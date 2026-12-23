import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# The trivial algebra among presentable infinity-categories

The families of points, with the only maps as operations, are a commutative algebra in the operad
of presentable infinity-categories.  All values of its diagram are points, so the elements of the
diagram are its base.

## Main definitions and results

* `InfinityCat.TrivialAlgebra.algebra`: the algebra.
* `InfinityCat.catElements.isIso_proj_of_isTerminal`: elements of a diagram of points.
* `InfinityCat.TrivialAlgebra.isIso_proj`: the elements of the trivial algebra are the base.
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalPiSSet {ι : Type} {X : ι → SSet.{u}} (h : ∀ i, IsTerminal (X i)) :
    IsTerminal (piSSet X) :=
  IsTerminal.ofUniqueHom (fun Z => piSSetLift fun i => (h i).from Z)
    fun _ _ => piSSet_hom_ext fun i => (h i).hom_ext _ _

/-- The elements of a diagram whose values are terminal are the base. -/
theorem catElements.isIso_proj_of_isTerminal {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (h : ∀ k : K _⦋0⦌, Nonempty (IsTerminal (CatInfty.obj (p.app (op ⦋0⦌) ⟨k⟩)).obj)) :
    IsIso (catElements.proj p) := by
  have hterm : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d)
      (j : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))),
      Nonempty (IsTerminal (CatObj.forget.obj ((show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) _ from
          p.app d ⟨x⟩).obj j))) := fun d x j => by
    let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ j.as.down
    obtain ⟨t⟩ := h (K.map v.op x)
    have e := NatTrans.naturality_apply p v.op ⟨x⟩
    have e' : CatObj.forget.obj ((show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin 1))) _ from
          p.app (op ⦋0⦌) ⟨K.map v.op x⟩).obj ⟨⟨0⟩⟩) = CatObj.forget.obj ((show EnrichedFunctor
        SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) _ from
          p.app d ⟨x⟩).obj j) :=
      congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        CatObj.{u} => CatObj.forget.obj (F.obj ⟨⟨0⟩⟩)) e
    exact ⟨e' ▸ t⟩
  have hbij : ∀ d, Function.Bijective ((catElements.proj p).app d) := fun d => by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · obtain ⟨x, c⟩ := a
      obtain ⟨x', c'⟩ := b
      obtain rfl : x = x' := hab
      exact congrArg (Sigma.mk x) (Subtype.ext (funext fun j => (hterm d x j).some.hom_ext _ _))
    · exact ⟨⟨x, ⟨fun j => (hterm d x j).some.from _, fun i j => (hterm d x j).some.hom_ext _ _⟩⟩,
        rfl⟩
  have : ∀ d, IsIso ((catElements.proj p).app d) := fun d =>
    (CategoryTheory.isIso_iff_bijective _).2 (hbij d)
  exact NatIso.isIso_of_isIso_app _

namespace TrivialAlgebra

/-- The point, a presentable infinity-category. -/
def point : PresentableObj.{w, u} :=
  ⟨nerve PUnit.{u + 1}, inferInstance, ZeroCategory.isPresentable⟩

/-- The family of `n` points. -/
abbrev family (n : ℕ) : PresentableFamily.subcategory.{w, u}.Obj := ⟨n, fun _ => point⟩

/-- The inputs of an operation on points form a point. -/
def isTerminalInputs {n : ℕ} {m : ℕ} (α : Fin n → Option (Fin m)) (j : Fin m) :
    IsTerminal ((PresentableFamily.toCatFamily (family.{w, u} n)).inputs α j) :=
  isTerminalPiSSet fun _ => ZeroCategory.isTerminalPoint

/-- The morphism of points over a pointed map. -/
def hom {m n : ℕ} (f : Fin m → Option (Fin n)) : family.{w, u} m ⟶ family n :=
  PrLTensor.familyHom (fun _ => point) (fun _ => point) f
    (fun _ => ZeroCategory.isTerminalPoint.from _)
    fun _ _ _ => ZeroCategory.preservesSmallColimits _

/-- The families of points, as a functor. -/
def functor : FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj n := family n.card
  map f := hom f
  map_id n := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    exact ZeroCategory.isTerminalPoint.hom_ext _ _
  map_comp {l m n} f g := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    exact ZeroCategory.isTerminalPoint.hom_ext _ _

/-- The section of the operad given by the points. -/
def sectionMap : NFin.{u + 1} ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x => (x : (nerve FinPtd.{u + 1}).obj d) ⋙ functor
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- The section lies over pointed finite sets. -/
theorem sectionMap_proj : sectionMap.{w, u} ≫ PrLTensor.proj = 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl

/-- Over an inert map the maps of points are strictly coCartesian. -/
theorem isStrictlyCoCartesian_hom {m n : ℕ} (f : Fin m → Option (Fin n))
    (hf : FinPtd.IsInert.{u + 1} (show FinPtd.of m ⟶ FinPtd.of n from f)) :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u} (hom f) := by
  intro Z β d x hx
  obtain ⟨⟨γ, s⟩, hs⟩ := x
  obtain rfl : γ = CatFamily.compIndex f β := hx 0
  choose σ hσ using fun k => Conjunction.exists_index (f := f) (β := β) (k := k)
  let R : ∀ k, (PresentableFamily.toCatFamily (family.{w, u} n)).inputs β k ⟶
      (PresentableFamily.toCatFamily (family.{w, u} m)).inputs (CatFamily.compIndex f β) k :=
    fun k => (isTerminalInputs _ k).from _
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (s k).1 ∈ (core _).obj d :=
    fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom ((PresentableFamily.toCatFamily (family.{w, u} m)).inputs
        (CatFamily.compIndex f β) k) ((PresentableFamily.toCatFamily Z).member k)).map e.op
          (s k).1)) rfl ((s k).2 e)).map (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) e.op _
  let t : (CatFamily.mapObj (PresentableFamily.toCatFamily (family.{w, u} n))
      (PresentableFamily.toCatFamily Z)).obj d := ⟨β, fun k => ⟨_, hcore k⟩⟩
  have hmem : t ∈ (PresentableFamily.subcategory.{w, u}.hom (family n) Z).obj d := by
    intro v k q y
    obtain ⟨i, hi, -⟩ := hf q.1
    obtain ⟨i', rfl⟩ : ∃ i', σ k i' = q := ⟨⟨i, by
      change (f i).bind β = some k
      rw [hi]
      exact q.2⟩, Subtype.ext (Option.some.inj ((hσ k _).symm.trans hi))⟩
    have hop : CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily (family.{w, u} n))
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op t)) k =
        R k ≫ CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily (family.{w, u} m))
          (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
            ⟨CatFamily.compIndex f β, s⟩)) k := by
      rfl
    rw [hop]
    have hins : ∀ x', piSSetInsert (σ k i') y ≫ R k = piSSetInsert (X := fun i :
        {i // CatFamily.compIndex f β i = some k} =>
          (PresentableFamily.toCatFamily (family.{w, u} m)).member i.1) i' x' := fun x' =>
      (isTerminalInputs _ k).hom_ext _ _
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily (family.{w, u} m))
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
          ⟨CatFamily.compIndex f β, s⟩)) k)
        (hins fun _ _ => nerveEquiv.symm PUnit.unit)))).mpr (hs v k i' _)
  refine ⟨⟨t, hmem⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g z => ?_)
    exact congrArg (CatFamily.evalSimplex (s k).1 c g)
      (SSet.yonedaEquiv.symm.injective ((isTerminalInputs _ k).hom_ext _ _))
  · rintro ⟨⟨β', t'⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c g ((R k).app c y)) h)
    exact congrArg (CatFamily.evalSimplex (t' k).1 c g)
      (SSet.yonedaEquiv.symm.injective ((isTerminalInputs _ k).hom_ext _ _))

/-- The section is a map of operads. -/
theorem isOperadMap_sectionMap :
    IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj sectionMap.{w, u} := by
  refine ⟨sectionMap_proj, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app sectionMap_proj.{w, u} (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf : FinPtd.IsInert f := he.1
    have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ Conjunction.index
      Conjunction.isConstantOnEdges_index PrLTensor.proj.{w, u} Conjunction.proj_app _
      (isStrictlyCoCartesian_hom f hf)
    have e' : sectionMap.{w, u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (hom f)) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact e'.symm ▸ h

/-- The trivial commutative algebra among presentable infinity-categories. -/
def algebra : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ sectionMap, by
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · exact congrArg (homVertexEquiv _ _) sectionMap_proj
    · change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ sectionMap))
      rw [Equiv.symm_apply_apply]
      exact isOperadMap_sectionMap⟩

/-- The elements of the trivial algebra are pointed finite sets. -/
theorem isIso_proj : IsIso (catElements.proj (PrLTensor.algebraDiagram algebra.{w, u})) := by
  refine catElements.isIso_proj_of_isTerminal _ fun k => ⟨?_⟩
  have e : algebraSection PrLTensor.proj.{w, u} algebra = sectionMap :=
    Equiv.symm_apply_apply _ _
  rw [PrLTensor.algebraDiagram, e]
  exact (isTerminalPiSSet (fun _ => ZeroCategory.isTerminalPoint) :
    IsTerminal (piSSet fun _ : Fin (nerveEquiv k).card => nerve PUnit.{u + 1}))

end TrivialAlgebra

end InfinityCat

end
