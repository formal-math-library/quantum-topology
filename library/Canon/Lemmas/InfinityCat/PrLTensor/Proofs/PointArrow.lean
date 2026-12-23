import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalHom
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Canon.Lemmas.InfinityCat.UniversalArrowCancellation

/-!
# The point of the empty family of presentable infinity-categories

The product of the empty family is a point, and a morphism from the empty family to a family of
presentable infinity-categories is a point of the product of its members.  So the empty family has a
universal arrow from the point to the products of the members, and also to their opposites.

## Main results

* `InfinityCat.PresentableFamily.isUniversalHom_toEmpty`
* `InfinityCat.PrLTensor.exists_isUniversalArrow`
* `InfinityCat.exists_isUniversalArrow_of_prLTensor`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory CoherentNerve
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

section Points

variable {Z X : SSet.{u}} {d : SimplexCategoryᵒᵖ}

/-- The simplex of maps out of a point with a value in the core is in the core. -/
theorem pointSimplex_mem_core {x : X.obj d} (hx : x ∈ (core X).obj d) :
    pointSimplex (Z := Z) x ∈ (core (sHom Z X)).obj d := by
  let f : X ⟶ sHom Z X :=
    { app := fun d => ↾pointSimplex
      naturality := fun d d' θ => by
        ext x
        exact (pointSimplex_map θ x).symm }
  exact ((coreMap f).app d ⟨x, hx⟩).2

/-- The value of a simplex in the core of maps out of a point is in the core. -/
theorem pointValue_mem_core [∀ c, Unique (Z.obj c)] {s : (sHom Z X).obj d}
    (hs : s ∈ (core (sHom Z X)).obj d) : pointValue s ∈ (core X).obj d := by
  let f : sHom Z X ⟶ X :=
    { app := fun d => ↾pointValue
      naturality := fun d d' θ => by
        ext s
        have h := pointSimplex_map (Z := Z) θ (pointValue s)
        rw [pointSimplex_pointValue] at h
        exact (congrArg pointValue h).trans (pointValue_pointSimplex _) }
  exact ((coreMap f).app d ⟨s, hs⟩).2

end Points

namespace PresentableFamily

/-- The family with no member. -/
def empty : subcategory.{w, u}.Obj :=
  (⟨0, Fin.elim0⟩ : PresentableFamily.{w, u})

/-- The product of the members of a family of presentable infinity-categories, as a simplicial
functor. -/
def product : EnrichedFunctor SSet.{u} subcategory.{w, u}.Obj CatObj.{u} :=
  subcategory.inclusion.comp SSet CatFamily.product

/-- The map to the product of the empty family. -/
def toEmpty (P : CatObj.{u}) : P ⟶ product.{w}.obj empty :=
  show P.carrier ⟶ piSSet (subcategory.{w, u}.obj empty).member from
    piSSetLift fun i : Fin 0 => i.elim0

/-- The morphisms from the empty family to a family are the points of its product. -/
theorem isUniversalHom_toEmpty {P : CatObj.{u}} [∀ c, Unique (P.carrier.obj c)] :
    IsUniversalHom product.{w} (toEmpty P) := fun Z d => by
  have (α : Fin (subcategory.{w, u}.obj empty).card → Option (Fin (subcategory.obj Z).card)) (j)
      (c : SimplexCategoryᵒᵖ) : Unique (((subcategory.obj empty).inputs α j).obj c) :=
    ⟨⟨fun i => Fin.elim0 i.1⟩, fun _ => funext fun i => Fin.elim0 i.1⟩
  have key (s : (sHom empty Z).obj d) : pointValue (Z := P.carrier)
      (X := piSSet (subcategory.obj Z).member)
      (sComp (constSimplex (toEmpty.{w} P) d) ((product.map empty Z).app d s)).1 =
        fun j => pointValue (Z := (subcategory.obj empty).inputs s.1.1 j) (s.1.2 j).1 :=
    funext fun j => congrArg ((s.1.2 j).1.app d (𝟙 d)) (Subsingleton.elim _ _)
  refine ⟨fun s t h => ?_, fun w => ?_⟩
  · have h' := (key s).symm.trans ((congrArg (fun z => pointValue (Z := P.carrier)
      (X := piSSet (subcategory.obj Z).member) z.1) h).trans (key t))
    obtain ⟨⟨α, s⟩, hs⟩ := s
    obtain ⟨⟨β, t⟩, ht⟩ := t
    obtain rfl : α = β := funext fun i => Fin.elim0 i
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    exact (pointSimplex_pointValue _).symm.trans
      ((congrArg pointSimplex (congrFun h' j)).trans (pointSimplex_pointValue _))
  · have hw (j : Fin (subcategory.obj Z).card) := ((coreMap (piSSetProj (X := (subcategory.obj
      Z).member) j)).app d ⟨_, pointValue_mem_core (Z := P.carrier) w.2⟩).2
    let s : (sHom empty Z).obj d := ⟨⟨Fin.elim0, fun j => ⟨pointSimplex _,
      pointSimplex_mem_core (hw j)⟩⟩, fun v j i => Fin.elim0 i.1⟩
    refine ⟨s, Subtype.ext ?_⟩
    exact (pointSimplex_pointValue (Z := P.carrier) (X := piSSet (subcategory.obj Z).member)
      _).symm.trans ((congrArg pointSimplex ((key s).trans
        (funext fun j => pointValue_pointSimplex _))).trans
          (pointSimplex_pointValue (Z := P.carrier) (X := piSSet (subcategory.obj Z).member) _))

end PresentableFamily

namespace PrLTensor

/-- Over the pointed set with only the base point there is only the empty family. -/
theorem eq_vertexOf_empty {x : PrLTensor.{w, u} _⦋0⦌} (hx : PrLTensor.proj.app _ x = NFin.pt 0) :
    x = CoherentNerve.vertexOf PresentableFamily.empty := by
  obtain ⟨⟨n, C⟩, rfl⟩ := exists_eq_vertexOf x
  have h : nerveEquiv.symm (FinPtd.of n) = NFin.pt 0 := (ComposableArrows.ext₀ rfl).trans hx
  obtain rfl : n = 0 := congrArg FinPtd.card (nerveEquiv.symm.injective h)
  exact congrArg _ (congrArg _ (Subsingleton.elim _ _))

/-- The empty family has a universal arrow from the point to the products of the members. -/
theorem exists_isUniversalArrow_empty (c : CatInfty.{u} _⦋0⦌)
    [∀ n, Unique ((CatInfty.obj c).obj.obj n)] :
    ∃ e : Edge c ((PrLTensor.inclusion.{w} ≫ CatInftyTimes.product).app _
      (CoherentNerve.vertexOf PresentableFamily.empty)),
      IsUniversalArrow (PrLTensor.inclusion ≫ CatInftyTimes.product) e := by
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := Straightening.kanComplex_mappingSpace
  have hv {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D] (X : D) :
      objVertex X = CoherentNerve.vertexOf X := eq_vertexOf_obj (objVertex X)
  obtain ⟨P, rfl⟩ := exists_eq_vertexOf c
  have (n : SimplexCategoryᵒᵖ) : Unique (P.carrier.obj n) :=
    inferInstanceAs (Unique ((CatInfty.obj (CoherentNerve.vertexOf P)).obj.obj n))
  exact ⟨Edge.mk (nerveEdge (PresentableFamily.toEmpty.{w} P)).edge
    ((nerveEdge _).src_eq.trans (hv P)) ((nerveEdge _).tgt_eq.trans ((hv _).trans
      (eq_vertexOf_obj ((mapOfEnriched PresentableFamily.product.{w, u}).app _
        (CoherentNerve.vertexOf PresentableFamily.empty))).symm)),
    PresentableFamily.isUniversalHom_toEmpty.isUniversalArrow _ rfl⟩

end PrLTensor

/-- An infinity-category that is equivalent to a point is so by an invertible edge. -/
theorem exists_isInvertibleEdge_of_isEquivalence_point (c : CatInfty.{u} _⦋0⦌)
    [∀ n, Unique ((CatInfty.obj c).obj.obj n)] {c' : CatInfty.{u} _⦋0⦌} {Z : SSet.{u}}
    [∀ n, Unique (Z.obj n)] {k : (CatInfty.obj c').obj ⟶ Z} (hk : IsEquivalence k) :
    ∃ f : Edge c c', IsInvertibleEdge f := by
  obtain ⟨P, rfl⟩ := exists_eq_vertexOf c
  obtain ⟨Q, rfl⟩ := exists_eq_vertexOf c'
  have (n : SimplexCategoryᵒᵖ) : Unique (P.carrier.obj n) :=
    inferInstanceAs (Unique ((CatInfty.obj (CoherentNerve.vertexOf P)).obj.obj n))
  obtain ⟨hQ, hZ, g, hg, hg'⟩ := hk
  let i : P.carrier ⟶ Z := { app := fun _ => ↾fun _ => default }
  have : IsIso i := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (i.app n) := (isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨default, Subsingleton.elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let φ : P ⟶ Q := show P.carrier ⟶ Q.carrier from i ≫ g
  have hφ : IsEquivalence (X := P.carrier) (Y := Q.carrier) φ :=
    (isEquivalence_of_isIso i).comp ⟨hZ, hQ, k, hg'.symm, hg.symm⟩
  refine ⟨Edge.mk (nerveEdge φ).edge ((nerveEdge φ).src_eq.trans (eq_vertexOf_obj (objVertex P)))
    ((nerveEdge φ).tgt_eq.trans (eq_vertexOf_obj (objVertex Q))), ?_⟩
  exact isInvertibleEdge_of_edge_eq (X := CatInfty.{u}) (f := Edge.mk' (nerveEdge φ).edge) rfl
    (CatObj.isInvertibleEdge_ofNerve φ hφ)

/-- **The universal arrow from the point.**  Let `e` be an equivalence to the operad of presentable
infinity-categories and `T` an equivalence of the infinity-category of infinity-categories with
itself that keeps the point.  Then an object over the pointed set with only the base point has a
universal arrow from the point to the values of `T` at the products of the members. -/
theorem PrLTensor.exists_isUniversalArrow {X : SSet.{u + 1}} {e : X ⟶ PrLTensor.{w, u}}
    (he : IsEquivalence e) {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsEquivalence T)
    (c : CatInfty.{u} _⦋0⦌) [∀ n, Unique ((CatInfty.obj c).obj.obj n)] {Z : SSet.{u}}
    [∀ n, Unique (Z.obj n)] {k : (CatInfty.obj (T.app _ c)).obj ⟶ Z} (hk : IsEquivalence k)
    {x : X _⦋0⦌} (hx : (e ≫ PrLTensor.proj).app _ x = NFin.pt 0) :
    ∃ η : Edge c (((e ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ≫ T).app _ x),
      IsUniversalArrow ((e ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ≫ T) η := by
  have := he.1
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨η, hη⟩ : ∃ η : Edge c ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ (e.app _ x)),
      IsUniversalArrow (PrLTensor.inclusion ≫ CatInftyTimes.product) η := by
    have h : e.app _ x = CoherentNerve.vertexOf PresentableFamily.empty :=
      PrLTensor.eq_vertexOf_empty hx
    rw [h]
    exact PrLTensor.exists_isUniversalArrow_empty c
  have h := (hη.precomp_of_isHomotopyEquivalence (d := x)
    (isFullyFaithful_iff.1 he.isFullyFaithful_mapSpace x)).map_of_isEquivalence hT
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_isEquivalence_point c hk
  obtain ⟨η', hη'⟩ := TwoCells.exists_homMk_eq (E := CatInfty.{u})
    (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk (η.map T).toTruncated)
  exact ⟨η', h.comp_left hf hη'.symm⟩

/-- The same for a model of the operad in a smaller universe and a map `T` that takes
infinity-categories to their opposites. -/
theorem exists_isUniversalArrow_of_prLTensor {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {e : SSet.uliftFunctor.{u + 1, u}.obj V ⟶ PrLTensor.{w, u}} (he : IsEquivalence e)
    (h : e ≫ PrLTensor.proj = SSet.uliftFunctor.{u + 1, u}.map q ≫ NFin.ofULift)
    {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsEquivalence T)
    (hT' : ∀ C : CatInfty.{u} _⦋0⦌, ∃ k : (CatInfty.obj (T.app _ C)).obj ⟶
      SSet.opFunctor.obj (CatInfty.obj C).obj, IsEquivalence k)
    (c : CatInfty.{u} _⦋0⦌) [∀ n, Unique ((CatInfty.obj c).obj.obj n)] {v : V _⦋0⦌}
    (hv : q.app _ v = NFin.pt 0) :
    ∃ η : Edge c (((e ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ≫ T).app _ ⟨v⟩),
      IsUniversalArrow ((e ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ≫ T) η := by
  obtain ⟨k, hk⟩ := hT' c
  have (n : SimplexCategoryᵒᵖ) : Unique ((SSet.opFunctor.obj (CatInfty.obj c).obj).obj n) :=
    inferInstanceAs (Unique ((CatInfty.obj c).obj.obj _))
  refine PrLTensor.exists_isUniversalArrow he hT c hk ?_
  rw [h]
  exact (congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hv).trans (ComposableArrows.ext₀ rfl)

end InfinityCat

end
