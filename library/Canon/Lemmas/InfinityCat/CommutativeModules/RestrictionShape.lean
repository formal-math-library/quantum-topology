import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily

/-!
# The shape of restriction of modules along an edge of algebras

Along an edge `f : A ⟶ B` of commutative algebras a module over `A` with an invertible map to one
over `B` is a map on pairs of a pointed set with a marked point and a level `0` or `1`.  It is
given on the level `1` by the module over `B` and on the sets marked at the base point by `f`.

## Main definitions and results

* `InfinityCat.MarkedPointed.WithLevel`, `InfinityCat.MarkedPointed.IsGivenPart`
* `InfinityCat.MarkedPointed.IsLevelwiseInert`
* `InfinityCat.MarkedPointed.restrictionFamilies`
* `InfinityCat.MarkedPointed.exists_given`: the maps given by a module and `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension

namespace InfinityCat.MarkedPointed

/-- Pointed sets with a marked point and a level. -/
abbrev WithLevel : Type u := MarkedPointed.{u} × Fin (1 + 1)

/-- The targets. -/
def levelTarget : nerve WithLevel.{u} ⟶ NFin.{u} :=
  nerveMap (CategoryTheory.Prod.fst _ _) ≫ target

/-- The objects where restriction is given: level `1`, or marked at the base point. -/
def IsGivenPart (a : WithLevel.{u}ᵒᵖ) : Prop :=
  a.unop.2 = 1 ∨ FinPtd.IsNull a.unop.1.hom

/-- A marking at the base point stays there. -/
theorem isNull_of_hom {x y : MarkedPointed.{u}} (g : x ⟶ y) (hx : FinPtd.IsNull x.hom) :
    FinPtd.IsNull y.hom := fun i ↦ by
  rw [← Under.w g]
  change Option.bind (x.hom i) _ = none
  rw [hx i]
  rfl

/-- A given chain is at the level `1` or marked at the base point. -/
theorem level_eq_one_or_isNull {d : ℕ} (x : ComposableArrows WithLevel.{u} d)
    (hx : ∀ i, IsGivenPart (op (x.obj i))) :
    (∀ i, (x.obj i).2 = 1) ∨ ∀ i, FinPtd.IsNull (x.obj i).1.hom := by
  by_contra h
  simp only [not_or, not_forall] at h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  have hi' : FinPtd.IsNull (x.obj i).1.hom := (hx i).resolve_left hi
  rcases le_total i j with h | h
  · exact hj (isNull_of_hom (x.map (homOfLE h)).1 hi')
  · refine hj ((hx j).resolve_left fun e ↦ hi ?_)
    refine le_antisymm (Fin.le_last (x.obj i).2) ?_
    have := leOfHom (x.map (homOfLE h)).2
    exact e ▸ this

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- A map carries the inert arrows at a single level to coCartesian edges. -/
def IsLevelwiseInert {X : SSet.{u}} (j : X ⟶ nerve WithLevel.{u}) (G : X ⟶ C) : Prop :=
  ∀ e : X _⦋1⦌, ((j.app _ e : ComposableArrows WithLevel.{u} 1).obj 0).2 =
      ((j.app _ e : ComposableArrows WithLevel.{u} 1).obj 1).2 →
    NFin.IsInertEdge (levelTarget.app _ (j.app _ e)) → IsCoCartesianEdge q (G.app _ e)

/-- The edge between the two levels at the identity of `⟨1⟩`. -/
def levelEdge : (nerve WithLevel.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (Prod.mkHom (𝟙 (Under.mk (𝟙 (FinPtd.of.{u} 1))))
    (homOfLE (Fin.zero_le (1 : Fin (1 + 1)))))

/-- The maps that give restrictions: inert preserving at each level and invertible between the
two levels at the identity of `⟨1⟩`. -/
def restrictionFamilies : Set (nerve WithLevel.{u} ⟶ C) :=
  {G | IsLevelwiseInert q (𝟙 _) G ∧ IsInvertibleEdge (Edge.mk' (G.app _ levelEdge))}

variable {q} {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {K : SSet.{u}}

/-- The level of a chain, as a simplex. -/
def level : nerve WithLevel.{u} ⟶ Δ[1] :=
  timesSplit MarkedPointed.{u} 1 ≫ snd _ _

/-- The values of the algebras of `f` at the targets, by levels. -/
noncomputable def levelAlgebras (f : Edge A B) : nerve WithLevel.{u} ⟶ C :=
  lift (level ≫ SSet.yonedaEquiv.symm f.edge) levelTarget ≫ algebraEval q

/-- They lie over the targets. -/
theorem levelAlgebras_comp (f : Edge A B) : levelAlgebras f ≫ q = levelTarget := by
  rw [levelAlgebras, Category.assoc, algebraEval_comp, lift_snd]

/-- The algebras along `f` at the level `1` are `B`. -/
theorem levelAlgebras_of_level_one (f : Edge A B) (d : SimplexCategoryᵒᵖ)
    (z : (nerve WithLevel.{u}).obj d)
    (h : ∀ i, ((z : ComposableArrows WithLevel.{u} d.unop.len).obj i).2 = 1) :
    (levelAlgebras f).app d z = (algebraEval q).app d
      ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op B,
        levelTarget.app d z) := by
  have e : level.app d z = SSet.stdSimplex.objEquiv.symm
      (d.unop.const ⦋0⦌ 0 ≫ SimplexCategory.δ 0) := by
    refine SSet.stdSimplex.ext _ _ fun i ↦ (h i).trans ?_
    rfl
  refine congrArg (fun b ↦ (algebraEval q).app d (b, levelTarget.app d z)) ?_
  change (SSet.yonedaEquiv.symm f.edge).app d (level.app d z) = _
  rw [e]
  refine Eq.trans ?_ (congrArg ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map
    (d.unop.const ⦋0⦌ 0).op) f.tgt_eq)
  exact CategoryTheory.Functor.map_comp_apply (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
    (SimplexCategory.δ 0).op (d.unop.const ⦋0⦌ 0).op f.edge

/-- At a single level an algebra carries inert arrows to coCartesian edges. -/
theorem levelAlgebras_inert (f : Edge A B) (e : (nerve WithLevel.{u}) _⦋1⦌)
    (he : ((e : ComposableArrows WithLevel.{u} 1).obj 0).2 =
      ((e : ComposableArrows WithLevel.{u} 1).obj 1).2)
    (hi : NFin.IsInertEdge (levelTarget.app _ e)) :
    IsCoCartesianEdge q ((levelAlgebras f).app _ e) := by
  let s : (Δ[1] : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.obj₀Equiv.symm ((e : ComposableArrows WithLevel.{u} 1).obj 0).2
  let b := (SSet.yonedaEquiv.symm f.edge).app _ s
  have e₁ : (SSet.yonedaEquiv.symm f.edge).app _ (level.app _ e) =
      (const b : NFin.{u} ⟶ _).app _ (levelTarget.app _ e) := by
    refine Eq.trans (congrArg _ (SSet.stdSimplex.ext (level.app _ e)
      ((Δ[1] : SSet.{u}).map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op s) fun i ↦ ?_))
      (NatTrans.naturality_apply _ _ _)
    fin_cases i
    · rfl
    · exact he.symm
  have h := ((isOperadMap_algebraSection q b).2 (levelTarget.app _ e) ⟨hi, fun n σ₀ τ h _ ↦
    ⟨τ, h.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩⟩).2
  exact Eq.mp (congrArg (fun w ↦ IsCoCartesianEdge q ((algebraEval q).app _
    (w, levelTarget.app _ e))) e₁.symm) h

/-- Two maps that agree where both apply give one map. -/
theorem exists_glue_two {X L D : SSet.{u}} (i : L ⟶ X) (one zero : X ⟶ D) (P N : X.Subcomplex)
    (hor : ∀ d z, i.app d z ∈ P.obj d ∨ i.app d z ∈ N.obj d)
    (hboth : ∀ d x, x ∈ P.obj d → x ∈ N.obj d → one.app d x = zero.app d x) :
    ∃ g : L ⟶ D, (∀ d z, i.app d z ∈ P.obj d → g.app d z = one.app d (i.app d z)) ∧
      ∀ d z, i.app d z ∈ N.obj d → g.app d z = zero.app d (i.app d z) := by
  classical
  let val : ∀ d, L.obj d → D.obj d := fun d z ↦
    if i.app d z ∈ P.obj d then one.app d (i.app d z) else zero.app d (i.app d z)
  have hone : ∀ d z, i.app d z ∈ P.obj d → val d z = one.app d (i.app d z) :=
    fun d z h ↦ if_pos h
  have hzero : ∀ d z, i.app d z ∈ N.obj d → val d z = zero.app d (i.app d z) := fun d z h ↦ by
    by_cases hP : i.app d z ∈ P.obj d
    · rw [hone d z hP, hboth d _ hP h]
    · exact if_neg hP
  refine ⟨{ app := fun d ↦ ↾val d, naturality := fun d d' α ↦ ?_ }, hone, hzero⟩
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  change val d' _ = D.map α (val d z)
  have e := NatTrans.naturality_apply i α z
  rcases hor d z with h | h
  · rw [hone d z h, hone d' _ (e ▸ P.map α h)]
    exact NatTrans.naturality_apply (i ≫ one) α z
  · rw [hzero d z h, hzero d' _ (e ▸ N.map α h)]
    exact NatTrans.naturality_apply (i ≫ zero) α z

/-- The chains at the level `1`. -/
def levelOne : (nerve WithLevel.{u}).Subcomplex where
  obj _ := {z | ∀ l, ((z : ComposableArrows WithLevel.{u} _).obj l).2 = 1}
  map _ _ h _ := h _

/-- The family `H` of modules over `B` and the edge `f` give values on the given part. -/
theorem exists_given (f : Edge A B) (H : nerve MarkedPointed.{u} ⊗ K ⟶ C)
    (hH : H ≫ q = fst _ _ ≫ target)
    (hnull : ∀ d x k, x ∈ null.obj d → H.app d (x, k) = (algebraEval q).app d
      ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op B,
        target.app d x))
    (hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H)) :
    ∃ g : (chainsIn IsGivenPart.{u} : SSet.{u}) ⊗ K ⟶ C,
      g ≫ q = fst _ _ ≫ (chainsIn IsGivenPart.{u}).ι ≫ levelTarget ∧
        (∀ t, IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι (lift (𝟙 _) (const t) ≫ g)) ∧
        (∀ d z k, z.1 ∈ levelOne.obj d →
            g.app d (z, k) = H.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d z.1, k)) ∧
        ∀ d z (k : K.obj d),
          (nerveMap (CategoryTheory.Prod.fst _ _)).app d z.1 ∈ null.obj d →
            g.app d (z, k) = (levelAlgebras f).app d z.1 := by
  obtain ⟨g, hone, hzero⟩ := exists_glue_two ((chainsIn IsGivenPart.{u}).ι ▷ K)
    (nerveMap (CategoryTheory.Prod.fst _ _) ▷ K ≫ H) (fst _ _ ≫ levelAlgebras f)
    (levelOne.preimage (fst _ _)) (null.preimage (fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _)))
    (fun d z ↦ level_eq_one_or_isNull _ z.1.2)
    (fun d z hP hN ↦ (hnull d _ z.2 hN).trans (levelAlgebras_of_level_one f d z.1 hP).symm)
  refine ⟨g, ?_, fun t e he hi ↦ ?_, fun d z k h ↦ hone d (z, k) h,
    fun d z k h ↦ hzero d (z, k) h⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    rcases level_eq_one_or_isNull _ z.1.2 with h | h
    · exact (congrArg (q.app d) (hone d z h)).trans (congrArg (fun φ ↦ φ.app d
        ((nerveMap (CategoryTheory.Prod.fst _ _)).app d z.1.1, z.2)) hH)
    · exact (congrArg (q.app d) (hzero d z h)).trans
        (congrArg (fun φ ↦ φ.app d z.1.1) (levelAlgebras_comp f))
  · let k := (const t : (chainsIn IsGivenPart.{u} : SSet.{u}) ⟶ K).app _ e
    rcases level_eq_one_or_isNull _ e.2 with h | h
    · exact Eq.mp (congrArg (IsCoCartesianEdge q) (hone _ (e, k) h).symm) (hinert t _ hi)
    · exact Eq.mp (congrArg (IsCoCartesianEdge q) (hzero _ (e, k) h).symm)
        (levelAlgebras_inert f e.1 he hi)

end InfinityCat.MarkedPointed
