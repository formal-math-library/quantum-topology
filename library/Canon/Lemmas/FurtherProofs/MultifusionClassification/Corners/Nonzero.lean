/-
No corner of a multifusion 2-category with simple centre is zero.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Connected
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CutDown

/-!
# No corner is zero

Let `e` and `e'` be nonzero endomorphisms of the identity of the unit of a multifusion 2-category
whose centre is that of super vector spaces.  Then the action of `e` from the left and that of `e'`
from the right compose to something nonzero on some object: `e'` is a component of a morphism `t`
from the identity central endomorphism to the cofree one, `t` has a retraction, so `e ≫ t` is not
zero, and its values are these composites.  For idempotents this composite cuts out a summand of the
object, which lies in the corner.

* `FurtherProofs.MultifusionClassification.Framed.IsSplit.exists_not_isZero`: no corner is zero.
-/

universe u

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type u} [Field k] {D : LinearGrayCat.{u, u} k (Fin 1)}
  {e e' : 𝟙 (D.unit 0) ⟶ 𝟙 (D.unit 0)}

open MonoidalCategory in
/-- Morphisms from the identity central endomorphism that are not zero have a retraction. -/
theorem exists_comp_eq_id {J : D.CentralFunctor (SuperVec k).1} (hJ : J.lift.IsEquivalence)
    {A : D.CentralEnd} {g : 𝟙_ D.CentralEnd ⟶ A} (hg : g ≠ 0) : ∃ r : A ⟶ 𝟙_ _, g ≫ r = 𝟙 _ := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  have : Limits.HasKernels (SuperVec k).1 := IsLocallyFinite.hasKernels k _
  let ε := Functor.Monoidal.εIso J.lift
  let i := J.lift.objObjPreimageIso A
  obtain ⟨γ, hγ⟩ := J.lift.map_surjective (ε.inv ≫ g ≫ i.inv)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have h : J.lift.map (0 : 𝟙_ (SuperVec k).1 ⟶ J.lift.objPreimage A) = 0 :=
      CentralEnd.hom_ext fun i => by
        have := (J.linear i).1
        exact (J.fn i).map_zero _ _
    refine hg ?_
    rw [← cancel_epi ε.inv, ← cancel_mono i.inv, Category.assoc, ← hγ, h]
    simp
  obtain ⟨ρ, hρ⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k _) hγ0
  refine ⟨i.inv ≫ J.lift.map ρ ≫ ε.inv, ?_⟩
  simpa [hγ] using congrArg (ε.hom ≫ · ≫ ε.inv) (congrArg J.lift.map hρ)

/-- Endomorphisms of the identity of the unit that are not zero act together on some object. -/
theorem exists_scalar_comp_coscalar_ne_zero [IsAlgClosed k] (hD : D.IsMultifusion)
    {J : D.CentralFunctor (SuperVec k).1} (hJ : J.lift.IsEquivalence) (he : e ≠ 0) (he' : e' ≠ 0) :
    ∃ x : D.hom 0 0, scalar D e x ≫ coscalar D e' x ≠ 0 := by
  by_contra! h
  obtain ⟨A, c, hA, hu⟩ := exists_cofree (D := D) (𝟙 (D.unit 0))
    (fun i j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact hD.isFiniteSemisimpleTwoCategory) hD.hasDuals
  obtain ⟨t, r, hr, ht⟩ : ∃ (t : 𝟙 (D.unit 0) ⟶ A.app 0) (r : A.app 0 ⟶ 𝟙 (D.unit 0)),
      t ≫ r = 𝟙 _ ∧ ∀ x : D.hom 0 0, (D.actRight x).map t ≫ value A c x =
        eqToHom (actRight_obj_id x) ≫ coscalar D e' x := by
    obtain ⟨g, hg, -⟩ := hA (CentralEnd.unit D) e'
    have hg0 : g ≠ 0 := fun h0 => he' (by
      rw [← hg, h0]
      exact Limits.zero_comp)
    obtain ⟨r, hr⟩ := exists_comp_eq_id hJ hg0
    refine ⟨g.app 0, r.app 0, congrArg (LinearGrayCat.CentralEnd.Hom.app · 0) hr, fun x => ?_⟩
    refine (map_value g c x).trans ((congrArg (value _ · x) hg).trans ?_)
    simp [value, coscalar, CentralEnd.unit]
  have h1 : e ≫ t = 0 := eq_of_value (hu 0) fun x => by
    rw [Functor.map_comp, Category.assoc, ht, Functor.map_zero, Limits.zero_comp,
      ← cancel_epi (eqToHom (actRight_obj_id x).symm), Limits.comp_zero, ← h x, scalar]
    simp
  rw [← Category.comp_id e, ← hr, reassoc_of% h1, Limits.zero_comp] at he
  exact he rfl

end

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
  {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1} (hX : X.IsSplit)

include hX in
/-- **No corner is zero.** -/
theorem Framed.IsSplit.exists_not_isZero (i j : Fin (n + 1)) :
    ∃ x : (Framed.corners.obj X).toGrayCat.hom i j, ¬ Limits.IsZero (𝟙 x) := by
  obtain ⟨x, hx⟩ := exists_scalar_comp_coscalar_ne_zero hX.isMultifusion hX.isEquivalence_lift
    (hX.ne_zero i) (hX.ne_zero j)
  obtain ⟨y, l, r, s, p, hsp, h₁, h₂⟩ := exists_cutDown
    hX.isMultifusion.isFiniteSemisimpleTwoCategory (hX.idempotent i) (hX.idempotent j) x
  have hy := cornerPart_obj_iff.2 (h₁.trans h₂.symm)
  refine ⟨⟨y, hy⟩, fun h => hx ?_⟩
  have h3 := (isZero_corner_iff (x := ⟨y, hy⟩) (y := ⟨y, hy⟩) (𝟙 y)).1 h
  have h4 : Limits.IsZero (𝟙 y) :=
    (Limits.IsZero.iff_id_eq_zero _).2 (h₁.symm.trans (by simpa [scaled] using h3))
  have := hX.isMultifusion.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  have h5 := IsLocallyAdditive.isZero_comp_of_isZero_left
    ((IsLocallyAdditive.isZero_comp_of_isZero_right l h4).of_iso (ρ_ l).symm) r
  rw [← hsp, h5.eq_zero_of_src p, Limits.comp_zero]

end FurtherProofs.MultifusionClassification
