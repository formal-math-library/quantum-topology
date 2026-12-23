import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Morphisms given by their values at field-valued points

Morphisms from a reduced scheme to a separated one are determined by their values at field-valued
points, and local morphisms with prescribed values at these points can be glued.

## Main results

* `FurtherNotions.WeierstrassScheme.hom_ext_of_field`: the values determine the morphism.
* `FurtherNotions.WeierstrassScheme.exists_hom_of_field`: local morphisms can be glued.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable (R : Type u) [CommRing R]

/-- The spectrum of an algebra, as a scheme over the spectrum of the ring. -/
abbrev specOver (K : Type u) [CommRing K] [Algebra R K] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))

variable {R} {T Y : Over (Spec (.of R))}

/-- Morphisms from a reduced scheme to a separated scheme are determined by their values at
field-valued points. -/
theorem hom_ext_of_field [IsReduced T.left] [IsSeparated Y.hom] {f g : T ⟶ Y}
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ T), t ≫ f = t ≫ g) : f = g := by
  ext1
  refine ext_of_fromSpecResidueField_eq f.left g.left Y.hom Set.univ dense_univ (fun x _ => ?_)
    ((Over.w f).trans (Over.w g).symm)
  let K := T.left.residueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  let := φ.hom.toAlgebra
  exact congrArg (fun f => f.left) (h K (Over.homMk (T.left.fromSpecResidueField x) hφ.symm))

/-- Local morphisms from a reduced scheme to a separated scheme with prescribed values at
field-valued points can be glued. -/
theorem exists_hom_of_field [IsReduced T.left] [IsSeparated Y.hom]
    (F : ∀ (K : Type u) [Field K] [Algebra R K], (specOver R K ⟶ T) → (specOver R K ⟶ Y))
    (h : ∀ x : T.left, ∃ (U : Over (Spec (.of R))) (j : U ⟶ T) (r : U ⟶ Y),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧
        ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ U), t ≫ r = F K (t ≫ j)) :
    ∃ r : T ⟶ Y, ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ T), t ≫ r = F K t := by
  choose U j r hj hx hr using h
  let 𝒰 : T.left.OpenCover :=
    { I₀ := T.left
      X x := (U x).left
      f x := (j x).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x, hx x⟩, hj⟩ }
  have hc (x y : T.left) : pullback.fst (j x).left (j y).left ≫ (r x).left =
      pullback.snd (j x).left (j y).left ≫ (r y).left := by
    let V : Over (Spec (.of R)) := Over.mk (pullback.fst (j x).left (j y).left ≫ (U x).hom)
    let a : V ⟶ U x := Over.homMk (pullback.fst _ _)
    let b : V ⟶ U y := Over.homMk (pullback.snd _ _) (by
      rw [← Over.w (j y), ← pullback.condition_assoc, Over.w (j x)]
      rfl)
    have hab : a ≫ j x = b ≫ j y := by
      ext1
      exact pullback.condition
    have : IsReduced V.left := isReduced_of_isOpenImmersion (pullback.fst _ _ ≫ (j x).left)
    have : a ≫ r x = b ≫ r y := hom_ext_of_field fun K _ _ t => by
      rw [← Category.assoc, ← Category.assoc, hr, hr, Category.assoc, Category.assoc, hab]
    exact congrArg (fun f => f.left) this
  let g := 𝒰.glueMorphisms (fun x => (r x).left) hc
  have hg (x : T.left) : (j x).left ≫ g = (r x).left := 𝒰.ι_glueMorphisms _ hc x
  have hgY : g ≫ Y.hom = T.hom := 𝒰.hom_ext _ _ fun x => by
    change (j x).left ≫ g ≫ Y.hom = (j x).left ≫ T.hom
    rw [← Category.assoc, hg, Over.w, Over.w]
  refine ⟨Over.homMk g hgY, fun K _ _ t => ?_⟩
  let x := t.left (IsLocalRing.closedPoint K)
  have hlift : Set.range t.left ⊆ Set.range (j x).left := by
    rintro _ ⟨y, rfl⟩
    rw [show y = IsLocalRing.closedPoint K from Subsingleton.elim (α := Spec (.of K)) _ _]
    exact hx x
  let t' : specOver R K ⟶ U x := Over.homMk (IsOpenImmersion.lift (j x).left t.left hlift) (by
    rw [← Over.w (j x), IsOpenImmersion.lift_fac_assoc, Over.w])
  have ht' : t' ≫ j x = t := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  rw [← ht', ← hr]
  ext1
  exact (Category.assoc _ _ _).trans (congrArg (t'.left ≫ ·) (hg x))

end FurtherNotions.WeierstrassScheme
