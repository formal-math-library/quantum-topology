import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Base change to a simplicial subset

The base change of a map of simplicial sets to a simplicial subset of the base is the preimage
of the simplicial subset.

## Main results

* `SSet.exists_iso_preimage_of_isPullback`
-/

universe u

open CategoryTheory

namespace SSet

/-- **The base change to a simplicial subset is its preimage**, also when the map is itself a base
change. -/
theorem exists_iso_preimage_of_isPullback {C S T E R : SSet.{u}} {q : C ⟶ T} {g : S ⟶ T}
    {t : E ⟶ C} {p : E ⟶ S} (sq : IsPullback t p q g) (A : S.Subcomplex) {r : R ⟶ C}
    {v : R ⟶ (A : SSet.{u})} (sq' : IsPullback r v q (A.ι ≫ g)) :
    ∃ c : R ⟶ E, c ≫ p = v ≫ A.ι ∧ Mono c ∧
      ∃ e : R ≅ (A.preimage p : SSet.{u}), e.hom ≫ (A.preimage p).ι = c := by
  let c : R ⟶ E := sq.lift r (v ≫ A.ι) (by rw [sq'.w, Category.assoc])
  have hct : c ≫ t = r := sq.lift_fst _ _ _
  have hcp : c ≫ p = v ≫ A.ι := sq.lift_snd _ _ _
  let i : R ⟶ (A.preimage p : SSet.{u}) := Subcomplex.lift c (by
    rintro Δ _ ⟨x, rfl⟩
    change p.app Δ (c.app Δ x) ∈ A.obj Δ
    rw [show p.app Δ (c.app Δ x) = A.ι.app Δ (v.app Δ x) from
      ConcreteCategory.congr_hom (congr_app hcp Δ) x]
    exact (v.app Δ x).2)
  let w : (A.preimage p : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift ((A.preimage p).ι ≫ p) (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  have hw : w ≫ A.ι = (A.preimage p).ι ≫ p := Subcomplex.lift_ι _ _
  have hi : i ≫ (A.preimage p).ι = c := Subcomplex.lift_ι _ _
  let j : (A.preimage p : SSet.{u}) ⟶ R :=
    sq'.lift ((A.preimage p).ι ≫ t) w (by rw [Category.assoc, sq.w, reassoc_of% hw])
  have h₁ : i ≫ j = 𝟙 R := by
    apply sq'.hom_ext
    · rw [Category.assoc, sq'.lift_fst, reassoc_of% hi, hct, Category.id_comp]
    · rw [Category.assoc, sq'.lift_snd, Category.id_comp, ← cancel_mono A.ι, Category.assoc, hw,
        reassoc_of% hi, hcp]
  have h₂ : j ≫ i = 𝟙 _ := by
    rw [← cancel_mono (A.preimage p).ι, Category.assoc, hi, Category.id_comp]
    apply sq.hom_ext
    · rw [Category.assoc, hct, sq'.lift_fst]
    · rw [Category.assoc, hcp, sq'.lift_snd_assoc, hw]
  exact ⟨c, hcp, hi ▸ @mono_comp _ _ _ _ _ i (mono_of_mono_fac h₁) _ _, ⟨i, j, h₁, h₂⟩, hi⟩

end SSet
