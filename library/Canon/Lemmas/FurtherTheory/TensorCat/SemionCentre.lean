/-
No braided functor from the semion category to its centre centralises the semion category.
-/
import Canon.Lemmas.FurtherTheory.CentralHopfMonad.SemionExample
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# Central objects that centralise the semion category

The semion category sits in its Drinfeld centre by its braiding. The central objects that
centralise all of it carry the inverse braiding, so none of them has the self-braiding `i` of the
semion.

* `FurtherTheory.not_centralize_ofBraided_semion`: a linear braided functor from the semion
  category to its centre has a value that does not centralise the semion category.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat TensorCat.VecG groupCohomology
open CentralHopfMonad

/-- No linear braided functor `F` from the semion category to its centre has values that centralise
all objects with the half-braidings given by the braiding. -/
theorem not_centralize_ofBraided_semion (F : SemionCategory ⥤ DrinfeldCenter SemionCategory)
    [F.Monoidal] [F.Linear ℂ]
    (hb : ∀ s, μ F s s ≫ F.map (β_ s s).hom = (β_ (F.obj s) (F.obj s)).hom ≫ μ F s s)
    (hc : ∀ s y, Centralize ((DrinfeldCenter.ofBraided SemionCategory).obj y) (F.obj s)) :
    False := by
  let s := semionLine
  let X := F.obj s
  let x := (DrinfeldCenter.forget SemionCategory).obj X
  have h₁ : (β_ X X).hom = Complex.I • 𝟙 (X ⊗ X) := by
    have h := hb s
    rw [braiding_hom_single_self, semion_braid, if_pos ⟨rfl, rfl⟩, Functor.map_smul,
      CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h
    rw [← cancel_mono (μ F s s), ← h, Linear.smul_comp, Category.id_comp]
    rfl
  have h₂ : (β_ x x).hom ≫ (Complex.I • 𝟙 (x ⊗ x)) = 𝟙 (x ⊗ x) :=
    (congrArg (_ ≫ ·) (congrArg (DrinfeldCenter.forget SemionCategory).map h₁).symm).trans
      (congrArg (DrinfeldCenter.forget SemionCategory).map (hc s x))
  rw [Linear.comp_smul, Category.comp_id] at h₂
  -- so `x` has no coordinates: on each, the braiding is `1` or `i`, and never `-i`
  have hx : IsEmpty x.ι := ⟨fun p => by
    have h := congrArg (fun f => mat f (p, p) (p, p)) h₂
    simp only [mat_smul_apply, mat_id_apply_self] at h
    rw [mat_braiding_hom_swap, semion_braid] at h
    split_ifs at h
    · exact absurd (Complex.I_mul_I.symm.trans h) (by norm_num)
    · exact absurd (congrArg Complex.re (h : Complex.I * 1 = 1)) (by simp)⟩
  have h₃ : 𝟙 (F.obj (s ⊗ s)) = 0 := by
    have h : 𝟙 (X ⊗ X) = 0 := DrinfeldCenter.hom_ext (hom_ext fun p => (hx.false p.1).elim)
    rw [← cancel_epi (μ F s s), Category.comp_id, ← Category.id_comp (μ F s s), h,
      Limits.zero_comp, Limits.zero_comp]
  -- but the unit is a factor of `s ⊗ s`
  obtain ⟨i⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle semion) genTwo genTwo
  let e : s ⊗ s ≅ 𝟙_ SemionCategory := i ≪≫ eqToIso (by rw [genTwo_mul_genTwo]; rfl)
  have h₄ : 𝟙 (F.obj (𝟙_ SemionCategory)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← e.inv_hom_id, ← Category.id_comp e.hom, F.map_comp,
      F.map_comp, CategoryTheory.Functor.map_id, h₃, Limits.zero_comp, Limits.comp_zero]
  have h₅ : 𝟙 (𝟙_ (DrinfeldCenter SemionCategory)) = 0 := by
    rw [← cancel_mono (ε F), Category.id_comp, ← Category.comp_id (ε F), h₄, Limits.comp_zero,
      Limits.zero_comp]
  have h₆ : 𝟙 (𝟙_ SemionCategory) = 0 := congrArg (DrinfeldCenter.forget SemionCategory).map h₅
  have h₇ := congrArg (fun f => mat f PUnit.unit PUnit.unit) h₆
  simp only [mat_id_apply_self] at h₇
  exact one_ne_zero h₇

end FurtherTheory

end
