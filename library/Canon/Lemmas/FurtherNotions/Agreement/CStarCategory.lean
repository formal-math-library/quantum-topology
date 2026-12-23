import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.Lemmas.TensorCat.Unitary.CStarNormUnique
import Canon.FurtherNotions.Agreement.CStarCategory
import Canon.TensorCat.Unitary.CStarTensor

/-!
# The norm of a C*-category is given by its formula

`TensorCat.IsCStarCategory` asks that complete submultiplicative norms with the C*-identity exist.
They are given by the formula `FurtherNotions.cstarENorm`, so the two definitions of C*-categories are
the same.

## Main results

* `FurtherNotions.ofReal_eq_cstarENorm`: norms as in the definition are given by the formula.
* `FurtherNotions.isCStarCategory_iff_isSpectralCStarCategory`: **the two definitions agree**.
* `FurtherNotions.id_eq_zero_of_spectralRadius_smul`: without the square root the formula is a norm on
  the endomorphisms of zero objects alone.
-/

universe v u

namespace FurtherNotions

open CategoryTheory TensorCat TensorCat.DaggerCategory Filter Topology
open scoped ENNReal NNReal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- Complete submultiplicative norms with the C*-identity satisfy `‖f‖² = sup |z|`, over the numbers
`z` for which `f† ∘ f - z` is not invertible. -/
theorem ofReal_sq_eq_spectralRadius (hpos : IsCStarPositive C)
    (N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y))
    (hdef : ∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0)
    (hcomplete : ∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
      (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
        ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0))
    (hmul : ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g)
    (hstar : ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2)
    {X Y : C} (f : X ⟶ Y) :
    ENNReal.ofReal (N X Y f ^ 2) = spectralRadius ℂ (End.of (f ≫ dagger f)) := by
  by_cases hX : 𝟙 X = 0
  · have h0 : f = 0 := by rw [← Category.id_comp f, hX, Limits.zero_comp]
    have : Subsingleton (End X) := ⟨fun a b => by
      rw [← mul_one a, ← mul_one b, show (1 : End X) = 0 from hX, mul_zero, mul_zero]⟩
    rw [h0, map_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, spectralRadius,
      spectrum.of_subsingleton]
    simp
  · obtain ⟨g, hg⟩ := hpos f
    let _ : StarRing (End X) := starRingEnd X
    have : StarModule ℂ (End X) := starModuleEnd X
    have : Nontrivial (End X) := ⟨⟨1, 0, hX⟩⟩
    obtain ⟨h₁, z, hz, hzr⟩ := cstarNorm_sq_spectrum (A := End X) (N X X) (hdef X X)
      (hcomplete X X) (fun a b => (hmul X X X b a).trans_eq (mul_comm _ _))
      (fun a => hstar X X a) g
    have hN : N X Y f ^ 2 = N X X g ^ 2 := by rw [← hstar, ← hstar, hg]
    rw [hN, hg]
    refine le_antisymm ?_ (iSup₂_le fun w hw => ?_)
    · rw [← hzr, ofReal_norm]
      exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ spectrum ℂ (End.of (g ≫ dagger g))) => ‖w‖ₑ) z hz
    · rw [← enorm_eq_nnnorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h₁ w hw)

/-- **Complete submultiplicative norms with the C*-identity are given by the formula.** -/
theorem ofReal_eq_cstarENorm (hpos : IsCStarPositive C)
    (N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y))
    (hdef : ∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0)
    (hcomplete : ∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
      (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
        ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0))
    (hmul : ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g)
    (hstar : ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2)
    {X Y : C} (f : X ⟶ Y) : ENNReal.ofReal (N X Y f) = cstarENorm f := by
  have hf : 0 ≤ N X Y f := apply_nonneg _ _
  rw [cstarENorm, ← ofReal_sq_eq_spectralRadius hpos N hdef hcomplete hmul hstar,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hf]

variable (C) in
/-- **The two definitions of C*-categories agree**: complete submultiplicative norms with the
C*-identity exist exactly when the formula defines them. -/
theorem isCStarCategory_iff_isSpectralCStarCategory :
    IsCStarCategory C ↔ IsSpectralCStarCategory C := by
  constructor
  · rintro ⟨hpos, N, hdef, hcomplete, hmul, hstar⟩
    have key : ∀ {X Y : C} (f : X ⟶ Y), cstarENorm f = ENNReal.ofReal (N X Y f) := fun f =>
      (ofReal_eq_cstarENorm hpos N hdef hcomplete hmul hstar f).symm
    have hN : ∀ {X Y : C} (f : X ⟶ Y), 0 ≤ N X Y f := fun f => apply_nonneg _ _
    refine
      { cstarPositive := hpos
        ne_top := fun f => by rw [key]; exact ENNReal.ofReal_ne_top
        eq_zero := fun f hf => hdef _ _ f (le_antisymm (ENNReal.ofReal_eq_zero.1
          ((key f).symm.trans hf)) (hN f))
        add_le := fun f g => ?_
        smul := fun z f => ?_
        complete := fun {X Y} u hu => ?_
        comp_le := fun f g => ?_
        comp_dagger_self := fun f => ?_ }
    · rw [key, key, key, ← ENNReal.ofReal_add (hN f) (hN g)]
      exact ENNReal.ofReal_le_ofReal (map_add_le_add _ f g)
    · rw [key, key, map_smul_eq_mul, ENNReal.ofReal_mul (norm_nonneg z), ofReal_norm,
        enorm_eq_nnnorm]
    · obtain ⟨f, hf⟩ := hcomplete X Y u fun ε hε => by
        obtain ⟨n, hn⟩ := hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
        refine ⟨n, fun p hp q hq => ?_⟩
        have h := hn p hp q hq
        rw [key] at h
        exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h
      refine ⟨f, ?_⟩
      simp only [key]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal hf
    · rw [key, key, key, ← ENNReal.ofReal_mul (hN f)]
      exact ENNReal.ofReal_le_ofReal (hmul _ _ _ f g)
    · rw [key, key, hstar, ENNReal.ofReal_pow (hN f)]
  · intro h
    let N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y) := fun X Y =>
      Seminorm.of (fun f => (cstarENorm f).toReal)
        (fun f g => by
          rw [← ENNReal.toReal_add (h.ne_top f) (h.ne_top g)]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h.ne_top f, h.ne_top g⟩) (h.add_le f g))
        fun z f => by
          rw [h.smul, ENNReal.toReal_mul]
          rfl
    have key : ∀ {X Y : C} (f : X ⟶ Y), N X Y f = (cstarENorm f).toReal := fun f => rfl
    refine ⟨h.cstarPositive, N, fun X Y f hf => ?_, fun X Y u hu => ?_,
      fun X Y Z f g => ?_, fun X Y f => ?_⟩
    · exact h.eq_zero f (((ENNReal.toReal_eq_zero_iff _).1 hf).resolve_right (h.ne_top f))
    · obtain ⟨f, hf⟩ := h.complete u fun ε hε => by
        obtain rfl | hε' := eq_or_ne ε ∞
        · exact ⟨0, fun p _ q _ => (h.ne_top _).lt_top⟩
        · obtain ⟨n, hn⟩ := hu ε.toReal (ENNReal.toReal_pos hε.ne' hε')
          exact ⟨n, fun p hp q hq => (ENNReal.toReal_lt_toReal (h.ne_top _) hε').1 (hn p hp q hq)⟩
      exact ⟨f, (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf⟩
    · rw [key, key, key, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (h.ne_top f) (h.ne_top g)) (h.comp_le f g)
    · rw [key, key, h.comp_dagger_self, ENNReal.toReal_pow]

/-- Without the square root the formula is not homogeneous: if it doubles when the identity of an
object is doubled, then the object is a zero object. -/
theorem id_eq_zero_of_spectralRadius_smul {X : C}
    (h : spectralRadius ℂ (End.of (((2 : ℂ) • 𝟙 X) ≫ dagger ((2 : ℂ) • 𝟙 X))) =
      2 * spectralRadius ℂ (End.of (𝟙 X ≫ dagger (𝟙 X)))) : 𝟙 X = 0 := by
  by_contra hX
  have : Nontrivial (End X) := ⟨⟨1, 0, hX⟩⟩
  have key : ∀ c : ℂ, spectralRadius ℂ (End.of ((c • 𝟙 X) ≫ dagger (c • 𝟙 X))) =
      ‖c * starRingEnd ℂ c‖₊ := by
    intro c
    have hc : End.of ((c • 𝟙 X) ≫ dagger (c • 𝟙 X)) =
        algebraMap ℂ (End X) (c * starRingEnd ℂ c) := by
      rw [map_smulₛₗ, dagger_id, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm,
        Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hc, spectralRadius, spectrum.scalar_eq]
    simp
  have h1 := key 1
  rw [one_smul] at h1
  rw [key, h1] at h
  norm_num at h

end FurtherNotions
