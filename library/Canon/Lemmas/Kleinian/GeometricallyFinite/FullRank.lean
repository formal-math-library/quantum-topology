/-
A bounded parabolic point on the whole sphere carries two independent translations.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspRank
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser

/-!
# Cusps bounded on the whole sphere have full rank

The converse of `Kleinian.isBoundedParabolicPoint_univ_of_translations`: in a discrete group the
stabiliser of a point that is bounded parabolic on the whole sphere holds translations in two
independent directions.  So every parabolic element fixing such a point has its square in a free
abelian subgroup of rank two, which acts faithfully.

## Main results

* `Kleinian.exists_translationMatrix_pair`: the second translation.
* `Kleinian.exists_free_abelian_pair`: the free abelian group of rank two.
-/

open Filter Topology Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- **Two directions.**  With a parabolic element of a discrete group fixing a point that is
bounded parabolic on the whole sphere, the group has a translation at the point in a direction
independent of that of the parabolic element. -/
theorem exists_translationMatrix_pair {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {g τ : SL(2, ℂ)} (hτ : τ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (hb : IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity g OnePoint.infty)) :
    ∃ v w : ℂ, (w / v).im ≠ 0 ∧ g * translationMatrix v * g⁻¹ = τ * τ ∧
      g * translationMatrix w * g⁻¹ ∈ Γ := by
  obtain ⟨h0, h1, h2⟩ := parabolic_coordinates hpar hfix
  set v := 2 * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) with hvdef
  have hv0 : v ≠ 0 := mul_ne_zero two_ne_zero h2
  have hττ : g * translationMatrix v * g⁻¹ = τ * τ := by
    rw [hvdef, ← mul_self_eq_translationMatrix h0 h1]
    simp [mul_assoc]
  by_contra hcon
  push Not at hcon
  have hline : ∀ w, g * translationMatrix w * g⁻¹ ∈ Γ → (w / v).im = 0 := fun w hw => by
    by_contra h
    exact hcon v w h hττ hw
  -- the turns are `1` and `-1`
  have hturn : ∀ δ ∈ Γ, moebiusAtInfinity δ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty → cuspRot g δ = 1 ∨ cuspRot g δ = -1 := fun δ hδ hδg => by
    have hnorm := norm_apply_zero_zero_eq_one hτ hδ hpar hfix hδg
    set s := g⁻¹ * δ * g with hs
    have hs0 : s 1 0 = 0 := apply_one_zero_eq_zero_of_fixed hδg
    have e : s * translationMatrix v * s⁻¹ = translationMatrix (s 0 0 ^ 2 * v) := by
      obtain ⟨e00, e01, e10, e11⟩ := conj_translationMatrix_apply s v
      rw [hs0] at e00 e10 e11
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact e00.trans (by simp [translationMatrix])
      · exact e01.trans (by simp [translationMatrix])
      · exact e10.trans (by simp [translationMatrix])
      · exact e11.trans (by simp [translationMatrix])
    have him : (cuspRot g δ).im = 0 := by
      have hmem : g * translationMatrix (s 0 0 ^ 2 * v) * g⁻¹ ∈ Γ := by
        rw [← e, hs, show g * (g⁻¹ * δ * g * translationMatrix v * (g⁻¹ * δ * g)⁻¹) * g⁻¹ =
          δ * (g * translationMatrix v * g⁻¹) * δ⁻¹ by group, hττ]
        exact mul_mem (mul_mem hδ (mul_mem hτ hτ)) (inv_mem hδ)
      simpa [hv0, cuspRot, ← hs] using hline _ hmem
    have habs : ‖cuspRot g δ‖ = 1 := by rw [cuspRot, norm_pow, ← hs, hnorm, one_pow]
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, him, mul_zero, add_zero] at habs
    exact (mul_self_eq_one_iff.1 habs).imp
      (fun h => Complex.ext (by simpa using h) (by simpa using him))
      fun h => Complex.ext (by simpa using h) (by simpa using him)
  -- the translation parts stay in a strip
  have hzero : ∀ δ ∈ Γ, moebiusAtInfinity δ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty → cuspRot g δ = 1 → (cuspShift g δ / v).im = 0 := by
    intro δ hδ hδg hrot
    have hmem : g * translationMatrix (2 * cuspShift g δ) * g⁻¹ ∈ Γ := by
      rw [cuspShift, ← mul_self_eq_translationMatrix (apply_one_zero_eq_zero_of_fixed hδg) hrot,
        show g * (g⁻¹ * δ * g * (g⁻¹ * δ * g)) * g⁻¹ = δ * δ by group]
      exact mul_mem hδ hδ
    have := hline _ hmem
    rw [mul_div_assoc] at this
    simpa using this
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ δ ∈ Γ, moebiusAtInfinity δ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty → |(cuspShift g δ / v).im| ≤ c := by
    by_cases h : ∃ δ₀ ∈ Γ, moebiusAtInfinity δ₀ (moebiusAtInfinity g OnePoint.infty) =
        moebiusAtInfinity g OnePoint.infty ∧ cuspRot g δ₀ = -1
    · obtain ⟨δ₀, hδ₀, hδ₀g, hrot₀⟩ := h
      refine ⟨|(cuspShift g δ₀ / v).im|, fun δ hδ hδg => ?_⟩
      rcases hturn δ hδ hδg with hr | hr
      · rw [hzero δ hδ hδg hr, abs_zero]
        exact abs_nonneg _
      · have hfix' : moebiusAtInfinity (δ₀⁻¹ * δ) (moebiusAtInfinity g OnePoint.infty) =
            moebiusAtInfinity g OnePoint.infty := by
          rw [moebiusAtInfinity_mul, hδg, moebiusAtInfinity_inv_eq_self hδ₀g]
        have hr' : cuspRot g (δ₀⁻¹ * δ) = 1 := by
          have := cuspRot_mul (G := g) (δ := δ₀) hfix'
          rw [mul_inv_cancel_left, hr, hrot₀] at this
          linear_combination this
        have hs := cuspShift_mul (G := g) (δ := δ₀) hfix'
        rw [mul_inv_cancel_left, hrot₀] at hs
        have := hzero _ (mul_mem (inv_mem hδ₀) hδ) hfix' hr'
        rw [hs, add_div, neg_one_mul, neg_div, Complex.add_im, Complex.neg_im, this, neg_zero,
          zero_add]
    · refine ⟨0, fun δ hδ hδg => ?_⟩
      rcases hturn δ hδ hδg with hr | hr
      · rw [hzero δ hδ hδg hr, abs_zero]
      · exact absurd ⟨δ, hδ, hδg, hr⟩ h
  -- so a point far off the line stays far
  obtain ⟨-, K, hK, hxK, hcov⟩ := hb
  have hK' : IsCompact ((fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' (moebiusAtInfinity g⁻¹ '' K)) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
      (hK.image (OnePoint.continuous_gl_smul _)) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine OnePoint.ne_infty_iff_exists.1 fun e => hxK ?_
    rwa [← e, moebiusAtInfinity_apply_inv]
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  set t := c + max R 0 / ‖v‖ + 1
  obtain ⟨δ, hδ, hδg, hδK⟩ := hcov (moebiusAtInfinity g ((t * I * v : ℂ) : OnePoint ℂ)) trivial
    fun e => OnePoint.coe_ne_infty _ (MulAction.injective (SpecialLinearGroup.toGL g) e)
  have hval : moebiusAtInfinity (g⁻¹ * δ * g) ((t * I * v : ℂ) : OnePoint ℂ) =
      ((cuspRot g δ * (t * I * v) + cuspShift g δ : ℂ) : OnePoint ℂ) := by
    rw [moebiusAtInfinity_coe_of_upper (apply_one_zero_eq_zero_of_fixed hδg)]
    rfl
  rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul] at hval
  have hle := hR _ (show (cuspRot g δ * (t * I * v) + cuspShift g δ : ℂ) ∈
    (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' (moebiusAtInfinity g⁻¹ '' K) from ⟨_, hδK, hval⟩)
  have him : |((cuspRot g δ * (t * I * v) + cuspShift g δ) / v).im| ≤ max R 0 / ‖v‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hle.trans (le_max_left _ _)) (norm_nonneg v)
  rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ hv0, Complex.add_im, abs_le] at him
  have h3 := abs_le.1 (hc δ hδ hδg)
  rcases hturn δ hδ hδg with hr | hr <;>
  · simp [hr] at him
    linarith

/-- **Rank two.**  The square of a parabolic element fixing a point that is bounded parabolic on
the whole sphere lies in a free abelian subgroup of rank two, which acts faithfully. -/
theorem exists_free_abelian_pair {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] {τ : SL(2, ℂ)}
    {x : OnePoint ℂ} (hτ : τ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ x = x) (hb : IsBoundedParabolicPoint Γ Set.univ x) :
    ∃ f : Multiplicative (ℤ × ℤ) →* SL(2, ℂ), f.range ≤ Γ ∧ τ * τ ∈ f.range ∧
      Function.Injective (moebius.comp f) := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g OnePoint.infty = x at hg
  subst hg
  obtain ⟨v, w, hind, hv, hw⟩ := exists_translationMatrix_pair hτ hpar hfix hb
  have hv0 : v ≠ 0 := fun e => hind (by simp [e])
  let u : Multiplicative (ℤ × ℤ) → ℂ := fun p => p.toAdd.1 * v + p.toAdd.2 * w
  let f : Multiplicative (ℤ × ℤ) →* SL(2, ℂ) :=
    MonoidHom.mk' (fun p => g * translationMatrix (u p) * g⁻¹) fun p q => by
      rw [show u (p * q) = u p + u q by simp [u]; ring, translationMatrix_add_eq_mul]
      group
  refine ⟨f, ?_, ⟨Multiplicative.ofAdd (1, 0), by simp [f, u, hv]⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    have : f p = (g * translationMatrix v * g⁻¹) ^ p.toAdd.1 *
        (g * translationMatrix w * g⁻¹) ^ p.toAdd.2 := by
      rw [conj_zpow, conj_zpow, translationMatrix_intCast_mul, translationMatrix_intCast_mul]
      show g * translationMatrix (u p) * g⁻¹ = _
      rw [show u p = p.toAdd.1 * v + p.toAdd.2 * w from rfl, translationMatrix_add_eq_mul]
      group
    rw [this]
    exact mul_mem (zpow_mem (hv ▸ mul_mem hτ hτ) _) (zpow_mem hw _)
  · refine (injective_iff_map_eq_one _).2 fun p hp => ?_
    have h1 : translationMatrix (u p) = 1 ∨ translationMatrix (u p) = -1 := by
      refine (moebius_eq_one_iff _).1 ?_
      have : moebius g * moebius (translationMatrix (u p)) * (moebius g)⁻¹ = 1 := by
        rw [← map_inv, ← map_mul, ← map_mul]
        exact hp
      simpa [mul_inv_eq_one] using this
    have hu : u p = 0 := by
      rcases h1 with h | h
      · simpa [translationMatrix] using congrArg (fun A : SL(2, ℂ) => A 0 1) h
      · have := congrArg (fun A : SL(2, ℂ) => A 0 0) h
        norm_num [translationMatrix] at this
    have h2 : p.toAdd.2 = 0 := by
      by_contra hn
      refine hind ?_
      have e : w / v = ((-(p.toAdd.1 : ℝ) / p.toAdd.2 : ℝ) : ℂ) := by
        push_cast
        field_simp
        linear_combination hu
      rw [e, Complex.ofReal_im]
    have h1' : p.toAdd.1 = 0 := by simpa [u, h2, hv0] using hu
    exact Multiplicative.toAdd.injective (Prod.ext h1' h2)

end Kleinian
