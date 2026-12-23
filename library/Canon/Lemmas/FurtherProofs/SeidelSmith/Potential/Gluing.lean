import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Gluing of potentials

A strictly plurisubharmonic function near a compact part of a family of complex submanifolds of a
Hermitian space is continued to all of them, and far out it is a multiple of the square of the norm
up to a constant.

## Main definitions and results

* `SeidelSmith.IsPotential`: a family of functions is strictly plurisubharmonic on a family of
  submanifolds.
* `SeidelSmith.exists_isPotential`.
-/

open Filter Function Set Topology
open scoped ContDiff

namespace SeidelSmith

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The functions `Φ (p, ·)` are strictly plurisubharmonic at the points of `F` in the directions
`T`. -/
def IsPotential (F : Set (P × E)) (T : P × E → Set E) (Φ : P × E → ℝ) : Prop :=
  ∀ x ∈ F, ∀ v ∈ T x, v ≠ 0 → 0 < levi (fun y => Φ (x.1, y)) x.2 v

variable {F : Set (P × E)} {T : P × E → Set E} {ψ Ψ u w : P × E → ℝ}

omit [NormedSpace ℝ P] in
theorem levi_slice_congr {x : P × E} (h : u =ᶠ[𝓝 x] w) {v : E} :
    levi (fun y => u (x.1, y)) x.2 v = levi (fun y => w (x.1, y)) x.2 v :=
  levi_congr (h.comp_tendsto (Continuous.prodMk_right x.1).continuousAt)

/-- The smooth maximum of two functions is a potential if each of them is one where it is not much
smaller than the other one. -/
theorem isPotential_softMax (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (h : IsPotential {x ∈ F | w x < u x + 1} T u) (h' : IsPotential F T w) :
    IsPotential F T (softMax u w) := fun x hx v hv hv0 =>
  levi_softMax_pos (u := fun y => u (x.1, y)) (w := fun y => w (x.1, y))
    (contDiff_infty.1 (hu.comp (contDiff_prodMk_right x.1)) 2)
    (contDiff_infty.1 (hw.comp (contDiff_prodMk_right x.1)) 2)
    (fun hx' => h x ⟨hx, hx'⟩ v hv hv0) fun _ => h' x hx v hv hv0

/-- **Gluing of potentials.**  On the part `ψ ≤ b` of a family of submanifolds let `Ψ` be a
potential.  It is continued from `ψ ≤ a` to the whole family, and far out the continuation is a
multiple of `‖y‖²` up to a constant. -/
theorem exists_isPotential [FiniteDimensional ℝ P] [FiniteDimensional ℂ E] (hψ : ContDiff ℝ ∞ ψ)
    (hψF : IsPotential F T ψ) {a b : ℝ} (hab : a < b) (hc : IsCompact {x ∈ F | ψ x ≤ b})
    {U : Set (P × E)} (hU : IsOpen U) (hFU : {x ∈ F | ψ x ≤ b} ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hΨF : IsPotential {x ∈ F | ψ x ≤ b} T Ψ) {A : ℝ} (hA : ∀ x ∈ F, ψ x ≤ A * (1 + ‖x.2‖ ^ 2)) :
    ∃ N₀ > 0, ∀ N ≥ N₀, ∃ Φ : P × E → ℝ, ContDiff ℝ ∞ Φ ∧ IsPotential F T Φ ∧
      (∀ x ∈ F, ψ x ≤ a → Φ =ᶠ[𝓝 x] Ψ) ∧
      ∃ R r : ℝ, ∀ x ∈ F, R < ‖x.2‖ → Φ =ᶠ[𝓝 x] fun z => N / 4 * ‖z.2‖ ^ 2 - r := by
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := exists_cutoff hU hc hFU
  let Ψ₁ : P × E → ℝ := fun x => χ x • Ψ x
  have hΨ₁ : ContDiff ℝ ∞ Ψ₁ := contDiff_smul_of_tsupport_subset hU hχ hχU hΨ
  have e₁ : ∀ x ∈ F, ψ x ≤ b → Ψ₁ =ᶠ[𝓝 x] Ψ := fun x hx hb => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (show x ∈ {x ∈ F | ψ x ≤ b} from ⟨hx, hb⟩))]
      with z hz
    simp [Ψ₁, hz]
  obtain ⟨m, hm⟩ := hΨ₁.continuous.bounded_above_of_compact_support hχc.smul_right
  have hm' : ∀ x, -m ≤ Ψ₁ x ∧ Ψ₁ x ≤ m := fun x => abs_le.1 (hm x)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  -- the smaller function near `ψ ≤ a`, the larger one for `b < ψ`
  let β : ℝ := (2 * m + 2) / (b - a)
  have hβ : 0 < β := div_pos (by linarith) (sub_pos.2 hab)
  have hβab : β * (b - a) = 2 * m + 2 := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
  let κ : P × E → ℝ := fun x => β * ψ x - (β * a + m + 1)
  have hκ : ContDiff ℝ ∞ κ := (contDiff_const.mul hψ).sub contDiff_const
  have hκF : IsPotential F T κ := fun x hx v hv hv0 => by
    rw [levi_sub_const, levi_const_mul (u := fun y => ψ (x.1, y))
      (contDiff_infty.1 (hψ.comp (contDiff_prodMk_right x.1)) 2)]
    exact mul_pos hβ (hψF x hx v hv hv0)
  let Φ₁ := softMax Ψ₁ κ
  have hΦ₁ : ContDiff ℝ ∞ Φ₁ := hΨ₁.add (contDiff_ramp.comp (hκ.sub hΨ₁))
  have hΦ₁F : IsPotential F T Φ₁ := by
    refine isPotential_softMax hΨ₁ hκ (fun x hx v hv hv0 => ?_) hκF
    have hb : ψ x ≤ b := by
      by_contra h
      have h1 : β * b < β * ψ x := mul_lt_mul_of_pos_left (not_le.1 h) hβ
      have h2 : κ x < Ψ₁ x + 1 := hx.2
      simp only [κ] at h2
      linarith [(hm' x).2]
    rw [levi_slice_congr (e₁ x hx.1 hb)]
    exact hΨF x ⟨hx.1, hb⟩ v hv hv0
  have e₂ : ∀ x ∈ F, ψ x ≤ a → Φ₁ =ᶠ[𝓝 x] Ψ := fun x hx ha => by
    refine (softMax_eventuallyEq_left hΨ₁.continuous hκ.continuous ?_).trans
      (e₁ x hx (ha.trans hab.le))
    have h1 : β * ψ x ≤ β * a := mul_le_mul_of_nonneg_left ha hβ.le
    simp only [κ]
    linarith [(hm' x).1]
  obtain ⟨ρ, hρ⟩ := (hc.image continuous_snd).isBounded.exists_norm_le
  refine ⟨4 * (β * |A| + 1), by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  let η : P × E → ℝ := fun x => N / 4 * ‖x.2‖ ^ 2 - (N / 4 * ρ ^ 2 + m + 1)
  have hη : ContDiff ℝ ∞ η :=
    (contDiff_const.mul ((contDiff_norm_sq ℂ).comp contDiff_snd)).sub contDiff_const
  have hηF : IsPotential F T η := fun x hx v hv hv0 => by
    rw [levi_sub_const, levi_const_mul (contDiff_norm_sq ℂ), levi_norm_sq]
    have := norm_pos_iff.2 hv0
    positivity
  refine ⟨softMax Φ₁ η, hΦ₁.add (contDiff_ramp.comp (hη.sub hΦ₁)),
    isPotential_softMax hΦ₁ hη (fun x hx => hΦ₁F x hx.1) hηF, fun x hx ha => ?_,
    β * |A| + |β * a| + 2 * m + N / 4 * ρ ^ 2 + 3, N / 4 * ρ ^ 2 + m + 1 + (1 - ramp 1),
    fun x hx hR => ?_⟩
  · refine (softMax_eventuallyEq_left hΦ₁.continuous hη.continuous ?_).trans (e₂ x hx ha)
    rw [(e₂ x hx ha).eq_of_nhds, ← (e₁ x hx (ha.trans hab.le)).eq_of_nhds]
    have h1 := hρ x.2 ⟨x, ⟨hx, ha.trans hab.le⟩, rfl⟩
    have h2 : N / 4 * ‖x.2‖ ^ 2 ≤ N / 4 * ρ ^ 2 := by gcongr
    simp only [η]
    linarith [(hm' x).1]
  · refine (softMax_eventuallyEq_right hΦ₁.continuous hη.continuous ?_).trans
      (Eventually.of_forall fun z => by simp only [η]; ring)
    have h0 : 0 ≤ β * |A| * (1 + ‖x.2‖ ^ 2) := by positivity
    have h1 : β * ψ x ≤ β * |A| * (1 + ‖x.2‖ ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hA x hx).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) hβ.le
    have h2 : Φ₁ x ≤ m + β * |A| * (1 + ‖x.2‖ ^ 2) + |β * a| := softMax_le.trans (max_le
      (by linarith [(hm' x).2, abs_nonneg (β * a)])
      (by simp only [κ]; linarith [neg_le_abs (β * a)]))
    have h3 : (β * |A| + 1) * ‖x.2‖ ^ 2 ≤ N / 4 * ‖x.2‖ ^ 2 := by
      gcongr
      linarith
    have h4 : 0 ≤ N / 4 * ρ ^ 2 := by positivity
    have h5 : ‖x.2‖ ≤ ‖x.2‖ ^ 2 := le_self_pow₀ (by
      linarith [abs_nonneg (β * a), mul_nonneg hβ.le (abs_nonneg A)]) two_ne_zero
    simp only [η]
    linarith

end SeidelSmith
