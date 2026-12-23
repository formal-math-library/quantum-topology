/-
Potentials are continued from a ball by potentials that are flat far out.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Gluing

/-!
# Potentials with a flat end

On the part in a ball, every family of potentials agrees up to a factor and a constant with one that
is the flat potential far out.  Nothing is asked of the given potentials far out.

## Main results

* `SeidelSmith.exists_isPotential_flat`
* `SeidelSmith.exists_isPotentialFamily_eq`: for the levels of a function.
-/

open Filter Function Set Topology
open scoped ContDiff

namespace SeidelSmith

open Transport

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Potentials with a flat end.**  On the part in a ball a potential agrees, up to a factor and a
constant, with one that is the flat potential far out. -/
theorem exists_isPotential_flat {F : Set (P × E)} (hF : ∀ R, IsCompact {x ∈ F | ‖x.2‖ ≤ R})
    {T : P × E → Set E} {Φ : P × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hpos : IsPotential F T Φ) (R : ℝ) :
    ∃ (Ψ : P × E → ℝ) (c r : ℝ), 0 < c ∧ ContDiff ℝ ∞ Ψ ∧ IsPotential F T Ψ ∧
      (∀ x ∈ F, ‖x.2‖ ≤ R → Ψ =ᶠ[𝓝 x] fun z => c * (Φ z + r)) ∧
      ∃ R' : ℝ, ∀ x ∈ F, R' ≤ ‖x.2‖ → Ψ x = ‖x.2‖ ^ 2 / 4 := by
  have hψ : ContDiff ℝ ∞ fun x : P × E => ‖x.2‖ ^ 2 := (contDiff_norm_sq ℂ).comp contDiff_snd
  have hc : IsCompact {x ∈ F | ‖x.2‖ ^ 2 ≤ R ^ 2 + 1} := by
    have h : {x ∈ F | ‖x.2‖ ^ 2 ≤ R ^ 2 + 1} = {x ∈ F | ‖x.2‖ ≤ √(R ^ 2 + 1)} :=
      ext fun x => and_congr_right fun _ => (Real.le_sqrt (norm_nonneg _) (by positivity)).symm
    exact h ▸ hF _
  obtain ⟨N, hN, h⟩ := exists_isPotential (F := F) (T := T) (Ψ := Φ) hψ
    (fun x _ v _ hv => by
      rw [levi_norm_sq]
      have := norm_pos_iff.2 hv
      positivity) (lt_add_one (R ^ 2)) hc isOpen_univ (subset_univ _) hΦ.contDiffOn
    (fun x hx => hpos x hx.1) (A := 1) fun x _ => by linarith
  obtain ⟨Φ', hΦ', hpos', heq, R', r, hflat⟩ := h N le_rfl
  refine ⟨fun x => N⁻¹ * (Φ' x + r), N⁻¹, r, inv_pos.2 hN,
    contDiff_const.mul (hΦ'.add contDiff_const), fun x hx v hv hv0 => ?_, fun x hx hR => ?_, R' + 1,
    fun x hx hR => ?_⟩
  · have h1 : ContDiff ℝ 2 fun y => Φ' (x.1, y) := contDiff_infty.1
      (hΦ'.comp (contDiff_prodMk_right x.1)) 2
    have h2 : levi (fun y => Φ' (x.1, y) + r) x.2 v = levi (fun y => Φ' (x.1, y)) x.2 v := by
      simpa using levi_sub_const (u := fun y => Φ' (x.1, y)) (y := x.2) (v := v) (-r)
    rw [levi_const_mul (h1.add contDiff_const), h2]
    exact mul_pos (inv_pos.2 hN) (hpos' x hx v hv hv0)
  · filter_upwards [heq x hx (pow_le_pow_left₀ (norm_nonneg _) hR 2)] with z hz
    rw [hz]
  · have h1 : Φ' x = N / 4 * ‖x.2‖ ^ 2 - r := (hflat x hx (by linarith)).eq_of_nhds
    simp only [h1]
    field_simp
    ring

/-- **Families of potentials with a flat end.** -/
theorem exists_isPotentialFamily_eq {B W : Type*} [TopologicalSpace B] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {G : B × E → W} (hG : Continuous G) {b : P → B} (hb : Continuous b)
    {S : Set P} (hS : IsCompact S) {Φ : P → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ p ∈ S, ∀ y ∈ level G (b p),
      ∀ v, slope G (b p, y) v = 0 → v ≠ 0 → 0 < levi (Φ p) y v) (R : ℝ) :
    ∃ (Ψ : P → E → ℝ) (c r : ℝ), 0 < c ∧ IsPotentialFamily G b S 1 Ψ ∧
      ∀ p ∈ S, ∀ y ∈ level G (b p), ‖y‖ ≤ R →
        uncurry Ψ =ᶠ[𝓝 (p, y)] fun z => c * (Φ z.1 z.2 + r) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  let F : Set (P × E) := {x | x.1 ∈ S ∧ x.2 ∈ level G (b x.1)}
  have hF : IsClosed F := (hS.isClosed.preimage continuous_fst).inter (isClosed_eq
    (hG.comp ((hb.comp continuous_fst).prodMk continuous_snd)) continuous_const)
  obtain ⟨Ψ, c, r, hc, hΨ, hpos', heq, R', hR'⟩ := exists_isPotential_flat (F := F)
    (T := fun x => {v | slope G (b x.1, x.2) v = 0}) (fun R =>
      (hS.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset
        (hF.inter (isClosed_le continuous_snd.norm continuous_const)) fun x hx =>
          ⟨hx.1.1, mem_closedBall_zero_iff.2 hx.2⟩) hΦ
    (fun x hx v hv hv0 => hpos x.1 hx.1 x.2 hx.2 v hv hv0) R
  exact ⟨fun p y => Ψ (p, y), c, r, hc, ⟨hΨ, fun p hp y hy v hv => hpos' (p, y) ⟨hp, hy⟩ v hv,
    one_pos, R', fun p hp y hy hR => by rw [hR' (p, y) ⟨hp, hy⟩ hR, one_mul]⟩,
    fun p hp y hy hR => heq (p, y) ⟨hp, hy⟩ hR⟩

end SeidelSmith
