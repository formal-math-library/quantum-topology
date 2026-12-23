/-
Potentials from the values of the vertical lines.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.VerticalPotentials
import Mathlib.Analysis.Complex.Convex

/-!
# Potentials from the values of the vertical lines

Let a set have, but for finitely many places, nothing above or nothing below every point off it.
If the values of the vertical lines that miss it lie in one coset of a subgroup, then the cocycle
has a potential modulo this subgroup: the views from above and from below give one off the vertical
lines over the exceptional places, and these lines are thin.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isPotentialMod_of_finite`: extension over finitely many
  places.
* `FurtherProofs.HaydenSundberg.exists_isPotentialMod_of_lineValue`.
-/

open Set Topology VanKampen Function Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- A punctured disc is path connected. -/
theorem isPathConnected_ball_diff_singleton (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball c r \ {c}) := by
  have h := ((convex_halfSpace_re_lt (Real.log r)).isPathConnected
    ⟨((Real.log r - 1 : ℝ) : ℂ), by simp⟩).image (f := fun w => c + Complex.exp w) (by fun_prop)
  convert h using 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : w - c ≠ 0 := sub_ne_zero.2 h2
    refine ⟨Complex.log (w - c), ?_, by simp only [Complex.exp_log h3, add_sub_cancel]⟩
    rw [mem_ofPred_eq, Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 h3) (mem_ball_iff_norm.1 h1)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, fun h => Complex.exp_ne_zero v (add_eq_left.1 h)⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hv

/-- **Extension over finitely many places.**  A potential on an open part of an open set which has
all points of the set but those over finitely many places extends. -/
theorem exists_isPotentialMod_of_finite {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [Group H] {U D : Set (ℂ × F)} {Φ : ∀ a b : ℂ × F, Path a b → H} {N : Subgroup H}
    {φ : ℂ × F → H} (h : IsPotentialMod Φ N D φ) (hΦ : IsCocycleOn U Φ) (hU : IsOpen U)
    (hD : IsOpen D) {X : Set ℂ} (hX : X.Finite) (hXD : ∀ p ∈ U, p.1 ∉ X → p ∈ D) :
    ∃ ψ, IsPotentialMod Φ N U ψ := by
  -- near every point there are only points over other places, but for its own one
  have hr : ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∀ p ∈ ball x r, p.1 ≠ x.1 → p ∈ D := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    have hX' : (X \ {x.1})ᶜ ∈ 𝓝 x.1 := (hX.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl
    obtain ⟨s, hs, hsX⟩ := Metric.mem_nhds_iff.1 hX'
    refine ⟨min r s, lt_min hr hs, (ball_subset_ball (min_le_left _ _)).trans hrU, fun p hp hne =>
      hXD p (hrU (ball_subset_ball (min_le_left _ _) hp)) fun hpX => ?_⟩
    refine hsX (?_ : p.1 ∈ ball x.1 s) ⟨hpX, hne⟩
    exact (le_max_left _ _).trans_lt ((mem_ball.1 hp).trans_le (min_le_right _ _))
  -- a point moved to another place
  have hmove : ∀ (x : ℂ × F) (O : Set (ℂ × F)), IsOpen O → x ∈ O → ∀ c : ℂ,
      ∃ y ∈ O, y.1 ≠ c ∧ JoinedIn O x y := by
    intro x O hO hx c
    by_cases hc : x.1 = c
    swap
    · exact ⟨x, hx, hc, .refl hx⟩
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x hx
    have hy : (x.1 + (r / 2 : ℝ), x.2) ∈ ball x r := by
      rw [mem_ball_iff_norm, Prod.norm_def]
      simp [abs_of_pos hr, hr]
    refine ⟨_, hrO hy, by simp [← hc, hr.ne'], .of_segment_subset ?_⟩
    exact ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hrO
  refine h.exists_extension hΦ (fun x hx => ?_) fun x hx O hO hxO => ?_
  · obtain ⟨r, hr, hrU, hrD⟩ := hr x hx
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, convex_ball x r, hrU, fun a ha b hb => ?_⟩
    obtain ⟨a', ha', hac, hja⟩ := hmove a _ (isOpen_ball.inter hD) ha x.1
    obtain ⟨b', hb', hbc, hjb⟩ := hmove b _ (isOpen_ball.inter hD) hb x.1
    refine hja.trans (.trans ?_ hjb.symm)
    have hprod := (isPathConnected_ball_diff_singleton x.1 hr).prod
      ((convex_ball x.2 r).isPathConnected ⟨x.2, mem_ball_self hr⟩)
    have hmem : ∀ p ∈ ball x r, p.1 ≠ x.1 → p ∈ (ball x.1 r \ {x.1}) ×ˢ ball x.2 r :=
      fun p hp hne => ⟨⟨(le_max_left _ _).trans_lt (mem_ball.1 hp), hne⟩,
        (le_max_right _ _).trans_lt (mem_ball.1 hp)⟩
    refine (hprod.joinedIn a' (hmem a' ha'.1 hac) b' (hmem b' hb'.1 hbc)).mono fun p hp => ?_
    have hpr : p ∈ ball x r := mem_ball.2 (max_lt hp.1.1 hp.2)
    exact ⟨hpr, hrD p hpr hp.1.2⟩
  · obtain ⟨r, hr, hrU, hrD⟩ := hr x hx
    obtain ⟨y, hy, hne, -⟩ := hmove x _ (hO.inter isOpen_ball) ⟨hxO, mem_ball_self hr⟩ x.1
    exact ⟨y, hy.1, hrD y hy.2 hne⟩

/-- **Potentials from the values of the vertical lines.**  Up to a time let every point off the set
have nothing above it or nothing below it, but for finitely many places, and let the values of the
vertical lines that miss the set lie in one coset of a subgroup. -/
theorem exists_isPotentialMod_of_lineValue {T : Set (ℂ × ℝ × ℝ)} {H : Type} [Group H]
    {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H} {φ ψ : ℂ × ℝ × ℝ → H} (hΦ : IsCocycleOn Tᶜ Φ)
    (hT : IsClosed T) {m M : ℝ} (hm : ∀ p ∈ T, m < p.2.1) (hM : ∀ p ∈ T, p.2.1 < M)
    (hφ : IsPotentialMod Φ ⊥ (freeAbove T) φ) (hψ : IsPotentialMod Φ ⊥ (freeBelow T) ψ)
    {N : Subgroup H} {c : H} {ε : ℝ} (hN : ∀ q ∈ freeLines T, q.2 < ε → lineValue φ ψ q * c⁻¹ ∈ N)
    {X : Set ℂ} (hX : X.Finite)
    (hfree : ∀ p ∉ T, p.2.2 < ε → p.1 ∉ X → p ∈ freeAbove T ∪ freeBelow T) :
    ∃ χ, IsPotentialMod Φ N (Tᶜ ∩ {p | p.2.2 < ε}) χ := by
  classical
  have hV : IsOpen {p : ℂ × ℝ × ℝ | p.2.2 < ε} := isOpen_lt (by fun_prop) continuous_const
  have hA : IsOpen (freeAbove T) := freeAbove_eq hM ▸
    isOpen_keptIn (continuous_vertically (by fun_prop)) hT.isOpen_compl
  have hB : IsOpen (freeBelow T) := freeBelow_eq hm ▸
    isOpen_keptIn (continuous_vertically (by fun_prop)) hT.isOpen_compl
  have hD : (freeAbove T ∪ freeBelow T) ∩ {p | p.2.2 < ε} ⊆ Tᶜ := fun p hp h =>
    hp.1.elim (fun h1 => h1 _ le_rfl h) fun h1 => h1 _ le_rfl h
  refine exists_isPotentialMod_of_finite (D := (freeAbove T ∪ freeBelow T) ∩ {p | p.2.2 < ε})
    (φ := fun p => if p ∈ freeAbove T then φ p else c * ψ p)
    (.of_locally (hΦ.mono hD) fun p hp => ?_) (hΦ.mono inter_subset_left)
    (hT.isOpen_compl.inter hV) ((hA.union hB).inter hV) hX fun p hp hpX =>
      ⟨hfree p hp.1 hp.2 hpX, hp.2⟩
  by_cases hpA : p ∈ freeAbove T
  · refine ⟨_, hA.mem_nhds hpA,
      ((hφ.mono inter_subset_left).mono_right bot_le).congr fun q hq => ?_⟩
    rw [if_pos hq.1, mul_inv_cancel]
    exact N.one_mem
  · refine ⟨_, hB.mem_nhds (hp.1.resolve_left hpA),
      (((hψ.const_mul c).mono inter_subset_left).mono_right bot_le).congr fun q hq => ?_⟩
    by_cases hqA : q ∈ freeAbove T
    · have hline : (q.1, q.2.2) ∈ freeLines T := fun h => (le_total q.2.1 h).elim (hqA h) (hq.1 h)
      have h1 := hN _ hline hq.2.2
      rw [← lineValue_eq hφ hψ hline q.2.1] at h1
      rwa [if_pos hqA, mul_inv_rev, ← mul_assoc]
    · rw [if_neg hqA, mul_inv_cancel]
      exact N.one_mem

end FurtherProofs.HaydenSundberg

end
