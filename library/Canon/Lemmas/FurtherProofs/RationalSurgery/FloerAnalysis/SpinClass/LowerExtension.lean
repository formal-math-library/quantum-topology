/-
Functions without zeros on the level extend over the handlebody when they are one near the circles.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Canon.Lemmas.Topology.PoleDegree
import Mathlib.Analysis.Complex.Tietze

/-!
# Extension over the lower handlebody

A function without zeros on the level which is `1` near the lower circles is carried by the exit
map to the handlebody less the source, with the value `1` on the core.  On a small sphere about
the source it has a logarithm, so it extends over the source too.

## Main results

* `FloerAnalysis.SpinClass.exists_log_lenSphere`: logarithms on the sphere.
* `FloerAnalysis.SpinClass.LowerFlow.exists_extension`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A continuous complex function of a closed set extends. -/
theorem exists_continuous_eqOn {X : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (hs : IsClosed s) {f : X → ℂ} (hf : ContinuousOn f s) :
    ∃ F : X → ℂ, Continuous F ∧ EqOn F f s := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hs ⟨_, hf.domRestrict⟩
  exact ⟨G, G.continuous, fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩⟩

/-- The unit sphere of `ℝ × ℂ`. -/
def lenSphere : Set (ℝ × ℂ) := {Y | len Y = 1}

/-- The unit ball of `ℝ × ℂ`. -/
def lenBall : Set (ℝ × ℂ) := {Y | len Y ≤ 1}

/-- The unit ball is compact. -/
theorem isCompact_lenBall : IsCompact lenBall := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_len continuous_const)
    ((isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 1)).subset fun Y (hY : len Y ≤ 1) => ?_)
  have h := len_sq Y
  have h0 : 0 ≤ len Y := Real.sqrt_nonneg _
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  constructor
  · exact abs_le.2 ⟨by nlinarith [norm_nonneg Y.2], by nlinarith [norm_nonneg Y.2]⟩
  · nlinarith [norm_nonneg Y.2, sq_nonneg Y.1]

/-- **Logarithms on the sphere.** -/
theorem exists_log_lenSphere {f : ℝ × ℂ → ℂ} (hf : ContinuousOn f lenSphere)
    (h0 : ∀ Y ∈ lenSphere, f Y ≠ 0) :
    ∃ l : ℝ × ℂ → ℂ, Continuous l ∧ ∀ Y ∈ lenSphere, Complex.exp (l Y) = f Y := by
  -- the two hemispheres
  have hmem : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ η ∈ closedBall (0 : ℂ) 1,
      (σ * √(1 - ‖η‖ ^ 2), η) ∈ lenSphere := fun σ hσ η hη => by
    show len _ = 1
    rw [len]
    show √((σ * √(1 - ‖η‖ ^ 2)) ^ 2 + ‖η‖ ^ 2) = 1
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt (by
      nlinarith [norm_nonneg η, mem_closedBall_zero_iff.1 hη]), sub_add_cancel, Real.sqrt_one]
  have hlog : ∀ σ : ℝ, σ ^ 2 = 1 → ∃ l : ℂ → ℂ, Continuous l ∧
      ∀ η ∈ closedBall (0 : ℂ) 1, Complex.exp (l η) = f (σ * √(1 - ‖η‖ ^ 2), η) := fun σ hσ =>
    CircleLog.exists_continuousOn_log_closedBall (fun η => f (σ * √(1 - ‖η‖ ^ 2), η))
      (hf.comp (by fun_prop) (hmem σ hσ)) fun η hη => h0 _ (hmem σ hσ η hη)
  obtain ⟨p, hp, hpe⟩ := hlog 1 (by norm_num)
  obtain ⟨q, hq, hqe⟩ := hlog (-1) (by norm_num)
  have hrim : ∀ θ : ℝ, Complex.exp (p (rim θ)) = Complex.exp (q (rim θ)) := fun θ => by
    rw [hpe _ (rim_mem θ), hqe _ (rim_mem θ), norm_rim]
    norm_num
  have hk : ∀ η : ℂ, ‖η‖ = 1 → p η = q η + (p (rim 0) - q (rim 0)) := fun η hη => by
    have e := congrFun (Complex.eq_of_forall_exp_eq_exp
      ((hp.comp continuous_rim).sub (hq.comp continuous_rim))
      (continuous_const (y := p (rim 0) - q (rim 0))) (fun θ => by
        simp only [Pi.sub_apply, comp_apply]
        rw [Complex.exp_sub, Complex.exp_sub, hrim, hrim, div_self (Complex.exp_ne_zero _),
          div_self (Complex.exp_ne_zero _)]) (x₀ := 0) rfl) η.arg
    simp only [Pi.sub_apply, comp_apply] at e
    have hr : rim η.arg = η := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I η, hη, Complex.ofReal_one, one_mul]
      rfl
    rw [hr] at e
    linear_combination e
  have hN : IsClosed lenSphere := isClosed_eq continuous_len continuous_const
  have hb : ∀ Y ∈ lenSphere, Y.2 ∈ closedBall (0 : ℂ) 1 ∧ ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ σ * Y.1 →
      Y = (σ * √(1 - ‖Y.2‖ ^ 2), Y.2) := fun Y (hY : len Y = 1) => by
    have h := len_sq Y
    rw [hY, one_pow] at h
    refine ⟨mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg Y.2, sq_nonneg Y.1]),
      fun σ hσ hσY => Prod.ext ?_ rfl⟩
    show Y.1 = σ * √(1 - ‖Y.2‖ ^ 2)
    rw [show 1 - ‖Y.2‖ ^ 2 = (σ * Y.1) ^ 2 by rw [mul_pow, hσ]; linarith, Real.sqrt_sq hσY,
      ← mul_assoc, ← sq, hσ, one_mul]
  set c := p (rim 0) - q (rim 0)
  let l₀ : ℝ × ℂ → ℂ := fun Y => if 0 ≤ Y.1 then p Y.2 else q Y.2 + c
  have hl : ContinuousOn l₀ lenSphere := by
    refine ContinuousOn.if (fun Y hY => ?_) (hp.comp continuous_snd).continuousOn
      ((hq.comp continuous_snd).add continuous_const).continuousOn
    have h1 : Y.1 = 0 := ((frontier_le_subset_eq continuous_const continuous_fst) hY.2).symm
    have h := len_sq Y
    rw [show len Y = 1 from hY.1, h1] at h
    exact hk _ (by nlinarith [norm_nonneg Y.2])
  obtain ⟨l, hlc, hle⟩ := exists_continuous_eqOn hN hl
  refine ⟨l, hlc, fun Y hY => ?_⟩
  obtain ⟨hY2, hYσ⟩ := hb Y hY
  rw [hle hY]
  by_cases h1 : 0 ≤ Y.1
  · rw [show l₀ Y = p Y.2 from if_pos h1, hpe _ hY2]
    exact congrArg f (hYσ 1 (by norm_num) (by simpa using h1)).symm
  · have hexp : Complex.exp c = 1 := by
      rw [Complex.exp_sub, hrim, div_self (Complex.exp_ne_zero _)]
    rw [show l₀ Y = q Y.2 + c from if_neg h1, Complex.exp_add, hexp, mul_one, hqe _ hY2]
    exact congrArg f (hYσ (-1) (by norm_num) (by linarith [not_le.1 h1])).symm

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g)

open Classical in
/-- A function of the level carried to the handlebody, `1` on the core. -/
def carriedFun (q : M → ℂ) (p : M) : ℂ := if p ∈ F.crossing then q (F.exit p) else 1

variable {q : M → ℂ} {S V : Set M}

/-- The carried function is continuous where the exits are in its domain. -/
theorem continuousWithinAt_carriedFun (hq : ContinuousOn q S) (hV : IsOpen V)
    (hVc : ∀ i, F.circle i ⊆ V) (h1 : ∀ p ∈ S ∩ V, q p = 1) {P : Set M}
    (hP : P ⊆ F.below) (hPS : ∀ p ∈ P, p ∈ F.crossing → F.exit p ∈ S)
    {p : M} (hp : p ∈ P) (h0 : p ≠ F.a₀) : ContinuousWithinAt (F.carriedFun q) P p := by
  classical
  by_cases hc : p ∈ F.crossing
  · have hn := (F.isOpen_crossing.mem_nhds hc)
    have hm : MapsTo F.exit (P ∩ F.crossing) S := fun r hr => hPS r hr.1 hr.2
    have h : ContinuousWithinAt (fun r => q (F.exit r)) (P ∩ F.crossing) p :=
      ((hq.comp (F.continuousOn_exit.mono inter_subset_right) hm) p ⟨hp, hc⟩)
    rw [← continuousWithinAt_inter hn]
    exact h.congr (fun r hr => if_pos hr.2) (if_pos hc)
  · refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (1 : ℂ))) ?_
      (if_neg hc)
    filter_upwards [(F.eventually_exit_mem ⟨hP hp, hc⟩ h0 hV hVc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hrP
    by_cases hrc : r ∈ F.crossing
    · show (if r ∈ F.crossing then q (F.exit r) else 1) = 1
      rw [if_pos hrc]
      exact h1 _ ⟨hPS r hrP hrc, hr (hP hrP) hrc⟩
    · exact if_neg hrc

omit [T2Space M] [CompactSpace M] in
/-- The carried function has no zero. -/
theorem carriedFun_ne_zero (h0 : ∀ p ∈ S, q p ≠ 0) {p : M}
    (hp : p ∈ F.crossing → F.exit p ∈ S) : F.carriedFun q p ≠ 0 := by
  unfold carriedFun
  split_ifs with hc
  exacts [h0 _ (hp hc), one_ne_zero]

/-- A linear change of coordinates into a ball of the chart at the source, below the level. -/
def IsSourceFrame (κ : (ℝ × ℂ) ≃L[ℝ] R3) : Prop :=
  ∃ ρ : ℝ, ball 0 ρ ⊆ F.e₀.target ∧ ∀ Y, len Y ≤ 1 →
    κ Y ∈ ball (0 : R3) ρ ∧ F.f (F.e₀.symm (κ Y)) < F.c

/-- The point with given coordinates in a source frame. -/
def sourcePoint (κ : (ℝ × ℂ) ≃L[ℝ] R3) (Y : ℝ × ℂ) : M := F.e₀.symm (κ Y)

variable {F} {κ : (ℝ × ℂ) ≃L[ℝ] R3} (hκ : F.IsSourceFrame κ)

include hκ

omit [T2Space M] [CompactSpace M] in
/-- Points of the frame are in the chart and below. -/
theorem sourcePoint_spec {Y : ℝ × ℂ} (hY : len Y ≤ 1) :
    κ Y ∈ F.e₀.target ∧ F.sourcePoint κ Y ∈ F.below ∧ (F.sourcePoint κ Y = F.a₀ → Y = 0) := by
  obtain ⟨ρ, hρ, h⟩ := hκ
  refine ⟨hρ (h Y hY).1, (h Y hY).2.le, fun e => ?_⟩
  have h1 := congrArg F.e₀ e
  rw [sourcePoint, F.e₀.right_inv (hρ (h Y hY).1), F.e₀_a₀] at h1
  exact κ.injective (h1.trans (map_zero κ).symm)

omit [T2Space M] [CompactSpace M] in
/-- The points of the frame depend continuously on the coordinates. -/
theorem continuousAt_sourcePoint {Y : ℝ × ℂ} (hY : len Y ≤ 1) :
    ContinuousAt (F.sourcePoint κ) Y :=
  (F.e₀.continuousAt_symm (sourcePoint_spec hκ hY).1).comp κ.continuous.continuousAt

/-- **The extension.** -/
theorem exists_extension (hq : ContinuousOn q F.level) (h0 : ∀ p ∈ F.level, q p ≠ 0)
    (hV : IsOpen V) (hVc : ∀ i, F.circle i ⊆ V) (h1 : ∀ p ∈ F.level ∩ V, q p = 1) :
    ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
      ∀ p ∈ F.level, A p = q p := by
  classical
  set h := F.carriedFun q
  have hhc : ∀ p ∈ F.below, p ≠ F.a₀ → ContinuousWithinAt h F.below p := fun p hp =>
    F.continuousWithinAt_carriedFun hq hV hVc h1 Subset.rfl (fun r _ hr => F.exit_mem_level hr) hp
  have hh0 : ∀ p, h p ≠ 0 := fun p => F.carriedFun_ne_zero h0 F.exit_mem_level
  have hlen0 : ∀ Y : ℝ × ℂ, Y ∈ lenSphere → Y ≠ 0 := fun Y (hY : len Y = 1) e => by
    simp [e, len] at hY
  have hsph : ContinuousOn (fun Y => h (F.sourcePoint κ Y)) lenSphere := fun Y hY =>
    (hhc _ (sourcePoint_spec hκ (le_of_eq hY)).2.1
      (fun e => hlen0 Y hY ((sourcePoint_spec hκ (le_of_eq hY)).2.2 e))).comp
        (continuousAt_sourcePoint hκ (le_of_eq hY)).continuousWithinAt
        fun Y' hY' => (sourcePoint_spec hκ (le_of_eq hY')).2.1
  obtain ⟨l, hl, hle⟩ := exists_log_lenSphere hsph fun Y _ => hh0 _
  set B : Set M := F.sourcePoint κ '' lenBall
  set U : Set M := F.e₀.source ∩ F.e₀ ⁻¹' (κ '' {Y | len Y < 1})
  have hU : IsOpen U := F.e₀.isOpen_inter_preimage
    (κ.toHomeomorph.isOpenMap _ (isOpen_lt continuous_len continuous_const))
  have hUB : U ⊆ B := fun p ⟨hp, Y, hY, e⟩ => ⟨Y, (le_of_lt hY : len Y ≤ 1), by
    rw [sourcePoint, e, F.e₀.left_inv hp]⟩
  have hB : IsCompact B := isCompact_lenBall.image_of_continuousOn fun Y hY =>
    (continuousAt_sourcePoint hκ hY).continuousWithinAt
  have hBc : ∀ p ∈ B, p ∈ F.e₀.source ∧ len (κ.symm (F.e₀ p)) ≤ 1 ∧
      F.sourcePoint κ (κ.symm (F.e₀ p)) = p := by
    rintro _ ⟨Y, hY, rfl⟩
    have ht := (sourcePoint_spec hκ hY).1
    have e : κ.symm (F.e₀ (F.sourcePoint κ Y)) = Y := by
      rw [sourcePoint, F.e₀.right_inv ht, κ.symm_apply_apply]
    exact ⟨F.e₀.map_target ht, by rw [e]; exact hY, by rw [e]⟩
  let A : M → ℂ := fun p => if p ∈ B then Complex.exp (l (κ.symm (F.e₀ p))) else h p
  have heq : ∀ p ∈ F.below \ U, A p = h p := fun p hp => by
    by_cases hpB : p ∈ B
    · obtain ⟨hs, hle1, e⟩ := hBc p hpB
      have h1' : len (κ.symm (F.e₀ p)) = 1 := hle1.antisymm (not_lt.1 fun hlt =>
        hp.2 ⟨hs, _, hlt, κ.apply_symm_apply _⟩)
      show (if p ∈ B then _ else _) = _
      rw [if_pos hpB, hle _ h1', e]
    · exact if_neg hpB
  have hBb : B ⊆ F.below := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (sourcePoint_spec hκ hY).2.1
  have hne : ∀ p ∈ F.below \ U, p ≠ F.a₀ := fun p hp e => hp.2 ⟨e ▸ F.mem_e₀,
    0, by simp [len], by rw [e, F.e₀_a₀, map_zero]⟩
  refine ⟨A, ?_, fun p _ => ?_, fun p hp => ?_⟩
  · rw [show F.below = B ∪ F.below \ U from Subset.antisymm
      (fun p hp => (em (p ∈ U)).elim (fun h => Or.inl (hUB h)) fun h => Or.inr ⟨hp, h⟩)
      (union_subset hBb sdiff_subset)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB.isClosed (F.isClosed_below.sdiff hU)
    · refine ContinuousOn.congr ?_ fun p hp => if_pos hp
      exact (Complex.continuous_exp.comp (hl.comp κ.symm.continuous)).comp_continuousOn
        (F.e₀.continuousOn.mono fun p hp => (hBc p hp).1)
    · exact ContinuousOn.congr (fun p hp =>
        (hhc p hp.1 (hne p hp)).mono sdiff_subset) heq
  · show (if p ∈ B then _ else _) ≠ _
    split_ifs
    exacts [Complex.exp_ne_zero _, hh0 p]
  · have hpU : p ∉ U := fun hpU => by
      obtain ⟨Y, hY, e⟩ := hUB hpU
      obtain ⟨ρ, -, hκ'⟩ := hκ
      exact (hκ' Y hY).2.ne (by rw [← sourcePoint, e]; exact hp)
    rw [heq p ⟨F.mem_below_of_level hp, hpU⟩]
    show (if p ∈ F.crossing then q (F.exit p) else 1) = _
    rw [if_pos (F.mem_crossing_of_level hp), F.exit_level hp]

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
