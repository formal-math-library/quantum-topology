/-
A correction which rises from the centres of boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Data

/-!
# The correction at the centres

A smooth function, between `-a / 2` and `-a / 4`, which is `boxBump (a / 2) (1 / 48)` on the part
of each box where both squared norms are at most `4 a`.

## Main definitions and results

* `HandleCalculus.Trisect.boxRise a`: the rise in one box.
* `HandleCalculus.Trisect.IsBoxData.exists_bump`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The rise in one box: `(X + Y) / 48` for `X + Y ≤ 8 a`, zero from `12 a` on. -/
def boxRise (a : ℝ) (z : ℂ × ℂ) : ℝ :=
  (1 / 48) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) *
    smoothTransition ((12 * a - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) / (4 * a))

/-- The rise vanishes from `12 a` on and is between zero and `a / 4`. -/
theorem boxRise_bounds {a : ℝ} (ha : 0 < a) (z : ℂ × ℂ) :
    0 ≤ boxRise a z ∧ boxRise a z ≤ a / 4 ∧
      (12 * a ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 → boxRise a z = 0) := by
  have hS : 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  have h0 := smoothTransition.nonneg ((12 * a - (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) / (4 * a))
  have hz : 12 * a ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 → boxRise a z = 0 := fun h => by
    rw [boxRise, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), mul_zero]
  refine ⟨mul_nonneg (by positivity) h0, ?_, hz⟩
  rcases le_total (12 * a) (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) with h | h
  · rw [hz h]; linarith
  · refine (mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)).trans ?_
    linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {m : ℕ} {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {C : Fin m → ℂ × ℂ → M} {a : ℝ}

/-- The correction. -/
theorem IsBoxData.exists_bump (h : IsBoxData f X φ C a) :
    ∃ Q : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Q ∧ (∀ x, -(a / 2) ≤ Q x ∧ Q x ≤ -(a / 4)) ∧
      ∀ i z, ‖z.1‖ ^ 2 ≤ 4 * a → ‖z.2‖ ^ 2 ≤ 4 * a →
        Q (C i z) = boxBump (a / 2) (1 / 48) z := by
  classical
  have ha := h.pos
  have ha4 := h.lt_quarter
  set P : M → ℝ := fun x => if hx : ∃ i, x ∈ C i '' boxDomain then
    boxRise a (invFunOn (C hx.choose) boxDomain x) else 0
  have hP : ∀ i, ∀ z ∈ (boxDomain : Set (ℂ × ℂ)), P (C i z) = boxRise a z := by
    intro i z hz
    have hx : ∃ j, C i z ∈ C j '' boxDomain := ⟨i, z, hz, rfl⟩
    have hj : hx.choose = i := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) hx.choose_spec ⟨z, hz, rfl⟩
    show (if hx : ∃ j, C i z ∈ C j '' boxDomain then _ else _) = _
    rw [dif_pos hx]
    simp only [hj, (h.box i).injOn.leftInvOn_invFunOn hz]
  have hsm : ContDiff ℝ ∞ (boxRise a) :=
    (contDiff_const.mul ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub
        ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))).div_const _))
  set K₀ : Set (ℂ × ℂ) := {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 12 * a}
  have hK₀d : K₀ ⊆ boxDomain := fun z (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 12 * a) =>
    mem_boxDomain_of_sq (by nlinarith [sq_nonneg ‖z.2‖]) (by nlinarith [sq_nonneg ‖z.1‖])
  have hK₀ : IsCompact K₀ := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset fun z hz => ?_)
    obtain ⟨h1, h2⟩ := hK₀d hz
    exact mem_closedBall_zero_iff.2 (max_le h1.le h2.le)
  have hcl : IsClosed (⋃ i, C i '' K₀) := (isCompact_iUnion fun i =>
    hK₀.image_of_continuousOn fun z hz =>
      ((h.box i).isLocalDiffeomorphAt z (hK₀d hz)).contMDiffAt.continuousAt.continuousWithinAt
    ).isClosed
  have hPs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ P := by
    intro x
    by_cases hx : ∃ i, x ∈ C i '' boxDomain
    · obtain ⟨i, z, hz, rfl⟩ := hx
      refine ((h.box i).isLocalDiffeomorphAt z hz).contMDiffAt_comp_iff_o.1 ?_
      refine (hsm.contMDiff z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_boxDomain.mem_nhds hz] with w hw using hP i w hw
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun hm => hx
        (let ⟨i, z, hz, e⟩ := mem_iUnion.1 hm; ⟨i, z, hK₀d hz, e⟩)] with y hy
      by_cases hy' : ∃ i, y ∈ C i '' boxDomain
      · obtain ⟨i, z, hz, rfl⟩ := hy'
        rw [hP i z hz]
        exact (boxRise_bounds ha z).2.2 (le_of_lt (not_le.1 fun hle =>
          hy (mem_iUnion.2 ⟨i, z, hle, rfl⟩)))
      · exact dif_neg hy'
  refine ⟨fun x => P x - a / 2, hPs.sub contMDiff_const, fun x => ?_, fun i z h1 h2 => ?_⟩
  · have : 0 ≤ P x ∧ P x ≤ a / 4 := by
      by_cases hx : ∃ i, x ∈ C i '' boxDomain
      · obtain ⟨i, z, hz, rfl⟩ := hx
        rw [hP i z hz]
        exact ⟨(boxRise_bounds ha z).1, (boxRise_bounds ha z).2.1⟩
      · rw [show P x = 0 from dif_neg hx]
        exact ⟨le_rfl, by linarith⟩
    constructor <;> linarith [this.1, this.2]
  · show P (C i z) - a / 2 = _
    rw [hP i z (mem_boxDomain_of_sq (by linarith) (by linarith)), boxRise,
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith), mul_one]
    rfl

end HandleCalculus.Trisect

end
