/-
The pieces of a broken limit of monopoles at an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Pieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Transform
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EndLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LimitFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular

/-!
# The pieces of a broken limit at an end

A sequence of monopoles on an end with regular data tends to a broken trajectory.  The pieces which
are lost are trajectories between generators, and each of them has a positive flow.  So the flow
from the limit of the first piece to that of the last one is at least the number of the lost pieces.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.isGenerator`: the pairs between the
  pieces are generators.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.le_flow`: the flow.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Limits of trajectories are trajectories**, also if the times are multiplied by a sign. -/
theorem SliceDatum.isFlowOn_of_tendsToPath {D : SliceDatum} {σ : ℝ} (hσ : σ * σ = 1) {J : Set ℝ}
    (hJ : {t | σ * t ∈ J}.OrdConnected) (hJ' : {t | σ * t ∈ J}.Nontrivial)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {w : ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (h : TendsToPath D.frame J z w)
    (hf : ∀ t, σ * t ∈ J → ∀ᶠ n in atTop, timeDeriv 1 (fun s => z n (σ * s)) t =
      -gradient D.isLocalFrameOn D.field D.perturbation (z n (σ * t))) :
    IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | σ * t ∈ J}
      fun t => w (σ * t) := by
  have hσs {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun t => z (σ * t) :=
    isSmoothFamily_comp hz (contDiff_const.mul contDiff_id)
  have ht : IsTame D.isLocalFrameOn D.field D.perturbation := D.isTame
  refine (isTameFamily_const D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    ht).isFlowOn_of_tendsToPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero tendsto_id
    (fun z hz => IsSmoothMap.isSmoothFamily ht.smooth hz)
    (fun t x _ => by simp [fieldNorm_zero_right]) hJ hJ' (fun n => hσs (hz n)) (hσs hw) ?_ hf
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul]
    exact h
  · simpa only [neg_one_mul] using h.neg D.isLocalFrameOn hz hw

namespace SpincBundle.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
  {e : S.End}

/-- **The flows form a cocycle.** -/
theorem flow_add {x y z : MonopoleFloer.Field e.datum.Slice} (hx : IsSmoothField x)
    (hy : IsSmoothField y) (hz : IsSmoothField z) : e.flow x y + e.flow y z = e.flow x z := by
  unfold flow
  split_ifs
  · exact SliceDatum.flow_add hx hy hz
  · rw [add_comm]
    exact SliceDatum.flow_add hz hy hx

theorem flow_self {x : MonopoleFloer.Field e.datum.Slice} (hx : IsSmoothField x) :
    e.flow x x = 0 := by
  have h := flow_add (e := e) hx hx hx
  omega

/-- A path from `x` to `y` which is a trajectory if its times are multiplied by the sign of the
end. -/
theorem isFlowLine_of_sign {w : ℝ → MonopoleFloer.Field e.datum.Slice}
    {x y : MonopoleFloer.Field e.datum.Slice} (hw : IsSmoothFamily w)
    (h : ∀ t, timeDeriv 1 (fun s => w (e.sign * s)) t =
      -gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (w (e.sign * t)))
    (hx : TendsToField e.datum.frame atBot w x) (hy : TendsToField e.datum.frame atTop w y) :
    (0 < e.sign → IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation x y w) ∧
      (e.sign < 0 → IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation y x
        fun t => w (-t)) := by
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with hσ | hσ <;> rw [hσ]
  · simp only [hσ, one_mul] at h
    exact ⟨fun _ => ⟨hw, h, hx, hy⟩, fun h0 => by norm_num at h0⟩
  · simp only [hσ, neg_one_mul] at h
    exact ⟨fun h0 => by norm_num at h0, fun _ => ⟨isSmoothFamily_comp hw contDiff_neg, h,
      hy.comp tendsto_neg_atBot_atTop, hx.comp tendsto_neg_atTop_atBot⟩⟩

variable (he : e.datum.IsRegular)
include he

/-- The zeros of the gradient on a broken trajectory are generators, if the one where it begins is
allowed. -/
theorem isGenerator_of_isFlowLine {m : ℕ} {x : Fin (m + 1) → MonopoleFloer.Field e.datum.Slice}
    (hx : ∀ i, IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (x i))
    {w : Fin m → ℝ → MonopoleFloer.Field e.datum.Slice} (h : ∀ i, (0 < e.sign → IsFlowLine
      e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (x i.castSucc) (x i.succ) (w i)) ∧
      (e.sign < 0 → IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (x i.succ)
        (x i.castSucc) fun t => w i (-t))) (h0 : 0 < e.sign → x 0 ∈ e.datum.allowed)
    (hl : e.sign < 0 → x (Fin.last m) ∈ e.datum.allowed) (i : Fin (m + 1)) :
    e.datum.IsGenerator (x i) := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one e.sign_mul_self) with hσ | hσ
  · have h1 := he.isGenerator_of_isFlowLine (x := fun i => x i.rev) (fun i => hx _)
      (fun i => ⟨_, by simpa only [Fin.rev_castSucc, Fin.rev_succ] using (h i.rev).2 hσ⟩)
      (by simpa only [Fin.rev_zero] using hl hσ) i.rev
    rwa [Fin.rev_rev] at h1
  · exact he.isGenerator_of_isFlowLine hx (fun i => ⟨_, (h i).1 hσ⟩) (h0 hσ) i

/-- **Trajectories which move** have a positive flow. -/
theorem flow_pos {x y : MonopoleFloer.Field e.datum.Slice} (hx : e.datum.IsGenerator x)
    (hy : e.datum.IsGenerator y) {w : ℝ → MonopoleFloer.Field e.datum.Slice} (h : (0 < e.sign →
      IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation x y w) ∧ (e.sign < 0 →
        IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation y x fun t => w (-t)))
    (hw : ∃ s, w s ≠ w 0) : 0 < e.flow x y := by
  obtain ⟨s, hs⟩ := hw
  unfold flow
  split_ifs with hσ
  · exact he.flow_pos hx hy (h.1 hσ) ⟨s, hs⟩
  · exact he.flow_pos hy hx (h.2 ((not_lt.1 hσ).lt_of_ne (left_ne_zero_of_mul_eq_one
      e.sign_mul_self))) ⟨-s, by simpa using hs⟩

omit he

namespace IsBrokenLimit

variable {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ}
  {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
  (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
include h

/-- The times of the later pieces tend to infinity. -/
theorem tendsto_time {i : Fin (m + 1)} (hi : i ≠ 0) : Tendsto (τ i) atTop atTop := by
  refine (tendsto_atTop_add_const_right _ t₀
    (h.tendsto_sub 0 i (Fin.pos_of_ne_zero hi))).congr fun n => ?_
  rw [h.first, sub_add_cancel]

/-- The times near those of a piece. -/
theorem eventually_mem (i : Fin (m + 1)) {s : ℝ} (hs : i = 0 → 0 ≤ s) :
    ∀ᶠ n in atTop, τ i n + s ∈ {s : ℝ | t₀ ≤ s ∧ (s : EReal) ≤ ⊤} := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact .of_forall fun n => ⟨by rw [h.first]; linarith [hs rfl], le_top⟩
  · filter_upwards [(h.tendsto_time hi).eventually_ge_atTop (t₀ - s)] with n hn
    exact ⟨by linarith, le_top⟩

/-- **The pieces are trajectories**, after their times are multiplied by the sign of the end. -/
theorem isFlowOn_piece (i : Fin (m + 1)) : IsFlowOn e.datum.isLocalFrameOn e.datum.field
    (fun _ => e.datum.perturbation) {t | i = 0 → 0 ≤ e.sign * t} fun t => w i (e.sign * t) := by
  have hσ (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  refine SliceDatum.isFlowOn_of_tendsToPath e.sign_mul_self (J := {s | i = 0 → 0 ≤ s})
    (z := fun n s => z n (τ i n + s)) ⟨fun a ha b hb t ht hi => ?_⟩ ?_ (fun n => ?_)
    (h.isSmoothFamily i) ((h.tendsToPath i).mono fun s hs => h.eventually_mem i hs) fun t ht => ?_
  · rcases mul_self_eq_one_iff.1 e.sign_mul_self with h1 | h1 <;>
      simp only [h1, one_mul, neg_one_mul, mem_ofPred_eq] at ha hb ⊢ <;>
      linarith [ha hi, hb hi, ht.1, ht.2]
  · refine ⟨e.sign * 1, fun _ => ?_, e.sign * 2, fun _ => ?_, ?_⟩
    · rw [hσ]
      norm_num
    · rw [hσ]
      norm_num
    · intro h1
      have h2 := congrArg (e.sign * ·) h1
      simp only [hσ] at h2
      norm_num at h2
  · exact isSmoothFamily_comp (h.isSmoothFamily_path n) (contDiff_const.add contDiff_id)
  · filter_upwards [h.eventually_mem i ht] with n hn
    have h1 : (fun s => z n (τ i n + e.sign * s)) =
        fun s => (fun t => z n (e.sign * t)) (s + e.sign * τ i n) := funext fun s => by
      simp only [mul_add, hσ, add_comm]
    have h2 := (h.isFlowOn n).2 (t + e.sign * τ i n) (by
      rw [mem_ofPred_eq, mul_add, hσ, add_comm]
      exact hn)
    simp only [mul_add, hσ] at h2
    rw [h1, add_comm (τ i n)]
    exact (timeDeriv_shift (fun t => z n (e.sign * t)) _ _).trans h2

/-- The later pieces begin and all pieces end at the pairs between them. -/
theorem tendsToField_atTop (i : Fin (m + 1)) :
    TendsToField e.datum.frame atTop (w i) (x i.succ) :=
  (h.toTendsToBroken.tendsToField e.datum.isLocalFrameOn h.isSmoothFamily_path h.isSmoothFamily
    h.isSmoothField i).1 fun _ hs => h.eventually_mem i fun _ => hs

theorem tendsToField_atBot {i : Fin (m + 1)} (hi : i ≠ 0) :
    TendsToField e.datum.frame atBot (w i) (x i.castSucc) :=
  (h.toTendsToBroken.tendsToField e.datum.isLocalFrameOn h.isSmoothFamily_path h.isSmoothFamily
    h.isSmoothField i).2 fun _ _ => h.eventually_mem i fun h0 => (hi h0).elim

/-- **The lost pieces** are trajectories between the pairs. -/
theorem isFlowLine {i : Fin (m + 1)} (hi : i ≠ 0) :
    (0 < e.sign → IsFlowLine e.datum.isLocalFrameOn e.datum.field e.datum.perturbation
      (x i.castSucc) (x i.succ) (w i)) ∧ (e.sign < 0 → IsFlowLine e.datum.isLocalFrameOn
        e.datum.field e.datum.perturbation (x i.succ) (x i.castSucc) fun t => w i (-t)) :=
  isFlowLine_of_sign (h.isSmoothFamily i) (fun t => (h.isFlowOn_piece i).2 t fun h0 => (hi h0).elim)
    (h.tendsToField_atBot hi) (h.tendsToField_atTop i)

variable (he : e.datum.IsRegular)
include he

/-- **The pairs between the pieces are zeros of the gradient.** -/
theorem isStationary (i : Fin (m + 1)) :
    IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (x i.succ) :=
  he.isStationary_of_tendsToField e.sign_mul_self (T := 0)
    ⟨(h.isFlowOn_piece i).1, fun t ht => (h.isFlowOn_piece i).2 t fun _ => ht⟩
    (h.isSmoothField _) (h.tendsToField_atTop i)

/-- **The pairs between the pieces are generators** if the one where they begin is allowed. -/
theorem isGenerator (h1 : 0 < e.sign → x 1 ∈ e.datum.allowed)
    (hl : e.sign < 0 → x (Fin.last _) ∈ e.datum.allowed) (i : Fin (m + 1)) :
    e.datum.IsGenerator (x i.succ) :=
  isGenerator_of_isFlowLine he (x := fun i => x i.succ) (h.isStationary he)
    (fun i => Fin.succ_castSucc i ▸ h.isFlowLine i.succ_ne_zero) h1 hl i

/-- **The flow from the limit of the first piece** counts the lost trajectories. -/
theorem le_flow (hx : ∀ i : Fin (m + 1), e.datum.IsGenerator (x i.succ)) (i : Fin (m + 1)) :
    (i : ℤ) ≤ e.flow (x 1) (x i.succ) := by
  induction i using Fin.induction with
  | zero => exact (flow_self (h.isSmoothField _)).ge
  | succ i hi =>
    have h1 := flow_pos he (hx i.castSucc) (hx i.succ)
      (Fin.succ_castSucc i ▸ h.isFlowLine i.succ_ne_zero)
      ((h.moves _ i.succ_ne_zero).resolve_left fun h0 => EReal.coe_ne_top _ (h0 0)).2
    have h2 := flow_add (e := e) (h.isSmoothField 1) (h.isSmoothField i.castSucc.succ)
      (h.isSmoothField i.succ.succ)
    simp only [Fin.val_castSucc, Fin.val_succ] at hi ⊢
    omega

end IsBrokenLimit

end SpincBundle.End

end FurtherProofs.MonopoleKnot
