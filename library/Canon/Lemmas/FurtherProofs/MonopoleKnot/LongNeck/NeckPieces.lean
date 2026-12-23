/-
The pieces of a broken limit of monopoles in a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.LimitEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Limit

/-!
# The pieces of a broken limit in a long neck

Monopoles in longer and longer necks tend to a broken trajectory.  The first piece belongs to the
left half and the last one to the right half.  The pieces between them are trajectories between
zeros of the gradient, and each of them has a positive flow if these are generators.

## Main results

* `FurtherProofs.MonopoleKnot.IsNeckLimit.swap`: the neck seen from the other side.
* `FurtherProofs.MonopoleKnot.IsNeckLimit.isGenerator`: the pairs between the pieces.
* `FurtherProofs.MonopoleKnot.IsNeckLimit.le_flow`: the flow.
* `FurtherProofs.MonopoleKnot.IsNeckLimit.exists_isAsymptotic`: the limit on the left half.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Broken limits of paths whose times are moved. -/
private theorem TendsToBroken.translate {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {N : ℕ} {J J' : ℕ → Set ℝ}
    {τ : Fin N → ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
    {x : Fin (N + 1) → MonopoleFloer.Field Y} (h : TendsToBroken e J τ z w x) (c : ℕ → ℝ)
    (hJ : ∀ n s, s ∈ J' n ↔ s - c n ∈ J n) :
    TendsToBroken e J' (fun i n => τ i n + c n) (fun n s => z n (s - c n)) w x where
  mem i n := (hJ n _).2 (by rw [add_sub_cancel_right]; exact h.mem i n)
  tendsto_sub i j hij := (h.tendsto_sub i j hij).congr fun n => by ring
  tendsToPath i := by
    have h1 (n : ℕ) (s : ℝ) : τ i n + c n + s - c n = τ i n + s := by ring
    simpa only [hJ, h1] using h.tendsToPath i
  tendsto_between k ε hε := (h.tendsto_between k ε hε).imp fun R hR => hR.mono
    fun n hn i s hs h1 h2 => hn i _ ((hJ n s).1 hs) (fun j hj => by linarith [h1 j hj])
      fun j hj => by linarith [h2 j hj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4} {r : ℕ → ℝ}
  {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {k : K} {t₀ : ℝ} {u : ∀ n, M n → PairSpace}
  {z : ℕ → ℝ → MonopoleFloer.Field (N k).Slice} {m : ℕ} {τ : Fin (m + 2) → ℕ → ℝ}
  {w : Fin (m + 2) → ℝ → MonopoleFloer.Field (N k).Slice}
  {x : Fin (m + 3) → MonopoleFloer.Field (N k).Slice}

namespace IsNeckLimit

variable (h : IsNeckLimit X W' W'' k t₀ u z τ w x)
include h

/-- **The neck seen from the other side.** -/
theorem swap (hε : ε' k = -ε k) :
    IsNeckLimit (fun n => (X n).swap) W'' W' k t₀ u (fun n t => z n (2 * r n + 6 - t))
      (fun i n => 2 * r n + 6 - τ i.rev n) (fun i t => w i.rev (-t)) fun i => x i.rev where
  toTendsToBroken := by
    have h1 := (h.toTendsToBroken.neg (N k).isLocalFrameOn h.isSmoothFamily_path
      h.isSmoothFamily).translate (J' := fun n => Icc t₀ (2 * r n + 6 - t₀))
        (fun n => 2 * r n + 6) fun n s => by
          rw [mem_ofPred_eq, mem_Icc, mem_Icc]
          constructor <;> intro h1 <;> constructor <;> linarith [h1.1, h1.2]
    simpa only [neg_add_eq_sub, neg_sub] using h1
  isSmoothFamily_path n := isSmoothFamily_comp (h.isSmoothFamily_path n)
    (contDiff_const.sub contDiff_id)
  isFlowOn n := by
    have hε' : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
    have h0 (t : ℝ) : 2 * r n + 6 - ε' k * t = ε k * (t + ε k * (2 * r n + 6)) := by
      rw [hε]
      linear_combination -(2 * r n + 6) * hε'
    have h1 : (fun t => z n (2 * r n + 6 - ε' k * t)) =
        fun t => (fun t => z n (ε k * t)) (t + ε k * (2 * r n + 6)) :=
      funext fun t => congrArg (z n) (h0 t)
    refine ⟨h1 ▸ isSmoothFamily_shift (h.isFlowOn n).1 _, fun t ht => ?_⟩
    have h2 := (h.isFlowOn n).2 (t + ε k * (2 * r n + 6)) (by
      rw [mem_ofPred_eq, ← h0]
      constructor <;> linarith [ht.1, ht.2])
    exact (congrArg (timeDeriv 1 · t) h1).trans ((timeDeriv_shift (fun t => z n (ε k * t)) _
      _).trans (h2.trans (congrArg (fun x => -gradient _ _ _ x) (congrFun h1 t).symm)))
  left n := h.right n
  right n t ht ht' := by
    rw [sub_sub_cancel]
    exact h.left n t ht ht'
  isSmoothFamily i := isSmoothFamily_comp (h.isSmoothFamily i.rev) contDiff_neg
  isSmoothField i := h.isSmoothField i.rev
  first n := by rw [Fin.rev_zero, h.last, sub_sub_cancel]
  last n := by rw [Fin.rev_last, h.first]
  moves i hi hi' := by
    obtain ⟨s, hs⟩ := h.moves i.rev (fun h1 => hi' (by rw [← Fin.rev_rev i, h1, Fin.rev_zero]))
      fun h1 => hi (by rw [← Fin.rev_rev i, h1, Fin.rev_last])
    exact ⟨-s, by rwa [neg_neg, neg_zero]⟩

/-- The times near those of a piece. -/
theorem eventually_mem {i : Fin (m + 2)} (hi : i ≠ Fin.last _) {s : ℝ} (hs : i = 0 → 0 ≤ s) :
    ∀ᶠ n in atTop, τ i n + s ∈ Icc t₀ (2 * r n + 6 - t₀) := by
  have h1 : ∀ᶠ n in atTop, t₀ ≤ τ i n + s := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact .of_forall fun n => by linarith [h.first n, hs rfl]
    · filter_upwards [(h.tendsto_sub 0 i (Fin.pos_of_ne_zero hi)).eventually_ge_atTop (-s)]
        with n hn
      linarith [h.first n]
  filter_upwards [h1, (h.tendsto_sub i (Fin.last _)
    (Fin.lt_last_iff_ne_last.2 hi)).eventually_ge_atTop s] with n h1 h2
  exact ⟨h1, by linarith [h.last n]⟩

/-- **The pieces are trajectories**, after their times are multiplied by the sign of the end. -/
theorem isFlowOn_piece {i : Fin (m + 2)} (hi : i ≠ Fin.last _) :
    IsFlowOn (N k).isLocalFrameOn (N k).field (fun _ => (N k).perturbation)
      {t | i = 0 → 0 ≤ ε k * t} fun t => w i (ε k * t) := by
  have hε : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  have hσ (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hε, one_mul]
  refine SliceDatum.isFlowOn_of_tendsToPath hε (J := {s | i = 0 → 0 ≤ s})
    (z := fun n s => z n (τ i n + s)) ⟨fun a ha b hb t ht hi => ?_⟩ ?_ (fun n => ?_)
    (h.isSmoothFamily i) ((h.tendsToPath i).mono fun s hs => h.eventually_mem hi hs) fun t ht => ?_
  · rcases mul_self_eq_one_iff.1 hε with h1 | h1 <;>
      simp only [h1, one_mul, neg_one_mul, mem_ofPred_eq] at ha hb ⊢ <;>
      linarith [ha hi, hb hi, ht.1, ht.2]
  · refine ⟨ε k * 1, fun _ => ?_, ε k * 2, fun _ => ?_, ?_⟩
    · rw [hσ]
      norm_num
    · rw [hσ]
      norm_num
    · intro h1
      have h2 := congrArg (ε k * ·) h1
      simp only [hσ] at h2
      norm_num at h2
  · exact isSmoothFamily_comp (h.isSmoothFamily_path n) (contDiff_const.add contDiff_id)
  · filter_upwards [h.eventually_mem hi ht] with n hn
    have h1 : (fun s => z n (τ i n + ε k * s)) =
        fun s => (fun t => z n (ε k * t)) (s + ε k * τ i n) := funext fun s => by
      simp only [mul_add, hσ, add_comm]
    have h2 := (h.isFlowOn n).2 (t + ε k * τ i n) (by
      rw [mem_ofPred_eq, mul_add, hσ, add_comm (ε k * t)]
      exact hn)
    simp only [mul_add, hσ] at h2
    rw [h1, add_comm (τ i n)]
    exact (timeDeriv_shift (fun t => z n (ε k * t)) _ _).trans h2

/-- The pieces end and the later pieces begin at the pairs between them. -/
theorem tendsToField_atTop {i : Fin (m + 2)} (hi : i ≠ Fin.last _) :
    TendsToField (N k).frame atTop (w i) (x i.succ) :=
  (h.toTendsToBroken.tendsToField (N k).isLocalFrameOn h.isSmoothFamily_path h.isSmoothFamily
    h.isSmoothField i).1 fun _ hs => h.eventually_mem hi fun _ => hs

theorem tendsToField_atBot {i : Fin (m + 2)} (hi : i ≠ Fin.last _) (hi' : i ≠ 0) :
    TendsToField (N k).frame atBot (w i) (x i.castSucc) :=
  (h.toTendsToBroken.tendsToField (N k).isLocalFrameOn h.isSmoothFamily_path h.isSmoothFamily
    h.isSmoothField i).2 fun _ _ => h.eventually_mem hi fun h0 => (hi' h0).elim

/-- **The lost pieces** are trajectories between the pairs. -/
theorem isFlowLine {i : Fin (m + 2)} (hi : i ≠ Fin.last _) (hi' : i ≠ 0) :
    (0 < ε k → IsFlowLine (N k).isLocalFrameOn (N k).field (N k).perturbation (x i.castSucc)
      (x i.succ) (w i)) ∧ (ε k < 0 → IsFlowLine (N k).isLocalFrameOn (N k).field (N k).perturbation
        (x i.succ) (x i.castSucc) fun t => w i (-t)) :=
  SpincBundle.End.isFlowLine_of_sign (e := W'.toEnd (.inl k)) (h.isSmoothFamily i)
    (fun t => (h.isFlowOn_piece hi).2 t fun h0 => (hi' h0).elim) (h.tendsToField_atBot hi hi')
      (h.tendsToField_atTop hi)

/-- The lost pieces in the order of the pairs between them. -/
private theorem isFlowLine_castSucc (i : Fin m) :
    (0 < ε k → IsFlowLine (N k).isLocalFrameOn (N k).field (N k).perturbation
      (x i.castSucc.castSucc.succ) (x i.succ.castSucc.succ) (w i.succ.castSucc)) ∧
    (ε k < 0 → IsFlowLine (N k).isLocalFrameOn (N k).field (N k).perturbation
      (x i.succ.castSucc.succ) (x i.castSucc.castSucc.succ) fun t => w i.succ.castSucc (-t)) := by
  have h1 : i.castSucc.succ ≠ Fin.last (m + 1) := Fin.succ_castSucc i ▸ (Fin.castSucc_lt_last _).ne
  rw [← Fin.succ_castSucc i, Fin.succ_castSucc i.castSucc]
  exact h.isFlowLine h1 (Fin.succ_ne_zero _)

variable (hN : (N k).IsRegular)
include hN

/-- **The pairs between the pieces are zeros of the gradient.** -/
theorem isStationary {i : Fin (m + 2)} (hi : i ≠ Fin.last _) :
    IsStationary (N k).isLocalFrameOn (N k).field (N k).perturbation (x i.succ) :=
  hN.isStationary_of_tendsToField (W'.sign_mul_self (.inl k)) (T := 0)
    ⟨(h.isFlowOn_piece hi).1, fun t ht => (h.isFlowOn_piece hi).2 t fun _ => ht⟩
    (h.isSmoothField _) (h.tendsToField_atTop hi)

/-- **The pairs between the pieces are generators** if the one where they begin is allowed. -/
theorem isGenerator (h1 : 0 < ε k → x 1 ∈ (N k).allowed)
    (hl : ε k < 0 → x (Fin.rev 1) ∈ (N k).allowed) (i : Fin (m + 1)) :
    (N k).IsGenerator (x i.castSucc.succ) := by
  have h0 : (Fin.last m).castSucc.succ = Fin.rev 1 := Fin.ext (by simp)
  exact SpincBundle.End.isGenerator_of_isFlowLine (e := W'.toEnd (.inl k)) hN
    (x := fun i => x i.castSucc.succ) (fun i => h.isStationary hN (Fin.castSucc_lt_last i).ne)
    h.isFlowLine_castSucc h1 (h0 ▸ hl) i

/-- **The flow from the limit on the left half** counts the lost trajectories. -/
theorem le_flow (hx : ∀ i : Fin (m + 1), (N k).IsGenerator (x i.castSucc.succ)) (i : Fin (m + 1)) :
    (i : ℤ) ≤ (W'.toEnd (.inl k)).flow (x 1) (x i.castSucc.succ) := by
  induction i using Fin.induction with
  | zero => exact (SpincBundle.End.flow_self (e := W'.toEnd (.inl k)) (h.isSmoothField _)).ge
  | succ i hi =>
    have h1 := SpincBundle.End.flow_pos (e := W'.toEnd (.inl k)) hN (hx i.castSucc) (hx i.succ)
      (h.isFlowLine_castSucc i) (h.moves _ (by simp) (Fin.castSucc_lt_last _).ne)
    have h2 := SpincBundle.End.flow_add (e := W'.toEnd (.inl k)) (h.isSmoothField 1)
      (h.isSmoothField i.castSucc.castSucc.succ) (h.isSmoothField i.succ.castSucc.succ)
    simp only [Fin.val_castSucc, Fin.val_succ] at hi ⊢
    omega

/-- **The limit on the left half** tends exponentially to the first of the monopoles between the
pieces. -/
theorem exists_isAsymptotic (hr : Tendsto r atTop atTop) {a : L → PairSpace}
    (ha : ∀ p, Tendsto (fun n => u n ((X n).left p)) atTop (𝓝 (a p))) :
    ∃ δ > 0, (W'.toEnd (.inl k)).IsAsymptotic a (x 1) t₀ δ := by
  have h0 : (0 : Fin (m + 2)) ≠ Fin.last _ := Fin.last_pos.ne
  have hw := h.isSmoothFamily 0
  refine SpincBundle.End.exists_isAsymptotic (e := W'.toEnd (.inl k)) hN (b := 0) hw
    ⟨(h.isFlowOn_piece h0).1, fun t ht => (h.isFlowOn_piece h0).2 t fun _ => ht⟩
    (h.isStationary hN h0) (h.tendsToField_atTop h0) (c := t₀) fun t ht => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hr.eventually_ge_atTop t)
  refine (W'.toEnd (.inl k)).time_slice_eq_of_tendsto (u := fun n => u (n + n₀) ∘ (X (n + n₀)).left)
    (fun p => (ha p).comp (tendsto_add_atTop_nat n₀)) (z := fun n => z (n + n₀) t) (fun n => ?_)
    (isSmoothField_slice hw _) fun ε hε => ?_
  · obtain ⟨h1, h2⟩ := h.left (n + n₀) t ht (by linarith [hn₀ (n + n₀) le_add_self])
    exact ⟨h1, h2, isSmoothField_slice (h.isSmoothFamily_path _) t⟩
  have h1 (s : ℝ) (hs : 0 ≤ s) : s ∈ {s | ∀ᶠ n in atTop, τ 0 n + s ∈
      Icc t₀ (2 * r n + 6 - t₀)} := h.eventually_mem h0 fun _ => hs
  have h2 := (h.tendsToPath 0).eventually_fieldNorm_le (N k).isLocalFrameOn
    (fun n => isSmoothFamily_comp (h.isSmoothFamily_path n) (contDiff_const.add contDiff_id)) hw
    (h1 (t - t₀) (by linarith)) (h1 (t - t₀ + 1) (by linarith)) le_rfl 2 hε
  filter_upwards [(tendsto_add_atTop_nat n₀).eventually h2] with n hn
  have h3 := hn (t - t₀) ⟨le_rfl, by linarith⟩
  rwa [h.first, add_sub_cancel] at h3

end IsNeckLimit

end FurtherProofs.MonopoleKnot
