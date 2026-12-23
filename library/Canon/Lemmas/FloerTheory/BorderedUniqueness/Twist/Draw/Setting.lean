/-
The data of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Charts

/-!
# The data of the drawing

A bordered code with a straight collar and a number of crossings for the finger to pass give the
new crossings.  Each of them in the collar lies over a crossing of the loop, at the height of the
loop, of the copy or of a side of the finger, and has a moved chart; the others keep a small part
of their chart.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting`: what is given.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsHeight`: the places of the new crossings.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsCharts`: charts for all new crossings.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.exists_isCharts`: such charts exist.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.exists_height_of_mem`: the crossings.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {M : Type*} [TopologicalSpace M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- A diagram with a code and a straight collar, for a finger past `R` crossings. -/
structure IsSetting [T2Space M] (W : AnnulusCollar bd φ C U D G w) (a : Fin g → Circle → M)
    (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) (pt : Fin m → M)
    (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (z : M) (s : TwistSite p₀ edge low P n)
    (up : Fin m → Fin (g + 1)) (θ : ℕ → ℝ) (R : ℕ) : Prop where
  /-- The diagram. -/
  diagram : IsBorderedDiagramOf bd φ g C U a b l
  /-- Its code. -/
  code : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c z
  /-- The annuli start at the loops. -/
  annulus_zero : ∀ j u, G j (u, 0) = l j u
  /-- The discs bound the α-circles. -/
  disc : ∀ i (x : closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u
  /-- The collar is straight. -/
  straight : IsStraight W b pt c s θ
  /-- The finger passes some of the crossings. -/
  le : R ≤ n

variable (n) in
/-- The crossing `q` is over the `k`th crossing of the loop, on the graph `f`. -/
def IsHeight (s : TwistSite p₀ edge low P n) (R : ℕ) (θ : ℕ → ℝ) (k : ℕ) (f : ℝ → ℝ)
    (q : Fin (m + n + (R + R))) : Prop :=
  k ≤ n ∧ (q = kept R (old n (s.pt k)) ∧ (f = fun _ => 0) ∨
    1 ≤ k ∧ q = kept R (s.copy k) ∧ f = copyH ∨
    1 ≤ k ∧ k ≤ R ∧ (q = far s R k ∧ f = farH n R θ ∨ q = near s R k ∧ f = nearH n R θ))

variable {R : ℕ} {θ : ℕ → ℝ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  {z₀ : M} {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

/-- Charts at the new crossings: moved over the crossings of the loop, shrunk elsewhere. -/
structure IsCharts [T2Space M] (W : AnnulusCollar bd φ C U D G w)
    (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (s : TwistSite p₀ edge low P n)
    (h : IsKnots n R θ)
    (l : Fin 2 → Circle → M) (η : ℝ) (r : Fin m → ℝ) (L : ℕ → ℂ → ℝ × ℝ)
    (c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ) : Prop where
  /-- The size of the boxes. -/
  gap : IsGap n R θ η
  /-- The radii. -/
  radius : ∀ p, r p ∈ Ioc (0 : ℝ) 1
  /-- The frames. -/
  frame : ∀ k ≤ n, IsFrame W η (θ k) (s.dir k)
    (fun z => (((c (s.pt k)).symm ((r (s.pt k) : ℂ) * z) : ↥(C ∩ U)) : M)) (L k)
  /-- The moved charts. -/
  shifted : ∀ k f q, IsHeight n s R θ k f q → IsShiftedChart W (c' q) (L k) f
  /-- The kept charts. -/
  off : ∀ p, (∀ k ≤ n, s.pt k ≠ p) → (c' (kept R (old n p))).target = ball 0 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      (c' (kept R (old n p))).symm z = (c p).symm ((r p : ℂ) * z) ∧
      (((c' (kept R (old n p))).symm z : ↥(C ∩ U)) : M) ∉ range W.toFun ∧
      ∀ j, (((c' (kept R (old n p))).symm z : ↥(C ∩ U)) : M) ∈ range (movedLoops W h l j) ↔
        (((c' (kept R (old n p))).symm z : ↥(C ∩ U)) : M) ∈ range (l j)
  /-- Each is joined to an old chart. -/
  joined : ∀ q, ∃ p, DiscsJoinedIn (C ∩ U)
    (fun z => (((c' q).symm z : ↥(C ∩ U)) : M)) fun z => (((c p).symm z : ↥(C ∩ U)) : M)

/-- Every new crossing keeps its chart or is over a crossing of the loop. -/
theorem off_or_height (s : TwistSite p₀ edge low P n) (hR : R ≤ n) (q : Fin (m + n + (R + R))) :
    (∃ p, q = kept R (old n p) ∧ ∀ k ≤ n, s.pt k ≠ p) ∨
      ∃ k f, IsHeight n s R θ k f q := by
  rcases eq_kept_or_finger s R q with ⟨q', rfl⟩ | ⟨k, hk, hk', e⟩
  · rcases s.eq_old_or_copy q' with ⟨p, rfl⟩ | ⟨k, hk, hk', rfl⟩
    · by_cases hp : ∀ k ≤ n, s.pt k ≠ p
      · exact .inl ⟨p, rfl, hp⟩
      · push Not at hp
        obtain ⟨k, hk, rfl⟩ := hp
        exact .inr ⟨k, _, hk, .inl ⟨rfl, rfl⟩⟩
    · exact .inr ⟨k, _, hk', .inr (.inl ⟨hk, rfl, rfl⟩)⟩
  · rcases e with rfl | rfl
    · exact .inr ⟨k, _, hk'.trans hR, .inr (.inr ⟨hk, hk', .inl ⟨rfl, rfl⟩⟩)⟩
    · exact .inr ⟨k, _, hk'.trans hR, .inr (.inr ⟨hk, hk', .inr ⟨rfl, rfl⟩⟩)⟩

namespace IsHeight

variable {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))} (hq : IsHeight n s R θ k f q)
include hq

theorem continuous : Continuous f := by
  rcases hq.2 with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> fun_prop

theorem range_mem (h : IsKnots n R θ) {η : ℝ} (hη : IsGap n R θ η) {t : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) : f t ∈ Icc (0 : ℝ) (3 / 4) := by
  rcases hq.2 with ⟨-, rfl⟩ | ⟨hk, -, rfl⟩ | ⟨hk, hk', e⟩
  · norm_num
  · obtain ⟨⟨t0, t1⟩, -⟩ := hη.mem_Ioo_one h hk hq.1 ht
    rw [copyH]
    constructor <;> linarith
  · obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hk' ht
    have := copyH_pos t0.le
    rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;>
      linarith [hη.pos, h.top_mem.2]

theorem newPoint_eq [T2Space M] {up : Fin m → Fin (g + 1)}
    (hS : IsSetting W a b l pt c z₀ s up θ R) :
    newPoint W pt R θ q = strip W (θ k, f (θ k)) := by
  obtain ⟨hk, ⟨rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, hk', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hq
  · rw [newPoint_old]
    exact pt_eq_strip W hS.straight hk
  · exact newPoint_copy W s hk1 hk
  · exact newPoint_far W s hk1 hk'
  · exact newPoint_near W s hk1 hk'

end IsHeight

namespace IsSetting

variable [T2Space M] (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

theorem knots : IsKnots n R θ := isKnots_of_isStraight W hS.straight hS.le

/-- The places are unique. -/
theorem height_unique {q : Fin (m + n + (R + R))} {k k' : ℕ} {f f' : ℝ → ℝ}
    (hq : IsHeight n s R θ k f q) (hq' : IsHeight n s R θ k' f' q) : k = k' ∧ f = f' := by
  have h := hS.knots
  obtain ⟨η, hη⟩ := h.exists_isGap
  have hmem : ∀ {j : ℕ}, θ j ∈ Ioo (θ j - η) (θ j + η) :=
    ⟨by linarith [hη.pos], by linarith [hη.pos]⟩
  have r1 := hq.range_mem h hη hmem
  have r2 := hq'.range_mem h hη hmem
  obtain ⟨ey, i, et⟩ := (strip_eq_strip_iff W ⟨by linarith [r1.1], by linarith [r1.2]⟩
    ⟨by linarith [r2.1], by linarith [r2.2]⟩).1
    ((hq.newPoint_eq hS).symm.trans (hq'.newPoint_eq hS))
  simp only at ey et
  have hlt : ∀ j ≤ n, θ j < 1 := fun j hj =>
    (h.apply_le hj (Nat.le_succ n)).trans_lt h.apply_last_lt_one
  have a1 : (-1 : ℝ) < i := by
    linarith [hlt k' hq'.1, (h.mem_Icc (hq.1.trans (Nat.le_succ n))).1]
  have a2 : (i : ℝ) < 1 := by
    linarith [hlt k hq.1, (h.mem_Icc (hq'.1.trans (Nat.le_succ n))).1]
  norm_cast at a1 a2
  obtain rfl : i = 0 := by omega
  rw [Int.cast_zero, add_zero] at et
  obtain rfl : k = k' := h.strictMonoOn.injOn (mem_Iic.2 (hq.1.trans (Nat.le_succ n)))
    (mem_Iic.2 (hq'.1.trans (Nat.le_succ n))) et
  refine ⟨rfl, ?_⟩
  rcases hq.2 with ⟨-, rfl⟩ | ⟨hk, -, rfl⟩ | ⟨hk, hk', e⟩ <;>
    rcases hq'.2 with ⟨-, rfl⟩ | ⟨hj, -, rfl⟩ | ⟨hj, hj', e'⟩
  all_goals first
    | rfl
    | (obtain ⟨⟨t0, -⟩, g1, g2, -⟩ := hη.finger_gaps h (by assumption) (by assumption) hmem
       have := copyH_pos t0.le
       first
        | (rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
            first
              | (rcases e' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | rfl | linarith [hη.pos])
              | linarith [hη.pos])
        | (rcases e' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith [hη.pos]))
    | (obtain ⟨⟨t0, -⟩, -⟩ := hη.mem_Ioo_one h (by assumption) hq.1 hmem
       have := copyH_pos t0.le
       linarith)

theorem pt_notMem_range {p : Fin m} (hp : ∀ k ≤ n, s.pt k ≠ p) : pt p ∉ range W.toFun := by
  obtain ⟨⟨hinj, hp0, -, hrange⟩, -, hch, -⟩ := hS.code
  have h := hS.knots
  have hS' : pt p ∈ C ∩ U := by
    obtain ⟨-, hc0, -⟩ := hch p
    exact hc0 ▸ ((c p).symm 0).2
  intro hW
  obtain ⟨⟨t, x⟩, e⟩ := (mem_range_strip_iff W).2 ⟨hW, hS'.2⟩
  set y : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) with hy_def
  have hy : y ∈ Icc (-1 : ℝ) 1 := Subtype.coe_prop _
  have e' : strip W (t, y) = pt p := by
    rw [← e, strip, strip]
    simp only [hy_def]
    rw [projIcc_of_mem _ hy]
  have hne : pt p ≠ l 0 1 := fun q => hp 0 (Nat.zero_le n) (by
    rw [s.pt_zero]
    exact (hinj (q.trans hp0.symm)).symm)
  obtain ⟨hA, hB⟩ := ((hrange _).1 ⟨p, rfl⟩).resolve_left hne
  rw [← e'] at hA hB
  rw [strip_mem_upper_iff W hS.straight] at hB
  obtain ⟨i, k, hk, hk', hi⟩ := hB
  simp only at hi
  have hy0 : y = 0 := by
    rcases hA with hA | hA
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 hA
      exact absurd hi' (strip_notMem_range_alpha W hS.disc _ i')
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hA
      fin_cases j
      · exact (strip_mem_range_loop_zero_iff W hS.annulus_zero hy).1 hj
      · obtain ⟨i', hi'⟩ := (strip_mem_range_loop_one_iff W hS.annulus_zero hy).1 hj
        simp only at hi'
        have h0 : 0 < θ k := h.zero ▸ h.apply_lt hk (hk'.trans (Nat.le_succ n))
        have h1 : θ k < 1 := (h.apply_le hk' (Nat.le_succ n)).trans_lt h.apply_last_lt_one
        have a1 : (0 : ℝ) < ((i - i' : ℤ) : ℝ) := by push_cast; linarith
        have a2 : ((i - i' : ℤ) : ℝ) < 1 := by push_cast; linarith
        norm_cast at a1 a2
        omega
  refine hp k hk' (hinj ?_)
  rw [pt_eq_strip W hS.straight hk', ← e', hy0, ← strip_add_int W (t, 0) i]
  simp [hi]

/-- **Charts exist.** -/
theorem exists_isCharts : ∃ η r L c', IsCharts W c s hS.knots l η r L c' := by
  classical
  have h := hS.knots
  obtain ⟨η, hη⟩ := h.exists_isGap
  obtain ⟨-, -, hch, -⟩ := hS.code
  choose rF hrF LF hLF using fun (k : ℕ) (hk : k ≤ n) =>
    exists_isFrame W h hS.code hS.straight hS.annulus_zero hS.disc hη hk
  have hoff : ∀ p, (∀ k ≤ n, s.pt k ≠ p) → ∃ ρ ∈ Ioc (0 : ℝ) 1,
      ∃ e : OpenPartialHomeomorph ↥(C ∩ U) ℂ, e.target = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 ∧
        e.symm z = (c p).symm ((ρ : ℂ) * z) ∧ ((e.symm z : ↥(C ∩ U)) : M) ∉ range W.toFun ∧
        ∀ j, ((e.symm z : ↥(C ∩ U)) : M) ∈ range (movedLoops W h l j) ↔
          ((e.symm z : ↥(C ∩ U)) : M) ∈ range (l j) := fun p hp =>
    exists_offChart W h (hch p).1 (by rw [(hch p).2.1]; exact hS.pt_notMem_range hp)
  choose rO hrO eO heO hoffO using hoff
  let r : Fin m → ℝ := fun p =>
    if hp : ∀ k ≤ n, s.pt k ≠ p then rO p hp
    else
      have hp' : ∃ k, k ≤ n ∧ s.pt k = p := by push Not at hp; exact hp
      rF hp'.choose hp'.choose_spec.1
  have hrk : ∀ k (hk : k ≤ n), r (s.pt k) = rF k hk := fun k hk => by
    have hp : ¬ ∀ j ≤ n, s.pt j ≠ s.pt k := fun q => q k hk rfl
    simp only [r, dif_neg hp]
    congr 1
    exact s.pt_injOn (mem_Iic.2 (Exists.choose_spec (_ : ∃ j, j ≤ n ∧ s.pt j = s.pt k)).1)
      (mem_Iic.2 hk) (Exists.choose_spec (_ : ∃ j, j ≤ n ∧ s.pt j = s.pt k)).2
  let L : ℕ → ℂ → ℝ × ℝ := fun k => if hk : k ≤ n then LF k hk else fun _ => 0
  have hframe : ∀ k ≤ n, IsFrame W η (θ k) (s.dir k)
      (fun z => (((c (s.pt k)).symm ((r (s.pt k) : ℂ) * z) : ↥(C ∩ U)) : M)) (L k) := fun k hk => by
    simp only [L, dif_pos hk, hrk k hk]
    exact hLF k hk
  have hr : ∀ p, r p ∈ Ioc (0 : ℝ) 1 := fun p => by
    by_cases hp : ∀ k ≤ n, s.pt k ≠ p
    · simp only [r, dif_pos hp]
      exact hrO p hp
    · simp only [r, dif_neg hp]
      exact hrF _ _
  have hq : ∀ q : Fin (m + n + (R + R)), ∃ e : OpenPartialHomeomorph ↥(C ∩ U) ℂ,
      (∀ k f, IsHeight n s R θ k f q → IsShiftedChart W e (L k) f) ∧
      (∀ p, q = kept R (old n p) → (∀ k ≤ n, s.pt k ≠ p) → e.target = ball 0 1 ∧
        ∀ z ∈ ball (0 : ℂ) 1, e.symm z = (c p).symm ((r p : ℂ) * z) ∧
          ((e.symm z : ↥(C ∩ U)) : M) ∉ range W.toFun ∧
          ∀ j, ((e.symm z : ↥(C ∩ U)) : M) ∈ range (movedLoops W h l j) ↔
            ((e.symm z : ↥(C ∩ U)) : M) ∈ range (l j)) ∧
      ∃ p, DiscsJoinedIn (C ∩ U) (fun z => ((e.symm z : ↥(C ∩ U)) : M))
        fun z => (((c p).symm z : ↥(C ∩ U)) : M) := by
    intro q
    rcases off_or_height (θ := θ) s hS.le q with ⟨p, rfl, hp⟩ | ⟨k, f, hkf⟩
    · refine ⟨eO p hp, fun k f hkf => ?_, fun p' e hp' => ?_, p, ?_⟩
      · obtain ⟨hk, ⟨e, -⟩ | ⟨hk1, e, -⟩ | ⟨hk1, hk', ⟨e, -⟩ | ⟨e, -⟩⟩⟩ := hkf
        · exact absurd (old_inj.1 (kept_inj.1 e)).symm (hp k hk)
        · exact absurd (kept_inj.1 e).symm (s.copy_ne_old hk1 hk p)
        · rw [far_of_pos s R hk1 hk'] at e
          exact absurd (congrArg Fin.val e) (by simp [kept]; omega)
        · rw [near_of_pos s R hk1 hk'] at e
          exact absurd (congrArg Fin.val e) (by simp [kept]; omega)
      · obtain rfl : p = p' := old_inj.1 (kept_inj.1 e)
        refine ⟨heO p hp, fun z hz => ?_⟩
        simp only [r, dif_pos hp]
        exact (hoffO p hp z hz).2
      · refine ((discsJoinedIn_chart (c p) (hch p).1 (hrO p hp)).congr (fun z _ => rfl)
          fun z hz => ?_).symm
        exact congrArg Subtype.val (hoffO p hp z hz).2.1.symm
    · obtain ⟨e, he, hj⟩ := exists_shiftedChart W hη.le_height (hframe k hkf.1) hkf.continuous
        fun t ht => hkf.range_mem h hη ht
      refine ⟨e, fun k' f' hkf' => ?_, fun p hpe hp => ?_, s.pt k, ?_⟩
      · obtain ⟨rfl, rfl⟩ := hS.height_unique hkf hkf'
        exact he
      · subst hpe
        obtain ⟨hk, ⟨e', -⟩ | ⟨hk1, e', -⟩ | ⟨hk1, hk', ⟨e', -⟩ | ⟨e', -⟩⟩⟩ := hkf
        · exact absurd (old_inj.1 (kept_inj.1 e')).symm (hp k hk)
        · exact absurd (kept_inj.1 e').symm (s.copy_ne_old hk1 hk p)
        · rw [far_of_pos s R hk1 hk'] at e'
          exact absurd (congrArg Fin.val e') (by simp [kept]; omega)
        · rw [near_of_pos s R hk1 hk'] at e'
          exact absurd (congrArg Fin.val e') (by simp [kept]; omega)
      · exact ((discsJoinedIn_chart (c (s.pt k)) (hch _).1 (hr _)).trans hj).symm
  choose e he1 he2 he3 using hq
  exact ⟨η, r, L, e, ⟨hη, hr, hframe, fun k f q hkf => he1 q k f hkf,
    fun p hp => he2 _ p rfl hp, he3⟩⟩

/-- On a fibre the new lower curves are at the heights of the new crossings. -/
theorem mem_lowerCurves_fibre {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) {y : ℝ}
    (hl : (θ k, y) ∈ lowerCurves n R θ) :
    ∃ f q, IsHeight n s R θ k f q ∧ y = f (θ k) := by
  have h := hS.knots
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
  obtain ⟨η, hη⟩ := h.exists_isGap
  have hmem : θ k ∈ Ioo (θ k - η) (θ k + η) := ⟨by linarith [hη.pos], by linarith [hη.pos]⟩
  obtain ⟨⟨t0, t1⟩, -⟩ := hη.mem_Ioo_one h hk hk' hmem
  rcases lt_trichotomy y 0 with q | q | q
  · rw [h.mem_lowerCurves_of_outside (.inl q)] at hl
    obtain ⟨i, hi⟩ := hl
    have a1 : (-1 : ℝ) < i := by linarith
    have a2 : (i : ℝ) < 0 := by linarith
    norm_cast at a1 a2
    omega
  · exact ⟨_, _, ⟨hk', .inl ⟨rfl, rfl⟩⟩, q⟩
  rcases lt_trichotomy y (copyH (θ k)) with e | e | e
  · have hρ : turned y < θ k := by
      by_contra! hc
      rcases hc.lt_or_eq with e' | e'
      · linarith [(lt_turned_iff ⟨t0.le, t1⟩).1 e']
      · linarith [(turned_eq_iff ⟨t0, t1⟩).1 e'.symm]
    have hwin : (θ k, y) ∈ window := ⟨q, hρ, show θ k < 1 + turned y by
      linarith [turned_nonneg y]⟩
    refine absurd ((h.mem_lowerCurves_window hwin).1 hl)
      (h.notMem_raisedFinger (.inr (.inl ?_)))
    linarith [(h.lt_farT q.le).2, h.apply_le hk' (Nat.le_succ n)]
  · exact ⟨_, _, ⟨hk', .inr (.inl ⟨hk, rfl, rfl⟩)⟩, e⟩
  have hwin : (θ k + 1, y) ∈ window := ⟨q, show turned y < θ k + 1 by linarith [turned_le_one y],
    show θ k + 1 < 1 + turned y by linarith [(lt_turned_iff ⟨t0.le, t1⟩).2 e]⟩
  have hl' : (θ k + 1, y) ∈ lowerCurves n R θ := by
    obtain ⟨i, hi⟩ := hl
    exact ⟨i - 1, by simpa [add_assoc] using hi⟩
  have hf := (h.mem_lowerCurves_window hwin).1 hl'
  have hI : θ k ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1.le⟩
  by_cases hkR : k ≤ R
  · obtain ⟨-, g1, g2, g3⟩ := hη.finger_gaps h hk hkR hmem
    by_cases ef : y = farH n R θ (θ k)
    · exact ⟨_, _, ⟨hk', .inr (.inr ⟨hk, hkR, .inl ⟨rfl, rfl⟩⟩)⟩, ef⟩
    by_cases en : y = nearH n R θ (θ k)
    · exact ⟨_, _, ⟨hk', .inr (.inr ⟨hk, hkR, .inr ⟨rfl, rfl⟩⟩)⟩, en⟩
    have hy2 : y ≤ 1 / 2 := (h.mem_Icc_of_mem_raisedFinger hf).2.2.trans h.top_mem.2.le
    rcases lt_or_gt_of_ne en with e1 | e1
    · exact absurd hf (h.notMem_raisedFinger
        (.inr (.inr (h.nearT_lt_of_lt_nearH hI q.le hy2 e1))))
    rcases lt_or_gt_of_ne ef with e2 | e2
    · exact absurd hf (IsKnots.notMem_raisedFinger_inside (e2.trans_le g3)
        (h.farT_lt_of_lt_farH hI hy2 e2) (h.lt_nearT_of_nearH_lt hI hy2 e1))
    · exact absurd hf (h.notMem_raisedFinger
        (.inr (.inl (h.lt_farT_of_farH_lt hI (g3.trans h.top_mem.2.le) e2))))
  · refine absurd hf (h.notMem_raisedFinger (h.apart_of_tip_lt hI ?_ q.le))
    linarith [h.apply_le (Nat.succ_le_of_lt (not_le.1 hkR)) (hk'.trans (Nat.le_succ n))]

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
