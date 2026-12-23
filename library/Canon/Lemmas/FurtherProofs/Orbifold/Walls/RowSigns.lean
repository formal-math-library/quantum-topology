/-
The signs of the necks between walls in a row.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTermFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.BorderTimes
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CommonFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FrameNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageSigns

/-!
# Signs of necks between walls in a row

Two walls lie one after the other in the part between two further walls.  The part is cut at both of
them, in two orders, and each cut is a neck with a sign.  The product of the signs is the same for
both orders when the necks are long.

## Main result

* `FurtherProofs.Orbifold.Passage.Neck.IsSign.eventually_mul_eq`: **the signs of necks in a row**.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Filter TopologicalSpace
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends
open FurtherProofs.Orbifold.LongNeck (IsNeckSign)

/-- Signs whose products agree for large indices, one after the other. -/
private theorem eventually_mul_eq_mul {ι G : Type*} [CommGroup G] {l : Filter ι} [l.NeBot]
    {a b c d : ι → G} (h : ∀ᶠ i in l, ∀ᶠ j in l, ∀ᶠ j' in l, ∀ᶠ i' in l,
      a j * b i = c i' * d j') : ∀ᶠ i in l, c i * d i = a i * b i := by
  obtain ⟨i₀, hi⟩ := h.exists
  obtain ⟨j₀, hj⟩ := hi.exists
  obtain ⟨k₀, hk⟩ := hj.exists
  filter_upwards [h, hi, hj, hk] with i h1 h2 h3 h4
  have e1 : b i = b i₀ := by
    obtain ⟨j, h5, h6⟩ := (h1.and hi).exists
    obtain ⟨k, h5, h6⟩ := (h5.and h6).exists
    obtain ⟨m, h5, h6⟩ := (h5.and h6).exists
    exact mul_left_cancel (h5.trans h6.symm)
  have e2 : a i = a j₀ := by
    obtain ⟨k, h5, h6⟩ := (h2.and hj).exists
    obtain ⟨m, h5, h6⟩ := (h5.and h6).exists
    exact mul_right_cancel (h5.trans h6.symm)
  have e3 : d i = d k₀ := by
    obtain ⟨m, h5, h6⟩ := (h3.and hk).exists
    exact mul_left_cancel (h5.symm.trans h6)
  rw [e1, e2, e3, h4]

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace Passage.Neck.IsSign

section

variable {N N' N'' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}
  {w'' : Wall F N''.datum r} {p : Passage w w''} {a : Passage w w'} {b : Passage w' w''}
  {n : p.Neck a b} {S : Slab r} {χ : ℝ≥0 → ℤˣ} (h : n.IsSign S χ)
include h

variable [Nonempty N.Generator] [Nonempty N'.Generator] [Nonempty N''.Generator]
  {G : p.frame.Stretch} {hG : ∀ x, 0 < p.ends.time x → G.toFun x = 1}
  {σ₁ : SignSystem (p.ends.inFrames hG) (p.late.inFrames p.ends hG) (fun _ => 0) fun _ => 0}
  (hσ₁ : σ₁.IsInFrames hG p.signs)
  (hG₁ : ∀ x, ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G.toFun x + c • n.metric.toFun x))
  {V : p.bundle.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N''.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)} (hV : V.IsReindexed p.ends (Equiv.refl _))
  (hVG : ∀ x, 0 < V.time x → G.toFun x = 1) {χ₁ : ℝ≥0 → ℤ}
include hσ₁ hG₁

/-- The signs of the neck in other frames of the passage and of its left half. -/
private theorem eventuallyEq_left {G' : a.frame.Stretch}
    {hG' : ∀ x, 0 < a.ends.time x → G'.toFun x = 1} {σ' : SignSystem (a.ends.inFrames hG')
      (a.late.inFrames a.ends hG') (fun _ => 0) fun _ => 0} (hσ' : σ'.IsInFrames hG' a.signs)
    (hG₁' : ∀ x, IsStraight (G'.toFun x)) {V' : a.bundle.Ends _ _} {V'' : b.bundle.Ends _ _}
    (hV' : V'.IsReindexed a.ends (Equiv.sumComm Unit Unit))
    (hV'' : V''.IsReindexed b.ends (Equiv.refl _)) (hVG' : ∀ x, 0 < V'.time x → G'.toFun x = 1)
    {Y : LongNeck (a.frame.stretch G') (fun x => placeTime r (w'.place x)) b.frame
      (fun x => placeTime r (-w'.place x)) (p.frame.stretch G) r}
    {hY : Y.JoinsEnds (p.bundle.stretch G) (V'.inFrames hVG') V''}
    {hYV : Y.HasOuterEnds (V'.inFrames hVG') V'' (V.inFrames hVG)} (hl : Y.left = n.neck.left)
    (hr : Y.right = n.neck.right) (hχ₁ : IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2)
      (incomingFirst σ₁ (hV.inFrames hVG)) (outgoingFirst σ' (hV'.inFrames hVG'))
        (incomingFirst b.signs hV'') χ₁) : (fun t => (χ t : ℤ)) =ᶠ[atTop] χ₁ := by
  have hVn (x) (hx : 0 < V.time x) : n.metric.toFun x = 1 := n.metric_eq_one x (hV.time_eq ▸ hx)
  obtain ⟨hX, hXV, σ, hσ, hχ⟩ := h.exists_isNeckSign hV' hV'' (hV.inFrames hVn)
  obtain ⟨σ₀, e₀, hχ⟩ := hV.exists_isInFrames hVn (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ
    (motive := fun _ τ => IsNeckSign hX hXV S atTop (fun t : ℝ≥0 => t.2) τ
      (outgoingFirst a.signs hV') (incomingFirst b.signs hV'') fun t => χ t) hχ
  obtain ⟨σ₂, e₁, hχ₁⟩ := hV.exists_isInFrames hVG (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ₁
    (motive := fun _ τ => IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2) τ
      (outgoingFirst σ' (hV'.inFrames hVG')) (incomingFirst b.signs hV'') χ₁) hχ₁
  obtain ⟨σ₂', e₁', hχ₁⟩ := hV'.exists_isInFrames hVG' (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ'
    (motive := fun _ τ => IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2) σ₂ τ
      (incomingFirst b.signs hV'') χ₁) hχ₁
  have hQ := hV.isLateTerm p.isLateTerm
  have hQ' := hV'.isLateTerm a.isLateTerm
  have hQ'' := hV''.isLateTerm b.isLateTerm
  obtain ⟨⟨B⟩⟩ := ‹Nonempty N.Generator›
  obtain ⟨⟨B'⟩⟩ := ‹Nonempty N'.Generator›
  obtain ⟨⟨B''⟩⟩ := ‹Nonempty N''.Generator›
  exact hχ.eventuallyEq_left hχ₁ hl hr e₀ e₁ e₁' (NNReal.tendsto_coe_atTop.2 tendsto_id)
    (fun t => n.isStraight S t.2) hG₁ hG₁' one_pos hQ.le_time hQ.isLocalOver
    (hV.isSliceTermAfter_iff.2 p.isSliceTermAfter) hQ'.le_time hQ'.isOver_family
    hQ''.isOver_family (fun _ => N'.isRegular) (fun _ => N.isRegular)
    (fun _ => N''.isRegular) (B := Sum.rec (fun _ => B') fun _ => B)
    (B' := Sum.rec (fun _ => B') fun _ => B'') fun _ => rfl

/-- The signs of the neck in other frames of the passage and of its right half. -/
private theorem eventuallyEq_right {G'' : b.frame.Stretch}
    {hG'' : ∀ x, 0 < b.ends.time x → G''.toFun x = 1} {σ'' : SignSystem (b.ends.inFrames hG'')
      (b.late.inFrames b.ends hG'') (fun _ => 0) fun _ => 0} (hσ'' : σ''.IsInFrames hG'' b.signs)
    (hG₁'' : ∀ x, IsStraight (G''.toFun x)) {V' : a.bundle.Ends _ _} {V'' : b.bundle.Ends _ _}
    (hV' : V'.IsReindexed a.ends (Equiv.sumComm Unit Unit))
    (hV'' : V''.IsReindexed b.ends (Equiv.refl _)) (hVG'' : ∀ x, 0 < V''.time x → G''.toFun x = 1)
    {Y : LongNeck a.frame (fun x => placeTime r (w'.place x)) (b.frame.stretch G'')
      (fun x => placeTime r (-w'.place x)) (p.frame.stretch G) r}
    {hY : Y.JoinsEnds (p.bundle.stretch G) V' (V''.inFrames hVG'')}
    {hYV : Y.HasOuterEnds V' (V''.inFrames hVG'') (V.inFrames hVG)} (hl : Y.left = n.neck.left)
    (hr : Y.right = n.neck.right) (hχ₁ : IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2)
      (incomingFirst σ₁ (hV.inFrames hVG)) (outgoingFirst a.signs hV')
        (incomingFirst σ'' (hV''.inFrames hVG'')) χ₁) : (fun t => (χ t : ℤ)) =ᶠ[atTop] χ₁ := by
  have hVn (x) (hx : 0 < V.time x) : n.metric.toFun x = 1 := n.metric_eq_one x (hV.time_eq ▸ hx)
  obtain ⟨hX, hXV, σ, hσ, hχ⟩ := h.exists_isNeckSign hV' hV'' (hV.inFrames hVn)
  obtain ⟨σ₀, e₀, hχ⟩ := hV.exists_isInFrames hVn (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ
    (motive := fun _ τ => IsNeckSign hX hXV S atTop (fun t : ℝ≥0 => t.2) τ
      (outgoingFirst a.signs hV') (incomingFirst b.signs hV'') fun t => χ t) hχ
  obtain ⟨σ₂, e₁, hχ₁⟩ := hV.exists_isInFrames hVG (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ₁
    (motive := fun _ τ => IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2) τ
      (outgoingFirst a.signs hV') (incomingFirst σ'' (hV''.inFrames hVG'')) χ₁) hχ₁
  obtain ⟨σ₂'', e₁'', hχ₁⟩ := hV''.exists_isInFrames hVG'' (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ''
    (motive := fun _ τ => IsNeckSign hY hYV S atTop (fun t : ℝ≥0 => t.2) σ₂
      (outgoingFirst a.signs hV') τ χ₁) hχ₁
  have hQ := hV.isLateTerm p.isLateTerm
  have hQ' := hV'.isLateTerm a.isLateTerm
  have hQ'' := hV''.isLateTerm b.isLateTerm
  obtain ⟨⟨B⟩⟩ := ‹Nonempty N.Generator›
  obtain ⟨⟨B'⟩⟩ := ‹Nonempty N'.Generator›
  obtain ⟨⟨B''⟩⟩ := ‹Nonempty N''.Generator›
  exact hχ.eventuallyEq_right hχ₁ hl hr e₀ e₁ e₁'' (NNReal.tendsto_coe_atTop.2 tendsto_id)
    (fun t => n.isStraight S t.2) hG₁ hG₁'' one_pos hQ.le_time hQ.isLocalOver
    (hV.isSliceTermAfter_iff.2 p.isSliceTermAfter) hQ''.le_time hQ'.isOver_family
    hQ''.isOver_family (fun _ => N'.isRegular) (fun _ => N.isRegular)
    (fun _ => N''.isRegular) (B := Sum.rec (fun _ => B') fun _ => B)
    (B' := Sum.rec (fun _ => B') fun _ => B'') fun _ => rfl

end

/-- The ends in the other order. -/
private theorem isReindexed_swap {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F : QuaternionBundle T} {N N' : Unit → SliceDatum (𝓡 3)} {ε ε' : Unit → ℝ}
    {V : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {K : Unit ⊕ Unit → SliceDatum (𝓡 3)}
    {δ : Unit ⊕ Unit → ℝ} {W : F.Ends K δ} (h : V.IsReindexed W (Equiv.sumComm Unit Unit)) :
    V.swap.IsReindexed W (Equiv.refl _) where
  slice_eq := Sum.rec (fun k => h.slice_eq (.inr k)) fun k => h.slice_eq (.inl k)
  sign_eq := Sum.rec (fun k => h.sign_eq (.inr k)) fun k => h.sign_eq (.inl k)
  time_eq := h.time_eq
  endAt_heq := Sum.rec (fun k => h.endAt_heq (.inr k)) fun k => h.endAt_heq (.inl k)

/-- Metrics which change in different places commute. -/
private theorem mul_comm_of_eq_one {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : A = 1 ∨ B = 1) :
    A * B = B * A := by
  rcases h with rfl | rfl <;> rw [one_mul, mul_one]

/-- Straight lines between metrics which change in different places. -/
private theorem isStraight_line {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsStraight A)
    (hB : IsStraight B) (h : A = 1 ∨ B = 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 - c) • (A * B) + c • B) := by
  rcases h with rfl | rfl
  · rwa [one_mul, ← add_smul, sub_add_cancel, one_smul]
  · have h1 := hA.shrink (c := 1 - c) ⟨sub_nonneg.2 hc.2, sub_le_self _ hc.1⟩
    rwa [sub_sub_cancel, add_comm, ← mul_one A] at h1

/-- The equation on a passage as a constant family, for the ends in a given order. -/
private theorem late_family {N N' K K' : FloerSlice} {w : Wall F N.datum r}
    {w' : Wall F N'.datum r} (p : Passage w w') {δ : Unit ⊕ Unit → ℝ}
    {V : p.bundle.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => K'.datum) δ}
    {e : Unit ⊕ Unit ≃ Unit ⊕ Unit} (h : V.IsReindexed p.ends e)
    (B : {B // K.datum.term.IsCritical B}) (B' : {B // K'.datum.term.IsCritical B}) :
    (p.late.family Unit).IsCylindricalAfter V 2 ∧
      (p.late.family Unit).IsIn V p.late (V.cylindricalData 1) ∧
        (p.late.family Unit).HasBorder V (Sum.rec (fun _ => B) fun _ => B') 1 := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part
  have (k : Unit ⊕ Unit) : ConnectedSpace
      (Sum.elim (fun _ : Unit => K.datum) (fun _ : Unit => K'.datum) k).Slice := by
    rcases k with k | k
    exacts [inferInstanceAs (ConnectedSpace K.datum.Slice),
      inferInstanceAs (ConnectedSpace K'.datum.Slice)]
  have hQ := h.isLateTerm p.isLateTerm
  have hP := hQ.isIn_family one_pos
  exact ⟨hQ.isCylindricalAfter_family (h.isSliceTermAfter_iff.2 p.isSliceTermAfter), hP,
    hP.toIsCylindrical.hasBorder (Sum.rec (fun _ => K.isRegular) fun _ => K'.isRegular) one_pos
      (hP.mem ()) (fun U hU hU' => h.time_eq ▸ p.exists_time_pos U (isClopenOnStrata hU) hU')
        one_pos _⟩

/-- **The signs of necks in a row.** -/
theorem eventually_mul_eq {N₁ N₂ N₃ N₄ : FloerSlice} [Nonempty N₁.Generator]
    [Nonempty N₂.Generator] [Nonempty N₃.Generator] [Nonempty N₄.Generator]
    {w₁ : Wall F N₁.datum r} {w₂ : Wall F N₂.datum r} {w₃ : Wall F N₃.datum r}
    {w₄ : Wall F N₄.datum r} {p₁₂ : Passage w₁ w₂} {p₁₃ : Passage w₁ w₃} {p₁₄ : Passage w₁ w₄}
    {p₂₃ : Passage w₂ w₃} {p₂₄ : Passage w₂ w₄} {p₃₄ : Passage w₃ w₄} {n₁₂₄ : p₁₄.Neck p₁₂ p₂₄}
    {n₂₃₄ : p₂₄.Neck p₂₃ p₃₄} {n₁₃₄ : p₁₄.Neck p₁₃ p₃₄} {n₁₂₃ : p₁₃.Neck p₁₂ p₂₃} {S : Slab r}
    (hS : 5 ≤ S.lower) (hS' : S.upper + 2 ≤ r) {χ₁₂₄ χ₂₃₄ χ₁₃₄ χ₁₂₃ : ℝ≥0 → ℤˣ}
    (h₁₂₄ : n₁₂₄.IsSign S χ₁₂₄) (h₂₃₄ : n₂₃₄.IsSign S χ₂₃₄) (h₁₃₄ : n₁₃₄.IsSign S χ₁₃₄)
    (h₁₂₃ : n₁₂₃.IsSign S χ₁₂₃) : ∀ᶠ t in atTop, χ₁₂₄ t * χ₂₃₄ t = χ₁₃₄ t * χ₁₂₃ t := by
  have hN : n₁₃₄.neck.AreNested n₁₂₃.neck n₁₂₄.neck n₂₃₄.neck :=
    n₁₃₄.areNested n₁₂₃ n₁₂₄ n₂₃₄ (n₁₂₃.areApart_right ())
  -- the ends
  have e₁ := n₁₂₄.isReindexed_leftEnds
  have e₂ := n₂₃₄.isReindexed_leftEnds
  have e₃ := n₁₃₄.isReindexed_rightEnds
  have e₁₂ := n₁₃₄.isReindexed_leftEnds
  have e₂₃ := n₁₂₄.isReindexed_rightEnds
  obtain ⟨V, e⟩ : ∃ V : p₁₄.bundle.Ends (Sum.elim (fun _ : Unit => N₁.datum) fun _ : Unit =>
      N₄.datum) (Sum.elim (fun _ => -1) fun _ => 1), V.IsReindexed p₁₄.ends (Equiv.refl _) :=
    p₁₄.ends.exists_isReindexed _ (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl)
  -- the metrics
  have hG₁ (x) (hx : 0 < V.time x) : n₁₂₄.metric.toFun x = 1 :=
    n₁₂₄.metric_eq_one x (e.time_eq ▸ hx)
  have hG₂ (x) (hx : 0 < V.time x) : n₁₃₄.metric.toFun x = 1 :=
    n₁₃₄.metric_eq_one x (e.time_eq ▸ hx)
  have hH₁ (x) (hx : 0 < n₁₃₄.leftEnds.time x) : n₁₂₃.metric.toFun x = 1 :=
    n₁₂₃.metric_eq_one x (e₁₂.time_eq ▸ hx)
  have hH₂ (x) (hx : 0 < n₁₂₄.rightEnds.time x) : n₂₃₄.metric.toFun x = 1 :=
    n₂₃₄.metric_eq_one x (e₂₃.time_eq ▸ hx)
  have hG (x) (hx : 0 < p₁₄.ends.time x) : (n₁₂₄.metric * n₁₃₄.metric).toFun x = 1 := by
    rw [MetricFrame.Stretch.mul_toFun, n₁₂₄.metric_eq_one x hx, n₁₃₄.metric_eq_one x hx, one_mul]
  have hG' (x) (hx : 0 < V.time x) : (n₁₂₄.metric * n₁₃₄.metric).toFun x = 1 :=
    hG x (e.time_eq ▸ hx)
  -- the necks
  obtain ⟨hA, hA', -⟩ := h₁₃₄.exists_isNeckSign e₁₂ e₃ (e.inFrames hG₂)
  obtain ⟨hB, hB', σB, hσB, hχB⟩ := h₁₂₃.exists_isNeckSign e₁ (isReindexed_swap e₂)
    (isReindexed_swap (e₁₂.inFrames hH₁))
  obtain ⟨hC, hC', -⟩ := h₁₂₄.exists_isNeckSign e₁ e₂₃ (e.inFrames hG₁)
  obtain ⟨hD, hD', σD, hσD, hχD⟩ := h₂₃₄.exists_isNeckSign e₂ e₃ (e₂₃.inFrames hH₂)
  obtain ⟨A, C, ⟨a₁, a₂, hA, hA'⟩, ⟨c₁, c₂, hC, hC'⟩, hR⟩ :=
    hN.exists_isRow hA hA' hC hC' hG' hH₁ hH₂
  -- their signs in common frames
  have hl : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have hQ := p₁₄.isLateTerm.inFrames hG
  have hQ' := fun k => Perturbation.isSliceTermAfter_inFrames hG (p₁₄.isSliceTermAfter k)
  obtain ⟨τ⟩ := Bordism.nonempty_signSystem (p₁₄.ends.inFrames hG) (p₁₄.late.inFrames p₁₄.ends hG)
    (r := fun _ => 0) (r' := fun _ => 0) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _)
  obtain ⟨σ, hσ⟩ := SignSystem.exists_isInFrames hG p₁₄.signs τ
    (Sum.rec (fun _ => N₁.isRegular) fun _ => N₄.isRegular)
  obtain ⟨χA, -, hχA⟩ := Bordism.exists_isNeckSign hA hA' S (fun t : ℝ≥0 => t.2) σ σB p₃₄.signs
    (e.inFrames hG') (e₁₂.inFrames hH₁) e₃ hl one_pos hQ.le_time hQ.isLocalOver hQ'
  obtain ⟨χC, -, hχC⟩ := Bordism.exists_isNeckSign hC hC' S (fun t : ℝ≥0 => t.2) σ p₁₂.signs σD
    (e.inFrames hG') e₁ (e₂₃.inFrames hH₂) hl one_pos hQ.le_time hQ.isLocalOver hQ'
  have s₁ (x) : IsStraight (n₁₂₄.metric.toFun x) := n₁₂₄.metric_eq x ▸ w₂.isStraight x
  have s₂ (x) : IsStraight (n₁₃₄.metric.toFun x) := n₁₃₄.metric_eq x ▸ w₃.isStraight x
  have s₃ (x) : IsStraight (n₁₂₃.metric.toFun x) := n₁₂₃.metric_eq x ▸ w₂.isStraight x
  have s₄ (x) : IsStraight (n₂₃₄.metric.toFun x) := n₂₃₄.metric_eq x ▸ w₃.isStraight x
  have l₁ (x) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : IsStraight
      ((1 - c) • (n₁₂₄.metric * n₁₃₄.metric).toFun x + c • n₁₃₄.metric.toFun x) := by
    rw [MetricFrame.Stretch.mul_toFun]
    exact isStraight_line (s₁ x) (s₂ x) (hN.eq_one x) hc
  have l₂ (x) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : IsStraight
      ((1 - c) • (n₁₂₄.metric * n₁₃₄.metric).toFun x + c • n₁₂₄.metric.toFun x) := by
    rw [MetricFrame.Stretch.mul_toFun, mul_comm_of_eq_one (hN.eq_one x)]
    exact isStraight_line (s₂ x) (s₁ x) (hN.eq_one x).symm hc
  have hχA' := h₁₃₄.eventuallyEq_left hσ l₁ e hG' hσB s₃ e₁₂ e₃ hH₁ a₁ a₂ hχA
  have hχC' := h₁₂₄.eventuallyEq_right hσ l₂ e hG' hσD s₄ e₁ e₂₃ hH₂ c₁ c₂ hχC
  -- the pieces
  obtain ⟨⟨B₁⟩⟩ := ‹Nonempty N₁.Generator›
  obtain ⟨⟨B₂⟩⟩ := ‹Nonempty N₂.Generator›
  obtain ⟨⟨B₃⟩⟩ := ‹Nonempty N₃.Generator›
  obtain ⟨⟨B₄⟩⟩ := ‹Nonempty N₄.Generator›
  obtain ⟨m₁, r₁, k₁⟩ := late_family p₁₂ e₁ B₂ B₁
  obtain ⟨m₂, r₂, k₂⟩ := late_family p₂₃ e₂ B₃ B₂
  obtain ⟨m₃, r₃, k₃⟩ := late_family p₃₄ e₃ B₃ B₄
  have key := hR.eventually_mul_eq hA hA' hB hB' hC hC' hD hD' hχA hχB hχC hχD
    (IsReindexed.hasSigns _ _ _ _ _ _ _ _ _) (IsReindexed.hasSigns _ _ _ _ _ _ _ _ _) hl
    (c := 2) (e := S.upper) (ρ := 1) (R := 1) (R₀ := 1) two_pos (by norm_num)
    (by linarith [S.lt]) (by linarith) hS' (by linarith) le_rfl (by linarith) le_rfl
    m₁ m₂ m₃ one_pos (e₁.isLateTerm p₁₂.isLateTerm).isLate (e₂.isLateTerm p₂₃.isLateTerm).isLate
    (e₃.isLateTerm p₃₄.isLateTerm).isLate r₁ r₂ r₃ one_pos ((e.inFrames hG').isLateTerm hQ)
    ((e₁₂.inFrames hH₁).isLateTerm (p₁₃.isLateTerm.inFrames _))
    ((e₂₃.inFrames hH₂).isLateTerm (p₂₄.isLateTerm.inFrames _)) k₁ k₂ k₃
  refine eventually_mul_eq_mul (key.mono fun i h => ?_)
  filter_upwards [h, hχA'] with j h ha
  refine h.mono fun j' h => ?_
  filter_upwards [h, hχC'] with i' h hc
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, ha, hc, h])

end Passage.Neck.IsSign

end FurtherProofs.Orbifold
