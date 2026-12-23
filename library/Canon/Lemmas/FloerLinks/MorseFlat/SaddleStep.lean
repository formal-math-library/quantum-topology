/-
The flat step and the flat map of a saddle on a square.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Enlarge
import Canon.Lemmas.FloerLinks.FlatMap.Transfer
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSquare

/-!
# A saddle on a square is a flat step

Two diagrams that agree outside the disc and are the two insides of a saddle in it differ by the
flow round the square.  So they have a flat map of degree `N - 1`, whose levels are those of the
saddle at a number that falls linearly in the time and is then cut off.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.isFlatStep_saddle`: the flat step.
* `FloerLinks.MorseFlat.SquareInDisc.exists_isFlatMap_saddle`: the flat map.
-/

open Set FoamCat GlFoam

noncomputable section

namespace FloerLinks.MorseFlat.SquareInDisc

variable (S : SquareInDisc) {b : Bool}

/-- The index of a corner of the square in the sense of the turn of the saddle. -/
def turnIndex (b : Bool) (j : Fin 4) : Fin 4 × Bool := (if b then 1 - j else j, false)

/-- The square, run through in the sense of the turn of the saddle. -/
def turnPolygon (b : Bool) (j : Fin 4) : ℝ × ℝ := S.point (turnIndex b j)

theorem flow_before : ∀ b j, ∑ e, ((if tailIndex b e = turnIndex b j ∧
      headIndex b false e = turnIndex b (j + 1) then 1 else 0) -
    if tailIndex b e = turnIndex b (j + 1) ∧ headIndex b false e = turnIndex b j then (1 : ℤ)
      else 0) = ![-1, 0, -1, 0] j := by
  decide

theorem flow_after : ∀ b, 0 ≤ ∑ e, ((if tailIndex b e = turnIndex b 1 ∧
      headIndex b true e = turnIndex b (1 + 1) then 1 else 0) -
    if tailIndex b e = turnIndex b (1 + 1) ∧ headIndex b true e = turnIndex b 1 then (1 : ℤ)
      else 0) := by
  decide

/-- A side of an inside is a side of the square. -/
theorem side_turn : ∀ b u m, ∃ i, (turnIndex b i = tailIndex b (.inr m) ∧
      turnIndex b (i + 1) = headIndex b u (.inr m)) ∨
    (turnIndex b i = headIndex b u (.inr m) ∧ turnIndex b (i + 1) = tailIndex b (.inr m)) := by
  decide

/-- A corner has three neighbours in the two insides. -/
theorem card_neighbours : ∀ b j, (Finset.univ.filter fun k => ∃ u e,
    (tailIndex b e = (j, false) ∧ headIndex b u e = k) ∨
      (tailIndex b e = k ∧ headIndex b u e = (j, false))).card ≤ 3 := by
  decide

theorem turnPolygon_eq (b : Bool) (j : Fin 4) :
    S.turnPolygon b j = S.squareCorner (if b then 1 - j else j) := rfl

/-- The square is strictly convex about the origin. -/
theorem isConvexFan_turnPolygon (b : Bool) :
    ∃ σ, IsConvexFan (S.turnPolygon b) 0 σ ∧
      ∀ j, 0 < σ * det2 (S.turnPolygon b (j + 1) - S.turnPolygon b j)
        (S.turnPolygon b (j - 1) - S.turnPolygon b j) := by
  have hl2 : 0 < S.lam * S.lam := mul_pos S.lam_pos S.lam_pos
  refine ⟨if b then -1 else 1, ⟨fun j => ?_, fun j k => ?_, fun i j h => ?_⟩, fun j => ?_⟩
  · cases b <;> fin_cases j <;>
      simp [turnPolygon_eq, squareCorner, det2]
        <;> nlinarith
  · cases b <;> fin_cases j <;> fin_cases k <;>
      simp [turnPolygon_eq, squareCorner, det2]
        <;> nlinarith
  · have := congrArg Prod.fst (S.point_injective h)
    cases b <;> simpa [turnIndex] using this
  · cases b <;> fin_cases j <;>
      simp [turnPolygon_eq, squareCorner, det2, show (-1 : Fin 4) = 3 from rfl]
        <;> nlinarith

/-- Every point of the square is spanned by two neighbouring corners. -/
theorem exists_spanned {q : ℝ × ℝ} (hq : q ∈ S.square) :
    ∃ (j : Fin 4) (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      q = α • S.squareCorner j + β • S.squareCorner (j + 1) := by
  have hl := S.lam_pos
  obtain ⟨x, y⟩ := q
  obtain ⟨h₁, h₂⟩ := hq
  simp only [abs_le] at h₁ h₂
  have d : ∀ {a : ℝ}, 0 ≤ a → 0 ≤ a / (2 * S.lam) := fun h => div_nonneg h (by linarith)
  have s : ∀ {a a' : ℝ}, a + a' ≤ 2 * S.lam → a / (2 * S.lam) + a' / (2 * S.lam) ≤ 1 := fun h => by
    rw [← add_div]
    exact (div_le_one (by linarith)).2 h
  rcases le_total 0 (x + y) with p | p <;> rcases le_total 0 (y - x) with m | m
  · refine ⟨0, _, _, d p, d m, s (by linarith), ?_⟩
    simp [squareCorner]; constructor <;> field_simp <;> ring
  · refine ⟨3, _, _, d (show 0 ≤ x - y by linarith), d p, s (by linarith), ?_⟩
    simp [squareCorner]; constructor <;> field_simp <;> ring
  · refine ⟨1, _, _, d m, d (show 0 ≤ -(x + y) by linarith), s (by linarith), ?_⟩
    simp [squareCorner]; constructor <;> field_simp <;> ring
  · refine ⟨2, _, _, d (show 0 ≤ -(x + y) by linarith), d (show 0 ≤ x - y by linarith),
      s (by linarith), ?_⟩
    simp [squareCorner]; constructor <;> field_simp <;> ring

/-- The height of the saddle at a point so spanned. -/
theorem fanHeight_spanned (j : Fin 4) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    fanHeight (α • S.squareCorner j + β • S.squareCorner (j + 1)) =
      α * fanHeight (S.squareCorner j) + β * fanHeight (S.squareCorner (j + 1)) ∧
    fanHeight (S.squareCorner j) = (![1, -1, 1, -1] j) * S.lam := by
  have hl := S.lam_pos
  have hA := mul_nonneg hα hl.le
  have hB := mul_nonneg hβ hl.le
  have hval : ∀ i, fanHeight (S.squareCorner i) = (![1, -1, 1, -1] i) * S.lam := fun i => by
    fin_cases i <;> simp [squareCorner, fanHeight] <;>
      first
      | (rw [abs_of_nonneg (by linarith)]; ring)
      | (rw [abs_of_nonpos (by linarith)]; ring)
  refine ⟨?_, hval j⟩
  rw [hval, hval]
  fin_cases j <;> simp [squareCorner, fanHeight] <;>
    first
    | (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring)
    | (rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring)
    | (rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring)
    | (rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring)

/-- Every point of the square lies in the fan, and the height is linear there. -/
theorem exists_weights (b : Bool) {q : ℝ × ℝ} (hq : q ∈ S.square) :
    ∃ (i : Fin 4) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      w 0 • S.turnPolygon b i + w 1 • S.turnPolygon b (i + 1) + w 2 • (0 : ℝ × ℝ) = q ∧
      fanHeight q =
        w 0 * fanHeight (S.turnPolygon b i) + w 1 * fanHeight (S.turnPolygon b (i + 1)) := by
  obtain ⟨j, α, β, hα, hβ, hαβ, rfl⟩ := S.exists_spanned hq
  have hw : ∀ γ δ : ℝ, 0 ≤ γ → 0 ≤ δ → γ + δ ≤ 1 →
      (∀ k, 0 ≤ ![γ, δ, 1 - γ - δ] k) ∧ ∑ k, ![γ, δ, 1 - γ - δ] k = 1 := fun γ δ h₁ h₂ h₃ =>
    ⟨fun k => by fin_cases k <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩
  rw [(S.fanHeight_spanned j hα hβ).1]
  cases b
  · exact ⟨j, _, (hw α β hα hβ hαβ).1, (hw α β hα hβ hαβ).2, by simp [turnPolygon_eq],
      by simp [turnPolygon_eq]⟩
  · refine ⟨-j, _, (hw β α hβ hα (by linarith)).1, (hw β α hβ hα (by linarith)).2, ?_, ?_⟩ <;>
      simp [turnPolygon_eq, (show ∀ j : Fin 4, 1 - (-j + 1) = j by decide) j,
        (show ∀ j : Fin 4, 1 - -j = j + 1 by decide) j, add_comm]

/-- The fan is the square. -/
theorem fanRegion_eq (b : Bool) : fanRegion (S.turnPolygon b) 0 = S.square := by
  ext q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    have := convexHull_min (t := Icc (-S.lam) S.lam ×ˢ Icc (-S.lam) S.lam) ?_
      ((convex_Icc _ _).prod (convex_Icc _ _)) hi
    · exact ⟨abs_le.2 this.1, abs_le.2 this.2⟩
    rintro _ ⟨k, rfl⟩
    have hc : ∀ j, S.squareCorner j ∈ Icc (-S.lam) S.lam ×ˢ Icc (-S.lam) S.lam := fun j =>
      ⟨abs_le.1 (S.squareCorner_mem j).1.le, abs_le.1 (S.squareCorner_mem j).2.le⟩
    fin_cases k <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [hc _, hc _, ⟨⟨by simpa using S.lam_pos.le, S.lam_pos.le⟩,
      ⟨by simpa using S.lam_pos.le, S.lam_pos.le⟩⟩]
  · obtain ⟨i, w, hw, hw1, e, -⟩ := S.exists_weights b hq
    exact mem_iUnion.2 ⟨i, mem_convexHull_range_iff.2
      ⟨w, hw, hw1, by simpa [Fin.sum_univ_three] using e⟩⟩

/-- The height is at most half a side, and that only at corners. -/
theorem abs_fanHeight_le {q : ℝ × ℝ} (hq : q ∈ S.square) :
    |fanHeight q| ≤ S.lam ∧ (|fanHeight q| = S.lam → q ∈ S.chords) := by
  have hl := S.lam_pos
  obtain ⟨j, α, β, hα, hβ, hαβ, rfl⟩ := S.exists_spanned hq
  obtain ⟨hh, hj⟩ := S.fanHeight_spanned j hα hβ
  obtain ⟨-, hj'⟩ := S.fanHeight_spanned (j + 1) hα hβ
  rw [hh, hj, hj']
  obtain ⟨σ, hσ, e⟩ : ∃ σ : ℝ, |σ| = 1 ∧ α * (![1, -1, 1, -1] j * S.lam) +
      β * (![1, -1, 1, -1] (j + 1) * S.lam) = σ * ((α - β) * S.lam) := by
    fin_cases j
    exacts [⟨1, abs_one, by simp; ring⟩, ⟨-1, by simp, by simp; ring⟩, ⟨1, abs_one, by simp; ring⟩,
      ⟨-1, by simp, by simp; ring⟩]
  rw [e, abs_mul, hσ, one_mul, abs_mul, abs_of_pos hl]
  refine ⟨mul_le_of_le_one_left hl.le (abs_le.2 ⟨by linarith, by linarith⟩), fun h => ?_⟩
  rcases (abs_eq zero_le_one).1 ((mul_eq_right₀ hl.ne').1 h) with h | h
  · obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 0 := ⟨by linarith, by linarith⟩
    exact mem_iUnion.2 ⟨j, by simp [right_mem_segment]⟩
  · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 1 := ⟨by linarith, by linarith⟩
    exact mem_iUnion.2 ⟨j + 1, by simp [right_mem_segment]⟩

/-- A cut-off number compares with the heights as the number does. -/
theorem le_cut_iff {h c' : ℝ} (hh : |h| ≤ S.lam) :
    (h ≤ max (-S.lam) (min S.lam c') ↔ h ≤ c' ∨ h = -S.lam) ∧
      (max (-S.lam) (min S.lam c') ≤ h ↔ c' ≤ h ∨ h = S.lam) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  simp only [le_max_iff, max_le_iff, le_min_iff, min_le_iff]
  constructor <;> constructor
  · rintro (h | ⟨-, h⟩)
    exacts [.inr (le_antisymm h h₁), .inl h]
  · rintro (h | h)
    exacts [.inr ⟨h₂, h⟩, .inl h.le]
  · rintro ⟨-, h | h⟩
    exacts [.inr (le_antisymm h₂ h), .inl h]
  · rintro (h | h)
    exacts [⟨h₁, .inr h⟩, ⟨h₁, .inl h.ge⟩]

variable {D D' : DrawnDiagram}

/-- The flow of a diagram with an inside of the saddle in the disc. -/
theorem edgeFlow_of_inside {u : Bool}
    (hD : discSegments D (roundDisc 0 S.r) =
      range fun e => ((S.inside b u).tail e, (S.inside b u).head e)) (p q : ℝ × ℝ) :
    edgeFlow D p q = (∑ e, ((if (S.inside b u).tail e = p ∧ (S.inside b u).head e = q then 1 else 0)
        - if (S.inside b u).tail e = q ∧ (S.inside b u).head e = p then (1 : ℤ) else 0)) +
      ∑ᶠ s ∈ {x | ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ x = (D.tail e, D.head e)},
        ((if s.1 = p ∧ s.2 = q then 1 else 0) - if s.1 = q ∧ s.2 = p then (1 : ℤ) else 0) := by
  classical
  rw [edgeFlow_split D (roundDisc 0 S.r), hD,
    finsum_mem_range fun e e' h => (S.inside b u).tail_injective (congrArg Prod.fst h),
    finsum_eq_sum_of_fintype]

/-- Between corners only the inside flows. -/
theorem edgeFlow_corners {u : Bool}
    (hfit : ∀ e, InDisc D (roundDisc 0 S.r) e ∨
      segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc 0 S.r) = ∅)
    (hD : discSegments D (roundDisc 0 S.r) =
      range fun e => ((S.inside b u).tail e, (S.inside b u).head e))
    {i i' : Fin 4 × Bool} (hi : i.2 = false) :
    edgeFlow D (S.point i) (S.point i') =
      ∑ e, ((if tailIndex b e = i ∧ headIndex b u e = i' then 1 else 0) -
        if tailIndex b e = i' ∧ headIndex b u e = i then (1 : ℤ) else 0) := by
  classical
  rw [S.edgeFlow_of_inside hD, finsum_mem_eq_zero_of_forall_eq_zero (s := {x | ∃ e, _}) ?_,
    add_zero]
  · simp only [inside_tail, inside_head, S.point_injective.eq_iff]
  rintro _ ⟨e, he, rfl⟩
  have h := Set.eq_empty_iff_forall_notMem.1 ((hfit e).resolve_left he) (S.point i)
  have hint := (S.point_mem_interior_iff i).2 hi
  rw [if_neg fun a : D.tail e = S.point i ∧ D.head e = _ =>
      h ⟨a.1 ▸ left_mem_segment ℝ _ _, hint⟩,
    if_neg fun a : D.tail e = _ ∧ D.head e = S.point i =>
      h ⟨a.2 ▸ right_mem_segment ℝ _ _, hint⟩, sub_zero]

variable (hA : AgreeOutside D D' (roundDisc 0 S.r) D.numCrossings)
  (hcard : D'.numCrossings = D.numCrossings)
  (hD : discSegments D (roundDisc 0 S.r) =
    range fun e => ((S.inside b false).tail e, (S.inside b false).head e))
  (hD' : discSegments D' (roundDisc 0 S.r) =
    range fun e => ((S.inside b true).tail e, (S.inside b true).head e))

include hA hD in
/-- The flow along the sides before the saddle. -/
theorem edgeFlow_turnPolygon (j : Fin 4) :
    edgeFlow D (S.turnPolygon b j) (S.turnPolygon b (j + 1)) = ![-1, 0, -1, 0] j := by
  rw [turnPolygon, turnPolygon, S.edgeFlow_corners hA.2.2.2.2.2.1.2.1 hD (by rfl)]
  exact flow_before b j

include hA hcard hD hD' in
/-- **A saddle on a square is a flat step.** -/
theorem isFlatStep_saddle :
    IsFlatStep D D' (roundDisc 0 S.r) (S.turnPolygon b) 0 := by
  classical
  have hseg : ∀ s ∈ discSegments D (roundDisc 0 S.r) ∪ discSegments D' (roundDisc 0 S.r),
      ∃ u e, s = ((S.inside b u).tail e, (S.inside b u).head e) := by
    rintro s (hs | hs)
    · rw [hD] at hs
      obtain ⟨e, rfl⟩ := hs
      exact ⟨false, e, rfl⟩
    · rw [hD'] at hs
      obtain ⟨e, rfl⟩ := hs
      exact ⟨true, e, rfl⟩
  refine ⟨hA, hcard, fun j => (S.point_mem_interior_iff _).2 rfl, by simp [roundDisc, sq_nonneg],
    S.isConvexFan_turnPolygon b, fun p q => ?_, ?_, fun s hs => ?_, fun p hp => ?_,
    fun s hs hout => ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, .inl ?_⟩⟩
  · rw [S.edgeFlow_of_inside hD, S.edgeFlow_of_inside hD', hA.2.2.2.2.2.2.2.1]
    simp only [inside_tail, inside_head, polygonTurns, Fintype.sum_sum_type, Fin.sum_univ_four,
      Fin.sum_univ_two, turnPolygon]
    cases b <;>
      simp [tailIndex, headIndex, source, partner, turnIndex, and_comm]
        <;> ring
  · intro s hs t ht
    rw [hD] at hs
    rw [hD'] at ht
    obtain ⟨e, rfl⟩ := hs
    obtain ⟨e', rfl⟩ := ht
    refine (S.segment_inter b false true e e').imp_left fun h => ?_
    simp only [inside_tail, inside_head]
    rcases kindEnds_kindOf b false e with k | k <;> rcases kindEnds_kindOf b true e' with k' | k' <;>
      rw [h, k'] at k <;> obtain ⟨e₁, e₂⟩ := Prod.mk.injEq _ _ _ _ ▸ k <;>
      simp [e₁, e₂, pair_comm]
  · obtain ⟨u, e, rfl⟩ := hseg s hs
    rcases e with j | m
    · refine .inr fun x hx => ?_
      have hsq : x ∈ Icc (-S.lam) S.lam ×ˢ Icc (-S.lam) S.lam := by
        refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _)) hx.1
        rintro _ ⟨i, rfl⟩
        obtain ⟨h₁, h₂⟩ := S.squareCorner_mem (if b then 1 - i else i)
        rw [turnPolygon_eq]
        exact ⟨abs_le.1 h₁.le, abs_le.1 h₂.le⟩
      have hk : x ∈ S.kindSegment (.inl j) := by
        have := hx.2
        rwa [inside_tail, inside_head, S.segment_eq_kindSegment] at this
      obtain rfl := S.eq_corner_of_mem_square hk (abs_le.2 hsq.1)
      refine ⟨⟨if b then 1 - j else j, by cases b <;> simp [turnPolygon_eq]⟩, ?_⟩
      show S.point (j, false) ∈ _
      rcases Bool.eq_false_or_eq_true (enters b j) with h | h <;>
        simp [inside_tail, inside_head, tailIndex, headIndex, h]
    · left
      obtain ⟨i, hi⟩ := side_turn b u m
      refine ⟨i, ?_⟩
      simp only [turnPolygon, inside_tail, inside_head]
      rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact pair_comm _ _
  · by_cases hex : ∃ i, S.point i = p
    · obtain ⟨⟨j, a⟩, rfl⟩ := hex
      obtain rfl : a = false := (S.point_mem_interior_iff _).1 hp
      refine (ncard_le_ncard (t := S.point '' ↑(Finset.univ.filter fun k => ∃ u e,
        (tailIndex b e = (j, false) ∧ headIndex b u e = k) ∨
          (tailIndex b e = k ∧ headIndex b u e = (j, false)))) (fun q hq => ?_)
        ((Finset.finite_toSet _).image _)).trans ((ncard_image_le (Finset.finite_toSet _)).trans ?_)
      · rcases hq with hq | hq <;> obtain ⟨u, e, he⟩ := hseg _ hq <;>
          obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ he
        · exact ⟨headIndex b u e, Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, u, e, .inl ⟨S.point_injective h₁.symm, rfl⟩⟩),
            h₂.symm⟩
        · exact ⟨tailIndex b e, Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, u, e, .inr ⟨rfl, S.point_injective h₂.symm⟩⟩),
            h₁.symm⟩
      · rw [ncard_coe_finset]
        exact card_neighbours b j
    · refine le_of_eq_of_le ?_ (Nat.zero_le 3)
      rw [show {q | _ ∨ _} = (∅ : Set (ℝ × ℝ)) from eq_empty_iff_forall_notMem.2 fun q hq => hex ?_,
        ncard_empty]
      rcases hq with hq | hq <;> obtain ⟨u, e, he⟩ := hseg _ hq
      exacts [⟨_, (congrArg Prod.fst he).symm⟩, ⟨_, (congrArg Prod.snd he).symm⟩]
  · obtain ⟨u, e, rfl⟩ := hseg s hs
    rcases e with j | m
    · rw [hD, hD']
      exact ⟨⟨.inl j, rfl⟩, ⟨.inl j, rfl⟩⟩
    · simp [inside_tail, inside_head, tailIndex, headIndex, S.point_mem_interior_iff] at hout
  · rw [S.edgeFlow_turnPolygon hA hD]
    rfl
  · rw [turnPolygon, turnPolygon, S.edgeFlow_corners hA.2.2.2.2.2.2.1.2.1 hD' (by rfl)]
    exact flow_after b
  · rw [S.edgeFlow_turnPolygon hA hD]
    rfl

include hA hcard hD hD' in
/-- **The flat map of a saddle.**  At each time the piece is a level of the saddle. -/
theorem exists_isFlatMap_saddle {N : ℕ} :
    ∃ (s : ℝ) (T : LocalTerm N) (F : GradedChainMap N D D' ((N : ℤ) - 1)),
      0 < s ∧ s * S.lam < 1 / 8 ∧ IsFlatMap (roundDisc 0 S.r) T F ∧
      (∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (q, t) ∈ T.support ↔
        q ∈ S.level (max (-S.lam) (min S.lam ((5 / 8 - t) / s)))) ∧
      (S.isFlatStep_saddle hA hcard hD hD').IsLevelMap T F := by
  have hl := S.lam_pos
  have hflow := S.edgeFlow_turnPolygon hA hD
  obtain ⟨s, T, F, f, hs, hF, hcomp, hrange, hseg, hfan, hsupp⟩ :=
    (S.isFlatStep_saddle hA hcard hD hD').exists_isFlatMap_levels (N := N)
      (degree_saddle (by simpa using hflow 0) (by simpa using hflow 1) (by simpa using hflow 2)
        (by simpa using hflow 3)) fun j => -fanHeight (S.turnPolygon b j)
  -- the height on the square
  have hsq : ∀ q ∈ S.square, f q = 5 / 8 - s * fanHeight q := fun q hq => by
    obtain ⟨i, w, hw, hw1, e, ef⟩ := S.exists_weights b hq
    rw [← e, hfan i w hw hw1, e, ef]
    ring
  have hsupport : ∀ {u : Bool} {E : DrawnDiagram}, discSegments E (roundDisc 0 S.r) =
      range (fun e => ((S.inside b u).tail e, (S.inside b u).head e)) →
      discSupport E (roundDisc 0 S.r) =
        S.chords ∪ if u then S.uprightSides else S.levelSides := by
    intro u E hE
    rw [← S.support_inside b u, discSupport, hE, biUnion_range]
  have hsides : ∀ q, (q ∈ S.levelSides → q ∈ S.square) ∧ (q ∈ S.uprightSides → q ∈ S.square) :=
    fun q => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.2.le, h.1⟩⟩
  refine ⟨s, T, F, hs, ?_, hF, fun q t ht => ?_,
    (S.isFlatStep_saddle hA hcard hD hD').isLevelMap_of_levels hF hcomp hrange hseg hfan hsupp⟩
  · have e := hsq (S.squareCorner 0) ⟨(S.squareCorner_mem 0).1.le,
      (S.squareCorner_mem 0).2.le⟩
    have := (hrange (S.squareCorner 0)).1
    rw [e, (S.fanHeight_spanned 0 le_rfl le_rfl).2] at this
    simp at this
    linarith
  rw [hsupp]
  simp only [levelSupport, hsupport hD, hsupport hD', S.fanRegion_eq, level, mem_union, mem_ofPred_eq,
    Bool.false_eq_true, if_false, if_true]
  set c' := (5 / 8 - t) / s with hc'
  set c := max (-S.lam) (min S.lam c') with hc
  have key : ∀ q ∈ S.square, (t ≤ f q → fanHeight q ≤ c) ∧ (f q ≤ t → c ≤ fanHeight q) ∧
      (fanHeight q ≤ c → t ≤ f q ∨ q ∈ S.chords) ∧
      (c ≤ fanHeight q → f q ≤ t ∨ q ∈ S.chords) := fun q hq => by
    obtain ⟨hb, hch⟩ := S.abs_fanHeight_le hq
    obtain ⟨e₁, e₂⟩ := S.le_cut_iff (c' := c') hb
    have k₁ : t ≤ f q ↔ fanHeight q ≤ c' := by
      rw [hsq q hq, hc', le_div_iff₀ hs]; constructor <;> intro <;> linarith
    have k₂ : f q ≤ t ↔ c' ≤ fanHeight q := by
      rw [hsq q hq, hc', div_le_iff₀ hs]; constructor <;> intro <;> linarith
    exact ⟨fun h => e₁.2 (.inl (k₁.1 h)), fun h => e₂.2 (.inl (k₂.1 h)),
      fun h => (e₁.1 h).imp k₁.2 fun e => hch (by rw [e, abs_neg, abs_of_pos hl]),
      fun h => (e₂.1 h).imp k₂.2 fun e => hch (by rw [e, abs_of_pos hl])⟩
  constructor
  · rintro ((⟨h | h, -, h'⟩ | ⟨h | h, h', -⟩) | ⟨h, h'⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr ⟨h, (key q ((hsides q).1 h)).1 h'⟩))
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr ⟨h, (key q ((hsides q).2 h)).2.1 h'⟩)
    · exact .inr ⟨h, le_antisymm ((key q h).1 h'.le) ((key q h).2.1 h'.ge)⟩
  · have chord : q ∈ S.chords →
        (((q ∈ S.chords ∨ q ∈ S.levelSides) ∧ 0 ≤ t ∧ t ≤ f q) ∨
          ((q ∈ S.chords ∨ q ∈ S.uprightSides) ∧ f q ≤ t ∧ t ≤ 1)) ∨ q ∈ S.square ∧ t = f q :=
      fun h => (le_total t (f q)).elim
      (fun h' => .inl (.inl ⟨.inl h, ht.1, h'⟩)) fun h' => .inl (.inr ⟨.inl h, h', ht.2⟩)
    rintro (((h | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact chord h
    · exact ((key q ((hsides q).1 h)).2.2.1 h').elim (fun e => .inl (.inl ⟨.inr h, ht.1, e⟩)) chord
    · exact ((key q ((hsides q).2 h)).2.2.2 h').elim (fun e => .inl (.inr ⟨.inr h, e, ht.2⟩)) chord
    · exact ((key q h).2.2.1 h'.le).elim (fun e => ((key q h).2.2.2 h'.ge).elim
        (fun e' => .inr ⟨h, le_antisymm e e'⟩) chord) chord

end FloerLinks.MorseFlat.SquareInDisc

end
