/-
Between two strands and both crossings thick an antiparallel second move has one disc each way.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.AntiparallelMove
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.ThickParts

/-!
# The entries of an antiparallel second move

Between two straight strands and the smoothed bigon the map is a saddle with a cup above it, and
back this turned over.  Where both crossings are thick the part of thickness two is the membrane
with a wall over each of the two thick edges, which is a disc.

* `FloerLinks.StandardAntiBigon.isCup_foldTerm`,
  `FloerLinks.StandardAntiBigon.isCap_unfoldTerm`: the pieces between the smooth choices.
* `FloerLinks.StandardAntiBigon.isDigon_upTerm`,
  `FloerLinks.StandardAntiBigon.isDigon_downTerm`: the pieces to and from both crossings thick.
* `FloerLinks.StandardAntiBigon.hasSecondEntries`: **they are the entries of a second move.**
-/

open GlFoam GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

open FoamCat
open FoamCat.StandardBigon (disc convex_disc bump bump_eq bump_le)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l : Bool}

/-- The heights turned over. -/
def turnOver : Space ≃ₜ Space := (Homeomorph.refl _).prodCongr (Homeomorph.subLeft 1)

/-- Turning over twice changes nothing. -/
theorem turnOver_turnOver (x : Space) : turnOver (turnOver x) = x :=
  Prod.ext rfl (sub_sub_cancel _ _)

/-- **The piece from the strands to the smoothed bigon** is a cup beside a sheet. -/
theorem isCup_foldTerm : IsCup [foldTerm N l] :=
  ⟨_, _, _, isSheetBeside_saddleCup (exists_saddleFoam (standard l)).choose_spec
    (exists_circleCupFoam (standard l) 0).choose_spec.1, rfl⟩

/-- **The piece from the smoothed bigon to the strands** is a cap beside a sheet. -/
theorem isCap_unfoldTerm : IsCap [unfoldTerm N l] := by
  obtain ⟨-, -, support, hAB, ⟨hA⟩, ⟨hB⟩, ⟨p, hp, h₀⟩, ⟨q, hq, h₁⟩, hne⟩ :=
    isSheetBeside_saddleCup (N := N) (exists_saddleFoam (standard l)).choose_spec
      (exists_circleCupFoam (standard l) 0).choose_spec.1
  refine ⟨_, turnOver '' saddleSheet, turnOver '' cupSheet, ⟨mul_one _, rfl, ?_,
    Set.disjoint_image_of_injective turnOver.injective hAB,
    ⟨(turnOver.image _).symm.trans hA⟩, ⟨(turnOver.image _).symm.trans hB⟩,
    ⟨_, ⟨q, hq, rfl⟩, (congrArg (1 - ·) h₁).trans (sub_self 1)⟩,
    ⟨_, ⟨p, hp, rfl⟩, (congrArg (1 - ·) h₀).trans (sub_zero 1)⟩, ?_⟩, rfl⟩
  · rw [← Set.image_union, ← support]
    refine Set.ext fun x => (mem_support_unfoldTerm (z := x.2)).trans
      ⟨fun h => ⟨turnOver x, h, turnOver_turnOver x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [← turnOver_turnOver y] at hy
  · rintro _ ⟨x, hx, rfl⟩ (h : 1 - x.2 = 1)
    exact hne x hx (by linarith)

/-- How far the level sides of the membrane to both crossings thick are from the middle. -/
def reach (l : Bool) : ℝ := bif l then 7 else 13

/-- The strands run together along the level sides only. -/
theorem common_steps : ∀ l : Bool,
    (∀ s ∈ steps (straightPaths l 0), s ∉ steps (straightPaths l 1)) ∧
    (∀ s ∈ steps (thickPaths l 0), s ∈ steps (thickPaths l 1) →
      s ∈ (bif l then [((6, 9), (18, 9)), ((18, 23), (6, 23))]
        else [((18, 3), (6, 3)), ((6, 29), (18, 29))] : List ((ℤ × ℤ) × (ℤ × ℤ)))) ∧
    ∀ s ∈ (bif l then [((6, 9), (18, 9)), ((18, 23), (6, 23))]
        else [((18, 3), (6, 3)), ((6, 29), (18, 29))] : List ((ℤ × ℤ) × (ℤ × ℤ))),
      s ∈ steps (thickPaths l 0) ∧ s ∈ steps (thickPaths l 1) := by
  decide +kernel

/-- The points of a level segment. -/
theorem mem_segment_level {a b y : ℤ} (h : a ≤ b) {x : ℝ × ℝ} :
    x ∈ segment ℝ (intPoint (a, y)) (intPoint (b, y)) ↔ x.1 ∈ Set.Icc (a : ℝ) b ∧ x.2 = y := by
  show x ∈ segment ℝ ((a : ℝ), (y : ℝ)) ((b : ℝ), (y : ℝ)) ↔ _
  rw [← Prod.image_mk_segment_left, segment_eq_Icc (Int.cast_le.2 h)]
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨hz, rfl⟩, fun h => ⟨x.1, h.1, Prod.ext rfl h.2.symm⟩⟩

/-- Points at the height of a level side. -/
theorem bump_reach {y : ℝ} (h : |y - 16| = reach l) : bump y = 6 := by
  rcases (abs_eq (by cases l <;> norm_num [reach])).1 h with h | h <;> cases l <;>
    simp only [reach, cond_true, cond_false] at h
  · rw [bump_eq.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]; norm_num
  · rw [bump_eq.2.2.2.2.2.1 ⟨by linarith, by linarith⟩]; norm_num
  · rw [bump_eq.2.1 ⟨by linarith, by linarith⟩]; norm_num
  · rw [bump_eq.2.1 ⟨by linarith, by linarith⟩]; norm_num

/-- **The edges of thickness two** are the level sides of the membrane. -/
theorem mem_thickRoad (x : ℝ × ℝ) : x ∈ thickRoad 2 disc ((standard l).web ![1, 1]) ↔
    |x.1 - 12| ≤ 12 - bump x.2 ∧ |x.2 - 16| = reach l := by
  have sides : x ∈ thickRoad 2 disc ((standard l).web ![1, 1]) ↔
      |x.1 - 12| ≤ 6 ∧ |x.2 - 16| = reach l := by
    rw [(isRouted_thick l).thickRoad_two]
    obtain ⟨-, h, h'⟩ := common_steps l
    have points : x ∈ road (trail (thickPaths l 0) ∩ trail (thickPaths l 1)) ↔
        ∃ s ∈ (bif l then [((6, 9), (18, 9)), ((18, 23), (6, 23))]
          else [((18, 3), (6, 3)), ((6, 29), (18, 29))] : List ((ℤ × ℤ) × (ℤ × ℤ))),
          x ∈ segment ℝ (intPoint s.1) (intPoint s.2) := by
      constructor
      · intro hx
        obtain ⟨_, ⟨⟨s, hs, rfl⟩, hs'⟩, hx⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨s, h s hs (mem_trail.1 hs'), hx⟩
      · rintro ⟨s, hs, hx⟩
        exact Set.mem_iUnion₂.2 ⟨_, ⟨⟨s, (h' s hs).1, rfl⟩, s, (h' s hs).2, rfl⟩, hx⟩
    have level : ∀ {y y' : ℤ} {c : ℝ}, (y : ℝ) = 16 - c → (y' : ℝ) = 16 + c →
        (x.1 ∈ Set.Icc ((6 : ℤ) : ℝ) (18 : ℤ) ∧ x.2 = y ∨
          x.1 ∈ Set.Icc ((6 : ℤ) : ℝ) (18 : ℤ) ∧ x.2 = y' ↔
          (-6 ≤ x.1 - 12 ∧ x.1 - 12 ≤ 6) ∧ (x.2 - 16 = c ∨ x.2 - 16 = -c)) := by
      intro y y' c h h'
      rw [h, h', Set.mem_Icc]
      push_cast
      constructor
      · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
        exacts [⟨⟨by linarith, by linarith⟩, .inr (by linarith)⟩,
          ⟨⟨by linarith, by linarith⟩, .inl (by linarith)⟩]
      · rintro ⟨⟨h₁, h₂⟩, h₃ | h₃⟩
        exacts [.inr ⟨⟨by linarith, by linarith⟩, by linarith⟩,
          .inl ⟨⟨by linarith, by linarith⟩, by linarith⟩]
    rw [points, abs_eq (by cases l <;> norm_num [reach]), abs_le]
    cases l <;> simp only [cond_true, cond_false, reach, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    · rw [segment_symm, mem_segment_level (by norm_num), mem_segment_level (by norm_num)]
      exact level (by norm_num) (by norm_num)
    · rw [segment_symm ℝ (intPoint (18, 23)), mem_segment_level (by norm_num),
        mem_segment_level (by norm_num)]
      exact level (by norm_num) (by norm_num)
  rw [sides]
  exact and_congr_left fun h => by rw [bump_reach h]; norm_num

/-- The membrane between the strands at height one half, out to its level sides, and the walls above
these. -/
def rampart (l : Bool) : Set Space :=
  {x | |x.1.1 - 12| ≤ 12 - bump x.1.2 ∧ (|x.1.2 - 16| ≤ reach l ∧ x.2 = 1 / 2 ∨
    |x.1.2 - 16| = reach l ∧ x.2 ∈ Set.Icc (1 / 2) 1)}

/-- **The membrane with its two walls is a disc.** -/
theorem nonempty_homeomorph_rampart (l : Bool) :
    Nonempty (rampart l ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨c, hc⟩ : ∃ c, reach l = c := ⟨_, rfl⟩
  have c₀ : 0 < c := by rw [← hc]; cases l <;> norm_num [reach]
  have hb : Continuous bump := by unfold bump; fun_prop
  let cl : ℝ → ℝ := fun t => max (-c) (min t c)
  have hcl : ∀ {t}, |t| ≤ c → cl t = t := fun h => by
    simp only [cl]
    rw [min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  have hup : ∀ {t}, c ≤ t → cl t = c := fun h => by
    simp only [cl]
    rw [min_eq_right h, max_eq_right (by linarith)]
  have hdown : ∀ {t}, t ≤ -c → cl t = -c := fun h => max_eq_left ((min_le_left _ _).trans h)
  have cases : ∀ t, |t| ≤ c ∨ c ≤ t ∨ t ≤ -c := fun t => by
    rcases le_total |t| c with h | h
    exacts [.inl h, .inr ((le_abs.1 h).imp id le_neg_of_le_neg)]
  have back : ∀ t, t = cl t + (if 0 ≤ cl t then 1 else -1) * |t - cl t| := fun t => by
    rcases cases t with h | h | h
    · rw [hcl h, sub_self, abs_zero, mul_zero, add_zero]
    · rw [hup h, if_pos c₀.le, abs_of_nonneg (by linarith)]
      ring
    · rw [hdown h, if_neg (by linarith), abs_of_nonpos (by linarith)]
      ring
  let f : ℝ × ℝ → Space := fun p =>
    ((12 + p.1 * (12 - bump (16 + cl p.2)), 16 + cl p.2), 1 / 2 + |p.2 - cl p.2|)
  have hf : Continuous f := by fun_prop
  have width : ∀ y, 0 < 12 - bump y := fun y => by linarith [bump_le y]
  have hinj : Function.Injective f := fun p q e => by
    obtain ⟨e₁, e₃⟩ := Prod.mk.inj e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e₁
    rw [add_left_cancel e₂] at e₃
    have h₂ : p.2 = q.2 := by rw [back p.2, back q.2, add_left_cancel e₂, add_left_cancel e₃]
    rw [h₂] at e₁
    exact Prod.ext (mul_right_cancel₀ (width _).ne' (add_left_cancel e₁)) h₂
  have image : f '' (Set.Icc (-1) 1 ×ˢ Set.Icc (-c - 1 / 2) (c + 1 / 2)) = rampart l := by
    refine subset_antisymm (Set.image_subset_iff.2 ?_) ?_
    · rintro ⟨s, t⟩ ⟨hs, h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · show |12 + s * (12 - bump (16 + cl t)) - 12| ≤ 12 - bump (16 + cl t)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (width _)]
        exact mul_le_of_le_one_left (width _).le (abs_le.2 hs)
      · show |16 + cl t - 16| ≤ reach l ∧ 1 / 2 + |t - cl t| = 1 / 2 ∨
          |16 + cl t - 16| = reach l ∧ 1 / 2 + |t - cl t| ∈ Set.Icc (1 / 2) 1
        rw [add_sub_cancel_left, hc]
        rcases cases t with h | h | h
        · exact .inl ⟨by rwa [hcl h], by rw [hcl h]; simp⟩
        · refine .inr ⟨by rw [hup h, abs_of_pos c₀], ?_⟩
          rw [hup h, abs_of_nonneg (by linarith)]
          constructor <;> linarith
        · refine .inr ⟨by rw [hdown h, abs_neg, abs_of_pos c₀], ?_⟩
          rw [hdown h, abs_of_nonpos (by linarith)]
          constructor <;> linarith
    · rintro ⟨⟨x, y⟩, z⟩ ⟨h, h'⟩
      obtain ⟨t, ht, e, e'⟩ : ∃ t ∈ Set.Icc (-c - 1 / 2) (c + 1 / 2), cl t = y - 16 ∧
          1 / 2 + |t - cl t| = z := by
        rcases h' with ⟨h', hz⟩ | ⟨h', hz₀, hz₁⟩
        · have h' : |y - 16| ≤ c := hc ▸ h'
          have := abs_le.1 h'
          refine ⟨y - 16, ⟨by linarith, by linarith⟩, hcl h', ?_⟩
          rw [hcl h', sub_self, abs_zero, add_zero]
          exact hz.symm
        · rcases (abs_eq c₀.le).1 (hc ▸ h' : |y - 16| = c) with q | q
          · refine ⟨c + (z - 1 / 2), ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
              rw [hup (show c ≤ c + (z - 1 / 2) by linarith)]
            · exact q.symm
            · rw [abs_of_nonneg (by linarith)]
              ring
          · refine ⟨-c - (z - 1 / 2), ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
              rw [hdown (show -c - (z - 1 / 2) ≤ -c by linarith)]
            · exact q.symm
            · rw [abs_of_nonpos (by linarith)]
              ring
      refine ⟨((x - 12) / (12 - bump y), t), ⟨abs_le.1 ?_, ht⟩, ?_⟩
      · rw [abs_div, abs_of_pos (width y)]
        exact div_le_one_of_le₀ h (width y).le
      · show ((12 + (x - 12) / (12 - bump y) * (12 - bump (16 + cl t)), 16 + cl t),
          1 / 2 + |t - cl t|) = _
        rw [e', e, add_sub_cancel, div_mul_cancel₀ _ (width y).ne', add_sub_cancel]
  rw [← image]
  exact nonempty_homeomorph_ball ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc) ⟨0, by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      constructor <;> constructor <;> norm_num <;> linarith⟩ hf hinj.injOn

/-- The straight strands have no edges of thickness two. -/
theorem notMem_thickRoad (x : ℝ × ℝ) : x ∉ thickRoad 2 disc (standard l).straight := by
  rw [(isRouted_straight l).thickRoad_two]
  intro hx
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hs'⟩, -⟩ := Set.mem_iUnion₂.1 hx
  exact (common_steps l).1 s hs (mem_trail.1 hs')

/-- The points of the membrane. -/
theorem mem_polygonFan {n : ℕ} [NeZero n] {Q : Fin n → ℤ × ℤ}
    (h : RunsAlong Q (bif l then octagonSides else saddleSides)) (x : ℝ × ℝ) :
    x ∈ polygonFan (fun j => intPoint (Q j)) (intPoint centre) ↔
      |x.1 - 12| ≤ 12 - bump x.2 ∧ |x.2 - 16| ≤ reach l := by
  have corners : ∀ a b c : ℝ × ℝ, Set.range ![a, b, c] = {a, b, c} := fun a b c => by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty]
    rfl
  simp only [polygonFan, corners]
  rw [iUnion_fan_eq h]
  cases l
  · rw [cond_false, iUnion_saddleSides, mem_saddleRegion_iff]
    exact and_comm
  · have e : x ∈ octagonPlate ↔ x ∈ saddleRegion ∧ |x.2 - 16| ≤ 7 := by
      refine ⟨fun h => ⟨.inr h, (mem_octagonPlate_iff.1 h).2.1⟩,
        fun ⟨h, h'⟩ => h.elim (fun h => ?_) id⟩
      exact mem_octagonPlate_iff.2 ⟨by linarith [h.1], h', by linarith [h.1]⟩
    rw [cond_true, iUnion_octagonSides, e, mem_saddleRegion_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.trans (by norm_num [reach]), h.1⟩, h.2⟩⟩

/-- The sides of the membrane, either way round. -/
theorem runsAlong_loopPoints : ∀ l : Bool,
    RunsAlong (loopPoints l true).get (bif l then octagonSides else saddleSides) ∧
      RunsAlong ((loopPoints l true).get ∘ Fin.rev) (bif l then octagonSides else saddleSides) := by
  decide +kernel

/-- **From the strands into both crossings thick there is one piece** whose part of thickness two is
a disc. -/
theorem isDigon_upTerm : IsDigon 1 [upTerm N l] := by
  have e : thickPart 2 (upTerm N l).pieces = rampart l := by
    refine ((exists_thickFoam (standard l)).1.choose_spec.thickPart_eq_union convex_disc
      (fun _ => ⟨loopPoints_mem l, interior_subset centre_mem_interior⟩) (standard l).clear_straight
      ((standard l).clear_web _)).trans (Set.ext fun x => ?_)
    simp only [Set.mem_union, Set.mem_prod, mem_thickRoad, notMem_thickRoad, false_and, false_or,
      Set.mem_ofPred_eq, and_true, mem_polygonFan (runsAlong_loopPoints l).1, rampart,
      Set.mem_singleton_iff]
    tauto
  refine ⟨_, Int.cast_one.symm, rfl, ?_, rfl⟩
  show Nonempty (thickPart 2 (upTerm N l).pieces ≃ₜ _)
  rw [e]
  exact nonempty_homeomorph_rampart l

/-- **From both crossings thick to the strands there is one piece** whose part of thickness two is a
disc. -/
theorem isDigon_downTerm : IsDigon (-1) [scaleTerm (-1) (downTerm N l)] := by
  have e : thickPart 2 (downTerm N l).pieces = turnOver '' rampart l := by
    refine ((exists_thickFoam (standard l)).2.choose_spec.thickPart_eq_union convex_disc
      (fun _ => ⟨fun j => loopPoints_mem l _, interior_subset centre_mem_interior⟩)
      ((standard l).clear_web _) (standard l).clear_straight).trans (Set.ext fun x => ?_)
    have image : x ∈ turnOver '' rampart l ↔ turnOver x ∈ rampart l :=
      ⟨by rintro ⟨y, hy, rfl⟩; rwa [turnOver_turnOver], fun h => ⟨_, h, turnOver_turnOver x⟩⟩
    have level : (1 - x.2 = 1 / 2 ↔ x.2 = 1 / 2) ∧
        (1 - x.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ↔ x.2 ∈ Set.Icc 0 (1 / 2)) := by
      refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_, ?_⟩ <;> rintro ⟨h, h'⟩ <;>
        constructor <;> linarith
    rw [image]
    simp only [Set.mem_union, Set.mem_prod, mem_thickRoad, notMem_thickRoad, false_and, or_false,
      Set.mem_ofPred_eq, and_true, mem_polygonFan (runsAlong_loopPoints l).2, rampart,
      Set.mem_singleton_iff]
    show _ ↔ _ ∧ (_ ∧ 1 - x.2 = 1 / 2 ∨ _ ∧ 1 - x.2 ∈ Set.Icc (1 / 2 : ℝ) 1)
    rw [level.1, level.2]
    show _ ↔ |x.1.1 - 12| ≤ 12 - bump x.1.2 ∧
      (|x.1.2 - 16| ≤ reach l ∧ _ ∨ |x.1.2 - 16| = reach l ∧ _)
    tauto
  obtain ⟨h⟩ := nonempty_homeomorph_rampart l
  refine ⟨_, ?_, rfl, ?_, rfl⟩
  · show (-1 : SymPoly N ℤ) * 1 = _
    simp
  show Nonempty (thickPart 2 (downTerm N l).pieces ≃ₜ _)
  rw [e]
  exact ⟨(turnOver.image _).symm.trans h⟩

/-- **The pieces of a standard antiparallel bigon are the entries of a second move.** -/
theorem hasSecondEntries (N : ℕ) (l : Bool) :
    HasSecondEntries (bigon l false) disc 0 (forth N l) (back N l) := by
  obtain ⟨e, e'⟩ := forth_back_zero (N := N) (l := l)
  refine ⟨fun h => absurd h (not_runsParallel l false), fun _ => ⟨e ▸ isCup_foldTerm,
    e' ▸ isCap_unfoldTerm⟩, fun c hc => ?_, fun s hs => ?_⟩
  · have sign : (bigon l false).crossingSign c = -1 := if_neg fun h => by
      have : (c : ℕ) = 1 := congrArg Fin.val ((isPositive_bigon l false c).1 h)
      omega
    have thick : bothThick ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    rw [sign, forth, back, if_neg fun h => thick h.2, if_pos ⟨rfl, rfl⟩, if_neg fun h => thick h.1,
      if_pos ⟨rfl, rfl⟩, neg_neg]
    exact ⟨isDigon_upTerm, isDigon_downTerm⟩
  · have ne : ¬(s 0 = 1 ∧ s 1 = 1) := fun h => hs (h.1.trans h.2.symm)
    exact ⟨(if_neg (by rintro ⟨-, rfl⟩; exact hs rfl)).trans (if_neg ne),
      (if_neg (by rintro ⟨rfl, -⟩; exact hs rfl)).trans (if_neg ne)⟩

end FloerLinks.StandardAntiBigon
