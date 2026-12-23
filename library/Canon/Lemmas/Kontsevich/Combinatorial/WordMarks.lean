/-
Marks with which a diagram reads as its word with curls at the extrema.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks

/-!
# Marks of a word with curls

Let horizontal cuts divide the diagram of a closed tangle into windows, each without a maximum or
reading one maximum.  Then there are marks with which the diagram reads as the word of the windows
with curls at its extrema, and on a component the sum of their multiplicities is, up to one for
each slab, the sum of the numbers prescribed for the maxima on this component.

## Main statements

* `TangleB.IsWordIn.exists_cut_snoc`: the last slab of a window is cut off by a regular level.
* `Kontsevich.Plat.exists_marks_twistedSlabs`.
-/

open Set Filter Topology Autonomous.WordCat TangleB

namespace TangleB

variable {a c : ℕ}

/-- A regular level cuts the last slab of a window off the others. -/
theorem IsWordIn.exists_cut_snoc {T : TangleB a c} {x₀ x₁ lo hi : ℝ}
    {w : List (Slab RibbonCat.sig)} {s : Slab RibbonCat.sig}
    (h : T.IsWordIn x₀ x₁ lo hi [] (w ++ [s])) :
    ∃ ζ, lo < ζ ∧ ζ < hi ∧ T.IsWordIn x₀ x₁ lo ζ [] w ∧ T.IsWordIn x₀ x₁ ζ hi [] [s] := by
  obtain ⟨zs, ws, hs, hr, hf, hw, ho⟩ := id h
  rcases zs.eq_nil_or_concat' with rfl | ⟨zs', z, rfl⟩
  · cases hf
    simp at hw
  obtain ⟨hlo, hhi⟩ := hr z (by simp)
  rw [List.pairwise_append] at hs
  have hgt : ∀ y ∈ zs', y < z := fun y hy => hs.2.2 y hy z List.mem_cons_self
  obtain ⟨ζ, ⟨h1, h2⟩, h3⟩ : ∃ ζ, (lo < ζ ∧ ζ < z) ∧ ∀ y ∈ zs'.toFinset, y < ζ := by
    have e1 : ∀ᶠ y in 𝓝[<] z, lo < y := (eventually_gt_nhds hlo).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ y in 𝓝[<] z, y < z := self_mem_nhdsWithin
    have e3 : ∀ᶠ y in 𝓝[<] z, ∀ x ∈ zs'.toFinset, x < y :=
      (eventually_all_finset _).2 fun x hx =>
        (eventually_gt_nhds (hgt x (List.mem_toFinset.1 hx))).filter_mono nhdsWithin_le_nhds
    exact ((e1.and e2).and e3).exists
  simp only [List.mem_toFinset] at h3
  have hn : ζ ∉ zs' ++ [z] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun hm => lt_irrefl _ (h3 _ hm), h2.ne⟩
  obtain ⟨⟨l, hl⟩, -⟩ := ho ζ ⟨h1.le, (h2.trans hhi).le⟩ hn
  obtain ⟨w₁, w₂, he, hlow, hupp⟩ :=
    h.exists_split h1.le (h2.trans hhi).le hl fun _ hm => absurd hm List.not_mem_nil
  obtain ⟨wz, -, hitem⟩ := exists_of_forall₂_of_mem hf (List.mem_append_right zs'
    (List.mem_singleton_self z))
  obtain ⟨s', -, rfl⟩ := isItemAt_nil_iff.1 hitem
  have hone : T.IsWordIn x₀ x₁ ζ hi [] [s'] := by
    refine ⟨[z], [[s']], List.pairwise_singleton _ _, fun y hy => ?_, .cons hitem .nil, rfl,
      fun y hy hne => ho y ⟨h1.le.trans hy.1, hy.2⟩ fun hm => ?_⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨h2, hhi⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact (h3 y hm).not_ge hy.1
      · exact hne hm
  obtain rfl := hupp.unique hone
  obtain ⟨rfl, hs'⟩ := List.append_inj' he rfl
  obtain rfl := List.singleton_injective hs'
  exact ⟨ζ, h1, h2.trans hhi, hlow, hupp⟩

/-- The lower end of a window is a regular level. -/
theorem IsWordIn.exists_isLevelWord_left {T : TangleB a c} {x₀ x₁ lo hi : ℝ}
    {M : List (Mark a c)} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ lo hi M w) (hle : lo ≤ hi) : ∃ l, T.IsLevelWord x₀ x₁ lo l := by
  obtain ⟨zs, ws, -, hr, -, -, ho⟩ := h
  exact (ho lo ⟨le_rfl, hle⟩ fun hm => lt_irrefl _ (hr _ hm).1).1

/-- The point of a mark on a closed component lies on the tangle. -/
theorem Mark.exists_mem_carrier {k : ℕ} (T : TangleB 0 k) (m : Mark 0 k) :
    ∃ p ∈ T.carrier, p.2.2 = m.height T := by
  obtain ⟨κ, t, n⟩ := m
  rcases κ with i | i
  · exact i.elim0
  · refine ⟨_, ?_, rfl⟩
    rw [carrier_eq_image_jets]
    exact ⟨_, T.comp_mem_jets (Sum.inr i) (mem_univ t), rfl⟩

end TangleB

namespace Kontsevich

namespace Plat

variable {k : ℕ} {T : TangleB 0 k}

/-- A window without maxima is read with marks whose multiplicities are, on each component, at
most one for each slab. -/
theorem exists_marks_of_numCaps_eq_zero {lo ζ hi : ℝ} (c : Fin k) (N : ℕ → ℤ)
    (w : List (Slab RibbonCat.sig)) (hw : numCaps w = 0) {M : List (Mark 0 k)}
    {u : List (Slab RibbonCat.sig)} (hlo : lo < ζ) (hζ : ζ < hi)
    (h₀ : T.IsWordIn 0 T.width lo ζ M u) (h₁ : T.IsWordIn 0 T.width ζ hi [] w)
    (hM : ∀ m ∈ M, m.height T < ζ) (hnd : M.Nodup) :
    ∃ M' : List (Mark 0 k), M'.Nodup ∧ (∀ m ∈ M', m.height T < hi) ∧
      T.IsWordIn 0 T.width lo hi M' (u ++ twistedSlabs N w) ∧
      ∀ κ, |markSum M' (Sum.inr κ) - markSum M (Sum.inr κ)| ≤ (w.length : ℤ) := by
  induction w using List.reverseRecOn generalizing hi N with
  | nil =>
    refine ⟨M, hnd, fun m hm => (hM m hm).trans hζ, ?_, fun κ => by simp⟩
    exact h₀.append hlo.le hζ.le ((IsWordIn.congr_marks fun m hm hmem =>
      absurd hmem.1 (not_le.2 (hM m hm))).2 h₁)
  | append_singleton w s ih =>
    rw [numCaps_append] at hw
    obtain ⟨η, h1, h2, hlow, hupp⟩ := h₁.exists_cut_snoc
    obtain ⟨M₁, hnd₁, hM₁, hread, hsum⟩ :=
      ih (fun j => N (numCaps [s] + j)) (by omega) h1 hlow
    obtain ⟨l, hl⟩ := hupp.exists_isLevelWord_left h2.le
    have hcap : ∀ b, s.gen ≠ .cap b := by
      rintro b hb
      obtain ⟨L, g, R⟩ := s
      subst hb
      simp [numCaps] at hw
    obtain ⟨M₂, hnd₂, hM₂, hread₂, hsum₂⟩ := exists_marks_twistedSlab s (hlo.trans h1) h2 hread
      hupp hM₁ hnd₁ hl (c := c) (fun b hb => absurd hb (hcap b)) (N 0)
    refine ⟨M₂, hnd₂, hM₂, ?_, fun κ => ?_⟩
    · rw [twistedSlabs_append, ← List.append_assoc]
      simpa [twistedSlabs, numCaps] using hread₂
    · have hz : capShare (N 0) c κ s.gen = 0 := by
        obtain ⟨L, g, R⟩ := s
        cases g with
        | cap b => exact absurd rfl (hcap b)
        | box g => rfl
        | cup b => rfl
      have e1 := hsum κ
      have e2 := hsum₂ κ
      rw [hz, sub_zero] at e2
      rw [List.length_append, List.length_singleton, Nat.cast_succ, abs_le]
      rw [abs_le] at e1 e2
      omega

/-- Marks below windows are continued over the windows. -/
theorem exists_marks_windows {m : ℕ} (z : ℕ → ℝ) (w : ℕ → List (Slab RibbonCat.sig))
    (comp : ℕ → Fin k) (N : ℕ → ℤ) (hz : ∀ j < m, z (j + 1) < z j)
    (hwin : ∀ j < m, T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (w j))
    (hcap : ∀ j < m, numCaps (w j) = 0 ∨ ∃ L s R, w j = [⟨L, .cap s, R⟩] ∧
      IsPointAt T (z (j + 1)) (comp ((List.range j).map fun i => numCaps (w i)).sum) L.length)
    {lo : ℝ} {M : List (Mark 0 k)} {u : List (Slab RibbonCat.sig)} (hlo : lo < z m)
    (h₀ : T.IsWordIn 0 T.width lo (z m) M u) (hM : ∀ p ∈ M, p.height T < z m) (hnd : M.Nodup) :
    ∃ M' : List (Mark 0 k), M'.Nodup ∧ lo < z 0 ∧ (∀ p ∈ M', p.height T < z 0) ∧
      T.IsWordIn 0 T.width lo (z 0) M'
        (u ++ twistedSlabs N (((List.range m).map w).reverse.flatten)) ∧
      ∀ κ, |markSum M' (Sum.inr κ) - markSum M (Sum.inr κ) -
          ∑ j ∈ Finset.range (numCaps (((List.range m).map w).reverse.flatten)),
            if comp j = κ then N j else 0| ≤
        ((((List.range m).map w).reverse.flatten).length : ℤ) := by
  induction m generalizing z w comp N with
  | zero =>
    exact ⟨M, hnd, hlo, hM, by simpa [twistedSlabs] using h₀, fun κ => by simp [numCaps]⟩
  | succ m ih =>
    have hword : ((List.range (m + 1)).map w).reverse.flatten =
        ((List.range m).map (w ∘ Nat.succ)).reverse.flatten ++ w 0 := by
      rw [List.range_succ_eq_map]
      simp [List.map_map]
    obtain ⟨M₁, hnd₁, hlo₁, hM₁, hread, hsum⟩ :=
      ih (z ∘ Nat.succ) (w ∘ Nat.succ) (fun j => comp (numCaps (w 0) + j))
        (fun j => N (numCaps (w 0) + j))
        (fun j hj => hz (j + 1) (by omega)) (fun j hj => hwin (j + 1) (by omega))
        (fun j hj => by
          rcases hcap (j + 1) (by omega) with h | ⟨L, s, R, h, hp⟩
          · exact Or.inl h
          · refine Or.inr ⟨L, s, R, h, ?_⟩
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map] at hp
            exact hp) hlo h₀ hM
    set U := ((List.range m).map (w ∘ Nat.succ)).reverse.flatten with hU
    have hz₀ : z (0 + 1) < z 0 := hz 0 (Nat.succ_pos m)
    have hwin₀ := hwin 0 (Nat.succ_pos m)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hlo₁ hM₁ hread hz₀ hwin₀
    rw [hword, twistedSlabs_append, numCaps_append, ← List.append_assoc]
    simp only [List.length_append, Nat.cast_add]
    rcases hcap 0 (Nat.succ_pos m) with h0 | ⟨L, s, R, h0, hp⟩
    · obtain ⟨M₂, hnd₂, hM₂, hread₂, hsum₂⟩ := exists_marks_of_numCaps_eq_zero (comp 0) N (w 0) h0
        hlo₁ hz₀ hread hwin₀ hM₁ hnd₁
      refine ⟨M₂, hnd₂, hlo₁.trans hz₀, hM₂, hread₂, fun κ => ?_⟩
      have e1 := hsum κ
      have e2 := hsum₂ κ
      simp only [h0, zero_add, add_zero] at e1 ⊢
      rw [abs_le] at e1 e2 ⊢
      omega
    · obtain ⟨l, hl⟩ := hwin₀.exists_isLevelWord_left hz₀.le
      rw [h0] at hwin₀
      have hp₀ : IsPointAt T (z 1) (comp 0) L.length := by simpa using hp
      obtain ⟨M₂, hnd₂, hM₂, hread₂, hsum₂⟩ := exists_marks_twistedSlab ⟨L, .cap s, R⟩
        hlo₁ hz₀ hread hwin₀ hM₁ hnd₁ hl (fun _ _ => hp₀) (N 0)
      have hnum : numCaps (w 0) = 1 := by simp [h0, numCaps]
      refine ⟨M₂, hnd₂, hlo₁.trans hz₀, hM₂, ?_, fun κ => ?_⟩
      · simpa [h0, twistedSlabs, numCaps] using hread₂
      · have e1 := hsum κ
        have e2 := hsum₂ κ
        simp only [capShare, eq_comm (a := κ)] at e2
        rw [hnum] at e1 ⊢
        rw [Finset.sum_range_succ' (fun j => if comp j = κ then N j else 0)]
        simp only [h0, List.length_singleton, Nat.cast_one, Nat.add_comm 1] at e1 ⊢
        rw [abs_le] at e1 e2 ⊢
        omega

/-- **Marks of a word with curls.** If cuts divide the diagram of a closed tangle into windows
that are free of maxima or read one maximum, with known components at the left legs of the
maxima, then the diagram reads with marks as the word of the windows with curls at its extrema;
the sums of the multiplicities follow the prescribed numbers up to one for each slab. -/
theorem exists_marks_twistedSlabs {m : ℕ} (z : ℕ → ℝ) (w : ℕ → List (Slab RibbonCat.sig))
    (comp : ℕ → Fin k) (N : ℕ → ℤ) (hz : ∀ j < m, z (j + 1) < z j)
    (hout : ∀ p ∈ T.carrier, z m < p.2.2 ∧ p.2.2 < z 0)
    (hwin : ∀ j < m, T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (w j))
    (hcap : ∀ j < m, numCaps (w j) = 0 ∨ ∃ L s R, w j = [⟨L, .cap s, R⟩] ∧
      IsPointAt T (z (j + 1)) (comp ((List.range j).map fun i => numCaps (w i)).sum) L.length) :
    ∃ M : List (Mark 0 k), M.Nodup ∧
      T.IsWordIn 0 T.width 0 T.height M
        (twistedSlabs N (((List.range m).map w).reverse.flatten)) ∧
      ∀ κ, |markSum M (Sum.inr κ) -
          ∑ j ∈ Finset.range (numCaps (((List.range m).map w).reverse.flatten)),
            if comp j = κ then N j else 0| ≤
        ((((List.range m).map w).reverse.flatten).length : ℤ) := by
  have hjet : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hnil : T.IsWordIn 0 T.width (z m - 1) (z m) [] [] :=
    ⟨[], [], .nil, fun _ h => absurd h List.not_mem_nil, .nil, rfl, fun y hy _ =>
      ⟨T.exists_isLevelWord_of_alone fun j hj hjz =>
        absurd (hjz ▸ (hout _ (hjet j hj)).1) (not_lt.2 hy.2),
      fun _ h => absurd h List.not_mem_nil⟩⟩
  obtain ⟨M, hnd, hlt, hM, hread, hsum⟩ := exists_marks_windows z w comp N hz hwin hcap
    (sub_one_lt (z m)) hnil (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
  refine ⟨M, hnd, ?_, fun κ => by simpa [markSum] using hsum κ⟩
  rw [List.nil_append] at hread
  refine hread.rewindow (fun p hp _ _ => ?_) (fun p hp _ _ => ?_) fun p hp _ _ => ?_
  · rw [carrier_eq_image_jets] at hp
    obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hp
    · exact i.elim0
    · exact ⟨(T.circle_mem_openBox i t).2.2.2.2.1, (T.circle_mem_openBox i t).2.2.2.2.2⟩
  · exact ⟨((sub_one_lt _).trans (hout p hp).1).le, (hout p hp).2.le⟩
  · obtain ⟨q, hq, hqz⟩ := Mark.exists_mem_carrier T p
    exact hqz ▸ ⟨((sub_one_lt _).trans (hout q hq).1).le, (hout q hq).2.le⟩

end Plat

end Kontsevich
