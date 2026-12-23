/-
Induction over closed ladder webs by the local moves.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderSplitting

/-!
# Induction over closed ladder webs

Over an increasing sequence of zeros and twos every closed ladder becomes empty by seven local
moves: exchanging opposite rungs at different nodes or between two uprights labelled `1`,
removing a digon, a square of rungs labelled `2` or a circle, and replacing a thick rung next to
an opposite thin one by a thin rung.  A property of closed ladders that passes back along the
moves and holds for the empty ladder therefore holds for all, with rungs of both labels.

## Main definitions

* `FoamCat.Sl2.LadderMove`: the moves.

## Main results

* `FoamCat.Sl2.closed_ladder_induction`: the induction.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A local move of ladders over the labels `μ` below it; the last argument says whether a circle
is removed. -/
inductive LadderMove (μ : Labels m) : List (Rung m) → List (Rung m) → Bool → Prop
  /-- Opposite rungs at different nodes. -/
  | exchange (k l : Rung m) (h : k.step.2 ≠ l.step.2) (hk : k.step.1 = -1) (hl : l.step.1 = 1) :
      LadderMove μ [k, l] [l, k] false
  /-- Opposite thin rungs between two uprights labelled `1`. -/
  | swap (a : Step m) (hs : μ a.source = 1) (ht : μ a.target = 1) :
      LadderMove μ [.single a, .single a.reverse] [.single a.reverse, .single a] false
  /-- A digon between labels differing by `1`. -/
  | cancel (a : Step m) (h : (μ a.target : ℕ) = μ a.source + 1) :
      LadderMove μ [.single a, .single a.reverse] [] false
  /-- Opposite rungs labelled `2`. -/
  | cancelThick (a : Step m) (hs : μ a.source = 0) (ht : μ a.target = 2) :
      LadderMove μ [.double a, .double a.reverse] [] false
  /-- A thin rung after an opposite thick one. -/
  | lowerThin (a : Step m) (hs : μ a.source = 0) (ht : μ a.target = 2) :
      LadderMove μ [.single a, .double a.reverse] [.single a.reverse] false
  /-- A thick rung after an opposite thin one. -/
  | raiseThin (a : Step m) (hs : μ a.source = 1) (ht : μ a.target = 1) :
      LadderMove μ [.double a, .single a.reverse] [.single a] false
  /-- A circle on a sheet labelled `2`. -/
  | circle (a : Step m) (hs : μ a.source = 0) (ht : μ a.target = 2) :
      LadderMove μ [.single a, .single a.reverse] [] true

/-- A rung with positive or negative direction is known from its plain rung. -/
theorem eq_of_toPlain {l : Rung m} {i r : ℕ} {b : Bool} (h : l.toPlain = (i, b, r)) :
    ∃ n : Fin (m - 1), i = m - 2 - n ∧ l.step = ((if b = true then (-1 : ℤˣ) else 1), n) ∧
      l.label = r := by
  simp only [Rung.toPlain, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  refine ⟨l.step.2, h1.symm, ?_, h3⟩
  refine Prod.ext ?_ rfl
  rcases Int.units_eq_one_or l.step.1 with e | e <;> simp [e, show (1 : ℤˣ) ≠ -1 by decide]

/-- Every move of plain rungs lifts to a move of ladders. -/
theorem exists_ladderMove {μ : Labels m} {b₁ b₂ : List PlainRung} {c : Bool}
    {u : List (Rung m)} (hu : u.map Rung.toPlain = b₁)
    (hm : PlainRung.Move (labelsRev μ) b₁ b₂ c) :
    ∃ u' : List (Rung m), u'.map Rung.toPlain = b₂ ∧ LadderMove μ u u' c := by
  cases hm with
  | exchange i j r s hij =>
    obtain ⟨k, l, rfl, hk, hl⟩ := eq_pair hu
    obtain ⟨n, hn, hkn, -⟩ := eq_of_toPlain hk
    obtain ⟨n', hn', hln, -⟩ := eq_of_toPlain hl
    refine ⟨[l, k], by simp [hk, hl], .exchange k l ?_ (by simp [hkn]) (by simp [hln])⟩
    rw [hkn, hln]
    exact fun e => hij (by rw [hn, hn', show n = n' from e])
  | swap i h h' =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[.single (Step.reverse (-1, n)), .single (-1, n)], ?_,
      .swap (-1, n) (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp [Rung.toPlain, Rung.step, Rung.label, Step.reverse, show (1 : ℤˣ) ≠ -1 by decide]
    · have := (factors_move.labelsRev_node μ n).2
      omega
    · have := (factors_move.labelsRev_node μ n).1
      omega
  | cancel i h =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[], rfl, .cancel (-1, n) ?_⟩
    have := (factors_move.labelsRev_node μ n).1
    have := (factors_move.labelsRev_node μ n).2
    omega
  | cancelThick i h h' =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[], rfl, .cancelThick (-1, n) (Fin.ext ?_) (Fin.ext ?_)⟩
    · have := (factors_move.labelsRev_node μ n).2
      omega
    · have := (factors_move.labelsRev_node μ n).1
      omega
  | lowerThin i h h' =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[.single (Step.reverse (-1, n))], ?_,
      .lowerThin (-1, n) (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp [Rung.toPlain, Rung.step, Rung.label, Step.reverse, show (1 : ℤˣ) ≠ -1 by decide]
    · have := (factors_move.labelsRev_node μ n).2
      omega
    · have := (factors_move.labelsRev_node μ n).1
      omega
  | raiseThin i h h' =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[.single (-1, n)], ?_, .raiseThin (-1, n) (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp [Rung.toPlain, Rung.step, Rung.label]
    · have := (factors_move.labelsRev_node μ n).2
      omega
    · have := (factors_move.labelsRev_node μ n).1
      omega
  | circle i h h' =>
    obtain ⟨n, rfl, rfl⟩ := node_pair hu
    refine ⟨[], rfl, .circle (-1, n) (Fin.ext ?_) (Fin.ext ?_)⟩
    · have := (factors_move.labelsRev_node μ n).2
      omega
    · have := (factors_move.labelsRev_node μ n).1
      omega
where
  /-- A word with two plain rungs has two rungs. -/
  eq_pair {p q : PlainRung} {u : List (Rung m)} (hu : u.map Rung.toPlain = [p, q]) :
      ∃ k l, u = [k, l] ∧ k.toPlain = p ∧ l.toPlain = q := by
    rcases u with _ | ⟨k, _ | ⟨l, _ | _⟩⟩ <;> simp at hu
    exact ⟨k, l, rfl, hu.1, hu.2⟩
  /-- Opposite plain rungs at one node come from opposite rungs at one node. -/
  node_pair {i r s : ℕ} {u : List (Rung m)}
      (hu : u.map Rung.toPlain = [(i, true, r), (i, false, s)]) :
      ∃ n : Fin (m - 1),
        u = [(if r = 1 then Rung.single else Rung.double) (-1, n),
          (if s = 1 then Rung.single else Rung.double) (Step.reverse (-1, n))] ∧
          i = m - 2 - n := by
    obtain ⟨k, l, rfl, hk, hl⟩ := eq_pair hu
    obtain ⟨n, hn, hkn, hkr⟩ := eq_of_toPlain hk
    obtain ⟨n', hn', hln, hls⟩ := eq_of_toPlain hl
    obtain rfl : n = n' := Fin.ext (by have := n.isLt; have := n'.isLt; omega)
    refine ⟨n, ?_, hn⟩
    have hk' : k = (if r = 1 then Rung.single else Rung.double) (-1, n) := by
      cases k with
      | single a => simp [Rung.label] at hkr; simp [← hkr]; simpa [Rung.step] using hkn
      | double a => simp [Rung.label] at hkr; simp [← hkr]; simpa [Rung.step] using hkn
    have hl' : l = (if s = 1 then Rung.single else Rung.double) (Step.reverse (-1, n)) := by
      cases l with
      | single a =>
        simp [Rung.label] at hls; simp [← hls, Step.reverse]; simpa [Rung.step] using hln
      | double a =>
        simp [Rung.label] at hls; simp [← hls, Step.reverse]; simpa [Rung.step] using hln
    rw [hk', hl']

/-- A ladder that is valid read from right to left avoids the zero object and has the labels
read there. -/
theorem wordAct_eq_of_valid {ℓ ℓ' : Labels m} {w : List (Rung m)}
    (hv : PlainRung.Valid (w.map Rung.toPlain) (labelsRev ℓ))
    (he : PlainRung.labelsAfter (w.map Rung.toPlain) (labelsRev ℓ) = labelsRev ℓ') :
    wordAct Rung.act w (some ℓ) = some ℓ' := by
  obtain ⟨μ, hμ⟩ := exists_of_valid hv
  have h2 := (valid_toPlain hμ).2
  rw [he] at h2
  rw [hμ, labelsRev_injective h2]
where
  /-- A valid ladder avoids the zero object. -/
  exists_of_valid {ℓ : Labels m} : ∀ {w : List (Rung m)},
      PlainRung.Valid (w.map Rung.toPlain) (labelsRev ℓ) →
        ∃ μ, wordAct Rung.act w (some ℓ) = some μ
    | [], _ => ⟨ℓ, rfl⟩
    | l :: w, hv => by
      obtain ⟨-, hv', hrange⟩ := hv
      obtain ⟨μ, hμ⟩ := exists_of_valid hv'
      rw [wordAct_cons, hμ]
      by_cases hc : l.label ≤ (μ l.step.source : ℕ) ∧ (μ l.step.target : ℕ) + l.label ≤ 2
      · exact ⟨_, by rw [Rung.act, dif_pos hc]⟩
      · refine absurd ?_ hc
        have hlab := (valid_toPlain hμ).2
        have a := hrange (m - 1 - l.step.source)
        have b := hrange (m - 1 - l.step.target)
        simp only [PlainRung.labelsAfter, hlab, labelsRev_rev] at a b
        rw [delta_source] at a
        rw [delta_target] at b
        omega
  /-- The change at the source of a rung. -/
  delta_source (l : Rung m) :
      PlainRung.delta l.toPlain (m - 1 - l.step.source) = -(l.label : ℤ) := by
    obtain ⟨⟨e, n⟩, hl⟩ : ∃ s, l.step = s := ⟨_, rfl⟩
    have := n.isLt
    rcases Int.units_eq_one_or e with rfl | rfl
    all_goals
      simp [PlainRung.delta, Rung.toPlain, hl, Step.source, Step.left, Step.right,
        show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]
      split_ifs <;> omega
  /-- The change at the target of a rung. -/
  delta_target (l : Rung m) :
      PlainRung.delta l.toPlain (m - 1 - l.step.target) = (l.label : ℤ) := by
    obtain ⟨⟨e, n⟩, hl⟩ : ∃ s, l.step = s := ⟨_, rfl⟩
    have := n.isLt
    rcases Int.units_eq_one_or e with rfl | rfl
    all_goals
      simp [PlainRung.delta, Rung.toPlain, hl, Step.target, Step.left, Step.right,
        show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]
      split_ifs <;> omega

variable {ℓ : Labels m}

/-- **Induction over closed ladder webs.** Over an increasing sequence of zeros and twos, a
property of closed ladders that holds for the empty ladder and passes back along the moves holds
for every closed ladder. -/
theorem closed_ladder_induction (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ)
    {P : List (Rung m) → Prop} (hnil : P [])
    (hmove : ∀ p mid mid' q (μ : Labels m) c, wordAct Rung.act q (some ℓ) = some μ →
      LadderMove μ mid mid' c → wordAct Rung.act (p ++ mid ++ q) (some ℓ) = some ℓ →
      wordAct Rung.act (p ++ mid' ++ q) (some ℓ) = some ℓ →
      P (p ++ mid' ++ q) → P (p ++ mid ++ q))
    {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ) : P w := by
  have hrev02 : ∀ k, labelsRev ℓ k = 0 ∨ labelsRev ℓ k = 2 := fun k => by
    unfold labelsRev
    split_ifs with hk
    · rcases h02 ⟨m - 1 - k, by omega⟩ with e | e <;> simp [e]
    · exact Or.inl rfl
  have hanti : ∀ k, labelsRev ℓ (k + 1) ≤ labelsRev ℓ k := fun k => by
    unfold labelsRev
    split_ifs with h1 h2
    · have h : (⟨m - 1 - (k + 1), by omega⟩ : Fin m) ≤ (⟨m - 1 - k, by omega⟩ : Fin m) :=
        Fin.mk_le_mk.2 (by omega)
      exact Int.ofNat_le.2 (hmono h)
    · omega
    · omega
    · rfl
  refine PlainRung.closed_induction hrev02 hanti (P := fun v => ∀ u : List (Rung m),
    u.map Rung.toPlain = v → wordAct Rung.act u (some ℓ) = some ℓ → P u)
    (fun u hu _ => List.map_eq_nil_iff.1 hu ▸ hnil) ?_ _ (valid_toPlain hw).1 (valid_toPlain hw).2
    w rfl hw
  intro p b₁ b₂ q c hm hv hlab ih u hu hclosed
  obtain ⟨u₁₂, u₃, rfl, hu₁₂, hq⟩ := List.map_eq_append_iff.1 hu
  obtain ⟨u₁, u₂, rfl, hp, hb⟩ := List.map_eq_append_iff.1 hu₁₂
  have hv₂ : PlainRung.Valid q (labelsRev ℓ) ∧ PlainRung.Valid b₁
      (PlainRung.labelsAfter q (labelsRev ℓ)) := by
    rw [List.append_assoc, PlainRung.valid_append, PlainRung.valid_append] at hv
    exact hv.1
  obtain ⟨hv', hlab'⟩ := hv.replace (hm.valid hv₂.2) hm.labelsAfter_eq
  rw [hlab] at hlab'
  obtain ⟨μ, hμ⟩ : ∃ μ, wordAct Rung.act u₃ (some ℓ) = some μ :=
    wordAct_eq_of_valid.exists_of_valid (by rw [hq]; exact hv₂.1)
  rw [← hq, (valid_toPlain hμ).2] at hm
  obtain ⟨u₂', hb', hlm⟩ := exists_ladderMove hb hm
  have hmap : (u₁ ++ u₂' ++ u₃).map Rung.toPlain = p ++ b₂ ++ q := by simp [hp, hb', hq]
  have hclosed' : wordAct Rung.act (u₁ ++ u₂' ++ u₃) (some ℓ) = some ℓ :=
    wordAct_eq_of_valid (by rw [hmap]; exact hv') (by rw [hmap]; exact hlab')
  exact hmove u₁ u₂ u₂' u₃ μ c hμ hlm hclosed hclosed' (ih _ hmap hclosed')

end FoamCat.Sl2
