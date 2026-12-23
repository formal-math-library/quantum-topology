/-
The first and the last window of the movie of an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusTowers
import Canon.Lemmas.FoamCategories.Kirby.Moves.MarkedRows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows

/-!
# The windows at the marked point

An annulus along a component begins as a small circle at the marked point and ends as a gap
between two turnbacks there.  When the circle is stretched along the first segment, and when the
turnbacks meet along the last one, the words of the window change by moves only.

## Main definitions

* `FoamCat.markedWord`: the word of the marked junction.

## Main results

* `FoamCat.wordMove_window`: the words of a window.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r a : ℕ}

/-- A cabled layer has room among its strands. -/
theorem fits_cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    Fits ((bottomSlots l).map fun s => (e s).length).sum
      ((cableLayer e l).map PlanarPiece.ofLayer) := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · rw [map_ofLayer_cableLayer_cap]
    convert ((fits_nestedCaps (e p.length).length).1.move (leftCount e p.length)).pad
      ((List.range' (p.length + 1) q.length).map fun s => (e s).length).sum using 1
    simp [bottomSlots, leftCount]
    ring
  · rw [map_ofLayer_cableLayer_cup]
    convert ((fits_nestedCups (e p.length).length).1.move (leftCount e p.length)).pad
      ((List.range' (p.length + 1) q.length).map fun s => (e s).length).sum using 1
    simp [bottomSlots, leftCount]
  · rw [map_ofLayer_cableLayer_cross]
    convert ((fits_grid o (e p.length).length (e (p.length + 1)).length).1.move
      (leftCount e p.length)).pad
      ((List.range' (p.length + 2) q.length).map fun s => (e s).length).sum using 1
    simp [bottomSlots, leftCount]
    ring

section Block

variable {l : TangleLayer r} {A C B : List ℕ} {μ μ' : ℕ → ℕ} {e e' : ℕ → List (TangleStrand r)}
  {J J' : List PlanarPiece}

/-- A move of a block below another row, with junctions that pass through that row. -/
theorem wordMove_through_below
    (hB : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A B)
    (h : WordMove B.sum (blockWord a e l μ B C) (blockWord a e' l μ' B C))
    (hJ : WordMove A.sum J (rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A B ++
      rowWord a (l.dom TangleStrand.reverse PEmpty.elim) B ((bottomSlots l).map μ)))
    (hJ' : WordMove A.sum J' (rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A B ++
      rowWord a (l.dom TangleStrand.reverse PEmpty.elim) B ((bottomSlots l).map μ'))) :
    WordMove A.sum
      (J ++ (cableLayer e l).map PlanarPiece.ofLayer ++
        rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C)
      (J' ++ (cableLayer e' l).map PlanarPiece.ofLayer ++
        rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ') C) := by
  obtain ⟨f, f'⟩ := fits_rowWord hB
  have h₁ := WordMove.append_left f (f'.symm ▸ h)
  simp only [blockWord, ← List.append_assoc] at h₁
  exact ((hJ.append _).append _).trans (h₁.trans ((hJ'.append _).append _).symm)

/-- A move of a block above another row, with junctions that pass through that row. -/
theorem wordMove_through_above
    (he : ∀ t ∈ bottomSlots l, (e t).length = μ t) (he' : ∀ t ∈ bottomSlots l, (e' t).length = μ' t)
    (ht : ∀ t ∈ topSlots l, (e t).length = μ t) (ht' : ∀ t ∈ topSlots l, (e' t).length = μ' t)
    (hA : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ))
    (hA' : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ'))
    (h : WordMove A.sum (blockWord a e l μ A B) (blockWord a e' l μ' A B))
    (hJ : WordMove ((topSlots l).map μ).sum J
      (rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B ++
        rowWord a (l.cod TangleStrand.reverse PEmpty.elim) B C))
    (hJ' : WordMove ((topSlots l).map μ').sum J'
      (rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ') B ++
        rowWord a (l.cod TangleStrand.reverse PEmpty.elim) B C)) :
    WordMove A.sum
      (rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) ++
        (cableLayer e l).map PlanarPiece.ofLayer ++ J)
      (rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ') ++
        (cableLayer e' l).map PlanarPiece.ofLayer ++ J') := by
  have key : ∀ {ν : ℕ → ℕ} {f : ℕ → List (TangleStrand r)} {K : List PlanarPiece},
      (∀ t ∈ bottomSlots l, (f t).length = ν t) → (∀ t ∈ topSlots l, (f t).length = ν t) →
      IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map ν) →
      WordMove ((topSlots l).map ν).sum K
        (rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map ν) B ++
          rowWord a (l.cod TangleStrand.reverse PEmpty.elim) B C) →
      WordMove A.sum
        (rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map ν) ++
          (cableLayer f l).map PlanarPiece.ofLayer ++ K)
        (blockWord a f l ν A B ++ rowWord a (l.cod TangleStrand.reverse PEmpty.elim) B C) := by
    intro ν f K hf hf' hν hK
    have h₁ := fits_cableLayer f l
    have h₂ := wordAfter_cableLayer f l
    rw [List.map_congr_left hf] at h₁ h₂
    rw [List.map_congr_left hf'] at h₂
    obtain ⟨g, g'⟩ := fits_rowWord hν
    rw [blockWord, List.append_assoc _ _ (rowWord a _ B C)]
    refine WordMove.append_left (fits_append.2 ⟨g, g'.symm ▸ h₁⟩) ?_
    rw [wordAfter_append, g', h₂]
    exact hK
  exact (key he ht hA hJ).trans ((h.append _).trans (key he' ht' hA' hJ').symm)

end Block

/-- A row changed at one point. -/
theorem forall₂_set {α β : Type*} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ {P : ℕ} {x : α} {y : β}, l₁[P]? = some x → R x y →
      List.Forall₂ R l₁ (l₂.set P y)
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons _ hs, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    exact .cons (hx ▸ hy) hs
  | _, _, .cons h hs, _ + 1, _, _, hx, hy => .cons h (forall₂_set hs (by simpa using hx) hy)

section Marking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r)

/-- **The marked point is an end** of the first and of the last segment. -/
theorem point_slot {p : ℕ} (hp : p < (M.path i).length) (hend : p = 0 ∨ p + 1 = (M.path i).length)
    {l : TangleLayer r} (hl : T.layers[((M.path i)[p]).1]? = some l) :
    ((M.point i).1 = ((M.path i)[p]).1 ∧
        (bottomSlots l)[(M.point i).2]? = some ((M.path i)[p]).2) ∨
      ((M.point i).1 = ((M.path i)[p]).1 + 1 ∧
        (topSlots l)[(M.point i).2]? = some ((M.path i)[p]).2) := by
  have hpos : 0 < (M.path i).length := by omega
  obtain ⟨τ, hτ, -⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hpos)
  have hpoint : M.point i = τ.tail := by
    rw [TangleMarking.point, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
      Option.bind_some, hτ, Option.elim_some]
  obtain ⟨σ, hσ, -⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hp)
  obtain ⟨l', hl', hseg⟩ := segmentAt_eq_some.1 hσ
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  refine ((isEnd_layerSegments hseg).1 (M.point i)).1 ?_
  rcases hend with rfl | hlast
  · obtain rfl : σ = τ := Option.some_injective _ (hσ.symm.trans hτ)
    exact Or.inl hpoint.symm
  · obtain ⟨σ', τ', hσ', hτ', e⟩ := M.follows_path i hp hpos (Or.inr ⟨hlast, rfl⟩)
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
    exact Or.inr (e.trans hpoint.symm)

/-- The word of the marked junction: a small circle before the first step and a gap after the
last. -/
def markedWord (a p : ℕ) (w : List PlanarPiece) : List PlanarPiece :=
  if p = 0 then [.cup (markedPlace M m i a (m i)), .cap (markedPlace M m i a (m i))]
  else if (M.path i).length ≤ p then
    [.cap (markedPlace M (addTwo m i) i a (m i)), .cup (markedPlace M (addTwo m i) i a (m i))]
  else w

/-- The junction at the level `j` when the annulus has reached on to the first `p` segments. -/
abbrev reachedRow (a p j : ℕ) : List PlanarPiece :=
  rowWord a (levelWord u T.layers j)
    (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j)
    (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j)

/-- The junction at the level `j` in the movie that begins with a small circle. -/
def annulusRow (a p j : ℕ) : List PlanarPiece :=
  if j = (M.point i).1 then markedWord M m i a p (reachedRow M m i a p j)
  else reachedRow M m i a p j

/-- At the beginning and at the end the rows have the multiplicities of the components. -/
theorem rows_reached {q j : ℕ} (hq : q = 0 ∨ q = (M.path i).length) (hj : j ≤ T.layers.length) :
    belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j =
        (levelWord u T.layers j).map (fun y => cableBase (if q = 0 then m else addTwo m i) y.1) ∧
      aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j =
        (levelWord u T.layers j).map
          fun y => cableBase (if q = 0 then m else addTwo m i) y.1 := by
  have h2 := M.one_lt_length_path i
  rcases hq with rfl | rfl
  · rw [M.reachedMultiplicity_start, if_pos rfl]
    exact multiplicities_straight T rfl m hj
  · rw [M.reachedMultiplicity_end, if_neg (by omega)]
    exact multiplicities_straight T rfl _ hj

/-- At the beginning and at the end the two rows of the marked level agree. -/
theorem marked_rows_eq {q : ℕ} (hq : q = 0 ∨ q = (M.path i).length) :
    belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1 =
      aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1 :=
  have h := rows_reached M m i hq (M.exists_point_strand i).1
  h.1.trans h.2.symm

/-- **The marked junction passes through a row** that is changed at the marked point. -/
theorem markedWord_through {q : ℕ} {B : List ℕ}
    (h₁ : IsTurnRow a (levelWord u T.layers (M.point i).1) (belowMultiplicities u T.layers
      (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1) B)
    (h₂ : IsTurnRow a (levelWord u T.layers (M.point i).1) B (aboveMultiplicities u T.layers
      (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1))
    (hq : q ≤ (M.path i).length)
    (h₀ : q = 0 → B = (belowMultiplicities u T.layers (cableBase m)
      (M.reachedMultiplicity m i q) (M.point i).1).set (M.point i).2 (m i + 2))
    (hl : q = (M.path i).length → B = (belowMultiplicities u T.layers (cableBase m)
      (M.reachedMultiplicity m i q) (M.point i).1).set (M.point i).2 (m i))
    (hm : ∀ n : ℕ, 0 < q → q < (M.path i).length →
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q)
        (M.point i).1)[n]? = B[n]? ∨ B[n]? = (aboveMultiplicities u T.layers (cableBase m)
          (M.reachedMultiplicity m i q) (M.point i).1)[n]?) :
    WordMove (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q)
        (M.point i).1).sum
      (markedWord M m i a q (reachedRow M m i a q (M.point i).1))
      (rowWord a (levelWord u T.layers (M.point i).1) (belowMultiplicities u T.layers
          (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1) B ++
        rowWord a (levelWord u T.layers (M.point i).1) B (aboveMultiplicities u T.layers
          (cableBase m) (M.reachedMultiplicity m i q) (M.point i).1)) := by
  have hL := (M.exists_point_strand i).1
  have h2 := M.one_lt_length_path i
  by_cases hq₀ : q = 0
  · have hA := (rows_reached M m i (Or.inl hq₀) hL).1
    rw [if_pos hq₀] at hA
    have e := rowWord_circle M (a := a) hA
    rw [← h₀ hq₀] at e
    rw [← marked_rows_eq M m i (Or.inl hq₀), e, markedWord, if_pos hq₀]
    exact .refl _ _
  by_cases hql : q = (M.path i).length
  · have hA := (rows_reached M m i (Or.inr hql) hL).1
    rw [if_neg hq₀] at hA
    have e := rowWord_gap M (a := a) hA
    rw [← hl hql] at e
    rw [← marked_rows_eq M m i (Or.inr hql), e, markedWord, if_neg hq₀, if_pos hql.ge]
    exact .refl _ _
  rw [markedWord, if_neg hq₀, if_neg (by omega)]
  exact (rowWord_through h₁ h₂ fun n => hm n (by omega) (by omega)).symm

/-- The multiplicities of a layer when the annulus reaches on to one of its segments. -/
theorem reached_succ {p : ℕ} (hp : p < (M.path i).length) :
    (fun t => M.reachedMultiplicity m i (p + 1) (((M.path i)[p]).1, t)) =
      Function.update (fun t => M.reachedMultiplicity m i p (((M.path i)[p]).1, t))
        ((M.path i)[p]).2 (m i + 2) := by
  funext t
  by_cases ht : t = ((M.path i)[p]).2
  · subst ht
    rw [Function.update_self]
    simpa using M.reached_path m i hp (p + 1)
  · have hne : (((M.path i)[p]).1, t) ≠ (M.path i)[p] := fun e => ht (congrArg Prod.snd e)
    rw [Function.update_of_ne ht]
    simp only [TangleMarking.reachedMultiplicity, List.take_succ_eq_append_getElem hp,
      List.mem_append, List.mem_singleton, hne, or_false]

/-- **The words of a window** change by moves only. -/
theorem wordMove_window (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length)
    {l : TangleLayer r} {j : ℕ} (hj : j = ((M.path i)[p]).1) (hl : T.layers[j]? = some l) :
    WordMove
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j).sum
      (annulusRow M m i a p j ++ (layerStage (M.reachedMultiplicity m i p) l j).word ++
        annulusRow M m i a p (j + 1))
      (annulusRow M m i a (p + 1) j ++ (layerStage (M.reachedMultiplicity m i (p + 1)) l j).word ++
        annulusRow M m i a (p + 1) (j + 1)) := by
  have h2 := M.one_lt_length_path i
  obtain ⟨hA, hC, -, hmv⟩ := M.isStepWord_level m i ℤ ha hp hj hl
  by_cases hmid : 0 < p ∧ p + 1 < (M.path i).length
  · have hrow : ∀ q, 0 < q → q < (M.path i).length → ∀ j', annulusRow M m i a q j' =
        reachedRow M m i a q j' := fun q h₀ h₁ j' => by
      simp only [annulusRow, markedWord, if_neg (show q ≠ 0 by omega), if_neg (Nat.not_le.2 h₁),
        ite_self]
    rw [hrow p hmid.1 hp, hrow p hmid.1 hp, hrow _ p.succ_pos hmid.2, hrow _ p.succ_pos hmid.2]
    have e := fun q => word_levelBlock (q := fun _ => 0) T.isPath (base := cableBase m)
      (μ := M.reachedMultiplicity m i q) (a := a) hl
    have h := hmv hmid.1 hmid.2
    have e₁ := e (p + 1)
    rw [hA, hC] at e₁
    rw [← e p, ← e₁] at h
    exact h
  have hend : p = 0 ∨ p + 1 = (M.path i).length := by omega
  obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hp)
  obtain ⟨l', hl', hseg⟩ := segmentAt_eq_some.1 hσ
  have hslot := point_slot M i hp hend (hj ▸ hl)
  have hupd := reached_succ M m i hp
  have hpk := fun t X => M.exists_outer_ge m i hp (hj ▸ hl) t X
  have hb := M.reached_path m i hp p
  obtain ⟨q', q'', hq', hq'', h', h''⟩ := M.exists_neighbours i hp
  have hO := M.isOuter_path i (base := cableBase m) (μ := M.reachedMultiplicity m i p) hp hq' hq''
    h' h'' (hj ▸ hl)
  rw [M.reached_path m i hq', M.reached_path m i hq''] at hO
  rw [← Prod.mk.eta (p := (M.path i)[p]), ← hj] at hb
  rw [← hj] at hl' hseg hslot hupd hpk hO
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  set t := ((M.path i)[p]).2
  set v := if p = 0 then m i + 2 else m i with hv
  rw [if_neg (lt_irrefl p), Nat.add_zero] at hb
  have hjl := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨-, d, hx⟩ := M.exists_point_strand i
  have hgv : IsGrown (cableBase m) i (some i, d).1 v := by
    rw [hv]
    split_ifs
    exacts [Or.inr ⟨rfl, rfl⟩, Or.inl rfl]
  have gD := fun q {j'} (h : j' ≤ T.layers.length) =>
    forall₂_below (u := u) (M.isGrown_reached m i q) h
  have gU := fun q j' => forall₂_above (j := j') T.isPath (M.isGrown_reached m i q)
  have eW : levelWord u T.layers j = l.dom TangleStrand.reverse PEmpty.elim :=
    (levelWord_eq T.isPath).1 j l hl
  have eW' : levelWord u T.layers (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have eU := fun q => show aboveMultiplicities u T.layers (cableBase m)
      (M.reachedMultiplicity m i q) j =
        (bottomSlots l).map fun t => M.reachedMultiplicity m i q (j, t)
    by simp [aboveMultiplicities, hl]
  have eD := fun q => show belowMultiplicities u T.layers (cableBase m)
      (M.reachedMultiplicity m i q) (j + 1) =
        (topSlots l).map fun t => M.reachedMultiplicity m i q (j, t)
    by simp [belowMultiplicities, hl]
  have houter : v = m i ∧ (∀ X, IsOuter l (belowMultiplicities u T.layers (cableBase m)
        (M.reachedMultiplicity m i p) j) (aboveMultiplicities u T.layers (cableBase m)
          (M.reachedMultiplicity m i p) (j + 1)) t X → X = m i + 2) ∨
      v = m i + 2 ∧ ∀ X, IsOuter l (belowMultiplicities u T.layers (cableBase m)
        (M.reachedMultiplicity m i p) j) (aboveMultiplicities u T.layers (cableBase m)
          (M.reachedMultiplicity m i p) (j + 1)) t X → X = m i := by
    rcases hend with h | h
    · refine Or.inr ⟨by simp [hv, h], fun X hX => ?_⟩
      rcases (hO X).1 hX with rfl | rfl
      · rw [if_neg (by omega), Nat.add_zero]
      · rw [if_neg (by omega), Nat.add_zero]
    · refine Or.inl ⟨by simp [hv, show p ≠ 0 by omega], fun X hX => ?_⟩
      rcases (hO X).1 hX with rfl | rfl
      · rw [if_pos (by omega)]
      · rw [if_pos (by omega)]
  have he : ∀ t < (layerSegments l j).length, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (M.reachedMultiplicity m i p (j, t)) σ.strand).length =
        M.reachedMultiplicity m i p (j, t) := fun t ht => length_layerParallels ht
  have he' : ∀ t < (layerSegments l j).length, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (M.reachedMultiplicity m i (p + 1) (j, t)) σ.strand).length =
        M.reachedMultiplicity m i (p + 1) (j, t) := fun t ht => length_layerParallels ht
  have hrow : ∀ {w : List (TangleStrand r)} {A B : List ℕ},
      List.Forall₂ (fun x A => IsGrown (cableBase m) i x.1 A) w A →
      List.Forall₂ (fun x A => IsGrown (cableBase m) i x.1 A) w B → IsTurnRow a w A B :=
    fun h h' => isRow_of_isGrown ha h h'
  have he'' := fun t ht => (he' t ht).trans (congrFun hupd t)
  rcases hslot with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- the marked point is below the layer
    obtain rfl : j = (M.point i).1 := h₁.symm
    have gB := forall₂_set (gD p hjl.le) hx hgv
    have hBD := hrow (gD p hjl.le) gB
    have hBU := fun q => hrow gB (gU q _)
    have hC₁ := fun q => hrow (gD q (Nat.succ_le_of_lt hjl)) (gU p _)
    have hJ := markedWord_through M m i hBD (hBU p) hp.le (fun h => by rw [hv, if_pos h])
      (fun h => absurd h hp.ne) (fun n h₀ _ => ?_)
    · have hJ' := markedWord_through M m i (q := p + 1) (by rw [hA]; exact hBD) (hBU (p + 1)) hp
        (fun h => absurd h p.succ_ne_zero) (fun h => by rw [hA, hv, if_neg (by omega)])
        (fun n _ h => ?_)
      · have hb₁ := hBU p
        have hb₂ := hBU (p + 1)
        have hc₁ := hC₁ p
        have hc₂ := hC₁ (p + 1)
        rw [eW, eU] at hb₁ hb₂ hJ
        rw [hA, eW, eU] at hJ'
        rw [eW', eD] at hc₁ hc₂
        rw [hupd] at hb₂ hc₂ hJ'
        rw [eW] at hBD
        have key := wordMove_through_below hBD (wordMove_block_below
          (μ := fun t => M.reachedMultiplicity m i p ((M.point i).1, t)) ha hb hseg he he'' hb₁ hc₁
          hb₂ hc₂ h₂ houter hpk) hJ hJ'
        simp only [annulusRow, if_pos, if_neg (Nat.succ_ne_self _)]
        rw [← hupd, ← eD, ← eD, ← eW'] at key
        rw [show reachedRow M m i a (p + 1) ((M.point i).1 + 1) = _ from
          congrArg (rowWord a _ _) hC]
        exact key
      · rw [hA, eU]
        by_cases hn : n = (M.point i).2
        · subst hn
          right
          have hP : (M.point i).2 < (belowMultiplicities u T.layers (cableBase m)
            (M.reachedMultiplicity m i p) (M.point i).1).length := by
            rw [← (gD p hjl.le).length_eq]
            exact (List.getElem?_eq_some_iff.1 hx).1
          rw [List.getElem?_set_self hP, List.getElem?_map, h₂, Option.map_some,
            congrFun hupd t, Function.update_self, hv, if_pos (by omega)]
        · exact Or.inl (List.getElem?_set_ne (Ne.symm hn)).symm
    · rw [eU]
      by_cases hn : n = (M.point i).2
      · subst hn
        right
        have hP : (M.point i).2 < (belowMultiplicities u T.layers (cableBase m)
          (M.reachedMultiplicity m i p) (M.point i).1).length := by
          rw [← (gD p hjl.le).length_eq]
          exact (List.getElem?_eq_some_iff.1 hx).1
        rw [List.getElem?_set_self hP, List.getElem?_map, h₂, Option.map_some, hb, hv,
          if_neg (by omega)]
      · exact Or.inl (List.getElem?_set_ne (Ne.symm hn)).symm
  · -- the marked point is above the layer
    have gB := forall₂_set (gU p _) hx hgv
    have hBU := hrow gB (gU p _)
    have hDB := fun q => hrow (gD q (h₁ ▸ Nat.succ_le_of_lt hjl)) gB
    have hC' : aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i (p + 1))
      (M.point i).1 = aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p)
        (M.point i).1 := by rw [h₁, hC]
    have hP : (M.point i).2 < (aboveMultiplicities u T.layers (cableBase m)
        (M.reachedMultiplicity m i p) (M.point i).1).length := by
      rw [← (gU p _).length_eq]
      exact (List.getElem?_eq_some_iff.1 hx).1
    have hJ := markedWord_through M m i (hDB p) hBU hp.le
      (fun h => by rw [marked_rows_eq M m i (Or.inl h), hv, if_pos h])
      (fun h => absurd h hp.ne) (fun n h₀ _ => ?_)
    · have hJ' := markedWord_through M m i (q := p + 1) (hDB (p + 1)) (by rw [hC']; exact hBU) hp
        (fun h => absurd h p.succ_ne_zero)
        (fun h => by rw [marked_rows_eq M m i (Or.inr h), hC', hv, if_neg (by omega)])
        (fun n _ h => ?_)
      · have ha₁ := hrow (gD p hjl.le) (gU p j)
        have ha₂ := hrow (gD p hjl.le) (gU (p + 1) j)
        have hb₁ := hDB p
        have hb₂ := hDB (p + 1)
        rw [hC'] at hJ'
        rw [h₁, eW', eD] at hb₁ hb₂ hJ hJ'
        rw [eW, eU] at ha₁ ha₂
        rw [hupd] at ha₂ hb₂ hJ'
        have hlt : ∀ {slots : List ℕ} {w : List (TangleStrand r)},
            slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
              w.map (fun x => some x.1) → ∀ t ∈ slots, t < (layerSegments l j).length :=
          fun h t ht => by
            obtain ⟨σ, hσ⟩ := exists_segment_of_slot h ht
            exact (List.getElem?_eq_some_iff.1 hσ).1
        have key := wordMove_through_above
          (fun t ht => he t (hlt (map_bottomSlots l j) t ht))
          (fun t ht => he'' t (hlt (map_bottomSlots l j) t ht))
          (fun t ht => he t (hlt (map_topSlots l j) t ht))
          (fun t ht => he'' t (hlt (map_topSlots l j) t ht)) ha₁ ha₂
          (wordMove_block_above (μ := fun t => M.reachedMultiplicity m i p (j, t)) ha hb hseg he
            he'' ha₁ hb₁ ha₂ hb₂ h₂ houter hpk) hJ hJ'
        rw [← hupd, ← eU, ← eU, ← eW] at key
        simp only [annulusRow, h₁, if_pos, if_neg (Nat.succ_ne_self j).symm]
        rw [show reachedRow M m i a (p + 1) j = _ from
          congrArg (fun A => rowWord a _ A _) hA]
        exact key
      · by_cases hn : n = (M.point i).2
        · subst hn
          left
          rw [List.getElem?_set_self hP, h₁, eD, List.getElem?_map, h₂, Option.map_some,
            congrFun hupd t, Function.update_self, hv, if_pos (by omega)]
        · rw [hC']
          exact Or.inr (List.getElem?_set_ne (Ne.symm hn))
    · by_cases hn : n = (M.point i).2
      · subst hn
        left
        rw [List.getElem?_set_self hP, h₁, eD, List.getElem?_map, h₂, Option.map_some, hb, hv,
          if_neg (by omega)]
      · exact Or.inr (List.getElem?_set_ne (Ne.symm hn))

end Marking

end FoamCat

end
