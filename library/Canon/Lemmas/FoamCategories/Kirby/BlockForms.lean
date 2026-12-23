/-
Planar words that are caps followed by cups.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockSlide
import Canon.Lemmas.FoamCategories.Kirby.PlanarSmoothing

/-!
# Words of caps followed by cups

A word of caps followed by cups closes no circle.  Two junctions combined point by point move to
such a word unless at some point the multiplicity between them is the largest of the three; so
do nested cups or caps with turnbacks on their legs, unless both legs have fewer parallels than
the cable.

## Main definitions

* `FoamCat.MovesToCaps`, `FoamCat.MovesToCups`, `FoamCat.IsCapsCups`: the three kinds of words.
* `FoamCat.HasNoPeak`: no multiplicity is above both its neighbours.
* `FoamCat.cupPiece`, `FoamCat.capPiece`: cabled cups and caps with turnbacks on their legs.

## Main results

* `FoamCat.IsCapsCups.exists_hasSmoothing`: such words have no circle.
* `FoamCat.isCapsCups_pairRow`: two combined junctions.
* `FoamCat.movesToCups_cupPiece`, `FoamCat.movesToCaps_capPiece`: the pieces.
-/

open BarNatan Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The word moves to a word of caps. -/
def MovesToCaps (n : ℕ) (w : List PlanarPiece) : Prop :=
  wordCrossings w = 0 ∧ ∃ u, (∀ p ∈ u, ∃ i, p = .cap i) ∧ Fits n u ∧ WordMove n w u

/-- The word moves to a word of cups. -/
def MovesToCups (n : ℕ) (w : List PlanarPiece) : Prop :=
  wordCrossings w = 0 ∧ ∃ v, (∀ p ∈ v, ∃ i, p = .cup i) ∧ Fits n v ∧ WordMove n w v

/-- The word moves to caps followed by cups. -/
def IsCapsCups (n : ℕ) (w : List PlanarPiece) : Prop :=
  wordCrossings w = 0 ∧ ∃ u v, (∀ p ∈ u, ∃ i, p = .cap i) ∧ (∀ p ∈ v, ∃ i, p = .cup i) ∧
    Fits n (u ++ v) ∧ WordMove n w (u ++ v)

variable {n m m' c : ℕ} {u v w w' : List PlanarPiece}

theorem forall_cap_map_move (h : ∀ p ∈ w, ∃ i, p = PlanarPiece.cap i) (c : ℕ) :
    ∀ p ∈ w.map (PlanarPiece.move c), ∃ i, p = PlanarPiece.cap i := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, rfl⟩ := h q hq
  exact ⟨c + i, rfl⟩

theorem forall_cup_map_move (h : ∀ p ∈ w, ∃ i, p = PlanarPiece.cup i) (c : ℕ) :
    ∀ p ∈ w.map (PlanarPiece.move c), ∃ i, p = PlanarPiece.cup i := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, rfl⟩ := h q hq
  exact ⟨c + i, rfl⟩

theorem MovesToCaps.of_move (h : MovesToCaps n w) (hm : WordMove n w' w)
    (hc : wordCrossings w' = 0) : MovesToCaps n w' :=
  let ⟨_, u, hu, hf, he⟩ := h
  ⟨hc, u, hu, hf, hm.trans he⟩

theorem MovesToCups.of_move (h : MovesToCups n w) (hm : WordMove n w' w)
    (hc : wordCrossings w' = 0) : MovesToCups n w' :=
  let ⟨_, u, hu, hf, he⟩ := h
  ⟨hc, u, hu, hf, hm.trans he⟩

theorem IsCapsCups.of_move (h : IsCapsCups n w) (hm : WordMove n w' w)
    (hc : wordCrossings w' = 0) : IsCapsCups n w' :=
  let ⟨_, u, v, hu, hv, hf, he⟩ := h
  ⟨hc, u, v, hu, hv, hf, hm.trans he⟩

theorem MovesToCaps.isCapsCups (h : MovesToCaps n w) : IsCapsCups n w := by
  obtain ⟨hc, u, hu, hf, he⟩ := h
  exact ⟨hc, u, [], hu, by simp, by simpa using hf, by simpa using he⟩

theorem MovesToCups.isCapsCups (h : MovesToCups n w) : IsCapsCups n w := by
  obtain ⟨hc, v, hv, hf, he⟩ := h
  exact ⟨hc, [], v, by simp, hv, by simpa using hf, by simpa using he⟩

/-- Straight strands. -/
theorem isCapsCups_nil (n : ℕ) : IsCapsCups n [] :=
  ⟨rfl, [], [], by simp, by simp, trivial, .refl _ _⟩

theorem wordCrossings_of_caps : ∀ {w : List PlanarPiece}, (∀ p ∈ w, ∃ i, p = PlanarPiece.cap i) →
    wordCrossings w = 0
  | [], _ => rfl
  | p :: w, h => by
    obtain ⟨i, rfl⟩ := h p List.mem_cons_self
    rw [wordCrossings_cons, wordCrossings_of_caps fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

theorem wordCrossings_of_cups : ∀ {w : List PlanarPiece}, (∀ p ∈ w, ∃ i, p = PlanarPiece.cup i) →
    wordCrossings w = 0
  | [], _ => rfl
  | p :: w, h => by
    obtain ⟨i, rfl⟩ := h p List.mem_cons_self
    rw [wordCrossings_cons, wordCrossings_of_cups fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

theorem movesToCaps_of_forall (h : ∀ p ∈ w, ∃ i, p = PlanarPiece.cap i) (hf : Fits n w) :
    MovesToCaps n w :=
  ⟨wordCrossings_of_caps h, w, h, hf, .refl _ _⟩

theorem movesToCups_of_forall (h : ∀ p ∈ w, ∃ i, p = PlanarPiece.cup i) (hf : Fits n w) :
    MovesToCups n w :=
  ⟨wordCrossings_of_cups h, w, h, hf, .refl _ _⟩

theorem MovesToCaps.move (h : MovesToCaps n w) (c m : ℕ) :
    MovesToCaps (c + n + m) (w.map (PlanarPiece.move c)) := by
  obtain ⟨hc, u, hu, hf, he⟩ := h
  exact ⟨by rwa [wordCrossings_move], _, forall_cap_map_move hu c, (hf.move c).pad m,
    (he.move c).pad m⟩

theorem MovesToCups.move (h : MovesToCups n w) (c m : ℕ) :
    MovesToCups (c + n + m) (w.map (PlanarPiece.move c)) := by
  obtain ⟨hc, u, hu, hf, he⟩ := h
  exact ⟨by rwa [wordCrossings_move], _, forall_cup_map_move hu c, (hf.move c).pad m,
    (he.move c).pad m⟩

/-- **Words side by side.** -/
theorem IsCapsCups.beside (h : IsCapsCups m w) (h' : IsCapsCups m' v) (hc : wordAfter m w = c) :
    IsCapsCups (m + m') (w ++ v.map (PlanarPiece.move c)) := by
  obtain ⟨hw, wu, wv, hwu, hwv, hwf, hwe⟩ := h
  obtain ⟨hv, vu, vv, hvu, hvv, hvf, hve⟩ := h'
  obtain ⟨fu, fv⟩ := fits_append.1 hwf
  obtain ⟨gu, gv⟩ := fits_append.1 hvf
  have hc' : wordAfter (wordAfter m wu) wv = c := by
    rw [← wordAfter_append, hwe.wordAfter_eq, hc]
  have e₁ : WordMove (m + m') (w ++ v.map (PlanarPiece.move c))
      ((wu ++ wv) ++ (vu ++ vv).map (PlanarPiece.move c)) := by
    refine ((hwe.pad m').append _).trans (WordMove.append_left (hwf.pad m') ?_)
    rw [hwf.wordAfter_pad, hwe.wordAfter_eq, hc]
    exact hve.move c
  have e₂ : WordMove (m + m') (wu ++ (wv ++ vu.map (PlanarPiece.move c)) ++
        vv.map (PlanarPiece.move c))
      (wu ++ (vu.map (PlanarPiece.move (wordAfter m wu)) ++ wv) ++
        vv.map (PlanarPiece.move c)) := by
    refine WordMove.context _ (fu.pad m') ?_
    rw [fu.wordAfter_pad, ← hc']
    exact WordMove.interchange fv gu
  refine ⟨by rw [wordCrossings_append, wordCrossings_move, hw, hv],
    wu ++ vu.map (PlanarPiece.move (wordAfter m wu)), wv ++ vv.map (PlanarPiece.move c),
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    exacts [hwu p hp, forall_cap_map_move hvu _ p hp]
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    exacts [hwv p hp, forall_cup_map_move hvv _ p hp]
  · rw [List.append_assoc, fits_append, fits_append, fits_append, fu.wordAfter_pad,
      gu.wordAfter_move, fv.wordAfter_pad, hc']
    exact ⟨fu.pad _, gu.move _, fv.pad _, gv.move c⟩
  · simp only [List.map_append, List.append_assoc] at e₁ e₂ ⊢
    exact e₁.trans e₂

/-- Caps below. -/
theorem IsCapsCups.prepend (hu : MovesToCaps n u) (h : IsCapsCups (wordAfter n u) w) :
    IsCapsCups n (u ++ w) := by
  obtain ⟨hc, u', hu', hf, he⟩ := hu
  obtain ⟨hw, wu, wv, hwu, hwv, hwf, hwe⟩ := h
  refine ⟨by rw [wordCrossings_append, hc, hw], u' ++ wu, wv, fun p hp => ?_, hwv, ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [hu' p hp, hwu p hp]
  · rw [List.append_assoc, fits_append, he.wordAfter_eq]
    exact ⟨hf, hwf⟩
  · rw [List.append_assoc]
    refine (he.append w).trans (WordMove.append_left hf ?_)
    rw [he.wordAfter_eq]
    exact hwe

/-- Cups above. -/
theorem IsCapsCups.append (h : IsCapsCups n w) (hv : MovesToCups (wordAfter n w) v) :
    IsCapsCups n (w ++ v) := by
  obtain ⟨hw, wu, wv, hwu, hwv, hwf, hwe⟩ := h
  obtain ⟨hc, v', hv', hf, he⟩ := hv
  refine ⟨by rw [wordCrossings_append, hc, hw], wu, wv ++ v', hwu, fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [hwv p hp, hv' p hp]
  · rw [← List.append_assoc, fits_append, hwe.wordAfter_eq]
    exact ⟨hwf, hf⟩
  · rw [← List.append_assoc]
    refine (hwe.append v).trans (WordMove.append_left hwf ?_)
    rw [hwe.wordAfter_eq]
    exact he

theorem exists_hasSmoothing_of_cups {k : Type} [CommRing k]
    (hv : ∀ p ∈ v, ∃ i, p = PlanarPiece.cup i) (hf : Fits n v) :
    ∃ (b : ℕ) (D : TemperleyLiebB.Diagram n b), HasSmoothing k n v D 0 := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨n, _, HasSmoothing.nil n⟩
  | append_singleton v p ih =>
    obtain ⟨i, rfl⟩ := hv p (by simp)
    obtain ⟨hf₁, hf₂, -⟩ := fits_append.1 hf
    obtain ⟨b, D, hD⟩ := ih (fun q hq => hv q (by simp [hq])) hf₁
    rw [hD.wordAfter_eq] at hf₂
    exact ⟨_, _, hD.snoc_cup (show i ≤ b by simpa [place, ins] using hf₂)⟩

/-- **Caps followed by cups close no circle.** -/
theorem IsCapsCups.exists_hasSmoothing (k : Type) [CommRing k] (h : IsCapsCups n w) :
    ∃ (b : ℕ) (D : TemperleyLiebB.Diagram n b), HasSmoothing k n w D 0 := by
  obtain ⟨hw, u, v, hu, hv, hf, he⟩ := h
  suffices ∀ (u : List PlanarPiece) (n : ℕ), (∀ p ∈ u, ∃ i, p = PlanarPiece.cap i) →
      Fits n (u ++ v) → ∃ (b : ℕ) (D : TemperleyLiebB.Diagram n b),
        HasSmoothing k n (u ++ v) D 0 by
    obtain ⟨b, D, hD⟩ := this u n hu hf
    exact ⟨b, D, hD.of_wordMove he hw⟩
  intro u
  induction u with
  | nil => exact fun n _ hf => exists_hasSmoothing_of_cups hv hf
  | cons p u ih =>
    intro n hu hf
    obtain ⟨i, rfl⟩ := hu p List.mem_cons_self
    obtain ⟨hp, hf⟩ := hf
    simp only [place, ins] at hp
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    obtain ⟨b, D, hD⟩ := ih n (fun q hq => hu q (List.mem_cons_of_mem _ hq)) hf
    exact ⟨b, _, hD.cons_cap (i := i) (by omega)⟩

/-! ### Two junctions, combined -/

/-- No multiplicity in the middle row is above both of its neighbours. -/
def HasNoPeak : List ℕ → List ℕ → List ℕ → Prop
  | A :: As, B :: Bs, C :: Cs => ¬(A < B ∧ C < B) ∧ HasNoPeak As Bs Cs
  | _, _, _ => True

variable {a : ℕ} {x y : TangleStrand r} {A B C : ℕ}

/-- A turnback below one that is not higher. -/
theorem isCapsCups_slot (h : IsTurnback a A B) (h' : IsTurnback a B C) (x : TangleStrand r)
    (hp : ¬(A < B ∧ C < B)) : IsCapsCups A (slotWord a x A B ++ slotWord a x B C) := by
  have ht := h.turnbackPlace x
  have ht' := h'.turnbackPlace x
  obtain ⟨f, f'⟩ := ht.fits
  obtain ⟨g, -⟩ := ht'.fits
  rcases Nat.lt_trichotomy B A with hlt | rfl | hlt
  · have hu : MovesToCaps A (slotWord a x A B) := by
      refine movesToCaps_of_forall ?_ f
      rw [slotWord, turnback, if_neg (by omega)]
      split <;> simp
    refine IsCapsCups.prepend hu ?_
    rw [slotWord, f', slotWord]
    rcases h' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa [turnback] using isCapsCups_nil _
    · refine (movesToCups_of_forall ?_ g).isCapsCups
      simp [turnback]
    · refine (movesToCaps_of_forall ?_ g).isCapsCups
      rw [turnback, if_neg (by omega), if_pos rfl]
      simp
  · rw [show slotWord a x B B = [] by simp [slotWord, turnback], List.nil_append, slotWord]
    rcases h' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa [turnback] using isCapsCups_nil _
    · refine (movesToCups_of_forall ?_ g).isCapsCups
      simp [turnback]
    · refine (movesToCaps_of_forall ?_ g).isCapsCups
      rw [turnback, if_neg (by omega), if_pos rfl]
      simp
  · have hC : B ≤ C := by omega
    refine (movesToCups_of_forall ?_ (fits_append.2 ⟨f, by rw [slotWord, f']; exact g⟩)).isCapsCups
    rcases h with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h' with rfl | ⟨rfl, -⟩ | ⟨e, -⟩ <;>
      (try omega) <;> simp [slotWord, turnback]

theorem fits_pairRow : ∀ {w : List (TangleStrand r)} {As Bs Cs : List ℕ}, IsTurnRow a w As Bs →
    IsTurnRow a w Bs Cs → Fits As.sum (pairRow a w As Bs Cs) ∧
      wordAfter As.sum (pairRow a w As Bs Cs) = Cs.sum
  | [], [], [], [], _, _ => ⟨trivial, rfl⟩
  | x :: w, A :: As, B :: Bs, C :: Cs, h, h' => by
    obtain ⟨f, f'⟩ := h.1.fits_slotWord x
    obtain ⟨g, g'⟩ := h'.1.fits_slotWord x
    obtain ⟨i, i'⟩ := fits_pairRow h.2 h'.2
    have fg : Fits A (slotWord a x A B ++ slotWord a x B C) :=
      fits_append.2 ⟨f, by rw [f']; exact g⟩
    have fg' : wordAfter A (slotWord a x A B ++ slotWord a x B C) = C := by
      rw [wordAfter_append, f', g']
    rw [pairRow, List.sum_cons, List.sum_cons]
    refine ⟨fits_append.2 ⟨fg.pad _, ?_⟩, ?_⟩
    · rw [fg.wordAfter_pad, fg']
      exact i.move C
    · rw [wordAfter_append (A + As.sum) (slotWord a x A B ++ slotWord a x B C), fg.wordAfter_pad,
        fg', i.wordAfter_move, i']
  | [], _ :: _, _, _, h, _ => h.elim
  | [], [], _ :: _, _, h, _ => h.elim
  | [], [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem pairRow_append : ∀ {w : List (TangleStrand r)} {As Bs Cs : List ℕ}, IsTurnRow a w As Bs →
    IsTurnRow a w Bs Cs → ∀ (w' : List (TangleStrand r)) (As' Bs' Cs' : List ℕ),
      pairRow a (w ++ w') (As ++ As') (Bs ++ Bs') (Cs ++ Cs') =
        pairRow a w As Bs Cs ++ (pairRow a w' As' Bs' Cs').map (PlanarPiece.move Cs.sum)
  | [], [], [], [], _, _, _, _, _, _ => by simp [pairRow]
  | x :: w, A :: As, B :: Bs, C :: Cs, h, h', w', As', Bs', Cs' => by
    simp [pairRow, pairRow_append h.2 h'.2 w' As' Bs' Cs']
  | [], _ :: _, _, _, h, _, _, _, _, _ => h.elim
  | [], [], _ :: _, _, h, _, _, _, _, _ => h.elim
  | [], [], [], _ :: _, _, h, _, _, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _, _, _, _, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _, _, _ => h.elim

/-- **Two combined junctions without a peak are caps followed by cups.** -/
theorem isCapsCups_pairRow : ∀ {w : List (TangleStrand r)} {As Bs Cs : List ℕ},
    IsTurnRow a w As Bs → IsTurnRow a w Bs Cs → HasNoPeak As Bs Cs →
      IsCapsCups As.sum (pairRow a w As Bs Cs)
  | [], [], [], [], _, _, _ => isCapsCups_nil 0
  | x :: w, A :: As, B :: Bs, C :: Cs, h, h', hp => by
    rw [pairRow, List.sum_cons]
    refine (isCapsCups_slot h.1 h'.1 x hp.1).beside (isCapsCups_pairRow h.2 h'.2 hp.2) ?_
    rw [wordAfter_append, (h.1.fits_slotWord x).2, (h'.1.fits_slotWord x).2]
  | [], _ :: _, _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, h, _, _ => h.elim
  | [], [], [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h, _ => h.elim

/-- The middle of two junctions at a point may change from `b` to `b + 2` between equal words,
unless its neighbours are equal: then a circle is born or a saddle is passed. -/
theorem slotWord_pair_cases {b : ℕ} (x : TangleStrand r) :
    (slotWord a x b b ++ slotWord a x b b = [] ∧
      slotWord a x b (b + 2) ++ slotWord a x (b + 2) b =
        [.cup (turnbackPlace a x b (b + 2)), .cap (turnbackPlace a x b (b + 2))]) ∧
    (slotWord a x (b + 2) b ++ slotWord a x b (b + 2) =
        [.cap (turnbackPlace a x b (b + 2)), .cup (turnbackPlace a x b (b + 2))] ∧
      slotWord a x (b + 2) (b + 2) ++ slotWord a x (b + 2) (b + 2) = []) ∧
    (slotWord a x (b + 2) b ++ slotWord a x b b =
      slotWord a x (b + 2) (b + 2) ++ slotWord a x (b + 2) b) ∧
    slotWord a x b b ++ slotWord a x b (b + 2) =
      slotWord a x b (b + 2) ++ slotWord a x (b + 2) (b + 2) := by
  simp [slotWord, turnback, turnbackPlace, show b ≠ b + 2 + 2 by omega]

/-! ### Cups and caps with turnbacks on their legs -/

/-- Nested cups with turnbacks on the legs. -/
def cupPiece (a : ℕ) (x x' : TangleStrand r) (μ L R : ℕ) : List PlanarPiece :=
  nestedCups μ ++ rowWord a [x, x'] [μ, μ] [L, R]

/-- Nested caps with turnbacks on the legs. -/
def capPiece (a : ℕ) (x x' : TangleStrand r) (μ L R : ℕ) : List PlanarPiece :=
  rowWord a [x, x'] [L, R] [μ, μ] ++ nestedCaps μ

theorem rowWord_pair (x x' : TangleStrand r) (A A' B B' : ℕ) :
    rowWord a [x, x'] [A, A'] [B, B'] =
      slotWord a x A B ++ (slotWord a x' A' B').map (PlanarPiece.move B) := by
  rw [rowWord_cons, rowWord_cons,
    show rowWord a ([] : List (TangleStrand r)) [] [] = [] from rfl, List.map_nil, List.append_nil]

theorem forall_cup_nestedCups : ∀ μ : ℕ, ∀ p ∈ nestedCups μ, ∃ i, p = PlanarPiece.cup i
  | 0 => by simp [nestedCups]
  | μ + 1 => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [⟨0, rfl⟩, forall_cup_map_move (forall_cup_nestedCups μ) 1 p hp]

theorem forall_cap_nestedCaps : ∀ μ : ℕ, ∀ p ∈ nestedCaps μ, ∃ i, p = PlanarPiece.cap i
  | 0 => by simp [nestedCaps]
  | μ + 1 => by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    exacts [forall_cap_map_move (forall_cap_nestedCaps μ) 1 p hp, ⟨0, List.mem_singleton.1 hp⟩]

theorem forall_cup_slotWord {A B : ℕ} (h : IsTurnback a A B) (hAB : A ≤ B) (x : TangleStrand r) :
    ∀ p ∈ slotWord a x A B, ∃ i, p = PlanarPiece.cup i := by
  rcases h with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> (try omega) <;> simp [slotWord, turnback]

theorem forall_cap_slotWord {A B : ℕ} (h : IsTurnback a A B) (hAB : B ≤ A) (x : TangleStrand r) :
    ∀ p ∈ slotWord a x A B, ∃ i, p = PlanarPiece.cap i := by
  rcases h with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> (try omega) <;>
    simp [slotWord, turnback, show B ≠ B + 2 + 2 by omega]

theorem turnbackPlace_le {b : ℕ} (h : a ≤ b) (x : TangleStrand r) :
    turnbackPlace a x b (b + 2) ≤ b ∧ turnbackPlace a x (b + 2) b =
      turnbackPlace a x b (b + 2) := by
  simp only [turnbackPlace]
  constructor <;> split <;> omega

variable {x' : TangleStrand r}

theorem turnbackPlace_opposite (hx : x'.2 = !x.2) {b : ℕ} (h : a ≤ b) :
    turnbackPlace a x' b (b + 2) = b - turnbackPlace a x b (b + 2) ∧
      turnbackPlace a x' (b + 2) b = b - turnbackPlace a x b (b + 2) := by
  simp only [turnbackPlace, hx]
  constructor <;> cases x.2 <;> simp <;> omega

theorem fits_cupPiece {μ L R : ℕ} (hL : IsTurnback a μ L) (hR : IsTurnback a μ R)
    (x x' : TangleStrand r) :
    Fits 0 (cupPiece a x x' μ L R) ∧ wordAfter 0 (cupPiece a x x' μ L R) = L + R := by
  obtain ⟨f, f'⟩ := fits_nestedCups μ
  obtain ⟨g, g'⟩ := fits_rowWord (w := [x, x']) (As := [μ, μ]) (Bs := [L, R]) ⟨hL, hR, trivial⟩
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at g g'
  rw [← Nat.two_mul] at g g'
  rw [cupPiece, fits_append, wordAfter_append, f']
  exact ⟨⟨f, g⟩, g'⟩

theorem fits_capPiece {μ L R : ℕ} (hL : IsTurnback a L μ) (hR : IsTurnback a R μ)
    (x x' : TangleStrand r) :
    Fits (L + R) (capPiece a x x' μ L R) ∧ wordAfter (L + R) (capPiece a x x' μ L R) = 0 := by
  obtain ⟨f, f'⟩ := fits_nestedCaps μ
  obtain ⟨g, g'⟩ := fits_rowWord (w := [x, x']) (As := [L, R]) (Bs := [μ, μ]) ⟨hL, hR, trivial⟩
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at g g'
  rw [← Nat.two_mul] at g'
  rw [capPiece, fits_append, wordAfter_append, g']
  exact ⟨⟨g, f⟩, f'⟩

/-- **Cabled cups with turnbacks move to cups**, unless both legs carry fewer parallels. -/
theorem movesToCups_cupPiece {μ L R : ℕ} (hL : IsTurnback a μ L)
    (hR : IsTurnback a μ R) (hp : ¬(L < μ ∧ R < μ)) :
    MovesToCups 0 (cupPiece a x x' μ L R) := by
  obtain ⟨g, g'⟩ := hL.fits_slotWord x
  obtain ⟨g₂, g₂'⟩ := hR.fits_slotWord x'
  obtain ⟨hf, -⟩ := fits_cupPiece hL hR x x'
  have hmem : ∀ {u v : List PlanarPiece}, (∀ p ∈ u, ∃ i, p = PlanarPiece.cup i) →
      (∀ p ∈ v, ∃ i, p = PlanarPiece.cup i) → ∀ p ∈ u ++ v, ∃ i, p = PlanarPiece.cup i :=
    fun hu hv p hp => (List.mem_append.1 hp).elim (hu p) (hv p)
  rw [cupPiece, rowWord_pair] at hf ⊢
  by_cases hl : L < μ
  · obtain ⟨b, hab, hμb, hLb⟩ : ∃ b, a ≤ b ∧ μ = b + 2 ∧ L = b := by
      rcases hL with rfl | ⟨rfl, -⟩ | ⟨rfl, h⟩ <;> [omega; omega; exact ⟨L, h, rfl, rfl⟩]
    subst μ L
    obtain ⟨hc, hc'⟩ := turnbackPlace_le hab x
    have e : slotWord a x (b + 2) b = [.cap (turnbackPlace a x b (b + 2))] := by
      simp [slotWord, turnback, hc', show b ≠ b + 2 + 2 by omega]
    have hm := (nestedCups_cup_right (n := b) hc).symm.append
      ((slotWord a x' (b + 2) R).map (PlanarPiece.move b))
    rw [e] at hf ⊢
    rw [List.append_assoc] at hm
    refine MovesToCups.of_move (movesToCups_of_forall (hmem (hmem (forall_cup_nestedCups b)
      (v := [.cup (2 * b - turnbackPlace a x b (b + 2))]) (by simp))
        (forall_cup_map_move (forall_cup_slotWord hR (by omega) x') b)) ?_) hm ?_
    · obtain ⟨f, f'⟩ := fits_nestedCups b
      refine fits_append.2 ⟨fits_append.2 ⟨f, by simp [place, ins]; omega, trivial⟩, ?_⟩
      rw [wordAfter_append, f']
      simpa [wordAfter, PlanarPiece.after, show 2 * b + 2 = b + (b + 2) by omega] using g₂.move b
    · simp [wordCrossings_of_cups (forall_cup_nestedCups _),
        wordCrossings_of_cups (forall_cup_slotWord hR (by omega) x'), PlanarPiece.crossings]
  by_cases hr : R < μ
  · obtain ⟨b, hab, hμb, hRb⟩ : ∃ b, a ≤ b ∧ μ = b + 2 ∧ R = b := by
      rcases hR with rfl | ⟨rfl, -⟩ | ⟨rfl, h⟩ <;> [omega; omega; exact ⟨R, h, rfl, rfl⟩]
    subst μ R
    obtain ⟨hc, hc'⟩ := turnbackPlace_le hab x'
    set c' := turnbackPlace a x' b (b + 2)
    have e : slotWord a x' (b + 2) b = [.cap c'] := by
      simp [slotWord, turnback, hc', c', show b ≠ b + 2 + 2 by omega]
    obtain ⟨f, f'⟩ := fits_nestedCups (b + 2)
    have h₁ : WordMove 0 (nestedCups (b + 2) ++
        (slotWord a x (b + 2) L ++ (slotWord a x' (b + 2) b).map (PlanarPiece.move L)))
        (nestedCups (b + 2) ++ [.cap (b + 2 + c')] ++ slotWord a x (b + 2) L) := by
      rw [List.append_assoc]
      refine WordMove.append_left f ?_
      have h := WordMove.interchange g g₂
      rw [g', e] at h
      rw [f', Nat.two_mul, e]
      simpa using h
    have h₂ := (nestedCups_cup_left (n := b) (a := b - c') (by omega)).symm.append
      (slotWord a x (b + 2) L)
    rw [show 2 * b + 2 - (b - c') = b + 2 + c' by omega] at h₂
    refine MovesToCups.of_move (movesToCups_of_forall (hmem (hmem (forall_cup_nestedCups b)
      (by simp)) (forall_cup_slotWord hL (by omega) x)) ?_) (h₁.trans h₂) ?_
    · obtain ⟨f, f'⟩ := fits_nestedCups b
      refine fits_append.2 ⟨fits_append.2 ⟨f, by simp [place, ins]; omega, trivial⟩, ?_⟩
      rw [wordAfter_append, f']
      simpa [wordAfter, PlanarPiece.after, show 2 * b + 2 = b + 2 + b by omega] using g.pad b
    · simp [wordCrossings_of_cups (forall_cup_nestedCups _), e,
        wordCrossings_of_cups (forall_cup_slotWord hL (by omega) x), PlanarPiece.crossings]
  exact movesToCups_of_forall (hmem (forall_cup_nestedCups μ)
    (hmem (forall_cup_slotWord hL (by omega) x)
      (forall_cup_map_move (forall_cup_slotWord hR (by omega) x') L))) hf

/-- **Cabled caps with turnbacks move to caps**, unless both legs carry fewer parallels. -/
theorem movesToCaps_capPiece {μ L R : ℕ} (hL : IsTurnback a L μ)
    (hR : IsTurnback a R μ) (hp : ¬(L < μ ∧ R < μ)) :
    MovesToCaps (L + R) (capPiece a x x' μ L R) := by
  obtain ⟨g, g'⟩ := hL.fits_slotWord x
  obtain ⟨g₂, g₂'⟩ := hR.fits_slotWord x'
  obtain ⟨hf, -⟩ := fits_capPiece hL hR x x'
  have hmem : ∀ {u v : List PlanarPiece}, (∀ p ∈ u, ∃ i, p = PlanarPiece.cap i) →
      (∀ p ∈ v, ∃ i, p = PlanarPiece.cap i) → ∀ p ∈ u ++ v, ∃ i, p = PlanarPiece.cap i :=
    fun hu hv p hp => (List.mem_append.1 hp).elim (hu p) (hv p)
  rw [capPiece, rowWord_pair] at hf ⊢
  by_cases hl : L < μ
  · obtain ⟨b, hab, hμb, hLb⟩ : ∃ b, a ≤ b ∧ μ = b + 2 ∧ L = b := by
      rcases hL with rfl | ⟨rfl, h⟩ | ⟨rfl, -⟩ <;> [omega; exact ⟨L, h, rfl, rfl⟩; omega]
    subst μ L
    obtain ⟨hc, -⟩ := turnbackPlace_le hab x
    set c := turnbackPlace a x b (b + 2)
    have e : slotWord a x b (b + 2) = [.cup c] := by simp [slotWord, turnback, c]
    have h₁ := (WordMove.interchange g g₂).append (nestedCaps (b + 2))
    rw [g', e] at h₁
    rw [e] at hf ⊢
    have hu := forall_cap_map_move (forall_cap_slotWord hR (by omega) x') b
    have gu := g₂.move b
    have gu' := g₂.wordAfter_move b
    rw [g₂'] at gu'
    have h₂ : WordMove (b + R) ((slotWord a x' R (b + 2)).map (PlanarPiece.move b) ++
          (.cup c :: nestedCaps (b + 2)))
        ((slotWord a x' R (b + 2)).map (PlanarPiece.move b) ++
          (.cap (2 * b - c) :: nestedCaps b)) := by
      refine WordMove.append_left gu ?_
      rw [gu', show b + (b + 2) = 2 * b + 2 by omega]
      exact (cap_nestedCaps_right hc).symm
    simp only [List.append_assoc, List.singleton_append] at h₁ ⊢
    refine MovesToCaps.of_move (movesToCaps_of_forall (hmem hu (v := .cap (2 * b - c) ::
      nestedCaps b) fun p hp => (List.mem_cons.1 hp).elim (fun e => ⟨_, e⟩)
        (forall_cap_nestedCaps b p)) (fits_append.2 ⟨gu, ?_⟩)) (h₁.trans h₂) ?_
    · rw [gu']
      refine ⟨by simp [place, ins]; omega, ?_⟩
      simpa [PlanarPiece.after, show b + (b + 2) - 2 = 2 * b by omega] using (fits_nestedCaps b).1
    · simp [wordCrossings_of_caps (forall_cap_nestedCaps _),
        wordCrossings_of_caps (forall_cap_slotWord hR (by omega) x'), PlanarPiece.crossings]
  by_cases hr : R < μ
  · obtain ⟨b, hab, hμb, hRb⟩ : ∃ b, a ≤ b ∧ μ = b + 2 ∧ R = b := by
      rcases hR with rfl | ⟨rfl, h⟩ | ⟨rfl, -⟩ <;> [omega; exact ⟨R, h, rfl, rfl⟩; omega]
    subst μ R
    obtain ⟨hc, -⟩ := turnbackPlace_le hab x'
    set c' := turnbackPlace a x' b (b + 2)
    have e : (slotWord a x' b (b + 2)).map (PlanarPiece.move (b + 2)) = [.cup (b + 2 + c')] := by
      simp [slotWord, turnback, c']
    rw [e] at hf ⊢
    have hu := forall_cap_slotWord hL (by omega) x
    have h₂ : WordMove (L + b) (slotWord a x L (b + 2) ++
          (.cup (b + 2 + c') :: nestedCaps (b + 2)))
        (slotWord a x L (b + 2) ++ (.cap (b - c') :: nestedCaps b)) := by
      refine WordMove.append_left (g.pad b) ?_
      rw [g.wordAfter_pad, g', show b + 2 + b = 2 * b + 2 by omega,
        show b + 2 + c' = 2 * b + 2 - (b - c') by omega]
      exact (cap_nestedCaps_left (by omega)).symm
    rw [List.append_assoc, List.singleton_append]
    refine MovesToCaps.of_move (movesToCaps_of_forall (hmem hu (v := .cap (b - c') ::
      nestedCaps b) fun p hp => (List.mem_cons.1 hp).elim (fun e => ⟨_, e⟩)
        (forall_cap_nestedCaps b p)) (fits_append.2 ⟨g.pad b, ?_⟩)) h₂ ?_
    · rw [g.wordAfter_pad, g']
      refine ⟨by simp [place, ins]; omega, ?_⟩
      simpa [PlanarPiece.after, show b + 2 + b - 2 = 2 * b by omega] using (fits_nestedCaps b).1
    · simp [wordCrossings_of_caps (forall_cap_nestedCaps _),
        wordCrossings_of_caps hu, PlanarPiece.crossings]
  exact movesToCaps_of_forall (hmem (hmem (forall_cap_slotWord hL (by omega) x)
    (forall_cap_map_move (forall_cap_slotWord hR (by omega) x') μ)) (forall_cap_nestedCaps μ)) hf

/-- **A cabled cup changes from `b` to `b + 2` parallels**: equal up to moves, or by a circle or
a cap and a cup on top. -/
theorem cupPiece_cases (hx : x'.2 = !x.2) {b : ℕ} (h : a ≤ b) :
    let c := turnbackPlace a x b (b + 2)
    WordMove 0 (cupPiece a x x' b b b) (nestedCups b) ∧
      WordMove 0 (cupPiece a x x' (b + 2) b b) (nestedCups b ++ [.cup c, .cap c]) ∧
    WordMove 0 (cupPiece a x x' b (b + 2) (b + 2))
        (nestedCups (b + 2) ++ [.cap (2 * b + 2 - c), .cup (2 * b + 2 - c)]) ∧
      WordMove 0 (cupPiece a x x' (b + 2) (b + 2) (b + 2)) (nestedCups (b + 2)) ∧
    WordMove 0 (cupPiece a x x' b (b + 2) b) (cupPiece a x x' (b + 2) (b + 2) b) ∧
      WordMove 0 (cupPiece a x x' b b (b + 2)) (cupPiece a x x' (b + 2) b (b + 2)) := by
  intro c
  obtain ⟨hc, hc'⟩ := turnbackPlace_le h x
  obtain ⟨hd, hd'⟩ := turnbackPlace_opposite hx h
  have hb : b ≠ b + 2 + 2 := by omega
  have hl := nestedCups_cup_left (n := b) (a := c) hc
  have hr := nestedCups_cup_right (n := b) (a := c) hc
  simp only [cupPiece, rowWord_pair, slotWord, turnback, hb, hc', hd, hd', if_true, if_false,
    List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.singleton_append,
    move_cup, move_cap, Nat.left_eq_add, OfNat.ofNat_ne_zero]
  refine ⟨.refl _ _, ?_, ?_, .refl _ _, ?_, ?_⟩
  · obtain ⟨f, f'⟩ := fits_nestedCups (b + 2)
    have e := WordMove.exchange (n := 2 * (b + 2)) (.cap c) (.cap (2 * b - 2 * c))
      (by simp only [place, ins]; omega)
    simp only [move_cap, place, ins, outs, Nat.add_zero] at e
    rw [show c + (2 * b - 2 * c) = b + (b - c) by omega,
      show c + 2 + (2 * b - 2 * c) = 2 * b + 2 - c by omega] at e
    exact (WordMove.append_left f (f'.symm ▸ e)).trans
      ((WordMove.of_eq (by simp)).trans ((hl.symm.append [.cap c]).trans
        (WordMove.of_eq (by simp))))
  · rw [show b + 2 + (b - c) = 2 * b + 2 - c by omega]
    exact (WordMove.of_eq (by simp [c])).trans ((hl.append [.cup (2 * b + 2 - c)]).trans
      (WordMove.of_eq (by simp)))
  · rw [show b + 2 + (b - c) = 2 * b + 2 - c by omega]
    exact hl
  · rw [show b + (b - c) = 2 * b - c by omega]
    exact hr

/-- **A cabled cap changes from `b` to `b + 2` parallels**: equal up to moves, or by a circle or
a cap and a cup below. -/
theorem capPiece_cases (hx : x'.2 = !x.2) {b : ℕ} (h : a ≤ b) :
    let c := turnbackPlace a x b (b + 2)
    WordMove (b + b) (capPiece a x x' b b b) (nestedCaps b) ∧
      WordMove (b + b) (capPiece a x x' (b + 2) b b)
        ([.cup (2 * b - c), .cap (2 * b - c)] ++ nestedCaps b) ∧
    WordMove (b + 2 + (b + 2)) (capPiece a x x' b (b + 2) (b + 2))
        ([.cap c, .cup c] ++ nestedCaps (b + 2)) ∧
      WordMove (b + 2 + (b + 2)) (capPiece a x x' (b + 2) (b + 2) (b + 2)) (nestedCaps (b + 2)) ∧
    WordMove (b + 2 + b) (capPiece a x x' b (b + 2) b) (capPiece a x x' (b + 2) (b + 2) b) ∧
      WordMove (b + (b + 2)) (capPiece a x x' b b (b + 2)) (capPiece a x x' (b + 2) b (b + 2)) := by
  intro c
  obtain ⟨hc, hc'⟩ := turnbackPlace_le h x
  obtain ⟨hd, hd'⟩ := turnbackPlace_opposite hx h
  have hb : b ≠ b + 2 + 2 := by omega
  have hl := cap_nestedCaps_left (n := b) (a := c) hc
  have hr := cap_nestedCaps_right (n := b) (a := c) hc
  simp only [capPiece, rowWord_pair, slotWord, turnback, hb, hc', hd, hd', if_true, if_false,
    List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append,
    move_cup, move_cap, Nat.left_eq_add, OfNat.ofNat_ne_zero]
  refine ⟨.refl _ _, ?_, ?_, .refl _ _, ?_, ?_⟩
  · have e := WordMove.exchange (n := b + b) (.cup c) (.cup (2 * b - 2 * c))
      (by simp only [place, ins]; omega)
    simp only [move_cup, place, ins, outs, Nat.add_zero] at e
    rw [show c + (2 * b - 2 * c) = 2 * b - c by omega,
      show c + 2 + (2 * b - 2 * c) = b + 2 + (b - c) by omega] at e
    refine (e.append (nestedCaps (b + 2))).trans ?_
    refine WordMove.cons (.cup (2 * b - c)) (by simp [place, ins]; omega) ?_
    rw [PlanarPiece.after, show b + b + 2 = 2 * b + 2 by omega]
    exact hr.symm
  · rw [show b + (b - c) = 2 * b - c by omega]
    refine WordMove.cons (.cap c) (by simp [place, ins]; omega) ?_
    rw [PlanarPiece.after, show b + 2 + (b + 2) - 2 = 2 * b + 2 by omega]
    exact hr
  · rw [show b + 2 + (b - c) = 2 * b + 2 - c by omega, show b + 2 + b = 2 * b + 2 by omega]
    exact hl
  · rw [show b + (b - c) = 2 * b - c by omega, show b + (b + 2) = 2 * b + 2 by omega]
    exact hr

end FoamCat
