/-
Bounds on the highest homological degree of cubes drawn by words.
-/
import Canon.Lemmas.Khovanov.CableBound.FreeCircle
import Canon.Lemmas.Khovanov.CableBound.Twist

/-!
# Vanishing above a degree

The rank of a word vanishes above a degree if it vanishes for both smoothings of one of its
crossings one step beside it.  A word without crossings reduces, without raising that degree, to
minima followed by maxima, through no more strands than it has at any level.

## Main definitions and results

* `KhovanovB.PlatWord.Vanishes`, `KhovanovB.PlatWord.Below`.
* `KhovanovB.PlatWord.vanishes_of_smoothed`: all crossings of a part smoothed.
* `KhovanovB.PlatWord.exists_turnback_form`: minima followed by maxima.
-/

namespace KhovanovB

open PermCube

namespace PlatWord

/-- Every cube drawn by the word has rank zero above the degree `B`. -/
def Vanishes (w : List Piece) (B : ℤ) : Prop :=
  ∀ (n : ℕ) (C : PermCube n), C.Draws w → ∀ i k : ℤ, B < i → C.rank i k = 0

theorem Vanishes.mono {w : List Piece} {B B' : ℤ} (h : Vanishes w B) (hB : B ≤ B') :
    Vanishes w B' :=
  fun n C hC i k hi => h n C hC i k (lt_of_le_of_lt hB hi)

/-- The part `p` vanishes above what the part `q` does, moved by `d`. -/
def Below (p q : List Piece) (d : ℤ) : Prop :=
  ∀ u v B, Vanishes (u ++ q ++ v) B → Vanishes (u ++ p ++ v) (B + d)

theorem Below.refl (p : List Piece) : Below p p 0 :=
  fun u v B h => by simpa using h

theorem Below.trans {p q q' : List Piece} (h : Below p q 0) (h' : Below q q' 0) : Below p q' 0 :=
  fun u v B hB => by simpa using h u v _ (h' u v B hB)

theorem Below.mid {p q : List Piece} {d : ℤ} (h : Below p q d) (x y : List Piece) {a b : List Piece}
    (ha : a = x ++ p ++ y) (hb : b = x ++ q ++ y) : Below a b d := fun u v B hB => by
  subst ha hb
  have := h (u ++ x) (y ++ v) B (by simpa [List.append_assoc] using hB)
  simpa [List.append_assoc] using this

theorem Moves.below {p q : List Piece} {d : ℤ × ℤ} (h : Moves p q d) : Below p q (-d.1) :=
  fun u v B hB n C hC i k hi => by
    obtain ⟨n', C', hC', e⟩ := h u v n C hC
    rw [e]
    exact hB n' C' hC' _ _ (by omega)

theorem Same.below {p q : List Piece} (h : Same p q) : Below p q 0 := by
  simpa using Moves.below h

theorem Same.vanishes {p q : List Piece} (h : Same p q) {B : ℤ} (hq : Vanishes q B) :
    Vanishes p B := by
  simpa using h.below [] [] B (by simpa using hq)

/-- A circle may be dropped. -/
theorem below_circle (i : ℕ) : Below [.peak i, .valley i] [] 0 := fun u v B hB n C hC i' k hi => by
  obtain ⟨D, hD, hle⟩ := exists_free_circle hC
  have h := hle i' k
  rw [List.append_nil] at hB
  rw [hB n D hD i' _ (by omega), hB n D hD i' _ (by omega)] at h
  omega

/-- The inequality at a crossing. -/
theorem vanishes_of_resolution {u v : List Piece} {i : ℕ} {b : Bool} {B : ℤ}
    (h₀ : Vanishes (u ++ smoothing i b false ++ v) (B + 1))
    (h₁ : Vanishes (u ++ smoothing i b true ++ v) (B - 1)) :
    Vanishes (u ++ [.cross i b] ++ v) B := fun n C hC i' k hi => by
  obtain ⟨m, D, -, hD, hle⟩ := exists_resolution hC
  have h := hle i' k
  rw [h₀ m (D false) (hD false) _ _ (by omega), h₁ m (D true) (hD true) _ _ (by omega)] at h
  omega

/-- The number of crossings of a word. -/
def crossings : List Piece → ℕ
  | [] => 0
  | .cross _ _ :: w => crossings w + 1
  | _ :: w => crossings w

theorem crossings_append (w w' : List Piece) :
    crossings (w ++ w') = crossings w + crossings w' := by
  induction w with
  | nil => simp [crossings]
  | cons p w ih => cases p <;> simp [crossings, ih, Nat.add_right_comm]

theorem Step.card_code {α : Type*} {o : Bool} {p : Piece} {l N : List α}
    {C : Multiset (Quad α)} {m : List α} (h : Step o p l N C m) :
    Multiset.card C = crossings [p] := by
  induction p using Piece.induction generalizing o l m with
  | cross v => obtain ⟨a, b, c, d, B, -, -, rfl, -⟩ := step_cross_zero.1 h; rfl
  | peak => obtain ⟨x, -, rfl, -⟩ := step_peak_zero.1 h; rfl
  | valley => obtain ⟨x, -, rfl, -⟩ := step_valley_zero.1 h; rfl
  | succ p ih =>
    obtain ⟨a, l', m', -, -, hs⟩ := (step_succ ..).1 h
    rw [ih hs]
    cases p <;> rfl

theorem Reads.card_code {α : Type*} {o : Bool} {w : List Piece} : ∀ {l N : List α}
    {C : Multiset (Quad α)} {m : List α}, Reads o w l N C m → Multiset.card C = crossings w := by
  induction w with
  | nil => rintro l N C m ⟨-, rfl, -⟩; rfl
  | cons p w ih =>
    rintro l N C m ⟨N₁, C₁, k, N₂, C₂, hp, hw, -, rfl⟩
    rw [Multiset.card_add, hp.card_code, ih hw, ← crossings_append]
    rfl

/-- A word vanishes above its number of crossings. -/
theorem vanishes_crossings (w : List Piece) : Vanishes w (crossings w) := fun n C hC i k hi => by
  obtain ⟨N, hN, -⟩ := hC.exists_reading
  have hn : n = crossings w := by
    rw [← hN.card_code]
    simp [PermCube.code]
  exact C.rank_eq_zero_of_lt (by rw [hn]; exact hi) k

/-- The words left when every crossing of a word of vertical crossings is smoothed, with the
number of crossings smoothed horizontally. -/
inductive Smoothed : List Piece → List Piece → ℕ → Prop
  /-- Nothing to smooth. -/
  | nil : Smoothed [] [] 0
  /-- A vertical smoothing. -/
  | skip {i : ℕ} {ps w : List Piece} {j : ℕ} : Smoothed ps w j → Smoothed (σ i :: ps) w j
  /-- A horizontal smoothing. -/
  | turn {i : ℕ} {ps w : List Piece} {j : ℕ} :
      Smoothed ps w j → Smoothed (σ i :: ps) (.valley i :: .peak i :: w) (j + 1)

/-- **All crossings of a part smoothed.** -/
theorem vanishes_of_smoothed {ps : List Piece} : ∀ {u v : List Piece} {B : ℤ},
    (∀ x ∈ ps, ∃ i, x = σ i) →
    (∀ w j, Smoothed ps w j → Vanishes (u ++ w ++ v) (B + ps.length - 2 * j)) →
    Vanishes (u ++ ps ++ v) B := by
  induction ps with
  | nil =>
    intro u v B _ h
    simpa using h [] 0 .nil
  | cons p ps ih =>
    intro u v B hps h
    obtain ⟨i, rfl⟩ := hps p List.mem_cons_self
    have hps' : ∀ x ∈ ps, ∃ c, x = σ c := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have e : u ++ σ i :: ps ++ v = u ++ [Piece.cross i true] ++ (ps ++ v) := by simp [σ]
    rw [e]
    refine vanishes_of_resolution ?_ ?_
    · rw [show smoothing i true false = [] from rfl, List.append_nil, ← List.append_assoc]
      refine ih hps' fun w j hw => (h w j hw.skip).mono ?_
      simp only [List.length_cons]
      push_cast
      omega
    · rw [show smoothing i true true = [Piece.valley i, .peak i] from rfl, ← List.append_assoc]
      refine ih hps' fun w j hw => ?_
      have h' := h _ _ (hw.turn (i := i))
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
      refine h'.mono ?_
      simp only [List.length_cons]
      push_cast
      omega

/-! ### Words without crossings -/

/-- A word of maxima only. -/
def IsPeaks (w : List Piece) : Prop := ∀ x ∈ w, ∃ i, x = .peak i

/-- A word of minima only. -/
def IsValleys (w : List Piece) : Prop := ∀ x ∈ w, ∃ i, x = .valley i

/-- A word without crossings. -/
def IsFlat (w : List Piece) : Prop := ∀ x ∈ w, (∃ i, x = .peak i) ∨ ∃ i, x = .valley i

theorem Fits.exists_split {a b : ℕ} {u v : List Piece} (h : Fits a (u ++ v) b) :
    ∃ c, Fits a u c ∧ Fits c v b := by
  induction u generalizing a with
  | nil => exact ⟨a, .nil a, h⟩
  | cons p u ih =>
    cases h with
    | cross hi h => obtain ⟨c, h1, h2⟩ := ih h; exact ⟨c, .cross hi h1, h2⟩
    | peak hi h => obtain ⟨c, h1, h2⟩ := ih h; exact ⟨c, .peak hi h1, h2⟩
    | valley hi h => obtain ⟨c, h1, h2⟩ := ih h; exact ⟨c, .valley hi h1, h2⟩

theorem Fits.succ {a b : ℕ} {w : List Piece} (h : Fits a w b) : Fits (a + 1) w (b + 1) := by
  induction h with
  | nil a => exact .nil _
  | cross hi _ ih => exact .cross (by omega) ih
  | peak hi _ ih => exact .peak (by omega) (by simpa [Nat.add_right_comm] using ih)
  | @valley a b i w hi _ ih =>
    rw [Nat.add_right_comm]
    exact .valley (by omega) ih

theorem Fits.le_of_isPeaks {a b : ℕ} {w : List Piece} (h : Fits a w b) (hw : IsPeaks w) :
    a + 2 * w.length = b := by
  induction h with
  | nil a => simp
  | cross hi _ ih => obtain ⟨i, hi⟩ := hw _ List.mem_cons_self; cases hi
  | peak hi _ ih =>
    have := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    omega
  | valley hi _ ih => obtain ⟨i, hi⟩ := hw _ List.mem_cons_self; cases hi

theorem Fits.le_of_isValleys {a b : ℕ} {w : List Piece} (h : Fits a w b) (hw : IsValleys w) :
    b + 2 * w.length = a := by
  induction h with
  | nil a => simp
  | cross hi _ ih => obtain ⟨i, hi⟩ := hw _ List.mem_cons_self; cases hi
  | valley hi _ ih =>
    have := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    omega
  | peak hi _ ih => obtain ⟨i, hi⟩ := hw _ List.mem_cons_self; cases hi

theorem Fits.peak_iff {a b i : ℕ} : Fits a [.peak i] b ↔ i ≤ a ∧ b = a + 2 := by
  constructor
  · intro h
    cases h with
    | peak hi h => cases h; exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact .peak hi (.nil _)

theorem Fits.valley_iff {a b i : ℕ} : Fits a [.valley i] b ↔ i ≤ b ∧ a = b + 2 := by
  constructor
  · intro h
    cases h with
    | valley hi h => cases h; exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact .valley hi (.nil _)

theorem isPeaks_append {u v : List Piece} : IsPeaks (u ++ v) ↔ IsPeaks u ∧ IsPeaks v :=
  List.forall_mem_append

theorem isFlat_append {u v : List Piece} : IsFlat (u ++ v) ↔ IsFlat u ∧ IsFlat v :=
  List.forall_mem_append

/-- A minimum below maxima moves up or meets one of them. -/
theorem exists_push_valley {k m i : ℕ} {V : List Piece} (hf : Fits k V (m + 2)) (hV : IsPeaks V)
    (hi : i ≤ m) :
    ∃ U V' k', Fits k U k' ∧ IsValleys U ∧ Fits k' V' m ∧ IsPeaks V' ∧
      Below (V ++ [.valley i]) (U ++ V') 0 := by
  induction V using List.reverseRecOn generalizing m i with
  | nil =>
    cases hf
    exact ⟨[.valley i], [], m, Fits.valley_iff.2 ⟨hi, rfl⟩, by simp [IsValleys], .nil m,
      by simp [IsPeaks], by simpa using Below.refl _⟩
  | append_singleton V p ih =>
    obtain ⟨hV₀, hp⟩ := isPeaks_append.1 hV
    obtain ⟨q, rfl⟩ := hp p List.mem_cons_self
    obtain ⟨c, hf₀, hfp⟩ := hf.exists_split
    obtain ⟨hq, hc⟩ := Fits.peak_iff.1 hfp
    obtain rfl : c = m := by omega
    have direct : Below [Piece.peak q, .valley i] [] 0 →
        ∃ U V' k', Fits k U k' ∧ IsValleys U ∧ Fits k' V' c ∧ IsPeaks V' ∧
          Below (V ++ [Piece.peak q] ++ [.valley i]) (U ++ V') 0 := fun h =>
      ⟨[], V, k, .nil k, by simp [IsValleys], hf₀, hV₀, h.mid V [] (by simp) (by simp)⟩
    rcases (show i = q ∨ i = q + 1 ∨ q = i + 1 ∨ q + 2 ≤ i ∨ i + 2 ≤ q by omega) with
      rfl | rfl | rfl | h | h
    · exact direct (below_circle i)
    · exact direct (same_zigzag_left q).below
    · exact direct (same_zigzag_right i).below
    · obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_comm 2 c'] at hf₀
      obtain ⟨U, V', k', h1, h2, h3, h4, h5⟩ :=
        ih (m := c') (i := q + j) hf₀ hV₀ (by omega)
      refine ⟨U, V' ++ [.peak q], k', h1, h2,
        h3.append (Fits.peak_iff.2 ⟨by omega, by omega⟩), isPeaks_append.2 ⟨h4, hp⟩,
        Below.trans (q := V ++ [.valley (q + j)] ++ [.peak q]) ?_
          (h5.mid [] [.peak q] (by simp) (by simp))⟩
      rw [show q + 2 + j = q + j + 2 by omega]
      exact (same_peak_valley_right (i := q) (j := q + j) (by omega)).below.mid V [] (by simp)
        (by simp)
    · obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_comm 2 c'] at hf₀
      obtain ⟨U, V', k', h1, h2, h3, h4, h5⟩ := ih (m := c') (i := i) hf₀ hV₀ (by omega)
      refine ⟨U, V' ++ [.peak (i + j)], k', h1, h2,
        h3.append (Fits.peak_iff.2 ⟨by omega, by omega⟩),
        isPeaks_append.2 ⟨h4, by simp [IsPeaks]⟩,
        Below.trans (q := V ++ [.valley i] ++ [.peak (i + j)]) ?_
          (h5.mid [] [.peak (i + j)] (by simp) (by simp))⟩
      rw [show i + 2 + j = i + j + 2 by omega]
      exact (same_peak_valley_left (i := i) (j := i + j) (by omega)).below.mid V [] (by simp)
        (by simp)

/-- A flat word below maxima reduces to minima followed by maxima. -/
theorem exists_push {w : List Piece} : ∀ {k m b : ℕ} {V : List Piece}, Fits k V m → IsPeaks V →
    Fits m w b → IsFlat w →
    ∃ U V' k', Fits k U k' ∧ IsValleys U ∧ Fits k' V' b ∧ IsPeaks V' ∧
      Below (V ++ w) (U ++ V') 0 := by
  induction w with
  | nil =>
    intro k m b V hf hV hw _
    cases hw
    exact ⟨[], V, k, .nil k, by simp [IsValleys], hf, hV, by simpa using Below.refl V⟩
  | cons p w ih =>
    intro k m b V hf hV hw hflat
    have hflat' : IsFlat w := fun x hx => hflat x (List.mem_cons_of_mem _ hx)
    rcases hflat p List.mem_cons_self with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · cases hw with
      | peak hi hw =>
        obtain ⟨U, V', k', h1, h2, h3, h4, h5⟩ := ih (hf.append (Fits.peak_iff.2 ⟨hi, rfl⟩))
          (isPeaks_append.2 ⟨hV, by simp [IsPeaks]⟩) hw hflat'
        exact ⟨U, V', k', h1, h2, h3, h4, by simpa [List.append_assoc] using h5⟩
    · cases hw with
      | @valley a _ _ _ hi hw =>
        obtain ⟨U₁, V₁, k₁, g1, g2, g3, g4, g5⟩ := exists_push_valley hf hV hi
        obtain ⟨U, V', k', h1, h2, h3, h4, h5⟩ := ih g3 g4 hw hflat'
        refine ⟨U₁ ++ U, V', k', g1.append h1, List.forall_mem_append.2 ⟨g2, h2⟩, h3, h4, ?_⟩
        refine Below.trans (g5.mid [] w (by simp) rfl) ?_
        exact h5.mid U₁ [] (by simp) (by simp)

/-- **A flat word reduces to minima followed by maxima** through no more strands than it has at a
level. -/
theorem exists_turnback_form {a c b : ℕ} {x y : List Piece} (hx : Fits a x c) (hy : Fits c y b)
    (hfx : IsFlat x) (hfy : IsFlat y) :
    ∃ U V k, k ≤ a ∧ k ≤ c ∧ k ≤ b ∧ Fits a U k ∧ IsValleys U ∧ Fits k V b ∧ IsPeaks V ∧
      Below (x ++ y) (U ++ V) 0 := by
  obtain ⟨U₁, V₁, k₁, g1, g2, g3, g4, g5⟩ :=
    exists_push (V := []) (.nil a) (by simp [IsPeaks]) hx hfx
  obtain ⟨U, V, k, h1, h2, h3, h4, h5⟩ := exists_push g3 g4 hy hfy
  have e1 := g1.le_of_isValleys g2
  have e2 := g3.le_of_isPeaks g4
  have e3 := h1.le_of_isValleys h2
  have e4 := h3.le_of_isPeaks h4
  refine ⟨U₁ ++ U, V, k, by omega, by omega, by omega, g1.append h1,
    List.forall_mem_append.2 ⟨g2, h2⟩, h3, h4, ?_⟩
  refine Below.trans (g5.mid [] y (by simp) rfl) ?_
  exact h5.mid U₁ [] (by simp) (by simp)

theorem Smoothed.facts {ps w : List Piece} {j : ℕ} (h : Smoothed ps w j) :
    IsFlat w ∧ j ≤ ps.length ∧ (j = 0 → w = []) ∧
      ∀ a, Fits a ps a → Fits a w a ∧
        (0 < j → ∃ x y c, w = x ++ y ∧ Fits a x c ∧ Fits c y a ∧ c + 2 = a) := by
  induction h with
  | nil =>
    exact ⟨fun x hx => by simp at hx, le_rfl, fun _ => rfl,
      fun a _ => ⟨.nil a, fun h => absurd h (lt_irrefl 0)⟩⟩
  | @skip i ps w j _ ih =>
    refine ⟨ih.1, by simp only [List.length_cons]; omega, ih.2.2.1, fun a ha => ?_⟩
    cases ha with
    | cross hi ha => exact ih.2.2.2 a ha
  | @turn i ps w j _ ih =>
    refine ⟨?_, by simp only [List.length_cons]; omega, fun h => by omega, fun a ha => ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      exacts [Or.inr ⟨i, rfl⟩, Or.inl ⟨i, rfl⟩, ih.1 x hx]
    · cases ha with
      | cross hi ha =>
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have hv : Fits (i + 2 + t) [Piece.valley i] (i + t) :=
          Fits.valley_iff.2 ⟨by omega, by omega⟩
        have hw : Fits (i + t) (Piece.peak i :: w) (i + 2 + t) :=
          .peak (by omega) (by rw [Nat.add_right_comm]; exact (ih.2.2.2 _ ha).1)
        exact ⟨hv.append hw, fun _ => ⟨[.valley i], .peak i :: w, i + t, rfl, hv, hw, by omega⟩⟩

end PlatWord

end KhovanovB
