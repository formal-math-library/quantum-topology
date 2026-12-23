/-
A closed word of crossings, cups and caps with curls is a plat with curls.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedSlabs
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq

/-!
# A closed word of slabs is a plat

The events of a closed word of slabs, laid down as a plat by `StrandChord.SlicedPlat.eventsWord`,
give a plat word whose slabs have the morphism of the word in the presented ribbon category, as
soon as curls are put at the extrema: a maximum is carried by a slide of a pair to the right of
the live edges, a minimum comes from a slide of a pair to their left, and an extremum with the
wrong direction trades the crossing of its legs for a negative curl.

The induction adds one slab on top of a word that starts at the empty level.  Its state is a
plat with an open top: `n` cups, the letters read upwards, and the caps of the pairs that are
not yet born.

## Main statements

* `Kontsevich.Plat.exists_openPlat`: the open plat of a word from the empty level.
* `Kontsevich.Plat.valid_slabEvents`, `Kontsevich.Plat.isPlatWord_eventsWord`,
  `Kontsevich.Plat.ofWord_twistedSlabs_eq_platSlabs`: the closed case.
-/

open Autonomous.WordCat Braid StrandChord StrandChord.Plat StrandChord.SlicedPlat TangleB
  TangleB.RibbonCat

namespace Kontsevich

namespace Plat

/-! ### Letters read upwards -/

/-- The letters of a slide of a pair from the places `i`, `i + 1` over `k` strands, read
upwards. -/
def slideUp : ℕ → ℕ → List (ℕ × Bool)
  | _, 0 => []
  | i, k + 1 => (i + 1, true) :: (i, true) :: slideUp (i + 1) k

/-- The exchange of the legs of an extremum, read upwards. -/
def flipUp (i : ℕ) (fl : Bool) : List (ℕ × Bool) :=
  if fl then [(i, true)] else []

/-- A letter moved to the right by `j` places. -/
def shiftLetter (j : ℕ) (a : ℕ × Bool) : ℕ × Bool :=
  (j + a.1, a.2)

/-- The letters of a list of events below `m` live edges, read upwards, the places numbered from
the first live edge. -/
def upEvents : List Event → ℕ → List (ℕ × Bool)
  | [], _ => []
  | .cross i b :: l, m => upEvents l m ++ [(i, b)]
  | .cap i fl :: l, m => upEvents l (m + 2) ++ (slideUp i (m - i) ++ flipUp m fl)
  | .cup i fl :: l, m =>
      (upEvents l (m - 2)).map (shiftLetter 2) ++ (flipUp 0 fl ++ slideUp 0 i)

/-- The signs after an exchange of the places `p`, `p + 1`. -/
def swapSigns (X : List Bool) (p : ℕ) : List Bool :=
  X.take p ++ ([X.getD (p + 1) false, X.getD p false] ++ X.drop (p + 2))

/-- The slabs of letters read upwards from the signs `X`. -/
def upSlabs : List Bool → List (ℕ × Bool) → List (Slab RibbonCat.sig)
  | _, [] => []
  | X, a :: u => ⟨X.take a.1, .box (a.2, X.getD a.1 false, X.getD (a.1 + 1) false),
      X.drop (a.1 + 2)⟩ :: upSlabs (swapSigns X a.1) u

/-- The signs above letters read upwards from the signs `X`. -/
def upSigns : List Bool → List (ℕ × Bool) → List Bool
  | X, [] => X
  | X, a :: u => upSigns (swapSigns X a.1) u

/-- The caps with curls that close `k` pairs from the left, `N j` curls on the pair number `j`. -/
def capBlocks : (ℕ → ℤ) → ℕ → List (Slab RibbonCat.sig)
  | _, 0 => []
  | N, k + 1 => twistedSlab (N 0) ⟨[], .cap true, pairWord k⟩ ++ capBlocks (fun j => N (1 + j)) k

variable {X Y : List Bool}

/-- The slabs of a concatenation of letters. -/
theorem upSlabs_append (X : List Bool) (u v : List (ℕ × Bool)) :
    upSlabs X (u ++ v) = upSlabs X u ++ upSlabs (upSigns X u) v := by
  induction u generalizing X with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, upSlabs, upSigns, ih]

/-- The signs above a concatenation of letters. -/
theorem upSigns_append (X : List Bool) (u v : List (ℕ × Bool)) :
    upSigns X (u ++ v) = upSigns (upSigns X u) v := by
  induction u generalizing X with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, upSigns, ih]

/-- A sign right of passive signs. -/
theorem getD_append_add (P X : List Bool) (i : ℕ) :
    (P ++ X).getD (P.length + i) false = X.getD i false := by
  rw [List.getD_append_right P X false (P.length + i) (by omega), Nat.add_sub_cancel_left]

/-- An exchange right of passive signs. -/
theorem swapSigns_append (P X : List Bool) (p : ℕ) :
    swapSigns (P ++ X) (P.length + p) = P ++ swapSigns X p := by
  simp only [swapSigns, Nat.add_assoc, getD_append_add, List.take_append, List.drop_append]
  simp [List.take_of_length_le, List.drop_eq_nil_of_le]

/-- Letters moved to the right of passive signs. -/
theorem upSlabs_shift (P : List Bool) (u : List (ℕ × Bool)) : ∀ X,
    upSlabs (P ++ X) (u.map (shiftLetter P.length)) = (upSlabs X u).map (Slab.addLeft P) ∧
      upSigns (P ++ X) (u.map (shiftLetter P.length)) = P ++ upSigns X u := by
  induction u with
  | nil => intro X; exact ⟨rfl, rfl⟩
  | cons a u ih =>
    intro X
    simp only [List.map_cons, upSlabs, upSigns, shiftLetter, swapSigns_append]
    obtain ⟨h1, h2⟩ := ih (swapSigns X a.1)
    refine ⟨?_, h2⟩
    rw [h1]
    simp only [Nat.add_assoc, getD_append_add]
    simp [Slab.addLeft, List.take_append, List.drop_append, List.take_of_length_le,
      List.drop_eq_nil_of_le]

/-- One letter at a known pair of signs, below more letters. -/
theorem upSlabs_cons (L R : List Bool) (s t b : Bool) (u : List (ℕ × Bool)) :
    upSlabs (L ++ s :: t :: R) ((L.length, b) :: u) =
      ⟨L, .box (b, s, t), R⟩ :: upSlabs (L ++ t :: s :: R) u := by
  simp [upSlabs, swapSigns]

/-- One letter at a known pair of signs. -/
theorem upSlabs_singleton (L R : List Bool) (s t b : Bool) :
    upSlabs (L ++ s :: t :: R) [(L.length, b)] = [⟨L, .box (b, s, t), R⟩] ∧
      upSigns (L ++ s :: t :: R) [(L.length, b)] = L ++ t :: s :: R := by
  simp [upSlabs, upSigns, swapSigns]

/-- One letter right of passive signs, at a known pair of signs. -/
theorem swapSigns_pair (L R : List Bool) (s t : Bool) :
    swapSigns (L ++ s :: t :: R) L.length = L ++ t :: s :: R := by
  simp [swapSigns]

/-- An exchange in range keeps the number of signs. -/
theorem length_swapSigns {X : List Bool} {p : ℕ} (hp : p + 1 < X.length) :
    (swapSigns X p).length = X.length := by
  simp only [swapSigns, List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

/-- Letters in range do not see the signs to the right. -/
theorem upSlabs_addRight (Q : List Bool) (u : List (ℕ × Bool)) : ∀ X : List Bool,
    (∀ a ∈ u, a.1 + 1 < X.length) →
      upSlabs (X ++ Q) u = (upSlabs X u).map (Slab.addRight Q) ∧
        upSigns (X ++ Q) u = upSigns X u ++ Q := by
  induction u with
  | nil => intro X _; exact ⟨rfl, rfl⟩
  | cons a u ih =>
    intro X hu
    have ha := hu a List.mem_cons_self
    have h1 : List.take a.1 (X ++ Q) = List.take a.1 X :=
      List.take_append_of_le_length (by omega)
    have h2 : List.drop (a.1 + 2) (X ++ Q) = List.drop (a.1 + 2) X ++ Q :=
      List.drop_append_of_le_length (by omega)
    have h3 : ∀ q < X.length, (X ++ Q).getD q false = X.getD q false := fun q hq =>
      List.getD_append _ _ _ _ hq
    have h4 : swapSigns (X ++ Q) a.1 = swapSigns X a.1 ++ Q := by
      simp only [swapSigns, h1, h2, h3 a.1 (by omega), h3 (a.1 + 1) ha, List.append_assoc]
    obtain ⟨h5, h6⟩ := ih (swapSigns X a.1)
      fun b hb => by rw [length_swapSigns ha]; exact hu b (List.mem_cons_of_mem _ hb)
    simp only [upSlabs, upSigns, h4, h5, h6, h1, h2, h3 a.1 (by omega), h3 (a.1 + 1) ha,
      List.map_cons, Slab.addRight, and_self]

/-- The letters of a slide are in range. -/
theorem mem_slideUp_lt {a : ℕ × Bool} : ∀ {i k : ℕ}, a ∈ slideUp i k → a.1 + 1 < i + k + 2 := by
  intro i k
  induction k generalizing i with
  | zero => intro h; simp [slideUp] at h
  | succ k ih =>
    intro h
    simp only [slideUp, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · dsimp only; omega
    · dsimp only; omega
    · have := ih h; omega

/-- The letter of an exchange is at its place. -/
theorem eq_of_mem_flipUp {a : ℕ × Bool} {i : ℕ} {fl : Bool} (h : a ∈ flipUp i fl) : a.1 = i := by
  cases fl
  · simp [flipUp] at h
  · simp [flipUp] at h; simp [h]

/-- A slide carries the pair over the strands. -/
theorem upSigns_slideUp (a b : Bool) (T : List Bool) : ∀ L : List Bool,
    upSigns (L ++ a :: b :: T) (slideUp L.length T.length) = L ++ T ++ [a, b] := by
  induction T with
  | nil => intro L; simp [slideUp, upSigns]
  | cons t T ih =>
    intro L
    have e : swapSigns (L ++ a :: b :: t :: T) (L.length + 1) = L ++ a :: t :: b :: T := by
      simpa using swapSigns_pair (L ++ [a]) T b t
    have e' : swapSigns (L ++ a :: t :: b :: T) L.length = L ++ [t] ++ a :: b :: T := by
      simpa using swapSigns_pair L (b :: T) a t
    have h := ih (L ++ [t])
    simp only [List.length_append, List.length_singleton] at h
    simp only [List.length_cons, slideUp, upSigns, e, e', h]
    simp

/-- Passive strands on the left of a slab with curls. -/
theorem twistedSlab_map_addLeft (m : ℤ) (L : List Bool) (s : Slab RibbonCat.sig) :
    (twistedSlab m s).map (Slab.addLeft L) = twistedSlab m (Slab.addLeft L s) := by
  obtain ⟨l, g, r⟩ := s
  cases g <;> simp [twistedSlab, twistSlabs_map_addLeft, Slab.addLeft]

/-- Passive strands on the right of a slab with curls. -/
theorem twistedSlab_map_addRight (m : ℤ) (R : List Bool) (s : Slab RibbonCat.sig) :
    (twistedSlab m s).map (Slab.addRight R) = twistedSlab m (Slab.addRight R s) := by
  obtain ⟨l, g, r⟩ := s
  cases g <;> simp [twistedSlab, twistSlabs_map_addRight, Slab.addRight]

/-- A maximum with curls has the ends of the maximum. -/
theorem isPath_twistedSlab_cap (m : ℤ) (L R : List Bool) (c : Bool) :
    IsPath (S := RibbonCat.sig) (L ++ (!c) :: c :: R) (twistedSlab m ⟨L, .cap c, R⟩) (L ++ R) := by
  simpa [Slab.src, Slab.tgt, Gen.dom, Gen.cod] using isPath_twistedSlab m ⟨L, .cap c, R⟩

/-- The caps with curls lead from the pairs to the empty word. -/
theorem isPath_capBlocks (N : ℕ → ℤ) (k : ℕ) :
    IsPath (S := RibbonCat.sig) (pairWord k) (capBlocks N k) [] := by
  induction k generalizing N with
  | zero => exact rfl
  | succ k ih => exact (isPath_twistedSlab_cap (N 0) [] (pairWord k) true).append (ih _)

/-- A word commutes with caps that close everything to its right. -/
theorem WordEq.exchange_nil {P : List Bool} {W C : List (Slab RibbonCat.sig)} (h : IsPath X W Y)
    (h' : IsPath P C []) :
    WordEq (X ++ P) Y (W.map (Slab.addRight P) ++ C.map (Slab.addLeft Y))
      (C.map (Slab.addLeft X) ++ W) := by
  have e := WordEq.exchange h h'
  rwa [List.append_nil, Slab.addRight_nil, List.map_id] at e

/-! ### The moves of one extremum -/

/-- A cap with curls at the end of a slide is the cap at its start. -/
theorem wordEq_slideUp_cap (c : ℤ) (s : Bool) (T : List Bool) : ∀ L : List Bool,
    WordEq (L ++ (!s) :: s :: T) (L ++ T)
      (upSlabs (L ++ (!s) :: s :: T) (slideUp L.length T.length) ++
        (twistSlabs c (!s) (L ++ T) [s] ++ [⟨L ++ T, .cap s, []⟩]))
      (twistSlabs c (!s) L (s :: T) ++ [⟨L, .cap s, T⟩]) := by
  induction T with
  | nil =>
    intro L
    simp only [List.length_nil, slideUp, upSlabs, List.nil_append, List.append_nil]
    exact .refl ((isPath_twistSlabs c (!s) L [s]).append ⟨rfl, by simp [IsPath, Slab.tgt, Gen.cod]⟩)
  | cons t T ih =>
    intro L
    have h0 := ((wordEq_slide_twist_cap c s t).addRight T).addLeft L
    have h1 := ih (L ++ [t])
    have hp : IsPath (S := sig) (L ++ (!s) :: s :: t :: T) [⟨L ++ [!s], .box (true, s, t), T⟩,
        ⟨L, .box (true, !s, t), s :: T⟩] (L ++ t :: (!s) :: s :: T) := by
      simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]
    simp only [List.map_append, List.map_cons, List.map_nil, twistSlabs_map_addLeft,
      twistSlabs_map_addRight, Slab.addLeft, Slab.addRight, List.cons_append, List.nil_append,
      List.append_nil] at h0
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_singleton] at h1
    have h2 := WordEq.append_left hp h1
    have e : ∀ u, upSlabs (L ++ (!s) :: s :: t :: T) ((L.length + 1, true) :: u) =
        ⟨L ++ [!s], .box (true, s, t), T⟩ :: upSlabs (L ++ (!s) :: t :: s :: T) u := fun u => by
      simpa using upSlabs_cons (L ++ [!s]) T s t true u
    rw [List.length_cons, slideUp, e, upSlabs_cons L (s :: T) (!s) t true]
    simp only [List.cons_append, List.nil_append] at h2 h0 ⊢
    exact h2.trans h0

/-- A cup with curls at the start of a slide is the cup at its end. -/
theorem wordEq_cup_slideUp (c : ℤ) (s : Bool) (T : List Bool) : ∀ L : List Bool,
    WordEq (L ++ T) (L ++ (T ++ [s, !s]))
      (⟨L, .cup s, T⟩ :: twistSlabs c s L ((!s) :: T) ++
        upSlabs (L ++ s :: (!s) :: T) (slideUp L.length T.length))
      (⟨L ++ T, .cup s, []⟩ :: twistSlabs c s (L ++ T) [!s]) := by
  induction T with
  | nil =>
    intro L
    simp only [List.length_nil, slideUp, upSlabs, List.append_nil, List.nil_append]
    exact .refl ⟨by simp [Slab.src, Gen.dom], isPath_twistSlabs c s L [!s]⟩
  | cons t T ih =>
    intro L
    have h0 := ((wordEq_twist_cup_slide c s t).addRight T).addLeft L
    have h1 := ih (L ++ [t])
    simp only [List.map_append, List.map_cons, List.map_nil, twistSlabs_map_addLeft,
      twistSlabs_map_addRight, Slab.addLeft, Slab.addRight, List.cons_append, List.nil_append,
      List.append_nil] at h0
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_singleton] at h1
    have hp : IsPath (S := sig) (L ++ t :: s :: (!s) :: T)
        (upSlabs (L ++ t :: s :: (!s) :: T) (slideUp (L.length + 1) T.length))
        (L ++ t :: (T ++ [s, !s])) := by
      obtain ⟨Z, hZ, hZ'⟩ := isPath_append_iff.1 h1.isPath_left.2
      obtain rfl : Z = L ++ t :: s :: (!s) :: T := by
        have := (isPath_twistSlabs_iff.1 hZ).1
        simpa [Slab.tgt, Gen.cod] using this.symm
      exact hZ'
    have e : ∀ u, upSlabs (L ++ s :: (!s) :: t :: T) ((L.length + 1, true) :: u) =
        ⟨L ++ [s], .box (true, !s, t), T⟩ :: upSlabs (L ++ s :: t :: (!s) :: T) u := fun u => by
      simpa using upSlabs_cons (L ++ [s]) T (!s) t true u
    have h2 := h0.append_right hp
    rw [List.length_cons, slideUp, e, upSlabs_cons L ((!s) :: T) s t true]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h1 h2 ⊢
    exact h2.trans h1

/-- The legs of a maximum are brought to the directions of a plat. -/
theorem wordEq_flip_cap (m : ℤ) (c : Bool) :
    WordEq [!c, c] []
      (upSlabs [!c, c] (flipUp 0 (!c)) ++ twistedSlab m ⟨[], .cap true, []⟩)
      (twistedSlab m ⟨[], .cap c, []⟩) := by
  cases c
  · simpa [flipUp, upSlabs, twistedSlab] using wordEq_cross_twist_cap m
  · exact .refl (isPath_twistedSlab_cap m [] [] true)

/-- The legs of a minimum are brought to the directions of a plat. -/
theorem wordEq_cup_flip (m : ℤ) (c : Bool) :
    WordEq [] [c, !c] (⟨[], .cup false, []⟩ :: upSlabs [false, true] (flipUp 0 c))
      (twistedSlab m ⟨[], .cup c, []⟩) := by
  cases c
  · simpa [flipUp, upSlabs, twistedSlab, twistSlabs] using
      WordEq.refl (show IsPath (S := sig) [] [⟨[], .cup false, []⟩] [false, true] from ⟨rfl, rfl⟩)
  · simpa [flipUp, upSlabs, twistedSlab] using wordEq_cup_cross

/-- The signs above the letters of a maximum. -/
theorem upSigns_cap_event (L R : List Bool) (c : Bool) :
    upSigns (L ++ (!c) :: c :: R)
        (slideUp L.length R.length ++ flipUp (L.length + R.length) (!c)) =
      L ++ R ++ [false, true] := by
  rw [upSigns_append, upSigns_slideUp, ← List.length_append]
  cases c
  · exact swapSigns_pair (L ++ R) [] true false
  · simp [flipUp, upSigns]

/-- The signs above the letters of a minimum. -/
theorem upSigns_cup_event (L R : List Bool) (c : Bool) :
    upSigns ([false, true] ++ (L ++ R)) (flipUp 0 c ++ slideUp 0 L.length) =
      L ++ c :: (!c) :: R := by
  have h1 : upSigns ([false, true] ++ (L ++ R)) (flipUp 0 c) = [c, !c] ++ (L ++ R) := by
    cases c <;> simp [flipUp, upSigns, swapSigns]
  have h2 := (upSlabs_addRight R (slideUp 0 L.length) ([c, !c] ++ L) fun a ha => by
    have := mem_slideUp_lt ha; simp; omega).2
  have h3 := upSigns_slideUp c (!c) L []
  simp only [List.nil_append, List.length_nil] at h3
  rw [upSigns_append, h1, ← List.append_assoc, h2]
  simp [h3]

/-- A maximum, carried by the slide of its event to the right of the live edges, is the maximum
of a plat. -/
theorem wordEq_cap_event (m : ℤ) (L R : List Bool) (c : Bool) :
    WordEq (L ++ (!c) :: c :: R) (L ++ R)
      (upSlabs (L ++ (!c) :: c :: R)
          (slideUp L.length R.length ++ flipUp (L.length + R.length) (!c)) ++
        twistedSlab m ⟨L ++ R, .cap true, []⟩)
      (twistedSlab m ⟨L, .cap c, R⟩) := by
  have h0 := (wordEq_flip_cap m c).addLeft (L ++ R)
  have h1 : WordEq (L ++ (!c) :: c :: R) (L ++ R)
      (upSlabs (L ++ (!c) :: c :: R) (slideUp L.length R.length) ++
        twistedSlab m ⟨L ++ R, .cap c, []⟩)
      (twistedSlab m ⟨L, .cap c, R⟩) :=
    wordEq_slideUp_cap (if c then m else m - 1) c R L
  have hf := (upSlabs_shift (L ++ R) (flipUp 0 (!c)) [!c, c]).1
  rw [show (flipUp 0 (!c)).map (shiftLetter (L ++ R).length) =
      flipUp (L.length + R.length) (!c) by cases c <;> simp [flipUp, shiftLetter]] at hf
  simp only [List.map_append, twistedSlab_map_addLeft, ← hf, Slab.addLeft, List.append_nil] at h0
  obtain ⟨Z, hZ, hZ'⟩ := isPath_append_iff.1 h1.isPath_left
  obtain rfl : Z = L ++ R ++ [!c, c] :=
    isPath_src_unique hZ' (by simpa using isPath_twistedSlab_cap m (L ++ R) [] c)
  have h2 := WordEq.append_left hZ h0
  rw [upSlabs_append, upSigns_slideUp, List.append_assoc]
  exact h2.trans h1

/-- A minimum of a plat, carried by the slide of its event to its place among the live edges. -/
theorem wordEq_cup_event (m : ℤ) (L R : List Bool) (c : Bool) :
    WordEq (L ++ R) (L ++ c :: (!c) :: R)
      ([⟨[], .cup false, L ++ R⟩] ++
        upSlabs ([false, true] ++ (L ++ R)) (flipUp 0 c ++ slideUp 0 L.length))
      (twistedSlab m ⟨L, .cup c, R⟩) := by
  have h0 := (wordEq_cup_flip m c).addRight (L ++ R)
  have h1 := (wordEq_cup_slideUp (if c then -1 else 0) c L []).addRight R
  obtain ⟨hf, hs⟩ := upSlabs_addRight (L ++ R) (flipUp 0 c) [false, true] fun a ha => by
    rw [eq_of_mem_flipUp ha]; simp
  have hs' : upSigns [false, true] (flipUp 0 c) = [c, !c] := by
    cases c <;> simp [flipUp, upSigns, swapSigns]
  obtain ⟨hl, -⟩ := upSlabs_addRight R (slideUp 0 L.length) ([c, !c] ++ L) fun a ha => by
    have := mem_slideUp_lt ha; simp; omega
  simp only [List.map_cons, List.map_append, twistSlabs_map_addRight, Slab.addRight,
    List.nil_append, List.cons_append, List.length_nil, List.append_assoc, twistedSlab,
    ← hf] at h0 h1 hl hf hs ⊢
  rw [← hl] at h1
  rw [upSlabs_append, hs, hs']
  obtain ⟨-, hp⟩ := h1.isPath_left
  obtain ⟨Z, hZ, hZ'⟩ := isPath_append_iff.1 hp
  obtain rfl : Z = c :: (!c) :: (L ++ R) := by
    simpa [Slab.tgt, Gen.cod] using (isPath_twistSlabs_iff.1 hZ).1.symm
  have h2 := h0.append_right hZ'
  simp only [List.cons_append, List.nil_append] at h1 h2 ⊢
  exact h2.trans h1

/-! ### The open plat of a word from the empty level -/

/-- The events of a word with one more slab on top. -/
theorem slabEvents_append_singleton (w : List (Slab RibbonCat.sig)) (s : Slab RibbonCat.sig) :
    slabEvents (w ++ [s]) = eventOfSlab s :: slabEvents w := by
  simp [slabEvents]

/-- One more cup below a plat is born leftmost. -/
theorem cupSlabs_succ (K : ℕ) : cupSlabs (K + 1) = cupSlabs K ++ [cupSlab K] := by
  simp [cupSlabs, List.range_succ]

/-- A word put on top of an open plat goes below its caps. -/
theorem WordEq.onTop {P : List Bool} {A B C F S : List (Slab RibbonCat.sig)}
    (e : WordEq [] X A (B ++ C.map (Slab.addLeft X))) (f : WordEq X Y F S)
    (hB : IsPath [] B (X ++ P)) (hC : IsPath P C []) :
    WordEq [] Y (A ++ S) (B ++ (F.map (Slab.addRight P) ++ C.map (Slab.addLeft Y))) := by
  refine (e.append f.symm).trans ?_
  rw [List.append_assoc]
  exact WordEq.append_left hB (WordEq.exchange_nil f.isPath_left hC).symm

/-- A cup born below an open plat passes the letters on its right. -/
theorem WordEq.cupBelow {K : ℕ} {U : List (Slab RibbonCat.sig)}
    (hU : IsPath (pairWord K) U Y) :
    WordEq [] ([false, true] ++ Y) (cupSlabs (K + 1) ++ U.map (Slab.addLeft [false, true]))
      (cupSlabs K ++ (U ++ [⟨[], .cup false, Y⟩])) := by
  have h := WordEq.exchange
    (show IsPath (S := sig) [] [⟨[], .cup false, []⟩] [false, true] from ⟨rfl, rfl⟩) hU
  rw [Slab.addLeft_nil, List.map_id] at h
  simp only [List.map_cons, List.map_nil, Slab.addRight, List.nil_append] at h
  rw [cupSlabs_succ, List.append_assoc]
  exact WordEq.append_left (isPath_cupSlabs K) h

/-- **The open plat.**  A word from the empty level to the signs `V` with `k` maxima is, with
curls at its extrema, the word of `K` cups, of the letters of its events and of `k` caps to the
right of `V`; its events fit on `K` pairs. -/
theorem exists_openPlat (w : List (Slab RibbonCat.sig)) :
    ∀ V : List Bool, IsPath [] w V → ∀ N : ℕ → ℤ, ∃ K : ℕ,
      2 * K = 2 * numCaps w + V.length ∧
      (∀ d, Valid (d + K) (slabEvents w) d V.length) ∧
      upSigns (pairWord K) (upEvents (slabEvents w) V.length) = V ++ pairWord (numCaps w) ∧
      IsPath [] (cupSlabs K ++ upSlabs (pairWord K) (upEvents (slabEvents w) V.length))
        (V ++ pairWord (numCaps w)) ∧
      WordEq [] V (twistedSlabs N w)
        ((cupSlabs K ++ upSlabs (pairWord K) (upEvents (slabEvents w) V.length)) ++
          (capBlocks N (numCaps w)).map (Slab.addLeft V)) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro V h N
    obtain rfl : [] = V := h
    exact ⟨0, rfl, fun d => ⟨rfl, rfl⟩, rfl, rfl, .refl rfl⟩
  | append_singleton w s ih =>
    intro V h N
    obtain ⟨V₀, hw, rfl, rfl⟩ := isPath_append_iff.1 h
    obtain ⟨K, hK, hV, hsig, hB, he⟩ := ih _ hw fun j => N (numCaps [s] + j)
    have hk := isPath_capBlocks (fun j => N (numCaps [s] + j)) (numCaps w)
    rw [slabEvents_append_singleton, numCaps_append, twistedSlabs_append,
      show twistedSlabs N [s] = twistedSlab (N 0) s from List.append_nil _]
    obtain ⟨L, g, R⟩ := s
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      simp only [Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.length_append, List.length_cons,
        List.cons_append, List.nil_append, numCaps, eventOfSlab, upEvents, Nat.add_zero] at hK hV hsig hB he hk ⊢
      obtain ⟨h1, h2⟩ := upSlabs_singleton L (R ++ pairWord (numCaps w)) s t p
      have hb := upSlabs_append (pairWord K)
        (upEvents (slabEvents w) (L.length + (R.length + 1 + 1))) [(L.length, p)]
      rw [hsig, List.append_assoc, List.cons_append, List.cons_append, h1] at hb
      refine ⟨K, hK, fun d => ⟨by omega, by omega, hV d⟩, ?_, ?_, ?_⟩
      · rw [upSigns_append, hsig, List.append_assoc, List.cons_append, List.cons_append, h2]
        simp
      · rw [hb, ← List.append_assoc]
        exact hB.append ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
      · have hf : IsPath (S := sig) (L ++ s :: t :: R) [⟨L, .box (p, s, t), R⟩]
            (L ++ t :: s :: R) := ⟨rfl, rfl⟩
        have := WordEq.onTop he (.refl hf) hB hk
        rw [hb]
        simpa [twistedSlab, Slab.addRight] using this
    | cap c =>
      simp only [Slab.src, Slab.tgt, Gen.dom, Gen.cod, Equiv.coe_fn_mk, List.length_append,
        List.length_cons, List.cons_append, List.nil_append, numCaps, eventOfSlab, upEvents,
        Nat.zero_add] at hK hV hsig hB he hk ⊢
      have em : L.length + R.length + 2 = L.length + (R.length + 1 + 1) := by omega
      rw [em, Nat.add_sub_cancel_left]
      obtain ⟨h1, h2⟩ := upSlabs_addRight (pairWord (numCaps w))
        (slideUp L.length R.length ++ flipUp (L.length + R.length) (!c))
        (L ++ (!c) :: c :: R) fun a ha => by
          rw [List.length_append, List.length_cons, List.length_cons]
          rcases List.mem_append.1 ha with ha | ha
          · have := mem_slideUp_lt ha; omega
          · rw [eq_of_mem_flipUp ha]; omega
      have hev := wordEq_cap_event (N 0) L R c
      obtain ⟨Z, hU, hZ⟩ := isPath_append_iff.1 hev.isPath_left
      obtain rfl : Z = L ++ R ++ [false, true] :=
        isPath_src_unique hZ (by simpa using isPath_twistedSlab_cap (N 0) (L ++ R) [] true)
      refine ⟨K, by omega, fun d => ⟨by omega, by omega, em ▸ hV d⟩, ?_, ?_, ?_⟩
      · rw [upSigns_append, hsig, h2, upSigns_cap_event]
        simp [pairWord]
      · rw [upSlabs_append, hsig, h1, ← List.append_assoc]
        exact hB.append (by simpa [pairWord] using hU.addRight (pairWord (numCaps w)))
      · have := WordEq.onTop he hev hB hk
        rw [upSlabs_append, hsig, h1]
        simpa [capBlocks, twistedSlab_map_addLeft, twistedSlab_map_addRight, Slab.addLeft,
          Slab.addRight] using this
    | cup c =>
      simp only [Slab.src, Slab.tgt, Gen.dom, Gen.cod, Equiv.coe_fn_mk, List.length_append,
        List.length_cons, List.cons_append, List.nil_append, numCaps, eventOfSlab, upEvents,
        Nat.add_zero, Nat.zero_add] at hK hV hsig hB he hk ⊢
      have em : L.length + (R.length + 1 + 1) - 2 = L.length + R.length := by omega
      rw [em]
      obtain ⟨hs1, hs2⟩ := upSlabs_shift [false, true]
        (upEvents (slabEvents w) (L.length + R.length)) (pairWord K)
      obtain ⟨h1, h2⟩ := upSlabs_addRight (pairWord (numCaps w))
        (flipUp 0 c ++ slideUp 0 L.length) ([false, true] ++ (L ++ R)) fun a ha => by
          simp only [List.length_append, List.length_cons, List.length_nil]
          rcases List.mem_append.1 ha with ha | ha
          · rw [eq_of_mem_flipUp ha]; omega
          · have := mem_slideUp_lt ha; omega
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hs1 hs2
      rw [hsig] at hs2
      have hcons : pairWord (K + 1) = [false, true] ++ pairWord K := rfl
      have hassoc : [false, true] ++ (L ++ R ++ pairWord (numCaps w)) =
          [false, true] ++ (L ++ R) ++ pairWord (numCaps w) := (List.append_assoc _ _ _).symm
      obtain ⟨Z, hcups, hU⟩ := isPath_append_iff.1 hB
      obtain rfl : Z = pairWord K := isPath_tgt_unique hcups (isPath_cupSlabs K)
      have hev := wordEq_cup_event (N 0) L R c
      obtain ⟨-, hS⟩ := hev.isPath_left
      have hS' : IsPath (S := sig) ([false, true] ++ (L ++ R))
          (upSlabs ([false, true] ++ (L ++ R)) (flipUp 0 c ++ slideUp 0 L.length))
          (L ++ c :: (!c) :: R) := by simpa [Slab.tgt, Gen.cod] using hS
      have hB' : IsPath (S := sig) [] (cupSlabs (K + 1) ++
          (upSlabs (pairWord K) (upEvents (slabEvents w) (L.length + R.length))).map
            (Slab.addLeft [false, true])) ([false, true] ++ (L ++ R ++ pairWord (numCaps w))) :=
        (isPath_cupSlabs (K + 1)).append (by rw [hcons]; exact hU.addLeft _)
      refine ⟨K + 1, by omega, fun d => ⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩
      · rw [em, show d + (K + 1) = d + 1 + K by omega]
        exact hV (d + 1)
      · rw [hcons, upSigns_append, hs2, hassoc, h2, upSigns_cup_event]
      · rw [hcons, upSlabs_append, hs2, hassoc, h1, hs1, ← List.append_assoc]
        rw [hassoc] at hB'
        exact hB'.append (hS'.addRight _)
      · have h3 := WordEq.onTop he hev hB hk
        have h4 := WordEq.append_right (WordEq.cupBelow hU).symm
          ((by simpa only [hassoc] using hS'.addRight (pairWord (numCaps w)) :
            IsPath (S := sig) ([false, true] ++ (L ++ R ++ pairWord (numCaps w))) _ _).append
              (hk.addLeft (L ++ c :: (!c) :: R)))
        rw [hcons, upSlabs_append, hs2, hassoc, h1, hs1]
        simp only [List.map_cons, Slab.addRight, List.append_assoc, List.cons_append,
          List.nil_append, List.append_nil] at h3 h4 ⊢
        exact h3.trans h4

/-! ### The closed case -/

/-- A letter of a word, as a natural number with its exponent. -/
def natLetter {N : ℕ} (a : Fin (N - 1) × Bool) : ℕ × Bool :=
  ((a.1 : ℕ), a.2)

/-- The slabs of a word are the slabs of its letters read upwards. -/
theorem letterSlabs_eq {n : ℕ} (W : List (Fin (2 * n - 1) × Bool)) :
    letterSlabs W = upSlabs (pairWord n) (W.map natLetter).reverse ∧
      strandSigns W = upSigns (pairWord n) (W.map natLetter).reverse := by
  induction W with
  | nil => exact ⟨rfl, strandSigns_nil⟩
  | cons a W ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.reverse_cons, upSlabs_append, upSigns_append, ← h1, ← h2,
      letterSlabs]
    exact ⟨rfl, strandSigns_cons a W⟩

/-- A slide in range, read upwards. -/
theorem reverse_map_slideWord {N : ℕ} (k : ℕ) : ∀ i : ℕ, i + k + 1 < N →
    ((slideWord N i k).map natLetter).reverse = slideUp i k := by
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    simp [slideWord, slideUp, ih (i + 1) (by omega), letterWord,
      show i < N - 1 by omega, show i + 1 < N - 1 by omega, natLetter]

/-- An exchange in range, read upwards. -/
theorem reverse_map_flipWord {N : ℕ} (i : ℕ) (fl : Bool) (hi : i + 1 < N) :
    ((flipWord N i fl).map natLetter).reverse = flipUp i fl := by
  cases fl <;> simp [flipWord, flipUp, letterWord, show i < N - 1 by omega, natLetter]

/-- A slide moved to the right. -/
theorem map_shift_slideUp (j k : ℕ) : ∀ i : ℕ,
    (slideUp i k).map (shiftLetter j) = slideUp (j + i) k := by
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; simp [slideUp, ih, shiftLetter, Nat.add_assoc]

/-- An exchange moved to the right. -/
theorem map_shift_flipUp (i j : ℕ) (fl : Bool) :
    (flipUp i fl).map (shiftLetter j) = flipUp (j + i) fl := by
  cases fl <;> simp [flipUp, shiftLetter]

/-- The word of valid events, read upwards. -/
theorem reverse_map_eventsWord {n : ℕ} (l : List Event) : ∀ d m : ℕ, Valid n l d m →
    ((eventsWord (2 * n) l d m).map natLetter).reverse =
      (upEvents l m).map (shiftLetter (2 * d)) := by
  induction l with
  | nil => intro d m _; rfl
  | cons e l ih =>
    intro d m hl
    cases e with
    | cross i b =>
      obtain ⟨h1, h2, h3⟩ := hl
      simp [eventsWord, eventWord, Event.next, upEvents, ih d m h3, letterWord,
        show 2 * d + i < 2 * n - 1 by omega, natLetter, shiftLetter]
    | cap i fl =>
      obtain ⟨h1, h2, h3⟩ := hl
      simp [eventsWord, eventWord, Event.next, upEvents, ih d (m + 2) h3,
        reverse_map_slideWord (m - i) (2 * d + i) (by omega : 2 * d + i + (m - i) + 1 < 2 * n),
        reverse_map_flipWord (2 * d + m) fl (by omega : 2 * d + m + 1 < 2 * n),
        map_shift_slideUp, map_shift_flipUp, List.append_assoc]
    | cup i fl =>
      obtain ⟨h1, h2, h3⟩ := hl
      simp [eventsWord, eventWord, Event.next, upEvents, ih (d + 1) (m - 2) h3,
        reverse_map_slideWord i (2 * d) (by omega : 2 * d + i + 1 < 2 * n),
        reverse_map_flipWord (2 * d) fl (by omega : 2 * d + 1 < 2 * n),
        shiftLetter, map_shift_slideUp, map_shift_flipUp, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc]

/-- The events of a closed word fit on the pairs of its maxima. -/
theorem valid_slabEvents {w : List (Slab RibbonCat.sig)} (h : IsPath [] w []) :
    Valid (numCaps w) (slabEvents w) 0 0 := by
  obtain ⟨K, hK, hV, -, -, -⟩ := exists_openPlat w [] h 0
  obtain rfl : K = numCaps w := by simpa using hK
  simpa using hV 0

/-- The letters of the events of a closed word, read upwards. -/
theorem reverse_map_eventsWord_slabEvents {w : List (Slab RibbonCat.sig)} (h : IsPath [] w []) :
    ((eventsWord (2 * numCaps w) (slabEvents w) 0 0).map natLetter).reverse =
      upEvents (slabEvents w) 0 := by
  rw [reverse_map_eventsWord _ 0 0 (valid_slabEvents h),
    show shiftLetter (2 * 0) = id by funext a; simp [shiftLetter], List.map_id]

/-- **The word of a closed diagram is a plat word.** -/
theorem isPlatWord_eventsWord {w : List (Slab RibbonCat.sig)} (h : IsPath [] w []) :
    IsPlatWord (eventsWord (2 * numCaps w) (slabEvents w) 0 0) := by
  obtain ⟨K, hK, -, hsig, -, -⟩ := exists_openPlat w [] h 0
  obtain rfl : K = numCaps w := by simpa using hK
  set W := eventsWord (2 * numCaps w) (slabEvents w) 0 0 with hW
  have hs : strandSigns W = strandSigns ([] : List (Fin (2 * numCaps w - 1) × Bool)) := by
    rw [(letterSlabs_eq W).2, hW, reverse_map_eventsWord_slabEvents h, strandSigns_nil]
    simpa using hsig
  intro j
  have e := congrFun (List.ofFn_injective hs)
    (BraidGroup.toPerm (2 * numCaps w) (BraidGroup.mk _ (FreeGroup.mk W)) j)
  rw [strandPerm_nil] at e
  simp only [platSign, isUp, Equiv.Perm.one_apply, strandPerm_eq_toPerm_inv,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, Bool.not_inj_iff] at e
  have := decide_eq_decide.1 e
  omega

/-- The curls of a plat sit on its caps. -/
theorem twistedSlabs_capSlabs : ∀ (n : ℕ) (M N : ℕ → ℤ), (∀ j < n, M j = N (n - 1 - j)) →
    twistedSlabs M (capSlabs n) = capBlocks N n ∧ numCaps (capSlabs n) = n := by
  intro n
  induction n with
  | zero => intro M N _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro M N hMN
    obtain ⟨h1, h2⟩ := ih M (fun j => N (1 + j)) fun j hj => by
      rw [hMN j (by omega)]; congr 1; omega
    have e : capSlabs (n + 1) = capSlab n :: capSlabs n := by
      simp [capSlabs, List.range_succ]
    rw [e]
    refine ⟨?_, by simp [numCaps, capSlab, h2]⟩
    rw [twistedSlabs, h2, hMN n (by omega), show n + 1 - 1 - n = 0 by omega, h1]
    rfl

/-- Cups of a plat carry no curls. -/
theorem twistedSlabs_cupSlabs (n : ℕ) : ∀ M : ℕ → ℤ,
    twistedSlabs M (cupSlabs n) = cupSlabs n ∧ numCaps (cupSlabs n) = 0 := by
  induction n with
  | zero => intro M; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro M
    rw [cupSlabs_succ, twistedSlabs_append, numCaps_append, (ih _).1, (ih M).2]
    exact ⟨by simp [twistedSlabs, twistedSlab, cupSlab, twistSlabs], rfl⟩

/-- Letters carry no curls. -/
theorem twistedSlabs_upSlabs (u : List (ℕ × Bool)) : ∀ (X : List Bool) (M : ℕ → ℤ),
    twistedSlabs M (upSlabs X u) = upSlabs X u ∧ numCaps (upSlabs X u) = 0 := by
  induction u with
  | nil => intro X M; exact ⟨rfl, rfl⟩
  | cons a u ih =>
    intro X M
    simp [upSlabs, twistedSlabs, twistedSlab, numCaps, (ih _ M).1, (ih _ M).2]

/-- **A closed word of slabs is a plat.**  With `N j` curls below the maximum number `j` and a
negative curl at every extremum passed in the wrong direction, the morphism of a closed word is
the morphism of the plat of its events with the curls on its caps. -/
theorem ofWord_twistedSlabs_eq_platSlabs {w : List (Slab RibbonCat.sig)} (h : IsPath [] w [])
    (N : ℕ → ℤ) (h₁ : IsPath [] (twistedSlabs N w) [])
    (h₂ : IsPath [] (twistedSlabs (fun j => N (numCaps w - 1 - j))
      (platSlabs (eventsWord (2 * numCaps w) (slabEvents w) 0 0))) []) :
    ofWord _ h₁ = ofWord _ h₂ := by
  obtain ⟨K, hK, -, -, -, he⟩ := exists_openPlat w [] h N
  obtain rfl : K = numCaps w := by simpa using hK
  set W := eventsWord (2 * numCaps w) (slabEvents w) 0 0 with hW
  have e : twistedSlabs (fun j => N (numCaps w - 1 - j)) (platSlabs W) =
      (cupSlabs (numCaps w) ++ upSlabs (pairWord (numCaps w)) (upEvents (slabEvents w) 0)) ++
        (capBlocks N (numCaps w)).map (Slab.addLeft []) := by
    rw [platSlabs, twistedSlabs_append, (twistedSlabs_cupSlabs _ _).1, twistedSlabs_append,
      (letterSlabs_eq W).1, (twistedSlabs_upSlabs _ _ _).1, hW,
      reverse_map_eventsWord_slabEvents h,
      (twistedSlabs_capSlabs _ _ N fun j _ => rfl).1, Slab.addLeft_nil, List.map_id,
      List.append_assoc]
  obtain ⟨g₁, g₂, hg⟩ := he
  rw [ofWord_congr rfl h₁ g₁, ofWord_congr e h₂ g₂]
  exact hg

end Plat

end Kontsevich
