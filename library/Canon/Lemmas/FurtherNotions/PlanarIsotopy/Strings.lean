/-
Following a string of a tangle from a point of the output disc.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Following a string from the output disc

Every tangle which starts from no strand is isotopic to one in which a given strand at the top is
straight: it either belongs to an arc which is drawn at the end, or comes straight up from a disc
which is drawn at the end.

## Main results

* `FurtherNotions.PlanarIsotopy.hasArc_or_hasDisc`: the two cases.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {a b c d m n p q r k j : ℕ} {i : ι}
  {w w' u v x y y' z : List (Slice ι)}

/-- The tangle `y` under which an arc passes: a minimum with `y` between its legs. -/
def arc (y : List (Slice ι)) : List (Slice ι) :=
  Slice.min 0 :: sh 1 y

/-- The disc `i`, its first `j` strands led around it, all its strands except the first one joined
to strands on its right. -/
def tied (i : ι) (j k : ℕ) : List (Slice ι) :=
  turnBy j [Slice.disc 0 i] ++ maxes 1 k

/-- Isotopic lists of slices stay isotopic with further strands on their sides. -/
theorem IsoIn.sh_of (h : IsoIn X a b w w') {a' b' : ℕ} (ha : p + a ≤ a') (hb : b' + a = b + a') :
    IsoIn X a' b' (sh p w) (sh p w') := by
  have h' := h.shift p (a' - (p + a))
  rwa [show p + a + (a' - (p + a)) = a' by omega,
    show p + b + (a' - (p + a)) = b' by omega] at h'

/-- A tangle under which an arc passes has two strands more at the top. -/
theorem runs_arc (h : Runs X 0 y n) : Runs X 0 (arc y) (n + 2) :=
  ⟨Nat.le_refl 0, h.sh_of (by simp [Slice.inp, Slice.out]) (by simp [Slice.inp, Slice.out])⟩

/-- A slice with a disc adds the strands at the marked points of the disc. -/
theorem runs_disc (X : ι → Colour) (hp : p ≤ a) (i : ι) :
    Runs X a [Slice.disc p i] (a + 2 * (X i).2) :=
  ⟨hp, rfl⟩

/-- A maximum takes two strands away. -/
theorem runs_max (X : ι → Colour) (hp : p ≤ a) : Runs X (a + 2) [Slice.max p] a :=
  ⟨by simpa [Slice.pos, Slice.inp] using hp, rfl⟩

/-- The tied disc with `k + 1` marked points goes from `k` strands to one strand. -/
theorem runs_tied (h : 2 * (X i).2 = k + 1) (j : ℕ) : Runs X k (tied i j k) 1 := by
  have h₁ := ((runs_disc X (Nat.le_refl 0) i).led j).shift 0 k
  have h₂ := runs_maxes (X := X) (Nat.le_refl 1) k
  rw [sh_zero, h] at h₁
  rw [show 0 + (0 + (k + 1)) + k = 1 + 2 * k by omega, show 0 + 0 + k = k by omega] at h₁
  exact h₁.append h₂

/-- Slices which do not meet the first strand are drawn before the disc. -/
theorem Red.append_tied (h : 2 * (X i).2 = k + 1) (j s : ℕ) (z v : List (Slice ι)) :
    Red X (z ++ tied i j k ++ sh (s + 1) v) (z ++ sh (k + s) v ++ tied i j k) := by
  refine Red.at (Red.down_list (runs_tied h j) (p := 0) (q := s + 1) (q' := k + s) (by omega)
    (by omega) v) z [] ?_ ?_ <;> simp

/-- Slices which do not meet the first strand are drawn after the disc. -/
theorem Red.tied_append (h : 2 * (X i).2 = k + 1) (j s : ℕ) (z v : List (Slice ι)) :
    Red X (z ++ sh (k + s) v ++ tied i j k) (z ++ tied i j k ++ sh (s + 1) v) := by
  refine Red.at (Red.up_list (runs_tied h j) (p := 0) (q := k + s) (q' := s + 1) (by omega)
    (by omega) v) z [] ?_ ?_ <;> simp

/-- A tangle `y` inserted in another one is led around. -/
theorem Red.turnBy_insert (hy : Runs X 0 y (j + r)) (q : ℕ) (x : List (Slice ι)) :
    Red X (turnBy (j + q) (x ++ sh q y)) (turnBy j y ++ sh r (turnBy q x)) := by
  have h₁ := Red.turnBy_append X q 0 x y
  have h₂ := Red.up_list hy (p := 0) (q := 0) (q' := j + r) (by omega) (by omega) (turnBy q x)
  rw [Nat.add_zero, sh_zero] at h₁
  rw [sh_zero, sh_zero] at h₂
  rw [turnBy_add]
  exact ((h₁.trans h₂).led j).trans (Red.turnBy_append X j r y (turnBy q x))

/-- Nested zigzags are removed. -/
theorem Red.zigzags (X : ι → Colour) (p n : ℕ) : Red X (mins (p + n) n ++ maxes p n) [] := by
  induction n with
  | zero => exact Red.refl X _
  | succ n ih =>
    have e₁ : (mins (p + (n + 1)) (n + 1) : List (Slice ι)) =
        Slice.min (p + n + 1) :: mins (p + n + 2) n := by
      rw [Nat.add_comm n 1, mins_add, mins_one]
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have e₂ : (maxes p (n + 1) : List (Slice ι)) = Slice.max (p + n) :: maxes p n := by
      rw [maxes_add, maxes_one]; rfl
    rw [e₁, e₂]
    refine (Red.at (Red.up_list (runs_max X (Nat.le_refl 0)) (p := p + n) (q := p + n + 2)
      (q' := p + n) (by omega) (by omega) (mins 0 n)) [Slice.min (p + n + 1)] (maxes p n) ?_
      rfl).trans ((Red.at (Red.zigzag' X (p + n)) [] (mins (p + n) n ++ maxes p n) ?_ rfl).trans ih)
    · simp [sh_mins]
    · simp [sh_mins]

/-- The disc drawn at the end, when the strand comes up from the last slice. -/
theorem Red.tied_disc (h : 2 * (X i).2 = k + 1) (j r : ℕ) (v : List (Slice ι)) :
    Red X (mins 0 k ++ sh (k + r) v ++ tied i j k)
      (turnBy j [Slice.disc 0 i] ++ sh (r + 1) v) := by
  have hd := (runs_disc X (Nat.le_refl 0) i).led j
  rw [h, Nat.zero_add] at hd
  refine (Red.tied_append h j r _ v).trans ?_
  refine (Red.at (Red.up_list hd (p := 0) (q := 0) (q' := k + 1) (by omega) (by omega) (mins 0 k))
    [] (maxes 1 k ++ sh (r + 1) v) ?_ rfl).trans
    (Red.at (Red.zigzags X 1 k) (turnBy j [Slice.disc 0 i]) (sh (r + 1) v) ?_ ?_)
  · simp [tied]
  · simp [sh_mins, Nat.add_comm]
  · simp

/-! ### The two cases -/

/-- The strand `q` at the top of `w` belongs to an arc which is drawn at the end, and the rest of
the tangle has fewer than `N` slices. -/
def HasArc (X : ι → Colour) (b N : ℕ) (w : List (Slice ι)) (q : ℕ) : Prop :=
  ∃ (x y : List (Slice ι)) (m n q₀ : ℕ), Runs X 0 x m ∧ Runs X 0 y n ∧ q₀ ≤ m ∧ m + n + 2 = b ∧
    (q = q₀ ∨ q = q₀ + n + 1) ∧ x.length + y.length < N ∧ IsoIn X 0 b w (x ++ sh q₀ (arc y))

/-- The strand `q` at the top of `w` comes from a disc: when the strands on its left are led around
`w`, the disc may be drawn at the end, with this strand going straight up. -/
def HasDisc (X : ι → Colour) (b : ℕ) (w : List (Slice ι)) (q : ℕ) : Prop :=
  ∃ (i : ι) (j k b' : ℕ) (z : List (Slice ι)), 2 * (X i).2 = k + 1 ∧ j ≤ k ∧ b = b' + 1 ∧
    Runs X 0 z (k + b') ∧ IsoIn X 0 b (turnBy q w) (z ++ tied i j k)

/-- Slices which do not meet the strand coming from a disc. -/
theorem HasDisc.of_isoIn (h : HasDisc X c w q) {q' s : ℕ} (hs : s + 1 ≤ c)
    (hv : Runs X c (sh (s + 1) v) b)
    (hw : IsoIn X 0 b (turnBy q' w') (turnBy q w ++ sh (s + 1) v)) : HasDisc X b w' q' := by
  obtain ⟨i, j, k, c', z, hk, hj, rfl, hz, h⟩ := h
  obtain ⟨b₁, rfl, hv'⟩ := hv.of_shift hs
  have h₁ := h.append_right hv
  have hz' : Runs X 0 (z ++ tied i j k) (c' + 1) :=
    hz.append (by simpa using (runs_tied hk j).sh_of (p := 0) (by omega) (by omega))
  refine ⟨i, j, k, s + b₁, z ++ sh (k + s) v, hk, hj, by omega,
    hz.append (hv'.sh_of (by omega) (by omega)), ?_⟩
  exact (hw.trans h₁).trans (Red.append_tied hk j s z v 0 _ (hz'.append hv)).2

/-- A strand coming from a disc still does so above a slice which does not meet it. -/
theorem HasDisc.concat (h : HasDisc X c w q) {g : Slice ι} {q' : ℕ} (hw : Runs X 0 w c)
    (hg : Runs X c [g] b) (hq : q < c)
    (hq' : (q < g.pos ∧ q' = q) ∨ (g.pos + g.inp ≤ q ∧ q' + g.inp = q + g.out X)) :
    HasDisc X b (w ++ [g]) q' := by
  have hfit := hg.1
  have hb : c - g.inp + g.out X = b := hg.2
  have e : ∀ s, [g.setPos s] = sh s [g.setPos 0] := fun s => by cases g <;> rfl
  have hr : ∀ s, s + 1 + g.inp ≤ c → Runs X c (sh (s + 1) [g.setPos 0]) b := fun s hs => by
    rw [← e]
    refine ⟨by rw [pos_setPos, inp_setPos]; exact hs, ?_⟩
    rw [inp_setPos, out_setPos]
    exact hb
  rcases hq' with ⟨h₁, rfl⟩ | ⟨h₁, h₂⟩
  · obtain ⟨s, hs⟩ : ∃ s, g.pos = q' + (s + 1) := ⟨g.pos - q' - 1, by omega⟩
    refine h.of_isoIn (s := s) (by omega) (hr s (by omega)) ?_
    have h₃ := Red.turnBy_append X q' (s + 1) w [g.setPos 0]
    rw [← hs, ← e, setPos_pos] at h₃
    exact (h₃ 0 _ ((hw.append hg).led _)).2
  · cases g with
    | min p =>
      obtain ⟨d, rfl⟩ : ∃ d, q = d + p := ⟨q - p, (Nat.sub_add_cancel h₁).symm⟩
      obtain ⟨s, rfl⟩ : ∃ s, c = d + (s + 1) := ⟨c - d - 1, by omega⟩
      have h₃ := Red.turnBy_concat (g := Slice.min p) hw fun v hv => Red.turnBy_two_min hv
      refine h.of_isoIn (s := s) (by omega) (hr s (by simp [Slice.inp])) ?_
      rw [show q' = d + (2 + p) by simp only [Slice.inp, Slice.out] at h₂; omega]
      exact (h₃ 0 _ ((hw.append hg).led _)).2
    | disc p i =>
      obtain ⟨d, rfl⟩ : ∃ d, q = d + p := ⟨q - p, (Nat.sub_add_cancel h₁).symm⟩
      obtain ⟨s, rfl⟩ : ∃ s, c = d + (s + 1) := ⟨c - d - 1, by omega⟩
      have h₃ := Red.turnBy_concat (g := Slice.disc p i) hw fun v hv => Red.turnBy_disc hv i
      refine h.of_isoIn (s := s) (by omega) (hr s (by simp [Slice.inp])) ?_
      rw [show q' = d + (2 * (X i).2 + p) by simp only [Slice.inp, Slice.out] at h₂; omega]
      exact (h₃ 0 _ ((hw.append hg).led _)).2
    | max p =>
      simp only [Slice.inp, Slice.out, Slice.pos] at h₁ h₂ hfit hb
      obtain ⟨d, rfl⟩ : ∃ d, q = d + (2 + p) := ⟨q - 2 - p, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, c = d + (s + 1) + 2 := ⟨c - d - 3, by omega⟩
      have h₃ := Red.turnBy_concat_max hw p
      refine h.of_isoIn (s := s) (by omega) (hr s (by simp [Slice.inp])) ?_
      rw [show q' = d + p by omega]
      exact (h₃ 0 _ ((hw.led _).append (hr s (by simp [Slice.inp])))).2.symm

/-- A strand which belongs to an arc drawn at the end still does after an isotopy. -/
theorem HasArc.of_isoIn {N N' : ℕ} (h : HasArc X b N w q) (hN : N ≤ N') (hw : IsoIn X 0 b w' w) :
    HasArc X b N' w' q := by
  obtain ⟨x, y, m, n, q₀, hx, hy, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨x, y, m, n, q₀, hx, hy, h₁, h₂, h₃, h₄.trans_le hN, hw.trans h₅⟩

/-- A strand which comes from a disc drawn at the end still does after an isotopy. -/
theorem HasDisc.congr (h : HasDisc X b w q) (hw : IsoIn X 0 b w' w) : HasDisc X b w' q := by
  obtain ⟨i, j, k, b', z, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨i, j, k, b', z, h₁, h₂, h₃, h₄, (hw.led q).trans h₅⟩

/-- A slice on the left of an arc. -/
theorem hasArc_left {N : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y n) {g : Slice ι} {q₀ q₁ : ℕ}
    (hq₀ : q₀ ≤ m) (hg : g.pos + g.inp ≤ q₀) (hq₁ : q₁ + g.inp = q₀ + g.out X)
    (hN : x.length + y.length < N) (hq : q = q₁ ∨ q = q₁ + n + 1)
    (hb : b + g.inp = m + n + 2 + g.out X) :
    HasArc X b (N + 1) (x ++ sh q₀ (arc y) ++ [g]) q := by
  have hg₁ : Runs X g.inp [g.setPos 0] (g.out X) := by
    refine ⟨by rw [pos_setPos, inp_setPos]; omega, ?_⟩
    rw [inp_setPos, out_setPos]
    show g.inp - g.inp + g.out X = g.out X
    omega
  have e : ∀ s, [g.setPos s] = sh s [g.setPos 0] := fun s => by cases g <;> rfl
  have hg₂ : Runs X m [g] (m - g.inp + g.out X) := ⟨by omega, rfl⟩
  refine ⟨x ++ [g], y, _, n, q₁, hx.append hg₂, hy, by omega, by omega, hq,
    by simp; omega, ?_⟩
  have h : Red X (x ++ sh q₀ (arc y) ++ [g]) (x ++ [g] ++ sh q₁ (arc y)) := by
    refine Red.at (Red.up_list hg₁ (p := g.pos) (q := q₀) (q' := q₁) (by omega) (by omega) (arc y))
      x [] ?_ ?_ <;> rw [← e, setPos_pos] <;> simp
  refine (h 0 b ?_).2
  refine (hx.append ((runs_arc hy).sh_of (b' := m + n + 2) (by omega) (by omega))).append
    ⟨by omega, ?_⟩
  show m + n + 2 - g.inp + g.out X = b
  omega

/-- A slice on the right of an arc. -/
theorem hasArc_right {N : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y n) {g : Slice ι} {q₀ : ℕ}
    (hq₀ : q₀ ≤ m) (hg : q₀ + n + 2 ≤ g.pos) (hg' : g.pos + g.inp ≤ m + n + 2)
    (hN : x.length + y.length < N) (hq : q = q₀ ∨ q = q₀ + n + 1)
    (hb : b + g.inp = m + n + 2 + g.out X) :
    HasArc X b (N + 1) (x ++ sh q₀ (arc y) ++ [g]) q := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hg
  have e : ∀ s, [g.setPos s] = sh s [g.setPos 0] := fun s => by cases g <;> rfl
  have hg₂ : Runs X m [g.setPos (q₀ + s)] (m - g.inp + g.out X) := by
    refine ⟨by rw [pos_setPos, inp_setPos]; omega, ?_⟩
    rw [inp_setPos, out_setPos]; rfl
  refine ⟨x ++ [g.setPos (q₀ + s)], y, _, n, q₀, hx.append hg₂, hy, by omega, by omega, hq,
    by simp; omega, ?_⟩
  have h : Red X (x ++ sh q₀ (arc y) ++ [g]) (x ++ [g.setPos (q₀ + s)] ++ sh q₀ (arc y)) := by
    refine Red.at (Red.down_list (runs_arc hy) (p := q₀) (q := g.pos) (q' := q₀ + s) (by omega)
      (by omega) [g.setPos 0]) x [] ?_ ?_ <;> rw [← e] <;> simp [setPos_pos]
  refine (h 0 b ?_).2
  refine (hx.append ((runs_arc hy).sh_of (b' := m + n + 2) (by omega) (by omega))).append
    ⟨by omega, ?_⟩
  show m + n + 2 - g.inp + g.out X = b
  omega

/-- A slice under an arc. -/
theorem hasArc_inside {N : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y n) {g : Slice ι} {q₀ n' : ℕ}
    (hq₀ : q₀ ≤ m) (hg : q₀ + 1 ≤ g.pos) (hg' : g.pos + g.inp ≤ q₀ + n + 1)
    (hn' : n' + g.inp = n + g.out X)
    (hN : x.length + y.length < N) (hq : q = q₀ ∨ q = q₀ + n' + 1)
    (hb : b = m + n' + 2) :
    HasArc X b (N + 1) (x ++ sh q₀ (arc y) ++ [g]) q := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hg
  have hg₂ : Runs X n [g.setPos s] n' := by
    refine ⟨by rw [pos_setPos, inp_setPos]; omega, ?_⟩
    rw [inp_setPos, out_setPos]
    show n - g.inp + g.out X = n'
    omega
  have e : g = (g.setPos s).shift (q₀ + 1) := by cases g <;> simp_all [Slice.pos, Slice.setPos]
  have e' : x ++ sh q₀ (arc y) ++ [g] = x ++ sh q₀ (arc (y ++ [g.setPos s])) := by
    conv_lhs => rw [e]
    simp [arc, shift_shift]
  exact ⟨x, y ++ [g.setPos s], m, n', q₀, hx, hy.append hg₂, hq₀, hb.symm, hq, by simp; omega,
    e' ▸ IsoIn.refl ..⟩

/-! ### Arcs which are continued by a maximum -/

/-- The right leg of an arc is joined to the strand on its right. -/
theorem Red.arc_max_right (hy : Runs X 0 y n) :
    Red X (arc y ++ [Slice.max (n + 1)]) (sh 1 y) := by
  refine (Red.at (Red.down_list hy (p := 1) (q := n + 1) (q' := 1) (by omega) (by omega)
    [Slice.max 0]) [Slice.min 0] [] ?_ rfl).trans (Red.at (Red.zigzag X 0) [] (sh 1 y) ?_ ?_) <;>
  simp [arc]

/-- The left leg of an arc is joined to the strand on its left. -/
theorem Red.arc_max_left (X : ι → Colour) (y : List (Slice ι)) :
    Red X (sh 1 (arc y) ++ [Slice.max 0]) y := by
  refine (Red.at (Red.up_list (runs_max X (Nat.le_refl 0)) (p := 0) (q := 2) (q' := 0) (by omega)
    (by omega) y) [Slice.min 1] [] ?_ rfl).trans (Red.at (Red.zigzag' X 0) [] y ?_ ?_) <;>
  simp [arc]

/-- The right leg of an arc is joined to the right leg of an arc under it. -/
theorem Red.arc_arc_max (hy : Runs X 0 y n) (m : ℕ) (x : List (Slice ι)) :
    Red X (arc (x ++ sh m (arc y)) ++ [Slice.max (m + n + 2)]) (arc x ++ sh (m + 2) y) := by
  refine (Red.at (Red.down_list hy (p := m + 2) (q := m + n + 2) (q' := m + 2) (by omega)
    (by omega) [Slice.max 0]) (arc x ++ [Slice.min (m + 1)]) [] ?_ rfl).trans
    (Red.at (Red.zigzag X (m + 1)) (arc x) (sh (m + 2) y) ?_ ?_) <;>
  simp [arc, Nat.add_comm, Nat.add_left_comm]

/-- The left leg of an arc is joined to the left leg of an arc under it. -/
theorem Red.turnBy_one_arc (X : ι → Colour) (x y : List (Slice ι)) :
    Red X (turnBy 1 (x ++ arc y)) (arc x ++ y) := by
  refine (Red.at (Red.up_list (runs_max X (Nat.le_refl 0)) (p := 0) (q := 2) (q' := 0) (by omega)
    (by omega) y) (arc x ++ [Slice.min 1]) [] ?_ rfl).trans
    (Red.at (Red.zigzag' X 0) (arc x) y ?_ ?_) <;>
  simp [arc, turnBy, mins, maxes]

/-- The first strand is led to the end and back. -/
theorem Red.arc_turnBy_one (hy : Runs X 0 y (n + 1)) :
    Red X (arc (turnBy 1 y) ++ [Slice.max (n + 1)]) y := by
  refine (Red.at (Red.down_list (runs_max X (Nat.le_refl 0)) (p := 1) (q := n + 1) (q' := n + 3)
      (by omega) (by omega) [Slice.max 0]) ([Slice.min 0, Slice.min 1] ++ sh 2 y) [] ?_
      rfl).trans <|
    (Red.at (Red.down_list hy (p := 2) (q := n + 3) (q' := 2) (by omega) (by omega) [Slice.max 0])
      [Slice.min 0, Slice.min 1] [Slice.max 1] ?_ rfl).trans <|
    (Red.at (Red.zigzag X 1) [Slice.min 0] (sh 2 y ++ [Slice.max 1]) ?_ rfl).trans <|
    (Red.at (Red.down_list (runs_mins (X := X) (Nat.le_refl 0) 1) (p := 0) (q := 2) (q' := 0)
      (by omega) (by omega) y) [] [Slice.max 1] ?_ rfl).trans <|
      Red.at (Red.zigzag X 0) y [] ?_ ?_ <;>
  simp [arc, turnBy, mins, maxes]

/-- Isotopic tangles stay isotopic with an arc passing under them and a maximum on top. -/
theorem IsoIn.arc_concat (h : IsoIn X 0 n y y') (hp : p ≤ n) :
    IsoIn X 0 n (arc y ++ [Slice.max p]) (arc y' ++ [Slice.max p]) := by
  have h₁ : Runs X 0 [Slice.min 0] 2 := ⟨Nat.le_refl 0, rfl⟩
  exact ((h.sh_of (p := 1) (a' := 2) (b' := n + 2) (by omega) (by omega)).append_left h₁
    ).append_right (runs_max X hp)

/-- The right leg of an arc is joined to the last strand under it: the string is followed
further. -/
theorem hasArc_or_hasDisc_of_right {N : ℕ} {q₀ : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y (n + 1))
    (hq₀ : q₀ ≤ m) (hN : x.length + y.length < N) (hb : b = m + n + 1)
    (h : HasArc X (n + 1) y.length y n ∨ HasDisc X (n + 1) y n)
    (hw : IsoIn X 0 b w (x ++ sh q₀ (arc y ++ [Slice.max (n + 1)]))) :
    HasArc X b N w q₀ ∨ HasDisc X b w q₀ := by
  subst hb
  rcases h with ⟨x₁, y₁, m₁, n₁, q₁, hx₁, hy₁, h₁, h₂, h₃, h₄, h₅⟩ | h
  · obtain rfl : q₁ = m₁ := by omega
    refine Or.inl ⟨x ++ sh q₀ y₁, x₁, m + n₁, q₁, q₀, hx.append (hy₁.sh_of (by omega) (by omega)),
      hx₁, by omega, by omega, Or.inl rfl, by simp; omega, hw.trans ?_⟩
    have h₆ := (h₅.arc_concat (Nat.le_refl _)).sh_of (p := q₀) (a' := m) (b' := m + n + 1)
      (by omega) (by omega)
    refine (h₆.append_left hx).trans (Red.trans
      (Red.at ((Red.arc_arc_max hy₁ q₁ x₁).shift q₀) x [] ?_ rfl)
      (Red.at (Red.down_list (runs_arc hx₁) (p := q₀) (q := q₀ + q₁ + 2) (q' := q₀) (by omega)
        (by omega) y₁) x [] ?_ ?_) 0 _ ?_).2
    · rw [show q₁ + n₁ + 2 = n + 1 by omega, List.append_nil]
    · simp [Nat.add_assoc]
    · simp
    · exact (h₆.append_left hx).runs_iff.1 (hx.append
        (((runs_arc hy).append (runs_max X (Nat.le_refl _))).sh_of (by omega) (by omega)))
  · refine Or.inr (h.of_isoIn (s := n) (v := turnBy q₀ x) (by omega)
      ((hx.led q₀).sh_of (by omega) (by omega)) ((hw.led q₀).trans ?_))
    have hT : Runs X 0 (arc y ++ [Slice.max (n + 1)]) (n + 1) :=
      (runs_arc hy).append (runs_max X (Nat.le_refl _))
    have h₁ : IsoIn X 0 (n + 1) (arc y ++ [Slice.max (n + 1)]) (turnBy n y) := by
      have h₂ := (isoIn_turnBy hy).symm
      rw [Nat.add_comm n 1, turnBy_add, Nat.add_comm 1 n] at h₂
      have h₃ := h₂.arc_concat (Nat.le_refl _)
      exact h₃.trans (Red.arc_turnBy_one (hy.led n) 0 _ (h₃.runs_iff.1 hT)).2
    have h₂ := Red.turnBy_insert (j := 0) (r := n + 1) (by rwa [Nat.zero_add]) q₀ x
    rw [Nat.zero_add, turnBy_zero] at h₂
    have h₃ := h₂ 0 (m + n + 1) ((hx.append (hT.sh_of (by omega) (by omega))).led _)
    exact h₃.2.trans (h₁.append_right ((hx.led q₀).sh_of (by omega) (by omega)))

/-- The left leg of an arc is joined to the first strand under it: the string is followed
further. -/
theorem hasArc_or_hasDisc_of_left {N : ℕ} {q₀ : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y (n + 1))
    (hq₀ : q₀ ≤ m) (hN : x.length + y.length < N) (hb : b = m + n + 1)
    (h : HasArc X (n + 1) y.length y 0 ∨ HasDisc X (n + 1) y 0)
    (hw : IsoIn X 0 b w (x ++ sh q₀ (turnBy 1 y))) :
    HasArc X b N w (q₀ + n) ∨ HasDisc X b w (q₀ + n) := by
  subst hb
  rcases h with ⟨x₁, y₁, m₁, n₁, q₁, hx₁, hy₁, h₁, h₂, h₃, h₄, h₅⟩ | h
  · obtain rfl : q₁ = 0 := by omega
    rw [sh_zero] at h₅
    refine Or.inl ⟨x ++ sh q₀ y₁, x₁, m + n₁, m₁, q₀ + n₁,
      hx.append (hy₁.sh_of (by omega) (by omega)),
      hx₁, by omega, by omega, Or.inr (by omega), by simp; omega, hw.trans ?_⟩
    have h₆ := (h₅.led 1).sh_of (p := q₀) (a' := m) (b' := m + n + 1) (by omega) (by omega)
    refine (h₆.append_left hx).trans (Red.trans
      (Red.at ((Red.turnBy_one_arc X x₁ y₁).shift q₀) x [] (by simp) rfl)
      (Red.at (Red.up_list hy₁ (p := q₀) (q := q₀) (q' := q₀ + n₁) (by omega)
        (by omega) (arc x₁)) x [] ?_ ?_) 0 _ ?_).2
    · simp
    · simp
    · exact (h₆.append_left hx).runs_iff.1 (hx.append
        ((hy.led 1).sh_of (by omega) (by omega)))
  · refine Or.inr (h.of_isoIn (s := 0) (v := turnBy q₀ x) (by omega)
      ((hx.led q₀).sh_of (by omega) (by omega)) ((hw.led _).trans ?_))
    have h₂ := Red.turnBy_insert (j := n) (r := 1) (hy.led 1) q₀ x
    rw [← turnBy_add, Nat.add_comm n q₀] at h₂
    have h₃ := h₂ 0 (m + n + 1) ((hx.append ((hy.led 1).sh_of (by omega) (by omega))).led _)
    rw [turnBy_zero]
    exact h₃.2.trans ((isoIn_turnBy hy).append_right ((hx.led q₀).sh_of (by omega) (by omega)))

/-- An arc above which there is a slice that does not meet its legs. -/
theorem HasArc.concat {N : ℕ} {g : Slice ι} {q' : ℕ} (hx : Runs X 0 x m) (hy : Runs X 0 y n)
    {q₀ : ℕ} (hq₀ : q₀ ≤ m) (hN : x.length + y.length < N)
    (hq : q = q₀ ∨ q = q₀ + n + 1) (hg : Runs X (m + n + 2) [g] b)
    (hq' : (q < g.pos ∧ q' = q) ∨ (g.pos + g.inp ≤ q ∧ q' + g.inp = q + g.out X))
    (hp : g.pos + g.inp ≤ q₀ ∨ q₀ + n + 2 ≤ g.pos ∨
      (q₀ + 1 ≤ g.pos ∧ g.pos + g.inp ≤ q₀ + n + 1))
    (hw : IsoIn X 0 (m + n + 2) w (x ++ sh q₀ (arc y))) :
    HasArc X b (N + 1) (w ++ [g]) q' := by
  have hfit := hg.1
  have hb : m + n + 2 - g.inp + g.out X = b := hg.2
  refine HasArc.of_isoIn (N := N + 1) ?_ le_rfl (hw.append_right hg)
  rcases hp with hp | hp | ⟨hp, hp'⟩
  · exact hasArc_left (q₁ := q₀ - g.inp + g.out X) hx hy hq₀ hp (by omega) hN (by omega) (by omega)
  · exact hasArc_right hx hy hq₀ hp hfit hN (by omega) (by omega)
  · exact hasArc_inside (n' := n - g.inp + g.out X) hx hy hq₀ hp hp' (by omega) hN (by omega)
      (by omega)

/-- **Following a string.** A strand at the top of a tangle which starts from no strand belongs to
an arc which can be drawn at the end, or comes straight up from a disc which can be drawn at the
end. -/
theorem hasArc_or_hasDisc (h : Runs X 0 w b) (hq : q < b) :
    HasArc X b w.length w q ∨ HasDisc X b w q := by
  induction hN : w.length using Nat.strong_induction_on generalizing w b q with
  | _ N ih =>
  obtain rfl | ⟨w, g, rfl⟩ := w.eq_nil_or_concat'
  · obtain rfl : 0 = b := h
    exact absurd hq (Nat.not_lt_zero q)
  obtain ⟨c, hw, hg⟩ := h.of_append
  have hfit := hg.1
  have hb : c - g.inp + g.out X = b := hg.2
  rw [List.length_append, List.length_singleton] at hN
  subst hN
  -- the strand comes from the last slice
  by_cases hnew : g.pos ≤ q ∧ q < g.pos + g.out X
  · cases g with
    | min p =>
      have h₁ : p ≤ q := hnew.1
      have h₂ : q < p + 2 := hnew.2
      have hp : p ≤ c := hfit
      refine Or.inl ⟨w, [], c, 0, p, hw, rfl, hp, hb, by omega, by simp, ?_⟩
      simpa [arc] using IsoIn.refl X 0 b _
    | max p => exact absurd hnew.2 (Nat.not_lt.2 hnew.1)
    | disc p i =>
      have h₁ : p ≤ q := hnew.1
      have h₂ : q < p + 2 * (X i).2 := hnew.2
      have hp : p ≤ c := hfit
      have hb : c + 2 * (X i).2 = b := hb
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨r, hr⟩ : ∃ r, 2 * (X i).2 = j + r + 1 := ⟨2 * (X i).2 - j - 1, by omega⟩
      have hz : Runs X 0 (mins 0 (j + r) ++ sh (j + r + r) (turnBy p w)) (j + r + (c + j + r)) :=
        (runs_mins (Nat.le_refl 0) (j + r)).append ((hw.led p).sh_of (by omega) (by omega))
      refine Or.inr ⟨i, j, j + r, c + j + r, _, hr, by omega, by omega, hz, ?_⟩
      have h₃ := Red.turnBy_insert (X := X) (j := j) (r := r + 1) (y := [Slice.disc 0 i])
        (by rw [← Nat.add_assoc, ← hr]; simpa using runs_disc X (Nat.le_refl 0) i) p w
      have h₄ := Red.tied_disc hr j r (turnBy p w)
      have h₅ : Runs X 0 (mins 0 (j + r) ++ sh (j + r + r) (turnBy p w) ++ tied i j (j + r)) b :=
        hz.append (by simpa using (runs_tied hr j).sh_of (p := 0) (by omega) (by omega))
      rw [Nat.add_comm j p] at h₃
      exact (h₃ 0 b (h.led _)).2.trans (h₄ 0 b h₅).2.symm
  -- the strand is older
  obtain ⟨q', hq'c, hq'⟩ : ∃ q' < c,
      (q' < g.pos ∧ q = q') ∨ (g.pos + g.inp ≤ q' ∧ q + g.inp = q' + g.out X) := by
    by_cases h₁ : q < g.pos
    · exact ⟨q, by omega, Or.inl ⟨h₁, rfl⟩⟩
    · exact ⟨q + g.inp - g.out X, by omega, Or.inr ⟨by omega, by omega⟩⟩
  rcases ih _ (Nat.lt_succ_self _) hw hq'c rfl with
    ⟨x, y, m, n, q₀, hx, hy, hq₀, rfl, hqq, hlen, hiso⟩ | hd
  swap
  · exact Or.inr (hd.concat hw hg hq'c hq')
  by_cases hp : g.pos + g.inp ≤ q₀ ∨ q₀ + n + 2 ≤ g.pos ∨
      (q₀ + 1 ≤ g.pos ∧ g.pos + g.inp ≤ q₀ + n + 1)
  · exact Or.inl (HasArc.concat hx hy hq₀ hlen hqq hg hq' hp hiso)
  -- the last slice continues the arc
  cases g with
  | min p => simp only [Slice.pos, Slice.inp] at hp; omega
  | disc p i => simp only [Slice.pos, Slice.inp] at hp; omega
  | max p =>
    simp only [Slice.pos, Slice.inp, Slice.out] at hp hq' hfit hb
    have hw₁ : IsoIn X 0 b (w ++ [Slice.max p]) (x ++ sh q₀ (arc y) ++ [Slice.max p]) :=
      hiso.append_right hg
    have hv₁ := hw₁.runs_iff.1 h
    by_cases h₁ : p = q₀ + n + 1
    · -- the right leg goes on to the right
      subst h₁
      have h₂ : Red X (x ++ sh q₀ (arc y) ++ [Slice.max (q₀ + n + 1)]) (x ++ sh (q₀ + 1) y) := by
        refine Red.at ((Red.arc_max_right hy).shift q₀) x [] ?_ ?_ <;> simp [Nat.add_assoc]
      obtain ⟨hv₂, h₃⟩ := h₂ 0 b hv₁
      have h₄ := hw₁.trans h₃
      have hl : (x ++ sh (q₀ + 1) y).length < w.length + 1 := by simp; omega
      refine (ih _ hl hv₂ (q := q) hq rfl).imp (fun h => h.of_isoIn hl.le h₄) fun h => ?_
      exact h.congr h₄
    by_cases h₁ : p + 1 = q₀
    · -- the left leg goes on to the left
      subst h₁
      have h₂ : Red X (x ++ sh (p + 1) (arc y) ++ [Slice.max p]) (x ++ sh p y) := by
        refine Red.at ((Red.arc_max_left X y).shift p) x [] ?_ ?_ <;> simp
      obtain ⟨hv₂, h₃⟩ := h₂ 0 b hv₁
      have h₄ := hw₁.trans h₃
      have hl : (x ++ sh p y).length < w.length + 1 := by simp; omega
      refine (ih _ hl hv₂ (q := q) hq rfl).imp (fun h => h.of_isoIn hl.le h₄) fun h => ?_
      exact h.congr h₄
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hl : y.length < w.length + 1 := by omega
    by_cases h₁ : p = q₀
    · -- the left leg goes on under the arc
      subst h₁
      obtain rfl : q = p + n := by omega
      have e : x ++ sh p (arc y) ++ [Slice.max p] = x ++ sh p (turnBy 1 y) := by
        simp [arc, turnBy, mins, maxes]
      exact hasArc_or_hasDisc_of_left hx hy hq₀ (by omega) (by omega)
        (ih _ hl hy (Nat.succ_pos n) rfl) (e ▸ hw₁)
    · -- the right leg goes on under the arc
      obtain rfl : p = q₀ + (n + 1) := by omega
      obtain rfl : q = q₀ := by omega
      have e : x ++ sh q (arc y) ++ [Slice.max (q + (n + 1))] =
          x ++ sh q (arc y ++ [Slice.max (n + 1)]) := by simp
      exact hasArc_or_hasDisc_of_right hx hy hq₀ (by omega) (by omega)
        (ih _ hl hy (Nat.lt_succ_self n) rfl) (e ▸ hw₁)

end FurtherNotions.PlanarIsotopy
