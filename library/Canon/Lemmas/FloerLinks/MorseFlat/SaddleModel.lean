/-
The levels of the flat piece of a saddle as curves that meet each line of a tilted family twice.
-/
import Canon.Lemmas.FloerLinks.Picture.Chart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The levels of a saddle on a square

Two pairs of chords join four points of a circle to the corners of a square.  The level at the
number `c` of the saddle on the square consists of the chords, of the upper and lower sides where
the height is at most `c`, the other sides where it is at least `c`, and the places inside with
height `c`.  After a tilt of the plane that fixes all outside the disc every level meets each
horizontal line at most twice, the two points being given by one continuous function of the number
and the line.

## Main definitions

* `FloerLinks.MorseFlat.SquareInDisc`: the data.
* `FloerLinks.MorseFlat.SquareInDisc.level`: the level.
* `FloerLinks.MorseFlat.SquareInDisc.tiltHeight`: the tilted second coordinate.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.exists_branch`: the level in tilted coordinates.
* `FloerLinks.MorseFlat.SquareInDisc.exists_tilt`: the tilt is an isotopy of the plane.
-/

open Set FoamCat

noncomputable section

namespace FloerLinks.MorseFlat

/-- A square about the origin and four points of a circle about it, one beyond each corner. -/
structure SquareInDisc where
  /-- Half a side of the square. -/
  lam : ℝ
  /-- The first coordinate of the point beyond the first corner. -/
  u : ℝ
  /-- Its second coordinate. -/
  v : ℝ
  /-- The radius of the circle. -/
  r : ℝ
  /-- The square is not a point. -/
  lam_pos : 0 < lam
  /-- It is small. -/
  two_lam_le : 2 * lam ≤ u
  /-- The point is above the diagonal. -/
  u_le : u ≤ v
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The point is on the circle. -/
  sq_add_sq : u ^ 2 + v ^ 2 = r ^ 2

/-- The height of the saddle on the square. -/
def fanHeight (p : ℝ × ℝ) : ℝ := |p.1 + p.2| / 2 - |p.1 - p.2| / 2

theorem fanHeight_neg (p : ℝ × ℝ) : fanHeight (-p) = fanHeight p := by
  rw [fanHeight, fanHeight, Prod.fst_neg, Prod.snd_neg,
    show -p.1 + -p.2 = -(p.1 + p.2) by ring, show -p.1 - -p.2 = -(p.1 - p.2) by ring, abs_neg,
    abs_neg]

/-- The unbounded tilt of a square. -/
def squareBend (p : ℝ × ℝ) : ℝ := p.1 - 2 * max (-|p.2|) (min |p.2| p.1)

theorem squareBend_neg (p : ℝ × ℝ) : squareBend (-p) = -squareBend p := by
  simp only [squareBend, Prod.fst_neg, Prod.snd_neg, abs_neg, max_def, min_def]
  split_ifs <;> linarith [abs_nonneg p.2]

theorem abs_squareBend_le (p : ℝ × ℝ) : |squareBend p| ≤ |p.1| + 2 * |p.2| := by
  have h : |max (-|p.2|) (min |p.2| p.1)| ≤ |p.2| :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg p.2]) (min_le_left _ _)⟩
  rw [squareBend, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_two]
  linarith

theorem abs_squareBend_sub_le (p q : ℝ × ℝ) :
    |squareBend p - squareBend q| ≤ 3 * (|p.1 - q.1| + |p.2 - q.2|) := by
  have h : |max (-|p.2|) (min |p.2| p.1) - max (-|q.2|) (min |q.2| q.1)| ≤
      max |p.2 - q.2| |p.1 - q.1| := by
    have hy := abs_abs_sub_abs_le_abs_sub p.2 q.2
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [neg_sub_neg, abs_sub_comm]
      exact hy.trans (le_max_left _ _)
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max hy le_rfl)
  have h' := h.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [squareBend, squareBend]
  rw [abs_le] at h' ⊢
  constructor <;>
    linarith [le_abs_self (p.1 - q.1), neg_abs_le (p.1 - q.1), abs_nonneg (p.2 - q.2)]

namespace SquareInDisc

variable (S : SquareInDisc)

theorem bounds : 0 < S.u ∧ 0 < S.v ∧ S.lam < S.u ∧ S.lam < S.v ∧ 2 * S.lam ≤ S.r ∧ S.v ≤ S.r := by
  have h1 := S.lam_pos
  have h2 := S.two_lam_le
  have h3 := S.u_le
  have h4 := S.r_pos
  have h5 := S.sq_add_sq
  have hv : S.v ≤ S.r := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hv⟩

/-- How far a point may still be tilted. -/
def room (p : ℝ × ℝ) : ℝ := 6 * max 0 (S.r - ‖(⟨p.1, p.2⟩ : ℂ)‖)

theorem room_nonneg (p : ℝ × ℝ) : 0 ≤ S.room p := mul_nonneg (by norm_num) (le_max_left _ _)

theorem abs_room_sub_le (p q : ℝ × ℝ) :
    |S.room p - S.room q| ≤ 6 * (|p.1 - q.1| + |p.2 - q.2|) := by
  rw [room, room, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    simp

theorem room_neg (p : ℝ × ℝ) : S.room (-p) = S.room p := by
  rw [room, room, show (⟨(-p).1, (-p).2⟩ : ℂ) = -⟨p.1, p.2⟩ from rfl, norm_neg]

theorem room_eq_zero {p : ℝ × ℝ} (h : S.r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : S.room p = 0 := by
  have hn : S.r ≤ ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]
    exact Real.le_sqrt_of_sq_le (by linarith [sq p.1, sq p.2])
  rw [room, max_eq_left (by linarith), mul_zero]

/-- The tilt, cut off to the disc. -/
def bend (p : ℝ × ℝ) : ℝ := max (-S.room p) (min (S.room p) (squareBend p))

/-- The tilted second coordinate. -/
def tiltHeight (p : ℝ × ℝ) : ℝ := p.2 + S.bend p / 16

theorem abs_bend_sub_le (p q : ℝ × ℝ) :
    |S.bend p - S.bend q| ≤ 6 * (|p.1 - q.1| + |p.2 - q.2|) := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [neg_sub_neg, abs_sub_comm]
    exact S.abs_room_sub_le p q
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (S.abs_room_sub_le p q) ?_)
    linarith [abs_squareBend_sub_le p q, abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]

theorem continuous_tiltHeight : Continuous S.tiltHeight := by
  unfold tiltHeight bend room squareBend
  have h : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  fun_prop

theorem bend_eq_zero {p : ℝ × ℝ} (h : S.r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : S.bend p = 0 := by
  simp [bend, S.room_eq_zero h, neg_zero]

theorem tiltHeight_neg (p : ℝ × ℝ) : S.tiltHeight (-p) = -S.tiltHeight p := by
  have h : S.bend (-p) = -S.bend p := by
    rw [bend, bend, S.room_neg, squareBend_neg]
    simp only [max_def, min_def]
    split_ifs <;> linarith [S.room_nonneg p]
  rw [tiltHeight, tiltHeight, h, Prod.snd_neg]
  ring

/-- On the square the tilt is not cut off. -/
theorem bend_of_square {p : ℝ × ℝ} (h₁ : |p.1| ≤ S.lam) (h₂ : |p.2| ≤ S.lam) :
    S.bend p = squareBend p := by
  have h5 : 2 * S.lam ≤ S.r := S.bounds.2.2.2.2.1
  have hl := S.lam_pos
  have hn : ‖(⟨p.1, p.2⟩ : ℂ)‖ ≤ 3 / 2 * S.lam := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_left (by linarith)]
    nlinarith [abs_le.1 h₁, abs_le.1 h₂]
  have hroom : 3 * S.lam ≤ S.room p := by
    have := le_max_right (0 : ℝ) (S.r - ‖(⟨p.1, p.2⟩ : ℂ)‖)
    rw [room]
    linarith
  have hb := abs_le.1 ((abs_squareBend_le p).trans (by linarith : |p.1| + 2 * |p.2| ≤ S.room p))
  rw [bend, min_eq_right hb.2, max_eq_right hb.1]

/-- The tilt is an isotopy of the plane. -/
theorem exists_tilt : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = (p.1, S.tiltHeight p) := by
  have hu : LipschitzWith (3 / 4) fun p : ℝ × ℝ => ((0 : ℝ), S.bend p / 16) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 16), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have := S.abs_bend_sub_le p q
    push_cast
    linarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]
  obtain ⟨ψ, hψ⟩ := Picture.exists_planeIsotopy_of_lipschitz hu (by norm_num)
  exact ⟨ψ, fun p => by rw [hψ]; simp [tiltHeight, Prod.ext_iff]⟩

theorem eq_of_tiltHeight_eq {p q : ℝ × ℝ} (h₁ : p.1 = q.1) (h₂ : S.tiltHeight p = S.tiltHeight q) :
    p = q := by
  obtain ⟨ψ, hψ⟩ := S.exists_tilt
  exact (ψ.toFun 1).injective (by rw [hψ, hψ, h₁, h₂])

/-- The four points of the circle, the first beyond the first corner. -/
def rimPoint : Fin 4 → ℝ × ℝ := ![(S.u, S.v), (-S.u, S.v), (-S.u, -S.v), (S.u, -S.v)]

/-- The corners of the square, in the order of the points of the circle. -/
def squareCorner : Fin 4 → ℝ × ℝ :=
  ![(S.lam, S.lam), (-S.lam, S.lam), (-S.lam, -S.lam), (S.lam, -S.lam)]

/-- The four chords. -/
def chords : Set (ℝ × ℝ) := ⋃ j, segment ℝ (S.rimPoint j) (S.squareCorner j)

/-- The upper and the lower side. -/
def levelSides : Set (ℝ × ℝ) := {p | |p.1| ≤ S.lam ∧ |p.2| = S.lam}

/-- The right and the left side. -/
def uprightSides : Set (ℝ × ℝ) := {p | |p.2| ≤ S.lam ∧ |p.1| = S.lam}

/-- The square. -/
def square : Set (ℝ × ℝ) := {p | |p.1| ≤ S.lam ∧ |p.2| ≤ S.lam}

/-- The level of the saddle at the number `c`. -/
def level (c : ℝ) : Set (ℝ × ℝ) :=
  S.chords ∪ {p ∈ S.levelSides | fanHeight p ≤ c} ∪ {p ∈ S.uprightSides | c ≤ fanHeight p} ∪
    {p ∈ S.square | fanHeight p = c}

theorem neg_mem_chords {p : ℝ × ℝ} (h : p ∈ S.chords) : -p ∈ S.chords := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  refine mem_iUnion.2 ⟨j + 2, ?_⟩
  have e : S.rimPoint (j + 2) = -S.rimPoint j ∧ S.squareCorner (j + 2) = -S.squareCorner j := by
    fin_cases j <;> simp [rimPoint, squareCorner]
  rw [segment_eq_image, mem_image] at hj ⊢
  obtain ⟨θ, hθ, rfl⟩ := hj
  exact ⟨θ, hθ, by rw [e.1, e.2]; module⟩

theorem neg_mem_level {c : ℝ} {p : ℝ × ℝ} (h : p ∈ S.level c) : -p ∈ S.level c := by
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (S.neg_mem_chords h)))
  · exact .inl (.inl (.inr (by simpa [levelSides, fanHeight_neg] using h)))
  · exact .inl (.inr (by simpa [uprightSides, fanHeight_neg] using h))
  · exact .inr (by simpa [square, fanHeight_neg] using h)

/-- The nodes of the right branch of the level. -/
def node (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (S.u, S.v)
  | 1 => (S.lam, S.lam)
  | 2 => (S.lam, c)
  | 3 => (|c|, c)
  | 4 => (-c, -|c|)
  | 5 => (-c, -S.lam)
  | 6 => (S.lam, -S.lam)
  | _ => (S.u, -S.v)

/-- The right branch of the level, run through from the top. -/
def path (c s : ℝ) : ℝ × ℝ :=
  S.node c 0 + ∑ i ∈ Finset.range 7, max 0 (min 1 (s - i)) • (S.node c (i + 1) - S.node c i)

theorem continuous_node (i : ℕ) : Continuous fun c => S.node c i := by
  unfold node
  split <;> fun_prop

theorem continuous_path : Continuous fun x : ℝ × ℝ => S.path x.1 x.2 := by
  unfold path
  exact ((S.continuous_node 0).comp continuous_fst).add
    (continuous_finsetSum _ fun i _ => (continuous_const.max (continuous_const.min
      (continuous_snd.sub continuous_const))).smul
        (((S.continuous_node (i + 1)).comp continuous_fst).sub
          ((S.continuous_node i).comp continuous_fst)))

theorem path_eq_lineMap (c : ℝ) {n : ℕ} (hn : n < 7) {s : ℝ} (h₀ : (n : ℝ) ≤ s)
    (h₁ : s ≤ n + 1) :
    S.path c s = AffineMap.lineMap (S.node c n) (S.node c (n + 1)) (s - n) := by
  have e : ∀ i ∈ Finset.range 7, max 0 (min 1 (s - i)) • (S.node c (i + 1) - S.node c i) =
      (if i < n then S.node c (i + 1) - S.node c i else 0) +
        if i = n then (s - n) • (S.node c (n + 1) - S.node c n) else 0 := fun i _ => by
    rcases lt_trichotomy i n with h | rfl | h
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
      simp [h, h.ne, min_eq_left (show (1 : ℝ) ≤ s - i by linarith)]
    · simp [min_eq_right (show s - i ≤ (1 : ℝ) by linarith),
        max_eq_right (show 0 ≤ s - i by linarith)]
    · have : (n : ℝ) + 1 ≤ i := by exact_mod_cast h
      simp [h.not_gt, h.ne', min_eq_right (show s - i ≤ (1 : ℝ) by linarith),
        max_eq_left (show s - i ≤ (0 : ℝ) by linarith)]
  rw [path, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' _ n,
    if_pos (Finset.mem_range.2 hn), ← Finset.sum_filter,
    show (Finset.range 7).filter (· < n) = Finset.range n by ext; simp; omega,
    Finset.sum_range_sub (S.node c), AffineMap.lineMap_apply_module']
  abel

/-- The points of the right branch. -/
def branch (c : ℝ) : Set (ℝ × ℝ) := S.path c '' Icc 0 7

theorem mem_branch_iff {c : ℝ} {p : ℝ × ℝ} :
    p ∈ S.branch c ↔ ∃ n < 7, p ∈ segment ℝ (S.node c n) (S.node c (n + 1)) := by
  simp only [branch, mem_image, segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, ⟨h₀, h₁⟩, rfl⟩
    rcases h₁.eq_or_lt with rfl | h
    · exact ⟨6, by norm_num, 1, by norm_num, by
        rw [S.path_eq_lineMap c (n := 6) (by norm_num) (by norm_num) (by norm_num)]
        norm_num⟩
    have hn : ⌊s⌋₊ < 7 := (Nat.floor_lt h₀).2 (by exact_mod_cast h)
    refine ⟨⌊s⌋₊, hn, s - ⌊s⌋₊, ⟨?_, ?_⟩,
      (S.path_eq_lineMap c hn (Nat.floor_le h₀) (Nat.lt_floor_add_one s).le).symm⟩
    · linarith [Nat.floor_le h₀]
    · linarith [Nat.lt_floor_add_one s]
  · rintro ⟨n, hn, θ, hθ, rfl⟩
    have h7 : (n : ℝ) + 1 ≤ 7 := by exact_mod_cast hn
    exact ⟨n + θ, ⟨by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) n], by linarith [hθ.2]⟩, by
      rw [S.path_eq_lineMap c hn (by linarith [hθ.1]) (by linarith [hθ.2]), add_sub_cancel_left]⟩

/-- The first point is the second or higher in the tilted coordinate. -/
def Descends (p q : ℝ × ℝ) : Prop := p = q ∨ S.tiltHeight q < S.tiltHeight p

theorem Descends.trans {p q t : ℝ × ℝ} (h : S.Descends p q) (h' : S.Descends q t) :
    S.Descends p t := by
  rcases h with rfl | h
  · exact h'
  rcases h' with rfl | h'
  · exact .inr h
  · exact .inr (h'.trans h)

variable {c : ℝ}

theorem descends_segment (hc : |c| ≤ S.lam) {n : ℕ} (hn : n < 7) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    S.Descends (AffineMap.lineMap (S.node c n) (S.node c (n + 1)) a)
      (AffineMap.lineMap (S.node c n) (S.node c (n + 1)) b) := by
  obtain ⟨hu, hv, hlu, hlv, -, -⟩ := S.bounds
  rcases hab.eq_or_lt with rfl | hab
  · exact .inl rfl
  by_cases hnd : S.node c n = S.node c (n + 1)
  · exact .inl (by simp [hnd])
  refine .inr ?_
  set A := S.node c n with hA
  set B := S.node c (n + 1) with hB
  set p := AffineMap.lineMap A B a with hp
  set q := AffineMap.lineMap A B b with hq
  have e₁ : q.1 - p.1 = (b - a) * (B.1 - A.1) := by
    simp [hp, hq, AffineMap.lineMap_apply_module]; ring
  have e₂ : q.2 - p.2 = (b - a) * (B.2 - A.2) := by
    simp [hp, hq, AffineMap.lineMap_apply_module]; ring
  have hbend := S.abs_bend_sub_le q p
  rw [e₁, e₂, abs_mul, abs_mul, abs_of_pos (sub_pos.2 hab), abs_le] at hbend
  -- where the segment is steep
  have steep : |B.1 - A.1| ≤ -(B.2 - A.2) → B.2 - A.2 ≠ 0 → S.tiltHeight q < S.tiltHeight p := by
    intro h₁ h₂
    have hneg : B.2 - A.2 < 0 := lt_of_le_of_ne (by linarith [abs_nonneg (B.1 - A.1)]) h₂
    have := mul_neg_of_pos_of_neg (sub_pos.2 hab) hneg
    have h3 := mul_le_mul_of_nonneg_left h₁ (sub_pos.2 hab).le
    rw [mul_neg, abs_of_neg hneg] at *
    rw [tiltHeight, tiltHeight]
    linarith [hbend.2]
  -- where it lies on the square
  have flat : ∀ k : ℝ, 0 < 16 * (A.2 - B.2) + k * (A.1 - B.1) →
      (∀ z : ℝ, z ∈ Icc 0 1 → |(AffineMap.lineMap A B z).1| ≤ S.lam ∧
        |(AffineMap.lineMap A B z).2| ≤ S.lam ∧
        squareBend (AffineMap.lineMap A B z) =
          squareBend A + k * ((AffineMap.lineMap A B z).1 - A.1)) →
      S.tiltHeight q < S.tiltHeight p := by
    intro k hk h
    obtain ⟨a₁, a₂, a₃⟩ := h a ⟨ha, by linarith⟩
    obtain ⟨b₁, b₂, b₃⟩ := h b ⟨by linarith, hb⟩
    rw [tiltHeight, tiltHeight, S.bend_of_square a₁ a₂, S.bend_of_square b₁ b₂, a₃, b₃]
    have := mul_pos (sub_pos.2 hab) hk
    have e₁' : k * (q.1 - p.1) = k * ((b - a) * (B.1 - A.1)) := by rw [e₁]
    linarith
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  interval_cases n <;> simp only [node] at hA hB <;> rw [hA, hB] at steep flat hnd <;>
    simp only [zero_add, Nat.reduceAdd] at *
  · exact steep (by rw [abs_of_nonpos] <;> linarith [S.u_le]) (by linarith)
  · exact steep (by simpa using hc₂) fun e => hnd (Prod.ext rfl (by simpa using (sub_eq_zero.1 e).symm))
  · refine flat 1 ?_ fun z hz => ?_
    · rcases hc.eq_or_lt with e | e
      · exact (hnd (Prod.ext e.symm rfl)).elim
      · linarith
    simp only [AffineMap.lineMap_apply_module, squareBend, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hx : |c| ≤ (1 - z) * S.lam + z * |c| := by nlinarith [hz.2]
    rw [show (1 - z) * c + z * c = c by ring, abs_of_nonneg ((abs_nonneg c).trans hx),
      min_eq_left hx, max_eq_right (by linarith [abs_nonneg c]), min_eq_left hc,
      max_eq_right (by linarith [abs_nonneg c])]
    exact ⟨by nlinarith [hz.1], hc, by ring⟩
  · have hpos : 0 < c := by
      rcases le_or_gt c 0 with e | e
      · exact absurd (by rw [abs_of_nonpos e]; simp) hnd
      · exact e
    rw [abs_of_pos hpos] at flat
    refine flat (-1) (by linarith) fun z hz => ?_
    simp only [AffineMap.lineMap_apply_module, squareBend, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_of_pos hpos]
    have hx : |(1 - z) * c + z * -c| ≤ c := abs_le.2 ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩
    rw [min_eq_right (le_abs_self _), max_eq_right (neg_abs_le _), min_eq_left le_rfl,
      max_eq_right (by linarith)]
    exact ⟨hx.trans hc₂, hx.trans hc₂, by ring⟩
  · exact steep (by simpa using hc) fun e => hnd (Prod.ext rfl (by simpa using (sub_eq_zero.1 e).symm))
  · refine flat (-1) ?_ fun z hz => ?_
    · rcases (show -c ≤ S.lam by linarith).eq_or_lt with e | e
      · exact (hnd (Prod.ext e rfl)).elim
      · linarith
    simp only [AffineMap.lineMap_apply_module, squareBend, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hx : |(1 - z) * -c + z * S.lam| ≤ S.lam :=
      abs_le.2 ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    have hc' : |(-c)| ≤ S.lam := by rwa [abs_neg]
    rw [show (1 - z) * -S.lam + z * -S.lam = -S.lam by ring, abs_neg, abs_of_pos S.lam_pos,
      min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1, min_eq_right (abs_le.1 hc').2,
      max_eq_right (abs_le.1 hc').1]
    exact ⟨hx, le_rfl, by ring⟩
  · exact steep (by rw [abs_of_nonneg] <;> linarith [S.u_le]) (by linarith)

theorem descends_path (hc : |c| ≤ S.lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 7) :
    S.Descends (S.path c a) (S.path c b) := by
  suffices main : ∀ n : ℕ, n ≤ 7 → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ n →
      S.Descends (S.path c a) (S.path c b) from main 7 le_rfl a b ha hab (by exact_mod_cast hb)
  intro n
  induction n with
  | zero =>
    intro _ a b ha hab hb
    simp only [Nat.cast_zero] at hb
    exact .inl (by rw [show a = b by linarith])
  | succ n ih =>
    intro hn a b ha hab hb
    push_cast at hb
    have seg : ∀ x y : ℝ, (n : ℝ) ≤ x → x ≤ y → y ≤ n + 1 →
        S.Descends (S.path c x) (S.path c y) := fun x y hx hxy hy => by
      rw [S.path_eq_lineMap c (by omega) hx (by linarith),
        S.path_eq_lineMap c (by omega) (by linarith) hy]
      exact S.descends_segment hc (by omega) (by linarith) (by linarith) (by linarith)
    rcases le_or_gt b n with hbn | hbn
    · exact ih (by omega) a b ha hab hbn
    rcases le_or_gt (n : ℝ) a with han | han
    · exact seg a b han hab hb
    exact Descends.trans S (ih (by omega) a n ha han.le le_rfl) (seg n b le_rfl hbn.le hb)

theorem eq_of_mem_branch (hc : |c| ≤ S.lam) {p q : ℝ × ℝ} (hp : p ∈ S.branch c)
    (hq : q ∈ S.branch c) (h : S.tiltHeight p = S.tiltHeight q) : p = q := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  rcases le_total a b with hab | hab
  · exact (S.descends_path hc ha.1 hab hb.2).resolve_right fun e => e.ne h.symm
  · exact ((S.descends_path hc hb.1 hab ha.2).resolve_right fun e => e.ne h).symm

theorem tiltHeight_path_ends :
    S.tiltHeight (S.path c 0) = S.v ∧ S.tiltHeight (S.path c 7) = -S.v ∧
      S.path c 0 = (S.u, S.v) ∧ S.path c 7 = (S.u, -S.v) := by
  have e₀ : S.path c 0 = (S.u, S.v) := by
    rw [S.path_eq_lineMap c (n := 0) (by norm_num) (by norm_num) (by norm_num)]
    simp [node]
  have e₇ : S.path c 7 = (S.u, -S.v) := by
    rw [S.path_eq_lineMap c (n := 6) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [node]
  have h := S.sq_add_sq
  exact ⟨by rw [e₀, tiltHeight, S.bend_eq_zero (by simp [h])]; simp,
    by rw [e₇, tiltHeight, S.bend_eq_zero (by simp [h])]; simp, e₀, e₇⟩

/-- A point of the right branch on the diagonal part that the level leaves out. -/
def InGap (c : ℝ) (p : ℝ × ℝ) : Prop := p.1 = p.2 ∧ |p.1| < c

theorem mem_segment_vertical {x y₀ y₁ y : ℝ} (h₀ : min y₀ y₁ ≤ y) (h₁ : y ≤ max y₀ y₁) :
    (x, y) ∈ segment ℝ ((x, y₀) : ℝ × ℝ) (x, y₁) := by
  rw [← Prod.image_mk_segment_right (𝕜 := ℝ)]
  exact ⟨y, by rw [segment_eq_uIcc]; exact ⟨h₀, h₁⟩, rfl⟩

theorem mem_segment_horizontal {x₀ x₁ x y : ℝ} (h₀ : min x₀ x₁ ≤ x) (h₁ : x ≤ max x₀ x₁) :
    (x, y) ∈ segment ℝ ((x₀, y) : ℝ × ℝ) (x₁, y) := by
  rw [← Prod.image_mk_segment_left (𝕜 := ℝ)]
  exact ⟨x, by rw [segment_eq_uIcc]; exact ⟨h₀, h₁⟩, rfl⟩

/-- What the points of the right branch satisfy. -/
theorem branch_cases (hc : |c| ≤ S.lam) {p : ℝ × ℝ} (hp : p ∈ S.branch c) :
    p ∈ S.chords ∧ 0 < p.1 ∧ S.lam ≤ p.1 ∧ (p.1 = S.lam → |p.2| = S.lam) ∧
        (S.lam ≤ p.2 ∨ p.2 ≤ -S.lam) ∨
      p.1 = S.lam ∧ c ≤ p.2 ∧ p.2 ≤ S.lam ∨
      p.2 = c ∧ |c| ≤ p.1 ∧ p.1 ≤ S.lam ∨
      0 ≤ c ∧ p.1 = p.2 ∧ |p.1| ≤ c ∨
      p.1 = -c ∧ -S.lam ≤ p.2 ∧ p.2 ≤ -|c| ∨
      p.2 = -S.lam ∧ -c ≤ p.1 ∧ p.1 ≤ S.lam := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  obtain ⟨hu, hv, hlu, hlv, -, -⟩ := S.bounds
  obtain ⟨n, hn, hseg⟩ := S.mem_branch_iff.1 hp
  have hmem : p ∈ segment ℝ (S.node c n) (S.node c (n + 1)) := hseg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  interval_cases n <;> simp only [node, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem ⊢
  · refine .inl ⟨mem_iUnion.2 ⟨0, by simpa [rimPoint, squareCorner] using hmem⟩, ?_, ?_, ?_, ?_⟩
    · nlinarith [S.lam_pos]
    · nlinarith
    · intro e
      have : a = 0 := by nlinarith
      subst this
      simp [show b = 1 by linarith, abs_of_pos S.lam_pos]
    · left; nlinarith
  · exact .inr (.inl ⟨by rw [← add_mul, hab, one_mul], by nlinarith, by nlinarith⟩)
  · exact .inr (.inr (.inl ⟨by rw [← add_mul, hab, one_mul], by nlinarith, by nlinarith⟩))
  · rcases le_or_gt 0 c with e | e
    · rw [abs_of_nonneg e]
      exact .inr (.inr (.inr (.inl ⟨e, rfl, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩)))
    · rw [abs_of_neg e]
      exact .inr (.inr (.inl ⟨by linear_combination c * hab, by
        rw [show a * -c + b * -c = -c by linear_combination (-c) * hab], by
        rw [show a * -c + b * -c = -c by linear_combination (-c) * hab]; linarith⟩))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linear_combination (-c) * hab, by nlinarith,
      by nlinarith⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨by linear_combination (-S.lam) * hab, by nlinarith,
      by nlinarith⟩))))
  · refine .inl ⟨mem_iUnion.2 ⟨3, by rw [segment_symm]; simpa [rimPoint, squareCorner] using hmem⟩,
      ?_, ?_, ?_, ?_⟩
    · nlinarith [S.lam_pos]
    · nlinarith
    · intro e
      have : b = 0 := by nlinarith
      subst this
      simp [show a = 1 by linarith, abs_of_pos S.lam_pos]
    · right; nlinarith

theorem fanHeight_of_abs_le_left {p : ℝ × ℝ} (h : |p.2| ≤ p.1) : fanHeight p = p.2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [fanHeight, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

theorem fanHeight_of_abs_le_below {p : ℝ × ℝ} (h : |p.1| ≤ -p.2) : fanHeight p = -p.1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [fanHeight, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- A point of the right branch is in the level or in the gap. -/
theorem mem_level_or_inGap (hc : |c| ≤ S.lam) {p : ℝ × ℝ} (hp : p ∈ S.branch c) :
    p ∈ S.level c ∨ InGap c p := by
  have hl := S.lam_pos
  have hc' := abs_le.1 hc
  rcases S.branch_cases hc hp with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl h.1)))
  · obtain ⟨h₁, h₂, h₃⟩ := h
    have hy : |p.2| ≤ S.lam := abs_le.2 ⟨by linarith, h₃⟩
    exact .inl (.inl (.inr ⟨⟨hy, by rw [h₁, abs_of_pos hl]⟩, by
      rwa [fanHeight_of_abs_le_left (by rwa [h₁])]⟩))
  · obtain ⟨h₁, h₂, h₃⟩ := h
    exact .inl (.inr ⟨⟨abs_le.2 ⟨by linarith [abs_nonneg c], h₃⟩, by rwa [h₁]⟩, by
      rwa [fanHeight_of_abs_le_left (by rwa [h₁])]⟩)
  · obtain ⟨h₀, h₁, h₂⟩ := h
    rcases h₂.eq_or_lt with e | e
    · refine .inl (.inr ⟨⟨by linarith, by rw [← h₁]; linarith⟩, ?_⟩)
      rw [fanHeight, ← h₁, sub_self, abs_zero, ← e, ← two_mul, abs_mul, abs_two]
      ring
    · exact .inr ⟨h₁, e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h
    refine .inl (.inr ⟨⟨by rw [h₁, abs_neg]; exact hc,
      abs_le.2 ⟨h₂, by linarith [abs_nonneg c]⟩⟩, ?_⟩)
    rw [fanHeight_of_abs_le_below (by rw [h₁, abs_neg]; linarith), h₁, neg_neg]
  · obtain ⟨h₁, h₂, h₃⟩ := h
    refine .inl (.inl (.inl (.inr ⟨⟨abs_le.2 ⟨by linarith, h₃⟩, by rw [h₁, abs_neg,
      abs_of_pos hl]⟩, ?_⟩)))
    rw [fanHeight_of_abs_le_below (by rw [h₁, neg_neg]; exact abs_le.2 ⟨by linarith, h₃⟩)]
    linarith

/-- The level is made up of the two branches. -/
theorem mem_branch_of_mem_level (hc : |c| ≤ S.lam) {p : ℝ × ℝ} (hp : p ∈ S.level c) :
    (p ∈ S.branch c ∨ -p ∈ S.branch c) ∧ ¬InGap c p := by
  have hl := S.lam_pos
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have hgap : ∀ q : ℝ × ℝ, |q.1| ≤ S.lam → |q.2| ≤ S.lam → InGap c q →
      |q.1| < S.lam ∧ fanHeight q < c := by
    intro q _ _ ⟨e, h⟩
    refine ⟨by linarith, ?_⟩
    rw [fanHeight, ← e, sub_self, abs_zero, ← two_mul, abs_mul, abs_two]
    linarith
  have mk : ∀ q : ℝ × ℝ, ∀ n < 7, q ∈ segment ℝ (S.node c n) (S.node c (n + 1)) →
      q ∈ S.branch c := fun q n hn h => S.mem_branch_iff.2 ⟨n, hn, h⟩
  rcases hp with ((h | ⟨⟨h₁, h₂⟩, h₃⟩) | ⟨⟨h₁, h₂⟩, h₃⟩) | ⟨⟨h₁, h₂⟩, h₃⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have hneg : ∀ {q A B : ℝ × ℝ}, q ∈ segment ℝ A B → -q ∈ segment ℝ (-A) (-B) := by
      rintro q A B ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, b, ha, hb, hab, by module⟩
    constructor
    · fin_cases j <;> simp [rimPoint, squareCorner] at hj
      · exact .inl (mk p 0 (by norm_num) hj)
      · exact .inr (mk (-p) 6 (by norm_num) (by rw [segment_symm]; simpa [node] using hneg hj))
      · exact .inr (mk (-p) 0 (by norm_num) (by simpa [node] using hneg hj))
      · exact .inl (mk p 6 (by norm_num) (by rw [segment_symm]; simpa [node] using hj))
    · rintro ⟨e, hlt⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hj
      obtain ⟨hu, hv, hlu, hlv, -, -⟩ := S.bounds
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      fin_cases j <;>
        simp [rimPoint, squareCorner] at e h1 h2 <;> nlinarith
  · refine ⟨?_, fun hg => absurd (hg.1 ▸ h₂ : |p.1| = S.lam) (hgap p h₁ h₂.le hg).1.ne⟩
    rcases abs_choice p.2 with e | e <;> rw [e] at h₂
    · refine .inr (mk (-p) 5 (by norm_num) ?_)
      have hx : |-(-p.1)| ≤ - -p.2 := by rw [neg_neg, neg_neg, h₂]; exact h₁
      have := fanHeight_of_abs_le_below (p := -p) (by simpa [h₂] using h₁)
      rw [fanHeight_neg] at this
      simp only [node]
      rw [show -p = (-p.1, -S.lam) by rw [← h₂]; rfl]
      simp only [Prod.fst_neg, neg_neg] at this
      exact mem_segment_horizontal ((min_le_left _ _).trans (by linarith))
        (le_trans (by linarith [(abs_le.1 h₁).1]) (le_max_right _ _))
    · refine .inl (mk p 5 (by norm_num) ?_)
      have := fanHeight_of_abs_le_below (p := p) (by rw [h₂]; exact h₁)
      simp only [node]
      rw [show p = (p.1, -S.lam) by rw [← h₂, neg_neg]]
      exact mem_segment_horizontal ((min_le_left _ _).trans (by linarith))
        (le_trans (abs_le.1 h₁).2 (le_max_right _ _))
  · refine ⟨?_, fun hg => absurd h₂ (hgap p h₂.le h₁ hg).1.ne⟩
    rcases abs_choice p.1 with e | e <;> rw [e] at h₂
    · refine .inl (mk p 1 (by norm_num) ?_)
      have := fanHeight_of_abs_le_left (p := p) (by rw [h₂]; exact h₁)
      simp only [node]
      rw [show p = (S.lam, p.2) by rw [← h₂]]
      exact mem_segment_vertical ((min_le_right _ _).trans (by linarith))
        (le_trans (abs_le.1 h₁).2 (le_max_left _ _))
    · refine .inr (mk (-p) 1 (by norm_num) ?_)
      have := fanHeight_of_abs_le_left (p := -p) (by simpa [h₂] using h₁)
      rw [fanHeight_neg] at this
      simp only [Prod.snd_neg] at this
      simp only [node]
      rw [show -p = (S.lam, -p.2) by rw [← h₂]; rfl]
      exact mem_segment_vertical ((min_le_right _ _).trans (by linarith))
        (le_trans (by linarith [(abs_le.1 h₁).1]) (le_max_left _ _))
  · refine ⟨?_, fun hg => absurd h₃ (hgap p h₁ h₂ hg).2.ne⟩
    have side : ∀ q : ℝ × ℝ, |q.1| ≤ S.lam → |q.2| ≤ S.lam → fanHeight q = c →
        (|q.2| ≤ q.1 ∨ |q.1| ≤ -q.2) → q ∈ S.branch c := by
      intro q q₁ q₂ q₃ hq
      rcases hq with hq | hq
      · rw [fanHeight_of_abs_le_left hq] at q₃
        refine mk q 2 (by norm_num) ?_
        simp only [node]
        rw [show q = (q.1, c) by rw [← q₃]]
        exact mem_segment_horizontal ((min_le_right _ _).trans (q₃ ▸ hq))
          ((abs_le.1 q₁).2.trans (le_max_left _ _))
      · rw [fanHeight_of_abs_le_below hq] at q₃
        refine mk q 4 (by norm_num) ?_
        simp only [node]
        rw [show q = (-c, q.2) by rw [← q₃, neg_neg]]
        refine mem_segment_vertical ((min_le_right _ _).trans (abs_le.1 q₂).1)
          (le_trans ?_ (le_max_left _ _))
        rw [← q₃, abs_neg]
        linarith
    rcases le_total |p.2| |p.1| with hle | hle
    · rcases abs_choice p.1 with e | e <;> rw [e] at hle
      · exact .inl (side p h₁ h₂ h₃ (.inl hle))
      · exact .inr (side (-p) (by simpa using h₁) (by simpa using h₂) (by rwa [fanHeight_neg])
          (.inl (by simpa using hle)))
    · rcases abs_choice p.2 with e | e <;> rw [e] at hle
      · exact .inr (side (-p) (by simpa using h₁) (by simpa using h₂) (by rwa [fanHeight_neg])
          (.inr (by simpa using hle)))
      · exact .inl (side p h₁ h₂ h₃ (.inr hle))

/-- The branches meet on the closed gap. -/
theorem inGap_closed_of_mem_both (hc : |c| ≤ S.lam) {p : ℝ × ℝ} (hp : p ∈ S.branch c)
    (hp' : -p ∈ S.branch c) : p.1 = p.2 ∧ |p.1| ≤ c := by
  have hl := S.lam_pos
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  rcases le_or_gt 0 c with hc0 | hc0
  · rw [abs_of_nonneg hc0] at hc
    have key : ∀ q : ℝ × ℝ, q ∈ S.branch c → c ≤ q.1 ∧ c ≤ q.2 ∧
        (q.2 = c ∨ S.lam < q.1 ∨ q.1 = S.lam ∧ q.2 ≤ S.lam) ∨
        q.1 = q.2 ∧ |q.1| ≤ c ∨ -c ≤ q.1 ∧ q.2 ≤ -c := by
      intro q hq
      rcases S.branch_cases (abs_le.2 ⟨hc₁, hc₂⟩) hq with h | h | h | h | h | h
      · obtain ⟨-, -, h₁, h₂, h₃⟩ := h
        rcases h₃ with h₃ | h₃
        · rcases h₁.eq_or_lt with e | e
          · exact .inl ⟨by linarith, by linarith, .inr (.inr ⟨e.symm, by
              have := h₂ e.symm; rw [abs_of_pos (by linarith)] at this; linarith⟩)⟩
          · exact .inl ⟨by linarith, by linarith, .inr (.inl e)⟩
        · exact .inr (.inr ⟨by linarith, by linarith⟩)
      · exact .inl ⟨by linarith [h.1], h.2.1, .inr (.inr ⟨h.1, h.2.2⟩)⟩
      · exact .inl ⟨by linarith [h.2.1, abs_of_nonneg hc0], h.1.ge, .inl h.1⟩
      · exact .inr (.inl ⟨h.2.1, h.2.2⟩)
      · exact .inr (.inr ⟨h.1.ge, by linarith [h.2.2, abs_of_nonneg hc0]⟩)
      · exact .inr (.inr ⟨h.2.1, by linarith [h.1]⟩)
    have h₁ := key p hp
    have h₂ := key (-p) hp'
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg, neg_inj] at h₂
    rcases h₁ with ⟨a₁, a₂, a₃⟩ | a | ⟨a₁, a₂⟩
    · rcases h₂ with ⟨b₁, b₂, -⟩ | b | ⟨b₁, b₂⟩
      · exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact b
      · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
        rcases a₃ with e | e | ⟨e₁, e₂⟩ <;> linarith
    · exact a
    · rcases h₂ with ⟨b₁, b₂, b₃⟩ | b | ⟨b₁, b₂⟩
      · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
        rcases b₃ with e | e | ⟨e₁, e₂⟩ <;> linarith
      · exact b
      · exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have key : ∀ q : ℝ × ℝ, q ∈ S.branch c → 0 < q.1 := by
      intro q hq
      rcases S.branch_cases hc hq with h | h | h | h | h | h
      · exact h.2.1
      · linarith [h.1]
      · linarith [h.2.1, abs_pos.2 hc0.ne]
      · linarith [h.1]
      · linarith [h.1]
      · linarith [h.2.1]
    have := key (-p) hp'
    simp only [Prod.fst_neg] at this
    linarith [key p hp]

theorem diagonal_mem_branch (hc : |c| ≤ S.lam) {x : ℝ} (hx : |x| ≤ c) :
    (x, x) ∈ S.branch c ∧ S.tiltHeight (x, x) = x * (15 / 16) := by
  have hc0 : 0 ≤ c := (abs_nonneg x).trans hx
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  have hx' : |x| ≤ S.lam := by linarith [le_abs_self c]
  refine ⟨S.mem_branch_iff.2 ⟨3, by norm_num, ?_⟩, ?_⟩
  · simp only [node, abs_of_nonneg hc0]
    rcases hc0.eq_or_lt with rfl | hpos
    · obtain rfl : x = 0 := by linarith
      simpa using left_mem_segment ℝ ((0 : ℝ), (0 : ℝ)) (0, 0)
    refine ⟨(c + x) / (2 * c), (c - x) / (2 * c), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
    ext <;> simp <;> field_simp <;> ring
  · rw [tiltHeight, S.bend_of_square hx' hx']
    simp only [squareBend, min_eq_right (le_abs_self x), max_eq_right (neg_abs_le x)]
    ring

/-- One continuous function gives the first coordinate of the point of the right branch on each
line. -/
theorem exists_branchFn : ∃ A : ℝ × ℝ → ℝ, Continuous A ∧
    (∀ c p, |c| ≤ S.lam → p ∈ S.branch c →
      |S.tiltHeight p| ≤ S.v ∧ p.1 = A (c, S.tiltHeight p)) ∧
    ∀ c s, |c| ≤ S.lam → |s| ≤ S.v → ∃ p ∈ S.branch c, p.1 = A (c, s) ∧ S.tiltHeight p = s := by
  have hl := S.lam_pos
  obtain ⟨hu, hv, hlu, hlv, hlr, hvr⟩ := S.bounds
  have hcont : ∀ c, Continuous fun t => S.tiltHeight (S.path c t) := fun c =>
    S.continuous_tiltHeight.comp (S.continuous_path.comp (continuous_const.prodMk continuous_id))
  -- existence on each line
  have hex : ∀ c s, |s| ≤ S.v → ∃ t ∈ Icc (0 : ℝ) 7, S.tiltHeight (S.path c t) = s := fun c s hs => by
    obtain ⟨h₀, h₇, -, -⟩ := S.tiltHeight_path_ends (c := c)
    exact intermediate_value_Icc' (by norm_num) (hcont c).continuousOn
      (show s ∈ Icc _ _ by rw [h₀, h₇]; exact abs_le.1 hs)
  have hrange : ∀ c p, |c| ≤ S.lam → p ∈ S.branch c → |S.tiltHeight p| ≤ S.v := by
    rintro c p hc ⟨t, ht, rfl⟩
    obtain ⟨h₀, h₇, -, -⟩ := S.tiltHeight_path_ends (c := c)
    refine abs_le.2 ⟨?_, ?_⟩
    · rcases S.descends_path hc ht.1 ht.2 le_rfl with e | e
      · rw [e, h₇]
      · linarith
    · rcases S.descends_path hc le_rfl ht.1 ht.2 with e | e
      · rw [← e, h₀]
      · linarith
  let K : Set (ℝ × ℝ) := Icc (-S.lam) S.lam ×ˢ Icc (-S.v) S.v
  choose! τ hτ using hex
  let B : ℝ × ℝ → ℝ := fun x => (S.path x.1 (τ x.1 x.2)).1
  have hB : ContinuousOn B K := by
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    refine ⟨(fun x : ℝ × ℝ => (x.1, S.tiltHeight (S.path x.1 x.2))) ''
      ((Icc (-S.lam) S.lam ×ˢ Icc (0 : ℝ) 7) ∩ (fun x => (S.path x.1 x.2).1) ⁻¹' Z),
      ((isCompact_Icc.prod isCompact_Icc).inter_right (hZ.preimage S.continuous_path.fst)).image
        (continuous_fst.prodMk (S.continuous_tiltHeight.comp S.continuous_path)) |>.isClosed, ?_⟩
    ext ⟨c, s⟩
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_prod, Prod.exists, Prod.mk.injEq, K, B]
    constructor
    · rintro ⟨hZ', hc, hs⟩
      obtain ⟨ht, he⟩ := hτ c s (abs_le.2 hs)
      exact ⟨⟨c, τ c s, ⟨⟨hc, ht⟩, hZ'⟩, rfl, he⟩, hc, hs⟩
    · rintro ⟨⟨c', t, ⟨⟨hc', ht⟩, hZ'⟩, rfl, he⟩, hc, hs⟩
      obtain ⟨ht', he'⟩ := hτ c' s (abs_le.2 hs)
      refine ⟨?_, hc, hs⟩
      rwa [S.eq_of_mem_branch (abs_le.2 hc) ⟨_, ht', rfl⟩ ⟨t, ht, rfl⟩ (he'.trans he.symm)]
  let cl : ℝ → ℝ → ℝ := fun w x => max (-w) (min w x)
  have hcl : ∀ {w : ℝ}, 0 ≤ w → ∀ x, cl w x ∈ Icc (-w) w := fun hw x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl' : ∀ {w x : ℝ}, |x| ≤ w → cl w x = x := fun h => by
    simp [cl, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  let A : ℝ × ℝ → ℝ := fun x => B (cl S.lam x.1, cl S.v x.2)
  have hA : ∀ c p, |c| ≤ S.lam → p ∈ S.branch c → p.1 = A (c, S.tiltHeight p) := by
    intro c p hc hp
    have hs := hrange c p hc hp
    obtain ⟨ht, he⟩ := hτ c _ hs
    simp only [A, hcl' hc, hcl' hs, B]
    exact congrArg Prod.fst (S.eq_of_mem_branch hc hp ⟨_, ht, rfl⟩ he.symm)
  have hA' : ∀ c s, |c| ≤ S.lam → |s| ≤ S.v →
      ∃ p ∈ S.branch c, p.1 = A (c, s) ∧ S.tiltHeight p = s := fun c s hc hs => by
    obtain ⟨ht, he⟩ := hτ c s hs
    exact ⟨_, ⟨_, ht, rfl⟩, by simp only [A, hcl' hc, hcl' hs, B], he⟩
  have hAc : Continuous A := hB.comp_continuous
    (Continuous.prodMk (by fun_prop) (by fun_prop)) fun x => ⟨hcl hl.le _, hcl hv.le _⟩
  exact ⟨A, hAc, fun c p hc hp => ⟨hrange c p hc hp, hA c p hc hp⟩, hA'⟩

/-- **The level in tilted coordinates.**  One continuous function gives, on each line, the two
points of the level, except where they are left out in the middle. -/
theorem exists_branch : ∃ A : ℝ × ℝ → ℝ, Continuous A ∧
    (∀ c, |c| ≤ S.lam → A (c, S.v) = S.u ∧ A (c, -S.v) = S.u) ∧
    (∀ c s, |c| ≤ S.lam → |s| ≤ S.v →
      0 ≤ A (c, s) + A (c, -s) ∧
      (A (c, s) + A (c, -s) = 0 ↔ 0 ≤ c ∧ |s| ≤ c * (15 / 16)) ∧
      A (c, s) ^ 2 ≤ S.u ^ 2) ∧
    (∀ c p, |c| ≤ S.lam → (p ∈ S.level c ↔
      |S.tiltHeight p| ≤ S.v ∧ (p.1 = A (c, S.tiltHeight p) ∨ p.1 = -A (c, -S.tiltHeight p)) ∧
        ¬(|S.tiltHeight p| < c * (15 / 16)))) := by
  have hl := S.lam_pos
  obtain ⟨hu, hv, hlu, hlv, hlr, hvr⟩ := S.bounds
  obtain ⟨A, hAc, hA₀, hA'⟩ := S.exists_branchFn
  have hrange := fun c p hc hp => (hA₀ c p hc hp).1
  have hA := fun c p hc hp => (hA₀ c p hc hp).2
  have hends : ∀ c, |c| ≤ S.lam → A (c, S.v) = S.u ∧ A (c, -S.v) = S.u := fun c hc => by
    obtain ⟨h₀, h₇, e₀, e₇⟩ := S.tiltHeight_path_ends (c := c)
    have a := hA c _ hc ⟨0, by norm_num, rfl⟩
    have b := hA c _ hc ⟨7, by norm_num, rfl⟩
    rw [h₀, e₀] at a
    rw [h₇, e₇] at b
    exact ⟨a.symm, b.symm⟩
  -- the branches meet exactly in the gap
  have hzero : ∀ c s, |c| ≤ S.lam → |s| ≤ S.v →
      (A (c, s) + A (c, -s) = 0 ↔ 0 ≤ c ∧ |s| ≤ c * (15 / 16)) := by
    intro c s hc hs
    obtain ⟨p, hp, hp₁, hp₂⟩ := hA' c s hc hs
    obtain ⟨q, hq, hq₁, hq₂⟩ := hA' c (-s) hc (by rwa [abs_neg])
    constructor
    · intro e
      have hpq : p = -q := S.eq_of_tiltHeight_eq (by simp [hp₁, hq₁]; linarith)
        (by rw [S.tiltHeight_neg, hp₂, hq₂, neg_neg])
      obtain ⟨e₁, e₂⟩ := S.inGap_closed_of_mem_both hc hp (by rw [hpq, neg_neg]; exact hq)
      have := (S.diagonal_mem_branch hc e₂).2
      rw [show ((p.1, p.1) : ℝ × ℝ) = p from Prod.ext rfl e₁, hp₂] at this
      refine ⟨(abs_nonneg _).trans e₂, ?_⟩
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
      linarith
    · rintro ⟨-, hgap⟩
      have hx : |s * (16 / 15)| ≤ c := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
        linarith
      obtain ⟨m₁, e₁⟩ := S.diagonal_mem_branch hc hx
      obtain ⟨m₂, e₂⟩ := S.diagonal_mem_branch hc (x := -s * (16 / 15))
        (by rwa [neg_mul, abs_neg])
      have a := hA c _ hc m₁
      have b := hA c _ hc m₂
      rw [e₁, show s * (16 / 15) * (15 / 16) = s by ring] at a
      rw [e₂, show -s * (16 / 15) * (15 / 16) = -s by ring] at b
      rw [← a, ← b]
      ring
  have hpos : ∀ c s, |c| ≤ S.lam → |s| ≤ S.v → 0 ≤ A (c, s) + A (c, -s) := by
    intro c s hc hs
    wlog hs0 : 0 ≤ s generalizing s
    · simpa [add_comm] using this (-s) (by rwa [abs_neg]) (by linarith)
    by_contra hneg
    rw [not_le] at hneg
    have hf : Continuous fun x => A (c, x) + A (c, -x) := by fun_prop
    have hat : 0 < A (c, S.v) + A (c, -S.v) := by
      obtain ⟨a, b⟩ := hends c hc
      linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (le_of_abs_le hs) hf.continuousOn
      (show (0 : ℝ) ∈ Icc (A (c, s) + A (c, -s)) (A (c, S.v) + A (c, -S.v)) from
        ⟨hneg.le, hat.le⟩)
    obtain ⟨h₁, h₂⟩ := (hzero c x hc (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)).1 hx0
    have := (hzero c s hc hs).2 ⟨h₁, by
      rw [abs_of_nonneg hs0]; linarith [hx.1, le_abs_self x]⟩
    linarith
  have hsize : ∀ c s, |c| ≤ S.lam → |s| ≤ S.v → A (c, s) ^ 2 ≤ S.u ^ 2 := by
    intro c s hc hs
    obtain ⟨p, hp, hp₁, -⟩ := hA' c s hc hs
    obtain ⟨n, hn, a, b, ha, hb, hab, rfl⟩ := S.mem_branch_iff.1 hp
    have hn' : ∀ i, (S.node c i).1 ∈ Icc (-S.u) S.u := fun i => by
      obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
      unfold node
      split <;> simp only [mem_Icc] <;> constructor <;>
        linarith [le_abs_self c, abs_le.2 ⟨hc₁, hc₂⟩, abs_nonneg c]
    obtain ⟨k₁, k₂⟩ := hn' n
    obtain ⟨k₃, k₄⟩ := hn' (n + 1)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp₁
    rw [← hp₁, sq_le_sq, abs_of_pos hu]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine ⟨A, hAc, hends, fun c s hc hs => ⟨hpos c s hc hs, hzero c s hc hs, hsize c s hc hs⟩,
    fun c p hc => ⟨fun hp => ?_, fun h => ?_⟩⟩
  · obtain ⟨hbr, hgap⟩ := S.mem_branch_of_mem_level hc hp
    have hs : |S.tiltHeight p| ≤ S.v := by
      rcases hbr with h | h
      · exact hrange c p hc h
      · simpa [S.tiltHeight_neg] using hrange c _ hc h
    refine ⟨hs, ?_, fun hlt => hgap ?_⟩
    · rcases hbr with h | h
      · exact .inl (hA c p hc h)
      · right
        have := hA c _ hc h
        rw [S.tiltHeight_neg, Prod.fst_neg] at this
        linarith
    · -- on such a line the branches agree
      have hc0 : 0 ≤ c := by
        by_contra e
        linarith [abs_nonneg (S.tiltHeight p), not_le.1 e]
      set x := S.tiltHeight p * (16 / 15)
      have hx : |x| < c := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
        linarith
      obtain ⟨hm, he⟩ := S.diagonal_mem_branch hc hx.le
      have he' : S.tiltHeight (x, x) = S.tiltHeight p := by rw [he]; ring
      have : p = (x, x) := by
        rcases hbr with h | h
        · exact S.eq_of_mem_branch hc h hm he'.symm
        · obtain ⟨hm', he''⟩ := S.diagonal_mem_branch hc (x := -x) (by rw [abs_neg]; exact hx.le)
          have := S.eq_of_mem_branch hc h hm' (by rw [S.tiltHeight_neg, ← he', he, he'']; ring)
          rw [← neg_neg p, this]
          simp
      rw [this]
      exact ⟨rfl, hx⟩
  · obtain ⟨hs, hx, hgap⟩ := h
    have fin : ∀ q, q ∈ S.branch c → S.tiltHeight q = S.tiltHeight p → q.1 = p.1 →
        p ∈ S.level c := by
      intro q hq he hx'
      obtain rfl := S.eq_of_tiltHeight_eq hx' he
      rcases S.mem_level_or_inGap hc hq with h | ⟨e, hlt⟩
      · exact h
      · exfalso
        refine hgap ?_
        have := (S.diagonal_mem_branch hc hlt.le).2
        rw [show ((q.1, q.1) : ℝ × ℝ) = q from Prod.ext rfl e] at this
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
        linarith
    rcases hx with hx | hx
    · obtain ⟨q, hq, hq₁, hq₂⟩ := hA' c _ hc hs
      exact fin q hq hq₂ (hq₁.trans hx.symm)
    · obtain ⟨q, hq, hq₁, hq₂⟩ := hA' c (-S.tiltHeight p) hc (by rwa [abs_neg])
      have hlev : q ∈ S.level c ∨ InGap c q := S.mem_level_or_inGap hc hq
      have hqp : -q = p := S.eq_of_tiltHeight_eq (by simp [hq₁, hx])
        (by rw [S.tiltHeight_neg, hq₂, neg_neg])
      rcases hlev with h | ⟨e, hlt⟩
      · exact hqp ▸ S.neg_mem_level h
      · exfalso
        refine hgap ?_
        have := (S.diagonal_mem_branch hc hlt.le).2
        rw [show ((q.1, q.1) : ℝ × ℝ) = q from Prod.ext rfl e, hq₂] at this
        rw [← abs_neg, this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
        linarith

end SquareInDisc

end FloerLinks.MorseFlat

end
