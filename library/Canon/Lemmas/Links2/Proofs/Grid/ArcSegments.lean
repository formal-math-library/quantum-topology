/-
The segments between two skew lines of a grid diagram and its lifted link.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinKnot
import Canon.Published2.Grid.LiftedLink

/-!
# The arcs of a grid diagram in space

For a grid diagram the proofs mark the columns on a line of three-space and the rows on a skew line,
and join them by a segment for every decoration.  Officially the decorations are joined along the
columns and the rows, with the segments of the columns above those of the rows.  An explicit isotopy
of three-space carries one link onto the other.

## Main result

* `Published2.Links.GridLink.ambientIsotopic_arcSegments`: both links are ambient isotopic, for
  every grid diagram.
-/

open Set Canon.GridDiagram
open LowDimensionalTopology.GridJoin (arcSegments)
open Published2.GridLink (liftedLink)

noncomputable section

namespace Published2.Links.GridLink

/-- A continuous family of maps with continuous inverses, from the identity on, moves every set to
an ambient isotopic one. -/
theorem ambientIsotopic_image {M : Type*} [TopologicalSpace M] {f g : unitInterval → M → M}
    (hf : Continuous fun p : unitInterval × M => f p.1 p.2) (hg : ∀ t, Continuous (g t))
    (hl : ∀ t x, g t (f t x) = x) (hr : ∀ t x, f t (g t x) = x) (h0 : ∀ x, f 0 x = x) (K : Set M) :
    Knot.AmbientIsotopic K (f 1 '' K) :=
  .of_family (fun t =>
    { toFun := f t
      invFun := g t
      left_inv := hl t
      right_inv := hr t
      continuous_toFun := hf.comp (Continuous.prodMk_right t)
      continuous_invFun := hg t }) hf (Homeomorph.ext h0) K

/-- Negative heights are cut off to zero. -/
theorem unitClamp_of_nonpos {z : ℝ} (h : z ≤ 0) : unitClamp z = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

/-- Heights above one are cut off to one. -/
theorem unitClamp_of_one_le {z : ℝ} (h : 1 ≤ z) : unitClamp z = 1 := by
  rw [unitClamp, min_eq_right h, max_eq_right zero_le_one]

/-- Heights in the unit interval are not cut off. -/
theorem unitClamp_of_mem {z : ℝ} (h : z ∈ Icc (0 : ℝ) 1) : unitClamp z = z := by
  rw [unitClamp, min_eq_left h.2, max_eq_right h.1]

/-- The stretched height determines the height. -/
theorem unitClamp_stretch {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (z : ℝ) :
    unitClamp ((z + (a * unitClamp z - a' * (1 - unitClamp z)) + a') / (1 + a + a')) =
      unitClamp z := by
  have hpos : 0 < 1 + a + a' := by positivity
  rcases le_total z 0 with h | h
  · rw [unitClamp_of_nonpos h, unitClamp_of_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  rcases le_total z 1 with h1 | h1
  · rw [unitClamp_of_mem ⟨h, h1⟩, show z + (a * z - a' * (1 - z)) + a' = z * (1 + a + a') by ring,
      mul_div_cancel_right₀ _ hpos.ne', unitClamp_of_mem ⟨h, h1⟩]
  · rw [unitClamp_of_one_le h1, unitClamp_of_one_le]
    rw [le_div_iff₀ hpos]
    linarith

/-- The height determines the stretched height. -/
theorem unitClamp_shrink {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (w : ℝ) :
    unitClamp (w - (a * unitClamp ((w + a') / (1 + a + a')) -
      a' * (1 - unitClamp ((w + a') / (1 + a + a'))))) = unitClamp ((w + a') / (1 + a + a')) := by
  have hpos : 0 < 1 + a + a' := by positivity
  have hw : (w + a') / (1 + a + a') * (1 + a + a') = w + a' := div_mul_cancel₀ _ hpos.ne'
  generalize (w + a') / (1 + a + a') = c at hw
  rcases le_total c 0 with h | h
  · rw [unitClamp_of_nonpos h, unitClamp_of_nonpos]
    nlinarith
  rcases le_total c 1 with h1 | h1
  · rw [unitClamp_of_mem ⟨h, h1⟩, show w - (a * c - a' * (1 - c)) = c by linear_combination -hw,
      unitClamp_of_mem ⟨h, h1⟩]
  · rw [unitClamp_of_one_le h1, unitClamp_of_one_le]
    nlinarith

/-- The map that stretches the slab between the heights zero and one upwards by `b` and downwards by
`b'`. -/
def stretch (b b' : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, p 2 + (b (p 0) (p 1) * unitClamp (p 2) - b' (p 0) (p 1) * (1 - unitClamp (p 2)))]

/-- Stretching the slab is an ambient isotopy. -/
theorem ambientIsotopic_stretch {b b' : ℝ → ℝ → ℝ} (hb : Continuous fun p : ℝ × ℝ => b p.1 p.2)
    (hb' : Continuous fun p : ℝ × ℝ => b' p.1 p.2) (h0 : ∀ x y, 0 ≤ b x y) (h0' : ∀ x y, 0 ≤ b' x y)
    (K : Set (EuclideanSpace ℝ (Fin 3))) : Knot.AmbientIsotopic K (stretch b b' '' K) := by
  have hc := continuous_unitClamp
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => b (p 0) (p 1) :=
    hb.comp (g := fun q : ℝ × ℝ => b q.1 q.2)
      (f := fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) (by fun_prop)
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => b' (p 0) (p 1) :=
    hb'.comp (g := fun q : ℝ × ℝ => b' q.1 q.2)
      (f := fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) (by fun_prop)
  have h := ambientIsotopic_image (M := EuclideanSpace ℝ (Fin 3))
    (f := fun t p => !₂[p 0, p 1, p 2 + t * (b (p 0) (p 1) * unitClamp (p 2) -
      b' (p 0) (p 1) * (1 - unitClamp (p 2)))])
    (g := fun t p =>
      let c := unitClamp ((p 2 + t * b' (p 0) (p 1)) / (1 + t * b (p 0) (p 1) + t * b' (p 0) (p 1)))
      !₂[p 0, p 1, p 2 - t * (b (p 0) (p 1) * c - b' (p 0) (p 1) * (1 - c))]) ?_ ?_ ?_ ?_ ?_ K
  · convert h using 2
    ext k
    fin_cases k <;> simp [stretch]
  · have h3 := h1.comp (continuous_snd (X := unitInterval))
    have h4 := h2.comp (continuous_snd (X := unitInterval))
    simp only [Function.comp_def] at h3 h4
    fun_prop
  · intro t
    have h3 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => unitClamp
        ((p 2 + t * b' (p 0) (p 1)) / (1 + t * b (p 0) (p 1) + t * b' (p 0) (p 1))) :=
      hc.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => by
        have := mul_nonneg t.2.1 (h0 (p 0) (p 1))
        have := mul_nonneg t.2.1 (h0' (p 0) (p 1))
        positivity)
    fun_prop
  · intro t p
    have h := unitClamp_stretch (mul_nonneg t.2.1 (h0 (p 0) (p 1)))
      (mul_nonneg t.2.1 (h0' (p 0) (p 1))) (p 2)
    rw [mul_assoc, mul_assoc, ← mul_sub] at h
    ext k
    fin_cases k
    · rfl
    · rfl
    · simp [h]
  · intro t p
    have h := unitClamp_shrink (mul_nonneg t.2.1 (h0 (p 0) (p 1)))
      (mul_nonneg t.2.1 (h0' (p 0) (p 1))) (p 2)
    rw [mul_assoc, mul_assoc, ← mul_sub] at h
    ext k
    fin_cases k
    · rfl
    · rfl
    · simp [h]
  · intro p
    ext k
    fin_cases k <;> simp

/-- The map that moves the planes above the slab along the second coordinate and those below it
along the first. -/
def shear (c c' : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 - c' (p 1) * unitClamp (-p 2), p 1 - c (p 0) * unitClamp (p 2 - 1), p 2]

/-- Moving the planes along themselves is an ambient isotopy. -/
theorem ambientIsotopic_shear {c c' : ℝ → ℝ} (hc : Continuous c) (hc' : Continuous c')
    (K : Set (EuclideanSpace ℝ (Fin 3))) : Knot.AmbientIsotopic K (shear c c' '' K) := by
  have hu := continuous_unitClamp
  have h := ambientIsotopic_image (M := EuclideanSpace ℝ (Fin 3))
    (f := fun t p => !₂[p 0 - t * (c' (p 1) * unitClamp (-p 2)),
      p 1 - t * (c (p 0) * unitClamp (p 2 - 1)), p 2])
    (g := fun t p => !₂[p 0 + t * (c' (p 1) * unitClamp (-p 2)),
      p 1 + t * (c (p 0) * unitClamp (p 2 - 1)), p 2])
    (by fun_prop) (fun t => by fun_prop) ?_ ?_ ?_ K
  · convert h using 2
    ext k
    fin_cases k <;> simp [shear]
  · intro t p
    rcases le_total (p 2) 0 with hp | hp
    · have h1 := unitClamp_of_nonpos (show p 2 - 1 ≤ 0 by linarith)
      ext k
      fin_cases k <;> simp [h1]
    · have h1 := unitClamp_of_nonpos (neg_nonpos.2 hp)
      ext k
      fin_cases k <;> simp [h1]
  · intro t p
    rcases le_total (p 2) 0 with hp | hp
    · have h1 := unitClamp_of_nonpos (show p 2 - 1 ≤ 0 by linarith)
      ext k
      fin_cases k <;> simp [h1]
    · have h1 := unitClamp_of_nonpos (neg_nonpos.2 hp)
      ext k
      fin_cases k <;> simp [h1]
  · intro p
    ext k
    fin_cases k <;> simp

/-- The map that translates the horizontal planes and scales their two coordinates. -/
def scale (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p 0 - 1 / 2) * ((1 + 2 * unitClamp (p 2 / 2)) / 3),
    (p 1 - 1 / 2) * ((1 + 2 * unitClamp ((1 - p 2) / 2)) / 3), (2 * p 2 - 1) / 3]

/-- Scaling the horizontal planes is an ambient isotopy. -/
theorem ambientIsotopic_scale (K : Set (EuclideanSpace ℝ (Fin 3))) :
    Knot.AmbientIsotopic K (scale '' K) := by
  have hu := continuous_unitClamp
  have hu0 : ∀ z, 0 ≤ unitClamp z := fun z => le_max_left _ _
  have hpos : ∀ (t : unitInterval) z,
      0 < 1 - (t : ℝ) + t * ((1 + 2 * unitClamp z) / 3) := fun t z => by
    nlinarith [hu0 z, t.2.1, t.2.2, mul_nonneg t.2.1 (hu0 z)]
  have h := ambientIsotopic_image (M := EuclideanSpace ℝ (Fin 3))
    (f := fun t p => !₂[(p 0 - t / 2) * (1 - t + t * ((1 + 2 * unitClamp (p 2 / 2)) / 3)),
      (p 1 - t / 2) * (1 - t + t * ((1 + 2 * unitClamp ((1 - p 2) / 2)) / 3)),
      (1 - t / 3) * p 2 - t / 3])
    (g := fun t p =>
      let z := (p 2 + t / 3) / (1 - t / 3)
      !₂[p 0 / (1 - t + t * ((1 + 2 * unitClamp (z / 2)) / 3)) + t / 2,
        p 1 / (1 - t + t * ((1 + 2 * unitClamp ((1 - z) / 2)) / 3)) + t / 2, z])
    (by fun_prop) (fun t => ?_) ?_ ?_ ?_ K
  · convert h using 2
    ext k
    fin_cases k <;> simp [scale]
    ring
  · have h1 := fun z => (hpos t z).ne'
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 /
        (1 - t + t * ((1 + 2 * unitClamp ((p 2 + t / 3) / (1 - t / 3) / 2)) / 3)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => h1 _
    have h3 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 /
        (1 - t + t * ((1 + 2 * unitClamp ((1 - (p 2 + t / 3) / (1 - t / 3)) / 2)) / 3)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => h1 _
    dsimp only
    fun_prop
  · intro t p
    have h1 := fun z => (hpos t z).ne'
    have h2 : (1 - (t : ℝ) / 3) ≠ 0 := by linarith [t.2.2]
    have h3 := mul_div_cancel_left₀ (p 2) h2
    ext k
    fin_cases k <;> simp [h1, h3]
  · intro t p
    have h1 := fun z => (hpos t z).ne'
    have h2 : (1 - (t : ℝ) / 3) ≠ 0 := by linarith [t.2.2]
    ext k
    fin_cases k <;> simp [h1, mul_div_cancel₀ _ h2]
  · intro p
    ext k
    fin_cases k <;> simp

/-- The function that is one in the middle between two numbers, zero at the numbers and beyond them
and linear in between. -/
def tent (u v y : ℝ) : ℝ := max 0 (1 - |y - (u + v) / 2| / (|v - u| / 2))

/-- The function is continuous. -/
theorem continuous_tent (u v : ℝ) : Continuous (tent u v) := by
  unfold tent
  fun_prop

/-- The function on the way from the middle to one of the two numbers. -/
theorem tent_apply {u v w s : ℝ} (huv : u ≠ v) (hw : w = u ∨ w = v) (hs : s ∈ Icc (0 : ℝ) 1) :
    tent u v ((u + v) / 2 + (w - (u + v) / 2) * s) = 1 - s := by
  have h1 : |w - (u + v) / 2| = |v - u| / 2 := by
    rcases hw with rfl | rfl
    · rw [show w - (w + v) / 2 = -((v - w) / 2) by ring, abs_neg, abs_div, abs_two]
    · rw [show w - (u + w) / 2 = (w - u) / 2 by ring, abs_div, abs_two]
  have h2 : |v - u| / 2 ≠ 0 := by simpa [sub_eq_zero] using huv.symm
  rw [tent, add_sub_cancel_left, abs_mul, h1, mul_div_cancel_left₀ _ h2, abs_of_nonneg hs.1,
    max_eq_right (by linarith [hs.2])]

variable {n : ℕ} (G : Grid.Diagram n)

/-- The lifted link runs, for every marking, from the middle of the column to the marking, down and
on to the middle of the row. -/
theorem mem_liftedLink_iff {p : EuclideanSpace ℝ (Fin 3)} : p ∈ liftedLink G ↔
    ∃ i j, (j = G.X i ∨ j = G.O i) ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      p = !₂[(i : ℝ) + 1 / 2, (((G.X i : ℝ) + G.O i) / 2 + (j - ((G.X i : ℝ) + G.O i) / 2) * s) +
        1 / 2, 1] ∨
      p = !₂[(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2, s] ∨
      p = !₂[(((G.O.symm j : ℝ) + G.X.symm j) / 2 +
        (i - ((G.O.symm j : ℝ) + G.X.symm j) / 2) * s) + 1 / 2, (j : ℝ) + 1 / 2, 0] := by
  simp only [liftedLink, mem_iUnion, mem_union, segment_eq_image, mem_image]
  constructor
  · rintro ⟨k, ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩⟩
    · rcases le_total t (1 / 2) with h | h
      · refine ⟨G.O.symm k, k, .inr (by simp), 1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩,
          .inr (.inr ?_)⟩
        ext c
        fin_cases c <;> simp <;> ring
      · refine ⟨G.X.symm k, k, .inl (by simp), 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
          .inr (.inr ?_)⟩
        ext c
        fin_cases c <;> simp <;> ring
    · rcases le_total t (1 / 2) with h | h
      · refine ⟨k, G.X k, .inl rfl, 1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩, .inl ?_⟩
        ext c
        fin_cases c <;> simp <;> ring
      · refine ⟨k, G.O k, .inr rfl, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, .inl ?_⟩
        ext c
        fin_cases c <;> simp <;> ring
    · refine ⟨k, G.O k, .inr rfl, t, ht, .inr (.inl ?_)⟩
      ext c
      fin_cases c <;> simp <;> ring
    · refine ⟨k, G.X k, .inl rfl, t, ht, .inr (.inl ?_)⟩
      ext c
      fin_cases c <;> simp <;> ring
  · rintro ⟨i, j, hj, s, hs, rfl | rfl | rfl⟩
    · rcases hj with rfl | rfl
      · refine ⟨i, .inl (.inl (.inr ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩))⟩
        ext c
        fin_cases c <;> simp <;> ring
      · refine ⟨i, .inl (.inl (.inr ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩))⟩
        ext c
        fin_cases c <;> simp <;> ring
    · rcases hj with rfl | rfl
      · refine ⟨i, .inr ⟨s, hs, ?_⟩⟩
        ext c
        fin_cases c <;> simp <;> ring
      · refine ⟨i, .inl (.inr ⟨s, hs, ?_⟩)⟩
        ext c
        fin_cases c <;> simp <;> ring
    · rcases hj with rfl | rfl
      · refine ⟨G.X i, .inl (.inl (.inl ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          ?_⟩))⟩
        ext c
        fin_cases c <;> simp <;> ring
      · refine ⟨G.O i, .inl (.inl (.inl ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
          ?_⟩))⟩
        ext c
        fin_cases c <;> simp <;> ring

/-- **The arcs of a grid diagram in space.**  For every grid diagram the segments between the two
skew lines that the proofs use form a link that is ambient isotopic to the official lifted link. -/
theorem ambientIsotopic_arcSegments : Knot.AmbientIsotopic (arcSegments G) (liftedLink G) := by
  set b : ℝ → ℝ → ℝ := fun x y =>
    columnSpread (fun k => tent (G.X k) (G.O k) (y - 1 / 2)) (x - 1 / 2)
  set b' : ℝ → ℝ → ℝ := fun x y =>
    columnSpread (fun k => tent (G.O.symm k) (G.X.symm k) (x - 1 / 2)) (y - 1 / 2)
  have hb : Continuous fun p : ℝ × ℝ => b p.1 p.2 := by
    have := fun k => continuous_tent (G.X k) (G.O k)
    simp only [b, columnSpread]
    fun_prop
  have hb' : Continuous fun p : ℝ × ℝ => b' p.1 p.2 := by
    have := fun k => continuous_tent (G.O.symm k) (G.X.symm k)
    simp only [b', columnSpread]
    fun_prop
  have h0 : ∀ x y, 0 ≤ b x y := fun x y =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have h0' : ∀ x y, 0 ≤ b' x y := fun x y =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  set c : ℝ → ℝ := fun x => columnSpread (fun k => ((G.X k : ℝ) + G.O k) / 2) (x - 1 / 2)
  set c' : ℝ → ℝ := fun y => columnSpread (fun k => ((G.O.symm k : ℝ) + G.X.symm k) / 2) (y - 1 / 2)
  have hc : Continuous c := (continuous_columnSpread _).comp (continuous_sub_right _)
  have hc' : Continuous c' := (continuous_columnSpread _).comp (continuous_sub_right _)
  have h := ((ambientIsotopic_stretch hb hb' h0 h0' (liftedLink G)).trans
    (ambientIsotopic_shear hc hc' _)).trans (ambientIsotopic_scale _)
  rw [image_image, image_image] at h
  refine .symm ?_
  convert h
  -- the values at the middles of the squares
  have hbi : ∀ (i : Fin n) y, b (i + 1 / 2) (y + 1 / 2) = tent (G.X i) (G.O i) y := fun i y => by
    simp only [b, add_sub_cancel_right, columnSpread_apply]
  have hbj : ∀ (j : Fin n) x, b' (x + 1 / 2) (j + 1 / 2) = tent (G.O.symm j) (G.X.symm j) x :=
    fun j x => by simp only [b', add_sub_cancel_right, columnSpread_apply]
  have hci : ∀ i : Fin n, c (i + 1 / 2) = ((G.X i : ℝ) + G.O i) / 2 := fun i => by
    simp only [c, add_sub_cancel_right, columnSpread_apply]
  have hcj : ∀ j : Fin n, c' (j + 1 / 2) = ((G.O.symm j : ℝ) + G.X.symm j) / 2 := fun j => by
    simp only [c', add_sub_cancel_right, columnSpread_apply]
  have hmap : ∀ x y z z' : ℝ, z + (b x y * unitClamp z - b' x y * (1 - unitClamp z)) = z' →
      scale (shear c c' (stretch b b' !₂[x, y, z])) =
        !₂[(x - c' y * unitClamp (-z') - 1 / 2) * ((1 + 2 * unitClamp (z' / 2)) / 3),
          (y - c x * unitClamp (z' - 1) - 1 / 2) * ((1 + 2 * unitClamp ((1 - z') / 2)) / 3),
          (2 * z' - 1) / 3] := by
    rintro x y z _ rfl
    rfl
  have hne : ∀ i, (G.X i : ℝ) ≠ G.O i := fun i => by
    exact_mod_cast (Fin.val_ne_of_ne (G.O_ne_X i)).symm
  have hV : ∀ (i j : Fin n) (s : ℝ), (j = G.X i ∨ j = G.O i) → s ∈ Icc (0 : ℝ) 1 →
      scale (shear c c' (stretch b b' !₂[(i : ℝ) + 1 / 2, (((G.X i : ℝ) + G.O i) / 2 +
        (j - ((G.X i : ℝ) + G.O i) / 2) * s) + 1 / 2, 1])) = markPoint i j (s / 3) := by
    intro i j s hj hs
    have h1 := tent_apply (w := j) (hne i) (by rcases hj with rfl | rfl <;> simp) hs
    rw [hmap _ _ _ (2 - s) (by rw [unitClamp_of_one_le le_rfl, hbi, h1]; ring), hci,
      unitClamp_of_nonpos (by linarith [hs.2]), unitClamp_of_mem ⟨by linarith [hs.2], by
        linarith [hs.1]⟩, unitClamp_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      unitClamp_of_nonpos (by linarith [hs.2])]
    ext k
    fin_cases k <;> simp [markPoint] <;> ring
  have hsymm : ∀ i j, (j = G.X i ∨ j = G.O i) → (i : ℝ) = G.O.symm j ∨ (i : ℝ) = G.X.symm j := by
    rintro i j (rfl | rfl) <;> simp
  have hne' : ∀ j, (G.O.symm j : ℝ) ≠ G.X.symm j := fun j h => by
    have h1 : G.O.symm j = G.X.symm j := Fin.ext (by exact_mod_cast h)
    exact G.O_ne_X (G.O.symm j) (by rw [Equiv.apply_symm_apply, h1, Equiv.apply_symm_apply])
  have hU : ∀ (i j : Fin n) (s : ℝ), (j = G.X i ∨ j = G.O i) → s ∈ Icc (0 : ℝ) 1 →
      scale (shear c c' (stretch b b' !₂[(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2, s])) =
        markPoint i j ((2 - s) / 3) := by
    intro i j s hj hs
    have h1 := tent_apply (w := j) (s := 1) (hne i) (by rcases hj with rfl | rfl <;> simp) (by simp)
    have h2 := tent_apply (w := i) (s := 1) (hne' j) (hsymm i j hj) (by simp)
    rw [mul_one, add_sub_cancel, sub_self] at h1 h2
    rw [hmap _ _ _ s (by rw [hbi, hbj, h1, h2]; ring),
      unitClamp_of_nonpos (by linarith [hs.1]), unitClamp_of_mem ⟨by linarith [hs.1], by
        linarith [hs.2]⟩, unitClamp_of_nonpos (by linarith [hs.2]),
      unitClamp_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    ext k
    fin_cases k <;> simp [markPoint] <;> ring
  have hW : ∀ (i j : Fin n) (s : ℝ), (j = G.X i ∨ j = G.O i) → s ∈ Icc (0 : ℝ) 1 →
      scale (shear c c' (stretch b b' !₂[(((G.O.symm j : ℝ) + G.X.symm j) / 2 +
        (i - ((G.O.symm j : ℝ) + G.X.symm j) / 2) * s) + 1 / 2, (j : ℝ) + 1 / 2, 0])) =
        markPoint i j (1 - s / 3) := by
    intro i j s hj hs
    have h1 := tent_apply (hne' j) (hsymm i j hj) hs
    rw [hmap _ _ _ (s - 1) (by rw [unitClamp_of_nonpos le_rfl, hbj, h1]; ring), hcj,
      unitClamp_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      unitClamp_of_nonpos (by linarith [hs.2]), unitClamp_of_nonpos (by linarith [hs.2]),
      unitClamp_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    ext k
    fin_cases k <;> simp [markPoint] <;> ring
  ext p
  constructor
  · rintro ⟨i, j, s, hj, hs, rfl⟩
    rcases le_total s (1 / 3) with h3 | h3
    · refine ⟨_, (mem_liftedLink_iff G).2 ⟨i, j, hj, 3 * s, ⟨by linarith [hs.1], by linarith⟩,
        .inl rfl⟩, (hV i j _ hj ⟨by linarith [hs.1], by linarith⟩).trans ?_⟩
      rw [mul_div_cancel_left₀ _ three_ne_zero]
    rcases le_total s (2 / 3) with h4 | h4
    · refine ⟨_, (mem_liftedLink_iff G).2 ⟨i, j, hj, 2 - 3 * s, ⟨by linarith, by linarith⟩,
        .inr (.inl rfl)⟩, (hU i j _ hj ⟨by linarith, by linarith⟩).trans ?_⟩
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ three_ne_zero]
    · refine ⟨_, (mem_liftedLink_iff G).2 ⟨i, j, hj, 3 * (1 - s), ⟨by linarith [hs.2], by linarith⟩,
        .inr (.inr rfl)⟩, (hW i j _ hj ⟨by linarith [hs.2], by linarith⟩).trans ?_⟩
      rw [mul_div_cancel_left₀ _ three_ne_zero, sub_sub_cancel]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, j, hj, s, hs, rfl | rfl | rfl⟩ := (mem_liftedLink_iff G).1 hq
    · exact ⟨i, j, _, hj, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hV i j s hj hs⟩
    · exact ⟨i, j, _, hj, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hU i j s hj hs⟩
    · exact ⟨i, j, _, hj, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hW i j s hj hs⟩

end Published2.Links.GridLink

end
