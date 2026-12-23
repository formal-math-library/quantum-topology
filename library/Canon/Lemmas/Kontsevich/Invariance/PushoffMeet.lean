/-
In its slab the pushed edge of a frame of push-offs meets no other edge.
-/
import Canon.Lemmas.Kontsevich.Invariance.PushoffSlabs
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords
import Canon.Lemmas.Analysis.PeriodicArcs

/-!
# In its slab the pushed edge meets no other edge

A frame of horizontal push-offs of a singular curve `κ` gives a frame of slabs over the edges of
a picture of its corners (`Kontsevich.Invariance.pushoffSlabFrame`).  At a height of the slab of a
double point, the point of the pushed edge lies in the window of the double point.  A second
point of the curve at the same height with the same complex coordinate is then the second branch
of a double point, and the windows are at pairwise disjoint heights, so it is the second branch of
the double point of the slab itself, at the level of the crossing.  The same argument with the
pairs of points that differ by a multiple of the direction of the push shows that, where the bump
does not vanish, no other edge is on the line through the pushed edge in that direction.

## Main statements

* `Kontsevich.Invariance.pushoffSlabFrame_base_ne`: in its slab the pushed edge meets no other
  edge, except the second edge of the crossing at the level of the crossing.
* `Kontsevich.Invariance.pushoffSlabFrame_im_ne`: where the bump is not zero, no other edge is on
  the line through the pushed edge in the direction of the push, with the same exception.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Vassiliev

namespace IsPushoffFrame

variable {k : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
  {e : EuclideanSpace ℝ (Fin 3)} {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ}

/-- Two parameters that are the same point of the circle have the same image. -/
theorem apply_eq_of_samePt (hF : IsPushoffFrame κ a b e up ζ δ) {x y : ℝ} (h : SamePt x y) :
    κ x = κ y := by
  obtain ⟨m, hm⟩ := h
  have hx : x = y + m * (2 * Real.pi) := by linarith
  rw [hx, hF.apply_add_int_mul]

/-- The first parameter of a double point lies in its closed window. -/
theorem center_mem_window (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) :
    a l ∈ Icc (a l - δ) (a l + δ) :=
  ⟨by linarith [hF.width_pos], by linarith [hF.width_pos]⟩

/-- A point of the closed window of a double point at the height of the first parameter of a
double point is in the window of that double point: the two double points are the same. -/
theorem eq_of_height_eq_center (hF : IsPushoffFrame κ a b e up ζ δ) {l l' : Fin k} {x : ℝ}
    (hx : x ∈ Icc (a l - δ) (a l + δ)) (h : κ x 2 = κ (a l') 2) : l' = l := by
  by_contra hne
  exact hF.window_disjoint l l' (fun h' => hne h'.symm) x hx (a l') (hF.center_mem_window l') h

/-- The direction of the push, as a complex number, is not zero. -/
theorem dir_ne_zero (hF : IsPushoffFrame κ a b e up ζ δ) : (⟨e 0, e 1⟩ : ℂ) ≠ 0 := by
  intro h0
  have h1 : e 0 = 0 := congrArg Complex.re h0
  have h2 : e 1 = 0 := congrArg Complex.im h0
  have he : e = 0 := by
    ext i
    fin_cases i
    · exact h1
    · exact h2
    · exact hF.dir_two
  have hn := hF.norm_dir
  rw [he, norm_zero] at hn
  exact zero_ne_one hn

end IsPushoffFrame

end Vassiliev

namespace Kontsevich

namespace Invariance

variable {k : ℕ}

variable {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)}
  {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ} {L : (Fin k → Bool) → Knot3} {M : Picture}
  {s : Fin (M.c + 1) → ℝ} {A B : Fin k → Fin M.c} {ord : Fin k → Fin k}

/-- Two points of the open arcs of two edges that are the same point of the circle lie on the
same edge. -/
theorem Picture.PresentsBy.eq_of_samePt {K : Knot3} (hP : M.PresentsBy K s) {g g' : Fin M.c}
    {x y : ℝ} (hx : x ∈ Ioo (s g.castSucc) (s g.succ))
    (hy : y ∈ Ioo (s g'.castSucc) (s g'.succ)) (h : SamePt x y) : g = g' := by
  by_contra hne
  exact PeriodicArcs.not_exists_int_of_mem_Ioo hP.strictMono hP.last hne hx hy h

/-- At a height of the closed slab of a double point, the points of the pushed edge and of
another edge: a parameter `x₀` of the closed window with that height, whose translate by a
multiple of the period is the point of the pushed edge, and the point `y` of the other edge, in
its open arc and at the same height. -/
theorem exists_pushoff_points (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (l : Fin k) (g : Fin M.c) (t : ℝ)
    (ht : t ∈ Icc ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).bot l)
      ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).top l))
    (h1 : M.lo g < t) (h2 : t < M.hi g) :
    ∃ (x₀ : ℝ) (m : ℤ), x₀ ∈ Icc (a l - δ) (a l + δ) ∧ κ x₀ 2 = t ∧
      x₀ + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ) ∧
      edgeParam (L fun _ => true) s (A l) t = x₀ + m * (2 * Real.pi) ∧
      edgeParam (L fun _ => true) s g t ∈ Ioo (s g.castSucc) (s g.succ) ∧
      κ (edgeParam (L fun _ => true) s g t) 2 = t := by
  obtain ⟨m, hm⟩ := hA l
  have ht' : t ∈ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2))
      (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := ht
  obtain ⟨x₀, hx₀, hx₀t, hxeq⟩ := exists_edgeParam_eq_of_mem_slab hF hL hP hm ht'
  have hal : M.Alive g t := And.intro h1 h2
  have hyt : (L fun _ => true).height 0 (edgeParam (L fun _ => true) s g t) = t :=
    hP.height_edgeParam hal
  rw [height_pushoff hF hL fun _ => true] at hyt
  exact ⟨x₀, m, hx₀, hx₀t, hm x₀ hx₀, hxeq, hP.edgeParam_mem hal, hyt⟩

/-- In its slab the pushed edge meets no other edge, except the second edge of the crossing at
the level of the crossing. -/
theorem pushoffSlabFrame_base_ne (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (hB : ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ))
    (l : Fin k) (g : Fin M.c) (t : ℝ) (hg : g ≠ A l)
    (ht : t ∈ Icc ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).bot l)
      ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).top l))
    (h1 : M.lo g < t) (h2 : t < M.hi g) (h3 : g = B l → t ≠ κ (a l) 2) :
    (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (A l) t ≠
      (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g t := by
  obtain ⟨x₀, m, hx₀, hx₀t, hx, hxeq, hy, hyt⟩ :=
    exists_pushoff_points hF hL hP hA l g t ht h1 h2
  intro hbase
  have hbase' : (⟨κ (edgeParam (L fun _ => true) s (A l) t) 0,
      κ (edgeParam (L fun _ => true) s (A l) t) 1⟩ : ℂ) =
      ⟨κ (edgeParam (L fun _ => true) s g t) 0, κ (edgeParam (L fun _ => true) s g t) 1⟩ :=
    hbase
  rw [hxeq] at hbase'
  generalize edgeParam (L fun _ => true) s g t = y at hy hyt hbase'
  have hκx : κ (x₀ + m * (2 * Real.pi)) = κ x₀ := hF.apply_add_int_mul x₀ m
  -- the two points of the curve coincide
  have heq : κ (x₀ + m * (2 * Real.pi)) = κ y := by
    ext i
    fin_cases i
    · exact congrArg Complex.re hbase'
    · exact congrArg Complex.im hbase'
    · show κ (x₀ + m * (2 * Real.pi)) 2 = κ y 2
      rw [hκx, hx₀t, hyt]
  have hxx₀ : SamePt (x₀ + m * (2 * Real.pi)) x₀ := ⟨m, by ring⟩
  rcases (hF.sing.2.2.1 _ _).1 heq with hsame | ⟨l', hl'⟩
  · exact hg (hP.eq_of_samePt hx hy hsame).symm
  · rcases hl' with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · -- the pushed edge is at the double point: the other edge is the second edge
      have hta : κ x₀ 2 = κ (a l') 2 := by rw [← hκx, hF.apply_eq_of_samePt hxa]
      have hll : l' = l := hF.eq_of_height_eq_center hx₀ hta
      subst hll
      obtain ⟨m', hm'⟩ := hB l'
      have hyb' : SamePt y (b l' + m' * (2 * Real.pi)) := by
        obtain ⟨n, hn⟩ := hyb
        exact ⟨n - m', by push_cast; linarith⟩
      exact h3 (hP.eq_of_samePt hy hm' hyb') (by rw [← hx₀t, hta])
    · -- the other edge is at the first parameter of a double point: this is impossible
      have hta : κ x₀ 2 = κ (a l') 2 := by rw [hx₀t, ← hyt, hF.apply_eq_of_samePt hya]
      have hll : l' = l := hF.eq_of_height_eq_center hx₀ hta
      subst hll
      have hx₀a : x₀ = a l' := hF.injOn_window l' hx₀ (hF.center_mem_window l') hta
      refine hF.chordParams.2.2 l' l' ?_
      obtain ⟨n, hn⟩ := hxb
      exact ⟨n - m, by push_cast; linarith⟩

/-- Where the bump is not zero, no other edge is on the line through the pushed edge in the
direction of the push, except the second edge of the crossing at the level of the crossing. -/
theorem pushoffSlabFrame_im_ne (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (hB : ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ))
    (l : Fin k) (g : Fin M.c) (t : ℝ) (hg : g ≠ A l)
    (ht : t ∈ Icc ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).bot l)
      ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).top l))
    (h1 : M.lo g < t) (h2 : t < M.hi g) (h3 : g = B l → t ≠ κ (a l) 2)
    (h4 : (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).bump l (A l) t ≠ 0) :
    (((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (A l) t -
      (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g t) /
        (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir).im ≠ 0 := by
  have hne := pushoffSlabFrame_base_ne (ord := ord) hF hL hP hA hB l g t hg ht h1 h2 h3
  obtain ⟨x₀, m, hx₀, hx₀t, hx, hxeq, hy, hyt⟩ :=
    exists_pushoff_points hF hL hP hA l g t ht h1 h2
  have hdir : (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir ≠ 0 :=
    hF.dir_ne_zero
  intro him
  set w : ℂ := ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (A l) t -
    (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g t) /
      (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir with hw
  -- the difference of the base positions is a real multiple of the direction
  have hmul : (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (A l) t -
      (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g t =
        (w.re : ℂ) * (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir := by
    have hwre : (w.re : ℂ) = w := Complex.ext rfl (by simp [him])
    rw [hwre, hw, div_mul_cancel₀ _ hdir]
  have hr : w.re ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hmul
    exact hne hmul
  have hmul' : (⟨κ (edgeParam (L fun _ => true) s (A l) t) 0,
      κ (edgeParam (L fun _ => true) s (A l) t) 1⟩ : ℂ) -
      ⟨κ (edgeParam (L fun _ => true) s g t) 0, κ (edgeParam (L fun _ => true) s g t) 1⟩ =
      (w.re : ℂ) * ⟨e 0, e 1⟩ := hmul
  have h4' : ζ l (edgeParam (L fun _ => true) s (A l) t) ≠ 0 := h4
  rw [hxeq] at hmul' h4'
  generalize edgeParam (L fun _ => true) s g t = y at hy hyt hmul'
  have hκx : κ (x₀ + m * (2 * Real.pi)) = κ x₀ := hF.apply_add_int_mul x₀ m
  -- the two points of the curve differ by a nonzero multiple of the direction of the push
  have hdiff : κ (x₀ + m * (2 * Real.pi)) - κ y = w.re • e := by
    ext i
    fin_cases i
    · have := congrArg Complex.re hmul'
      simpa using this
    · have := congrArg Complex.im hmul'
      simpa using this
    · show κ (x₀ + m * (2 * Real.pi)) 2 - κ y 2 = w.re * e 2
      rw [hκx, hx₀t, hyt, hF.dir_two, sub_self, mul_zero]
  exact h4' (hF.off_crossings l _ _ _ hr hdiff).1

end Invariance

end Kontsevich

end
