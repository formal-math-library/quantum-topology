/-
The frame of slabs of the horizontal push-offs of a singular knot: the heights of the windows
and the edges of a picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabFrame
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPresents
import Canon.Lemmas.Vassiliev.PushoffFrame

/-!
# The slabs of a frame of horizontal push-offs

A frame of horizontal push-offs (`Vassiliev.IsPushoffFrame`) pushes a singular curve `κ` in a
horizontal direction, inside windows around the first parameters of the double points.  The
height `t ↦ κ t 2` is the same for all corners of the frame, and it is strictly monotone on every
closed window, so the heights of a window form an interval: the slab of the window.  With a
picture that presents one corner, the corners are presented by the pictures of one frame of
slabs (`Kontsevich.Invariance.pushoffSlabFrame`).

## Main definitions

* `Kontsevich.Invariance.pushoffSlabFrame`: the frame of slabs of the horizontal push-offs.

## Main results

* `Vassiliev.IsPushoffFrame.injOn_window`, `Vassiliev.IsPushoffFrame.image_window`,
  `Vassiliev.IsPushoffFrame.image_window_Ioo`: the height on a window.
* `Kontsevich.Invariance.height_pushoff`: all corners have the height of the singular curve.
* `Kontsevich.Invariance.presentsBy_pic`: the pictures of the frame of slabs present the corners.
* `Kontsevich.Invariance.exists_edges`: every window and every second parameter of a double
  point lies in the open arc of one edge.
* `Kontsevich.Invariance.exists_edgeParam_eq_of_mem_slab`: the points of the pushed edge at the
  heights of a slab are the points of the window.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Vassiliev

namespace IsPushoffFrame

variable {k : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
  {e : EuclideanSpace ℝ (Fin 3)} {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ}

/-- The two parameters of a double point have the same image. -/
theorem apply_eq (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) : κ (a l) = κ (b l) :=
  (hF.sing.2.2.1 _ _).2 (Or.inr ⟨l, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)

/-- The curve has the period `2π`. -/
theorem apply_add_int_mul (hF : IsPushoffFrame κ a b e up ζ δ) (t : ℝ) (m : ℤ) :
    κ (t + m * (2 * Real.pi)) = κ t :=
  (hF.sing.2.2.1 _ _).2 (Or.inl ⟨m, by ring⟩)

/-- The bumps have the period `2π`. -/
theorem bump_add_int_mul (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) (t : ℝ) (m : ℤ) :
    ζ l (t + m * (2 * Real.pi)) = ζ l t :=
  (show Function.Periodic (ζ l) (2 * Real.pi) from hF.bump_periodic l).int_mul m t

/-- The height of the curve is a continuous function of the parameter. -/
theorem continuous_height (hF : IsPushoffFrame κ a b e up ζ δ) : Continuous fun t => κ t 2 :=
  ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
    hF.sing.1).continuous

/-- The height is injective on every closed window. -/
theorem injOn_window (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) :
    InjOn (fun t => κ t 2) (Icc (a l - δ) (a l + δ)) := by
  have key : ∀ x ∈ Icc (a l - δ) (a l + δ), ∀ y ∈ Icc (a l - δ) (a l + δ), x < y →
      κ x 2 ≠ κ y 2 := by
    intro x hx y hy hxy heq
    obtain ⟨c, hc, h0⟩ := exists_deriv_eq_zero hxy hF.continuous_height.continuousOn heq
    exact hF.window_regular l c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩ h0
  intro x hx y hy heq
  rcases lt_trichotomy x y with h | h | h
  · exact absurd heq (key x hx y hy h)
  · exact h
  · exact absurd heq.symm (key y hy x hx h)

/-- The height is strictly monotone on every closed window. -/
theorem strictMonoOn_or_strictAntiOn_window (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) :
    StrictMonoOn (fun t => κ t 2) (Icc (a l - δ) (a l + δ)) ∨
      StrictAntiOn (fun t => κ t 2) (Icc (a l - δ) (a l + δ)) :=
  hF.continuous_height.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith [hF.width_pos])
    (hF.injOn_window l)

/-- The heights of a closed window form the closed interval between the heights
of its ends. -/
theorem image_window (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) :
    (fun t => κ t 2) '' Icc (a l - δ) (a l + δ) =
      Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := by
  have hlt : a l - δ < a l + δ := by linarith [hF.width_pos]
  have hc : ContinuousOn (fun t => κ t 2) (Icc (a l - δ) (a l + δ)) :=
    hF.continuous_height.continuousOn
  have hA : a l - δ ∈ Icc (a l - δ) (a l + δ) := left_mem_Icc.2 hlt.le
  have hB : a l + δ ∈ Icc (a l - δ) (a l + δ) := right_mem_Icc.2 hlt.le
  rcases hF.strictMonoOn_or_strictAntiOn_window l with h | h
  · have hAB : κ (a l - δ) 2 < κ (a l + δ) 2 := h hA hB hlt
    rw [min_eq_left hAB.le, max_eq_right hAB.le]
    refine Subset.antisymm ?_ (intermediate_value_Icc hlt.le hc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.monotoneOn hA hx hx.1, h.monotoneOn hx hB hx.2⟩
  · have hAB : κ (a l + δ) 2 < κ (a l - δ) 2 := h hA hB hlt
    rw [min_eq_right hAB.le, max_eq_left hAB.le]
    refine Subset.antisymm ?_ (intermediate_value_Icc' hlt.le hc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.antitoneOn hx hB hx.2, h.antitoneOn hA hx hx.1⟩

/-- The heights of an open window form the open interval between the heights of
its ends. -/
theorem image_window_Ioo (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) :
    (fun t => κ t 2) '' Ioo (a l - δ) (a l + δ) =
      Ioo (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := by
  have hlt : a l - δ < a l + δ := by linarith [hF.width_pos]
  have hc : ContinuousOn (fun t => κ t 2) (Icc (a l - δ) (a l + δ)) :=
    hF.continuous_height.continuousOn
  have hA : a l - δ ∈ Icc (a l - δ) (a l + δ) := left_mem_Icc.2 hlt.le
  have hB : a l + δ ∈ Icc (a l - δ) (a l + δ) := right_mem_Icc.2 hlt.le
  rcases hF.strictMonoOn_or_strictAntiOn_window l with h | h
  · have hAB : κ (a l - δ) 2 < κ (a l + δ) 2 := h hA hB hlt
    rw [min_eq_left hAB.le, max_eq_right hAB.le]
    refine Subset.antisymm ?_ (intermediate_value_Ioo hlt.le hc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h hA (Ioo_subset_Icc_self hx) hx.1, h (Ioo_subset_Icc_self hx) hB hx.2⟩
  · have hAB : κ (a l + δ) 2 < κ (a l - δ) 2 := h hA hB hlt
    rw [min_eq_right hAB.le, max_eq_left hAB.le]
    refine Subset.antisymm ?_ (intermediate_value_Ioo' hlt.le hc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h (Ioo_subset_Icc_self hx) hB hx.2, h hA (Ioo_subset_Icc_self hx) hx.1⟩

end IsPushoffFrame

end Vassiliev

namespace Kontsevich

namespace Invariance

variable {k : ℕ}

/-- The frame of slabs of the horizontal push-offs of a singular curve `κ`, over the edges of a
picture `M` cut by the parameters `s` along the height of the knot `K`: the base position of an
edge is the complex coordinate of its point on `κ`, the bump of the slab `l` is `ζ l` at that
point, the slab `l` is the interval of the heights of the window of half-width `δ` around
`a l`, its level is the height of `a l`, and `A l`, `B l` are the two edges of its crossing. -/
def pushoffSlabFrame (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a : Fin k → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (up : Fin k → Bool) (ζ : Fin k → ℝ → ℝ) (δ : ℝ)
    (K : Knot3) (M : Picture) (s : Fin (M.c + 1) → ℝ) (A B : Fin k → Fin M.c)
    (ord : Fin k → Fin k) : SlabFrame k where
  c := M.c
  up := M.up
  lo := M.lo
  hi := M.hi
  base g t := ⟨κ (edgeParam K s g t) 0, κ (edgeParam K s g t) 1⟩
  bump l g t := ζ l (edgeParam K s g t)
  dir := ⟨e 0, e 1⟩
  sg := up
  bot l := min (κ (a l - δ) 2) (κ (a l + δ) 2)
  top l := max (κ (a l - δ) 2) (κ (a l + δ) 2)
  fst := A
  snd := B
  level l := κ (a l) 2
  ord := ord

variable {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)}
  {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ} {L : (Fin k → Bool) → Knot3} {M : Picture}
  {s : Fin (M.c + 1) → ℝ} {A B : Fin k → Fin M.c} {ord : Fin k → Fin k}

/-- The corners of a frame of push-offs have the height of the singular curve. -/
theorem height_pushoff (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (ε : Fin k → Bool) : (L ε).height = fun _ t => κ t 2 := by
  funext i t
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change L ε 0 t 2 = κ t 2
  rw [hL ε t]
  simp [hF.dir_two]

/-- The pictures of the frame of slabs present the corners of the push-off, all
with the same parameters of the critical points. -/
theorem presentsBy_pic (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) (A B : Fin k → Fin M.c) (ord : Fin k → Fin k)
    (ε : Fin k → Bool) :
    Picture.PresentsBy ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).pic ε)
      (L ε) s := by
  have hh : (L ε).height = (L fun _ => true).height := by
    rw [height_pushoff hF hL, height_pushoff hF hL]
  refine ⟨hP.strictMono, hP.last, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]
    exact hP.crit
  · rw [hh]
    exact hP.up
  · rw [hh]
    exact hP.lo
  · rw [hh]
    exact hP.hi
  · intro g x hx
    rw [hh]
    have hx' : edgeParam (L fun _ => true) s g ((L fun _ => true).height 0 x) = x :=
      hP.edgeParam_height hx
    apply Complex.ext
    · simp [SlabFrame.pic, pushoffSlabFrame, integral.planar, hx', hL ε x]
    · simp [SlabFrame.pic, pushoffSlabFrame, integral.planar, hx', hL ε x]

/-- The point of an edge at the height of a parameter that lies, up to the period,
in the open arc of the edge is that parameter, moved by the period. -/
theorem edgeParam_height_add (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) {g : Fin M.c} {x : ℝ} {m : ℤ}
    (hx : x + m * (2 * Real.pi) ∈ Ioo (s g.castSucc) (s g.succ)) :
    edgeParam (L fun _ => true) s g (κ x 2) = x + m * (2 * Real.pi) := by
  have h := hP.edgeParam_height hx
  have hh : (L fun _ => true).height 0 (x + m * (2 * Real.pi)) = κ x 2 := by
    rw [height_pushoff hF hL]
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (hF.apply_add_int_mul x m)
  rwa [hh] at h

/-- Every closed window lies, up to the period, in the open arc of one edge, and
so does the second parameter of every double point. -/
theorem exists_edges (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) :
    ∃ A B : Fin k → Fin M.c,
      (∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
        x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ)) ∧
      ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ) := by
  have hh : (L fun _ => true).height 0 = fun t => κ t 2 :=
    congrFun (height_pushoff hF hL _) 0
  have hδ := hF.width_pos
  have hmid : ∀ l, a l ∈ Icc (a l - δ) (a l + δ) := fun l => ⟨by linarith, by linarith⟩
  have h1 : ∀ l, ∃ (g : Fin M.c) (m : ℤ), ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s g.castSucc) (s g.succ) := by
    intro l
    have hreg : deriv ((L fun _ => true).height 0) (a l) ≠ 0 := by
      rw [hh]
      exact hF.window_regular l (a l) (hmid l)
    obtain ⟨g, m, hgm⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero hreg
    refine ⟨g, m, fun x hx => ?_⟩
    -- the moved window contains no critical parameter
    have hcrit : ∀ y, deriv ((L fun _ => true).height 0) y = 0 →
        y - m * (2 * Real.pi) ∉ Icc (a l - δ) (a l + δ) := by
      intro y hy hmem
      refine hF.window_regular l _ hmem ?_
      have hper := (periodic_deriv_height (L fun _ => true)).int_mul m (y - m * (2 * Real.pi))
      rw [sub_add_cancel] at hper
      rw [← hh, ← hper]
      exact hy
    constructor
    · by_contra hcon
      exact hcrit _ (hP.deriv_height_castSucc g)
        ⟨by linarith [hx.1, not_lt.1 hcon], by linarith [hgm.1]⟩
    · by_contra hcon
      exact hcrit _ (hP.deriv_height_succ g)
        ⟨by linarith [hgm.2], by linarith [hx.2, not_lt.1 hcon]⟩
  have h2 : ∀ l, ∃ (g : Fin M.c) (m : ℤ),
      b l + m * (2 * Real.pi) ∈ Ioo (s g.castSucc) (s g.succ) := by
    intro l
    have hreg : deriv ((L fun _ => true).height 0) (b l) ≠ 0 := by
      rw [hh]
      intro h0
      exact hF.window_noncritical l (a l) (hmid l) (b l) h0 (by rw [hF.apply_eq l])
    exact hP.exists_mem_Ioo_of_deriv_ne_zero hreg
  choose A hA using h1
  choose B hB using h2
  exact ⟨A, B, hA, hB⟩

/-- The point of the pushed edge at a height of the closed slab lies in the closed
window, moved by the period. -/
theorem exists_edgeParam_eq_of_mem_slab (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) {l : Fin k} {g : Fin M.c} {m : ℤ}
    (hm : ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s g.castSucc) (s g.succ)) {t : ℝ}
    (ht : t ∈ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2))) :
    ∃ x ∈ Icc (a l - δ) (a l + δ), κ x 2 = t ∧
      edgeParam (L fun _ => true) s g t = x + m * (2 * Real.pi) := by
  rw [← hF.image_window l] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact ⟨x, hx, rfl, edgeParam_height_add hF hL hP (hm x hx)⟩

end Invariance

end Kontsevich

end
