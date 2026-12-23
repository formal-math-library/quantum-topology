/-
Families of framed curves between points, and the ribbon graphs in the cube that they draw.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlabGraph
import Canon.Lemmas.Links2.Proofs.StrandFamily.Graph
import Canon.RibbonGraph.Family

/-!
# Ribbon graphs in the cube drawn by families of framed curves

The proofs about ribbon graphs move systems of framed circles and arcs in space, whose coupons are
points, and single out the times at which the system is a ribbon graph.  In the official ribbon
graphs of the cube the coupons are squares.  A family draws an official ribbon graph when the
coupons of this graph are small squares round the points of the coupons and its ribbons are the
parts of the curves outside of these squares.  For this the slab of heights between `-1` and `1` is
read in the cube, and a band given by a vector along it is given by its normal on the front side.

## Main definitions

* `Published2.Links.StrandFamily.IsTame F δ s`: at the time `s` the curves of the family `F` are
  smooth, stay over the square, are vertical near the two levels and straight up to the distance `δ`
  from the coupons.
* `Published2.Links.StrandFamily.shape F r s n`: the parts of the curves outside of the squares,
  with the vectors `n` along them, and the squares.
* `Published2.Links.StrandFamily.IsDrawn F δ r s n D`: they are the ribbon graph `D`.

## Main result

* `Published2.Links.StrandFamily.IsDrawn.isRibbon`: a family that draws an official ribbon graph is
  a ribbon graph for the proofs.

The converse is shown in `Canon.Lemmas.Links2.Proofs.StrandFamily.Diagram`.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.StrandFamily

open Canon (TangleEnd CouponColour)
open Canon.Skein.RibbonLevel
open Published2.Links.RibbonGraph (slabVector)
open Published3.Links.StrandGraph (side sidePort stopBase strandColour)
open RibbonGraphB (det3 level outward openCube openSquare unitSquare Boundary Diagram Shape)
open RibbonSkein.OtherBridge (slabInv)

/-! ### Levels as boundaries -/

section Level

/-- A point of a level as a point of the square. -/
def levelPoint (c : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((c.1.2 + 1) / 2, (c.1.1 + 1) / 2)

/-- The normal of a vertical band, on its front side, at a point of a level. -/
def levelNormal (c : (ℝ × ℝ) × (ℝ × ℝ)) (ε : Bool) : ℝ × ℝ :=
  (-(outward ε * c.2.1), outward ε * c.2.2)

/-- Heights in the cube as heights in space. -/
theorem height_mem_of_slabInv {z : Point} (h : (slabInv (-1) 1 z).2.2 ∈ Ioo (0 : ℝ) 1) :
    z 1 ∈ Ioo (-1 : ℝ) 1 := by
  simp only [slabInv] at h
  constructor <;> linarith [h.1, h.2]

variable {V : Type u} {n : ℕ}

/-- A level of coloured directed points inside the square as a boundary. -/
def levelBoundary (c : Level (Fin n)) (e : Fin n → TangleEnd V) (hc : IsLevel c)
    (h : ∀ i, levelPoint (c i) ∈ openSquare) : Boundary V where
  pts := range fun i => (levelPoint (c i), levelNormal (c i) (e i).2, (e i).1, (e i).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact h i
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h0
    refine hc.2 i ?_
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    have h3 : outward (e i).2 ≠ 0 := by cases (e i).2 <;> simp [outward]
    simp only [levelNormal, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, mul_eq_zero, h3,
      false_or] at h1 h2
    exact Prod.ext h1 h2
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    simp only [levelPoint] at h1 h2
    rw [hc.1 (show (c i).1 = (c j).1 from Prod.ext (by linarith) (by linarith))]

end Level

/-! ### The ends of the arcs -/

section Stop

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
  {K : Strands V Coupon} {F : K.Family} {s : ℝ}

/-- Where an arc has its end `k`. -/
def stop (K : Strands V Coupon) (i : Fin K.numEdges) (k : Bool) :
    Stop K.label K.numBottom K.numTop :=
  cond k (K.head i).1 (K.tail i).1

/-- The base of the ribbon of an arc at the place of its end. -/
theorem stopBase_stop (i : Fin K.numEdges) (k : Bool) :
    stopBase K (stop K i k) = (finSumFinEquiv (.inr i), k) := by
  cases k
  exacts [Published3.Links.StrandGraph.stopBase_tail i,
    Published3.Links.StrandGraph.stopBase_head i]

/-- Different ends of arcs are at different places. -/
theorem stop_injective {i j : Fin K.numEdges} {k l : Bool} (h : stop K i k = stop K j l) :
    i = j ∧ k = l := by
  have h1 := congrArg (stopBase K) h
  rw [stopBase_stop, stopBase_stop] at h1
  exact ⟨Sum.inr_injective (finSumFinEquiv.injective (congrArg Prod.fst h1)),
    congrArg Prod.snd h1⟩

/-- An arc runs into the place of its last end and out of that of its first one. -/
theorem stopArrives_stop (i : Fin K.numEdges) (k : Bool) :
    stopArrives K.bottom K.top (stop K i k) = k := by
  cases k
  exacts [(K.tail i).2, (K.head i).2]

/-- Every place is the end of an arc. -/
theorem exists_stop_eq (x : Stop K.label K.numBottom K.numTop) : ∃ i k, stop K i k = x := by
  rcases Published3.Links.StrandGraph.stop_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [⟨i, true, rfl⟩, ⟨i, false, rfl⟩]

/-- An arc has the colour of the places of its ends. -/
theorem colour_stop (i : Fin K.numEdges) (k : Bool) :
    K.edgeColour i = (stopEnd K.bottom K.top (stop K i k)).1 := by
  cases k
  exacts [K.colour_tail i, K.colour_head i]

/-- The velocity at an end of an arc, pointing away from its place. -/
theorem outward_stop (i : Fin K.numEdges) (k : Bool) :
    F.outward s (stop K i k) = -(outward k • F.velocity (.inr i) s (level k)) := by
  have h := stopArrives_stop i k
  rw [Strands.Family.outward]
  cases k
  · rw [dif_neg (by simp [h])]
    simp [stop, outward, level]
  · rw [dif_pos h]
    simp [stop, outward, level]

/-- The points of the two levels. -/
def levelAt (F : K.Family) (x : Fin K.numBottom ⊕ Fin K.numTop) : (ℝ × ℝ) × (ℝ × ℝ) :=
  Sum.elim F.bottom F.top x

/-- The colours and directions at the two levels. -/
def endAt (K : Strands V Coupon) (x : Fin K.numBottom ⊕ Fin K.numTop) : TangleEnd V :=
  Sum.elim K.bottom K.top x

/-- The direction of a point of a level. -/
theorem endAt_stop {i : Fin K.numEdges} {k : Bool} {x : Fin K.numBottom ⊕ Fin K.numTop}
    (hx : stop K i k = .inr x) : (endAt K x).2 = (k == x.isRight) := by
  have h := stopArrives_stop i k
  rw [hx] at h
  rcases x with j | j
  · simpa [stopArrives, endAt, Bool.not_eq_eq_eq_not] using h
  · simpa [stopArrives, endAt] using h

end Stop

/-! ### The curves at a time -/

section Curves

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
  {K : Strands V Coupon} {F : K.Family} {δ r s : ℝ}

variable (F) in
/-- At the time `s` the curves of the family run like those of a ribbon graph in the cube, except
that they may meet and be tangent to their framings: they are smooth, stay over the open square, and
near their ends at the two levels the arcs are vertical.  Up to the distance `δ` from their ends at
coupons the arcs are straight, with constant framings, in the planes that face the viewer. -/
structure IsTame (δ s : ℝ) : Prop where
  contDiff : ∀ e, ContDiff ℝ ∞ (F.curve e s)
  edge_level : ∀ i k, F.edge i (s, level k) = F.stopData s (stop K i k)
  mem_square : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    (F.curve e s t).1 0 ∈ Ioo (-1 : ℝ) 1 ∧ (F.curve e s t).1 2 ∈ Ioo (-1 : ℝ) 1
  coupon_mem_square : ∀ c, F.coupon c s 0 ∈ Ioo (-1 : ℝ) 1 ∧ F.coupon c s 2 ∈ Ioo (-1 : ℝ) 1
  vertical : ∀ i k x, stop K i k = .inr x → ∀ᶠ t in 𝓝[Icc 0 1] (level k),
    (F.edge i (s, t)).1 0 = (F.edge i (s, level k)).1 0 ∧
      (F.edge i (s, t)).1 2 = (F.edge i (s, level k)).1 2
  straight : ∀ i k x, stop K i k = .inl x → ∀ t ∈ Icc (0 : ℝ) 1, |t - level k| ≤ δ →
    F.edge i (s, t) = F.stopData s (.inl x) +
      ((t - level k) • F.velocity (.inr i) s (level k), 0)
  flat : ∀ i k x, stop K i k = .inl x → F.velocity (.inr i) s (level k) 2 = 0

variable (F s) in
/-- A curve at a time, read in the cube. -/
def place (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) : ℝ × ℝ × ℝ :=
  slabInv (-1) 1 (F.curve e s t).1

variable (F s) in
/-- The framing vectors of a curve at a time, read in the cube. -/
def band (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) : ℝ × ℝ × ℝ :=
  slabVector (-1) 1 (F.curve e s t).2

variable (F s) in
/-- The velocity of a curve at a time, read in the cube. -/
def speed (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) : ℝ × ℝ × ℝ :=
  slabVector (-1) 1 (F.velocity e s t)

/-- The curves read in the cube are smooth. -/
theorem IsTame.contDiff_place (h : IsTame F δ s) (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContDiff ℝ ∞ (place F s e) :=
  RibbonGraph.contDiff_slabInv.comp (h.contDiff e).fst

/-- The framing vectors read in the cube are smooth. -/
theorem IsTame.contDiff_band (h : IsTame F δ s) (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContDiff ℝ ∞ (band F s e) :=
  (slabVector (-1) 1).toContinuousLinearMap.contDiff.comp (h.contDiff e).snd

/-- The velocity of a curve read in the cube. -/
theorem IsTame.hasDerivAt_place (h : IsTame F δ s) (e : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (place F s e) (speed F s e t) t := by
  have h1 : HasDerivAt (fun t => (F.curve e s t).1) (deriv (fun t => (F.curve e s t).1) t) t :=
    ((h.contDiff e).fst.differentiable (by simp) t).hasDerivAt
  have h2 : F.velocity e s t = deriv (fun t => (F.curve e s t).1) t := by
    rcases e with i | i
    · rfl
    · exact h1.differentiableAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  rw [speed, h2]
  exact (RibbonGraph.hasFDerivAt_slabInv _).comp_hasDerivAt t h1

/-- The circles have period one. -/
theorem periodic_place (i : Fin K.numLoops) : Periodic (place F s (.inl i)) 1 := fun t =>
  congrArg (fun z : Point × Point => slabInv (-1) 1 z.1) (F.periodic i s t)

/-- The framing vectors of the circles have period one. -/
theorem periodic_band (i : Fin K.numLoops) : Periodic (band F s (.inl i)) 1 := fun t =>
  congrArg (fun z : Point × Point => slabVector (-1) 1 z.2) (F.periodic i s t)

/-- The position of the end of an arc in the cube. -/
theorem IsTame.place_level (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    place F s (.inr i) (level k) =
      ((levelPoint (levelAt F x)).1, (levelPoint (levelAt F x)).2, level x.isRight) := by
  show slabInv (-1) 1 (F.edge i (s, level k)).1 = _
  rw [h.edge_level, hx]
  rcases x with j | j <;>
    simp [Strands.Family.stopData, slabInv, levelPoint, levelAt, level]

/-- The framing vector at the end of an arc in the cube. -/
theorem IsTame.band_level (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    band F s (.inr i) (level k) = ((levelAt F x).2.2 / 2, (levelAt F x).2.1 / 2, 0) := by
  show slabVector (-1) 1 (F.edge i (s, level k)).2 = _
  rw [h.edge_level, hx]
  rcases x with j | j <;> simp [Strands.Family.stopData, slabVector, levelAt]

/-- The end of a parameter interval. -/
theorem level_mem (k : Bool) : level k ∈ Icc (0 : ℝ) 1 :=
  RibbonGraphB.level_mem_Icc k

/-- At its ends at the levels an arc is vertical. -/
theorem IsTame.speed_level (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    (speed F s (.inr i) (level k)).1 = 0 ∧ (speed F s (.inr i) (level k)).2.1 = 0 := by
  have hd := h.hasDerivAt_place (.inr i) (level_mem k)
  have hu := uniqueDiffOn_Icc one_pos (level k) (level_mem k)
  have h1 : (fun t => (place F s (.inr i) t).1) =ᶠ[𝓝[Icc 0 1] (level k)]
      fun _ => (place F s (.inr i) (level k)).1 :=
    (h.vertical i k x hx).mono fun t ht => congrArg (fun x : ℝ => (x + 1) / 2) ht.2
  have h2 : (fun t => (place F s (.inr i) t).2.1) =ᶠ[𝓝[Icc 0 1] (level k)]
      fun _ => (place F s (.inr i) (level k)).2.1 :=
    (h.vertical i k x hx).mono fun t ht => congrArg (fun x : ℝ => (x + 1) / 2) ht.1
  have d1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ hd
  have d2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ hd
  exact ⟨hu.eq_deriv _ d1.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq h1 rfl),
    hu.eq_deriv _ d2.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq h2 rfl)⟩

/-- The rate at which an arc rises at an end, in the direction of the point of the level there, is a
positive multiple of the rate at which it leaves the face. -/
theorem outward_mul_speed {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    outward (endAt K x).2 * (speed F s (.inr i) (level k)).2.2 =
      -outward x.isRight * F.outward s (.inr x) 1 / 2 := by
  rw [endAt_stop hx, ← hx, outward_stop]
  simp only [speed, slabVector, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk,
    AddHom.coe_mk]
  cases k <;> cases x.isRight <;> simp [outward] <;> ring

/-- The points of the two levels are in the open square. -/
theorem IsTame.levelPoint_mem (h : IsTame F δ s) (x : Fin K.numBottom ⊕ Fin K.numTop) :
    levelPoint (levelAt F x) ∈ openSquare := by
  obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr x)
  have h1 := h.place_level hx
  have h2 := h.mem_square (.inr i) (level k) (level_mem k)
  have e1 : ((F.curve (.inr i) s (level k)).1 2 + 1) / 2 = (levelPoint (levelAt F x)).1 :=
    congrArg Prod.fst h1
  have e2 : ((F.curve (.inr i) s (level k)).1 0 + 1) / 2 = (levelPoint (levelAt F x)).2 :=
    congrArg (fun q => q.2.1) h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [← e1, ← e2] <;>
    linarith [h2.1.1, h2.1.2, h2.2.1, h2.2.2]

/-- The boundary at the bottom. -/
def lower (h : IsTame F δ s) (hc : IsLevel F.bottom) : Boundary V :=
  levelBoundary F.bottom K.bottom hc fun j => h.levelPoint_mem (.inl j)

/-- The boundary at the top. -/
def upper (h : IsTame F δ s) (hc : IsLevel F.top) : Boundary V :=
  levelBoundary F.top K.top hc fun j => h.levelPoint_mem (.inr j)

/-- The points of the two boundaries are those of the two levels. -/
theorem mem_pts_iff (h : IsTame F δ s) (hc : IsLevel F.bottom) (hc' : IsLevel F.top) (top : Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) :
    a ∈ (if top then upper h hc' else lower h hc).pts ↔ ∃ x, x.isRight = top ∧
      a = (levelPoint (levelAt F x), levelNormal (levelAt F x) (endAt K x).2, endAt K x) := by
  cases top
  · constructor
    · rintro ⟨j, rfl⟩
      exact ⟨.inl j, rfl, rfl⟩
    · rintro ⟨j | j, hj, rfl⟩
      · exact ⟨j, rfl⟩
      · simp at hj
  · constructor
    · rintro ⟨j, rfl⟩
      exact ⟨.inr j, rfl, rfl⟩
    · rintro ⟨j | j, hj, rfl⟩
      · simp at hj
      · exact ⟨j, rfl⟩

/-! ### Small squares round the points of the coupons -/

variable (F r s) in
/-- The square in the cube round the point of a coupon, of width `r` and height `r ^ 2`. -/
def square (c : Fin K.numCoupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slabInv (-1) 1 (F.coupon c s) + (0, r * (q.1 - 1 / 2), r ^ 2 * (q.2 - 1 / 2))

variable (F r s) in
/-- The time during which an arc runs in the square of a coupon at its end `k`. -/
def cut (i : Fin K.numEdges) (k : Bool) : ℝ :=
  if (stop K i k).isLeft then r ^ 2 / |F.velocity (.inr i) s (level k) 1| else 0

variable (F r s) in
/-- The parameters of the part of a curve that is outside of the squares. -/
def param (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) : ℝ :=
  Sum.elim (fun _ => t) (fun i => cut F r s i false +
    (1 - cut F r s i true - cut F r s i false) * t) e

variable (F r s) in
/-- Where an arc leaves the square of a coupon, on its lower or upper side. -/
def foot (x : Σ c, (K.label c).Port) : ℝ :=
  1 / 2 + r * F.outward s (.inl x) 0 / (2 * |F.outward s (.inl x) 1|)

variable (F r s) in
/-- The ray from the middle of the square of a coupon to the place where an arc leaves it. -/
def ray (x : Σ c, (K.label c).Port) (l : ℝ) : ℝ × ℝ :=
  (1 / 2 + l * (foot F r s x - 1 / 2), 1 / 2 + l * (level x.2.isRight - 1 / 2))

/-- The time in the square of a coupon. -/
theorem cut_eq {i : Fin K.numEdges} {k : Bool} {x : Σ c, (K.label c).Port}
    (hx : stop K i k = .inl x) : cut F r s i k = r ^ 2 / |F.outward s (.inl x) 1| := by
  rw [cut, if_pos (by simp [hx]), ← hx, outward_stop]
  cases k <;> simp [outward]

/-- An arc that ends at a level is not cut off there. -/
theorem cut_eq_zero {i : Fin K.numEdges} {k : Bool} {x : Fin K.numBottom ⊕ Fin K.numTop}
    (hx : stop K i k = .inr x) : cut F r s i k = 0 :=
  if_neg (by simp [hx])

/-- The part of an arc outside of the squares begins where the arc leaves them. -/
theorem param_level (i : Fin K.numEdges) (k : Bool) :
    param F r s (.inr i) (level k) = level k - outward k * cut F r s i k := by
  cases k <;> simp [param, level, outward]

/-- Near a coupon an arc runs straight away from it. -/
theorem IsTame.place_near (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : |t - level k| ≤ δ) :
    place F s (.inr i) t = slabInv (-1) 1 (F.coupon x.1 s) +
      (0, |t - level k| * (F.outward s (.inl x) 0 / 2),
        |t - level k| * (F.outward s (.inl x) 1 / 2)) := by
  have h1 : (t - level k) • F.velocity (.inr i) s (level k) =
      |t - level k| • F.outward s (.inl x) := by
    rw [← hx, outward_stop]
    cases k
    · simp [level, outward, abs_of_nonneg ht.1]
    · simp only [level, outward, if_true, one_smul, smul_neg]
      rw [abs_of_nonpos (by linarith [ht.2]), neg_smul, neg_neg]
  have h2 : F.outward s (.inl x) 2 = 0 := by
    rw [← hx, outward_stop]
    simp [h.flat i k x hx]
  have h3 : place F s (.inr i) t = slabInv (-1) 1
      (F.coupon x.1 s + |t - level k| • F.outward s (.inl x)) := by
    rw [← h1]
    exact congrArg (fun z : Point × Point => slabInv (-1) 1 z.1) (h.straight i k x hx t ht hδ)
  rw [h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [slabInv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.snd_add, Prod.fst_add,
      h2] <;> ring

/-- Near a coupon an arc has constant velocity and constant framing vectors. -/
theorem IsTame.velocity_near (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : |t - level k| < δ) : F.velocity (.inr i) s t = F.velocity (.inr i) s (level k) ∧
      (F.curve (.inr i) s t).2 = (F.stopData s (.inl x)).2 := by
  constructor
  · have h2 : HasDerivWithinAt (fun u => (F.stopData s (.inl x)).1 +
        (u - level k) • F.velocity (.inr i) s (level k))
        ((1 : ℝ) • F.velocity (.inr i) s (level k)) (Icc 0 1) t :=
      (((hasDerivWithinAt_id t _).sub_const _).smul_const _).const_add _
    rw [one_smul] at h2
    refine (h2.congr_of_eventuallyEq ?_ ?_).derivWithin (uniqueDiffOn_Icc one_pos t ht)
    · have h3 : ∀ᶠ u in 𝓝[Icc 0 1] t, |u - level k| < δ :=
        nhdsWithin_le_nhds ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt
          |>.eventually (gt_mem_nhds hδ))
      filter_upwards [h3, self_mem_nhdsWithin] with u hu hu'
      exact congrArg Prod.fst (h.straight i k x hx u hu' hu.le)
    · exact congrArg Prod.fst (h.straight i k x hx t ht hδ.le)
  · refine (congrArg Prod.snd (h.straight i k x hx t ht hδ.le)).trans ?_
    simp

/-- The way up or down from the middle of a square to its sides. -/
theorem outward_eq (b : Bool) : outward b = 2 * (level b - 1 / 2) := by
  cases b <;> norm_num [outward, level]

/-- In the square of a coupon an arc runs along the ray from the middle to the place where it leaves
the square. -/
theorem IsTame.place_eq_ray (h : IsTame F δ s) (hr : 0 < r) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x)
    (hw : 0 < outward x.2.isRight * F.outward s (.inl x) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : |t - level k| ≤ δ) :
    place F s (.inr i) t = square F r s x.1 (ray F r s x (|t - level k| / cut F r s i k)) := by
  have h4 : 0 < |F.outward s (.inl x) 1| := abs_pos.2 fun h0 => by simp [h0] at hw
  have h5 : outward x.2.isRight * |F.outward s (.inl x) 1| = F.outward s (.inl x) 1 := by
    cases hb : x.2.isRight <;> rw [hb] at hw
    · rw [abs_of_neg (by simpa [outward] using hw)]
      simp [outward]
    · rw [abs_of_pos (by simpa [outward] using hw)]
      simp [outward]
  rw [h.place_near hx ht hδ, cut_eq hx, square, ray, foot]
  generalize F.outward s (.inl x) = w at *
  refine congrArg (slabInv (-1) 1 _ + ·) (Prod.ext rfl (Prod.ext ?_ ?_))
  · show |t - level k| * (w 0 / 2) = _
    field_simp
    ring
  · refine Eq.trans (b := |t - level k| * (level x.2.isRight - 1 / 2) * |w 1|) ?_ ?_
    · rw [outward_eq] at h5
      linear_combination -(|t - level k| / 2) * h5
    · field_simp
      ring

/-- Arcs leave a square in the order of their slopes. -/
theorem foot_lt_foot_iff (hr : 0 < r) {x y : Σ c, (K.label c).Port} :
    foot F r s x < foot F r s y ↔ F.outward s (.inl x) 0 / |F.outward s (.inl x) 1| <
      F.outward s (.inl y) 0 / |F.outward s (.inl y) 1| := by
  have h1 : ∀ x, foot F r s x =
      1 / 2 + r / 2 * (F.outward s (.inl x) 0 / |F.outward s (.inl x) 1|) := fun x => by
    rw [foot, div_mul_div_comm]
  rw [h1, h1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (by positivity)]

/-- The rays to the sides of a square run inside it. -/
theorem ray_mem {x : Σ c, (K.label c).Port} (hf : foot F r s x ∈ Ioo (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Ico (0 : ℝ) 1) :
    ray F r s x l ∈ unitSquare ∧ (ray F r s x l).2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (ray F r s x l).2 ∈ Ioo (0 : ℝ) 1 := by
    cases hx : x.2.isRight <;> simp only [ray, hx, level] <;> constructor <;> norm_num <;>
      linarith [hl.1, hl.2]
  refine ⟨⟨⟨?_, ?_⟩, Ioo_subset_Icc_self h1⟩, h1⟩ <;> simp only [ray] <;>
    nlinarith [hl.1, hl.2, hf.1, hf.2]

/-- Different rays of a square meet in its middle only. -/
theorem ray_eq {c : Fin K.numCoupons} {p p' : (K.label c).Port}
    (hf : ∀ top, StrictMono fun j => foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩) {l l' : ℝ} (hl : 0 ≤ l)
    (hl' : 0 ≤ l') (he : ray F r s ⟨c, p⟩ l = ray F r s ⟨c, p'⟩ l') :
    (p = p' ∧ l = l') ∨ (l = 0 ∧ l' = 0) := by
  obtain ⟨⟨b, j⟩, rfl⟩ := (sidePort _).surjective p
  obtain ⟨⟨b', j'⟩, rfl⟩ := (sidePort _).surjective p'
  have hb : ∀ b j, (sidePort (K.label c) ⟨b, j⟩).isRight = b := by
    rintro (_ | _) j <;> rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have h3 : l * outward b = l' * outward b' := by
    rw [outward_eq, outward_eq]
    simp only [hb] at h2
    linarith
  rcases hl.eq_or_lt with rfl | h0
  · exact .inr ⟨rfl, by cases b' <;> simpa [outward, eq_comm] using h3⟩
  · left
    obtain ⟨rfl, rfl⟩ : b = b' ∧ l = l' := by
      cases b <;> cases b' <;> simp only [outward, if_true, Bool.false_eq_true, if_false] at h3 <;>
        constructor <;> first | rfl | linarith
    refine ⟨?_, rfl⟩
    rw [(hf b).injective (mul_left_cancel₀ h0.ne' (by linarith) :
      foot F r s ⟨c, sidePort _ ⟨b, j⟩⟩ = foot F r s ⟨c, sidePort _ ⟨b, j'⟩⟩)]

/-- The middle of the square of a coupon. -/
theorem square_middle (c : Fin K.numCoupons) :
    square F r s c (1 / 2, 1 / 2) = slabInv (-1) 1 (F.coupon c s) := by
  simp [square]

end Curves

/-! ### Ribbon graphs in the cube drawn by a family -/

section Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {K : Strands V (CouponColour V)} {F : K.Family} {δ r s : ℝ}
  {n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ × ℝ × ℝ} {A B : Boundary V} {D : Diagram A B}

variable (F r s n) in
/-- The curves of a family at a time, cut off at the squares round the points of the coupons, with
the vectors `n` along them, and these squares: what a ribbon graph in the cube consists of. -/
def shape : Shape V :=
  .mk (strandGraph K) (strandColouring K)
    (fun ρ t => place F s (finSumFinEquiv.symm ρ) (param F r s (finSumFinEquiv.symm ρ) t))
    (fun ρ => n (finSumFinEquiv.symm ρ)) (square F r s)

variable (F δ r s n) in
/-- The family **draws** the ribbon graph `D` in the cube at the time `s`: the coupons of `D` are
small squares round the points of the coupons of the family, and its ribbons are the parts of the
curves of the family outside of these squares, with normals of their bands on the front sides as
framing vectors. -/
structure IsDrawn (D : Diagram A B) : Prop where
  pos : 0 < r
  cut_lt : ∀ i k, cut F r s i k < min δ (1 / 2)
  front : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < det3 (speed F s e (param F r s e t)) (band F s e (param F r s e t)) (n e t)
  shape_eq : D.shape = shape F r s n

section Back

/-- The ribbon graph that a family draws, with the curves of the family in place of its own. -/
def IsDrawn.explicit (hD : IsDrawn F δ r s n D) : Diagram A B :=
  D.ofShape _ hD.shape_eq

variable (hD : IsDrawn F δ r s n D)
include hD

/-- The ribbons of a drawn graph are the curves of the family outside of the squares. -/
theorem IsDrawn.strand_eq (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) :
    hD.explicit.strand (finSumFinEquiv e) t = place F s e (param F r s e t) := by
  show place F s (finSumFinEquiv.symm (finSumFinEquiv e))
    (param F r s (finSumFinEquiv.symm (finSumFinEquiv e)) t) = _
  rw [Equiv.symm_apply_apply]

/-- Outside of the squares the curves of a drawn family do not meet. -/
theorem IsDrawn.eq_of_place_eq {e e' : Fin K.numLoops ⊕ Fin K.numEdges} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : place F s e (param F r s e t) = place F s e' (param F r s e' t')) :
    e = e' ∧ (t = t' ∨ e.isLeft = true ∧ |t - t'| = 1) := by
  rw [← hD.strand_eq, ← hD.strand_eq] at he
  have h1 := hD.explicit.strand_injective (finSumFinEquiv e) (finSumFinEquiv e') t t' ht ht' he
  refine ⟨finSumFinEquiv.injective h1.1, h1.2.imp_right fun h => ⟨?_, h.2⟩⟩
  have h2 : (finSumFinEquiv.symm (finSumFinEquiv e)).isLeft = true := h.1
  rwa [Equiv.symm_apply_apply] at h2

/-- The squares are disjoint and embedded. -/
theorem IsDrawn.eq_of_square_eq {c c' : Fin K.numCoupons} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (he : square F r s c q = square F r s c' q') : c = c' ∧ q = q' :=
  hD.explicit.plaque_injective c c' q q' hq hq' he

/-- Outside of the squares a curve of a drawn family meets a square only where it leaves it. -/
theorem IsDrawn.eq_level_of_place_eq {e : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {c : Fin K.numCoupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : place F s e (param F r s e t) = square F r s c q) : ∃ top, q.2 = level top := by
  obtain ⟨k, top, -, -, h⟩ := hD.explicit.strand_plaque (finSumFinEquiv e) c t q ht hq
    ((hD.strand_eq e t).trans he)
  exact ⟨top, h⟩

/-- The squares lie inside the cube. -/
theorem IsDrawn.square_mem (c : Fin K.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    square F r s c q ∈ openCube :=
  hD.explicit.plaque_mem_openCube c q hq

/-- Along each side of the square of a coupon the arcs leave it in the order of their places. -/
theorem IsDrawn.exists_feet (c : Fin K.numCoupons) (top : Bool) :
    ∃ X : Fin (side (K.label c) top).length → ℝ, StrictMono X ∧ (∀ j, X j ∈ Ioo (0 : ℝ) 1) ∧
      ∀ j i k, stop K i k = .inl ⟨c, sidePort _ ⟨top, j⟩⟩ →
        place F s (.inr i) (param F r s (.inr i) (level k)) = square F r s c (X j, level top) := by
  obtain ⟨xs, h1, h2, h3⟩ := hD.explicit.legs_attached c top
  obtain ⟨h4, h5⟩ := List.forall₂_iff_get.1 h3
  have h6 : (side (K.label c) top).length = xs.length := (List.length_ofFn (n := _)).symm.trans h4
  refine ⟨fun j => xs.get (j.cast h6), fun i j hij => h1.strictMono_get hij,
    fun j => h2 _ (List.get_mem _ _), fun j i k hx => ?_⟩
  have h7 := (h5 j (h4 ▸ (j.cast h6).2) (j.cast h6).2).1
  have h8 : (hD.explicit.graph.legs c top).get ⟨j, h4 ▸ (j.cast h6).2⟩ =
      (finSumFinEquiv (.inr i), k) :=
    (List.get_ofFn _ _).trans ((congrArg (stopBase K) hx).symm.trans (stopBase_stop i k))
  rw [h8] at h7
  exact (hD.strand_eq _ _).symm.trans h7

/-- The arcs at a side of a coupon leave it on that side, in their order. -/
theorem IsDrawn.feet (h : IsTame F δ s) (c : Fin K.numCoupons) (top : Bool) :
    (∀ j, 0 < outward top * F.outward s (.inl ⟨c, sidePort _ ⟨top, j⟩⟩) 1) ∧
      (StrictMono fun j => foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩) ∧
      ∀ j, foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨X, h1, h2, h3⟩ := hD.exists_feet c top
  have hr := hD.pos
  have key : ∀ j, 0 < outward top * F.outward s (.inl ⟨c, sidePort _ ⟨top, j⟩⟩) 1 ∧
      foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩ = X j := fun j => by
    obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inl ⟨c, sidePort _ ⟨top, j⟩⟩)
    have h4 := h3 j i k hx
    have h5 := hD.cut_lt i k
    have h6 : 0 ≤ cut F r s i k := by
      rw [cut_eq hx]
      positivity
    have h7 : |param F r s (.inr i) (level k) - level k| = cut F r s i k := by
      rw [param_level]
      cases k <;> simp [outward, abs_of_nonneg h6]
    have h8 : param F r s (.inr i) (level k) ∈ Icc (0 : ℝ) 1 := by
      rw [param_level]
      have h9 := h5.trans_le (min_le_right _ _)
      cases k <;> simp [outward, level] <;> constructor <;> linarith
    rw [h.place_near hx h8 (h7.le.trans (h5.le.trans (min_le_left _ _))), h7, square] at h4
    have h9 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (add_left_cancel h4)
    have h10 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (add_left_cancel h4)
    have h11 := cut_eq (F := F) (r := r) (s := s) hx
    dsimp only at h9 h10
    rw [foot]
    generalize F.outward s (.inl ⟨c, sidePort _ ⟨top, j⟩⟩) = w at *
    have h12 : outward top * w 1 * cut F r s i k = r ^ 2 := by
      have h13 : outward top * outward top = 1 := by cases top <;> simp [outward]
      have h14 := outward_eq top
      linear_combination 2 * outward top * h10 - r ^ 2 * outward top * h14 + r ^ 2 * h13
    have h13 : 0 < outward top * w 1 := by
      by_contra h0
      have h14 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) h6
      rw [h12] at h14
      exact absurd h14 (not_le.2 (by positivity))
    have h14 : 0 < |w 1| := abs_pos.2 fun h0 => by simp [h0] at h13
    refine ⟨h13, ?_⟩
    rw [h11] at h9
    field_simp at h9 ⊢
    linear_combination h9
  refine ⟨fun j => (key j).1, ?_, fun j => (key j).2 ▸ h2 j⟩
  simpa only [(key _).2] using h1

/-- A point of a curve is outside of the squares or inside the square of a coupon at an end of an
arc. -/
theorem IsDrawn.param_cases (e : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (∃ u ∈ Icc (0 : ℝ) 1, param F r s e u = t) ∨
      ∃ i k x, e = .inr i ∧ stop K i k = .inl x ∧ |t - level k| < cut F r s i k := by
  rcases e with i | i
  · exact .inl ⟨t, ht, rfl⟩
  have h0 : ∀ k, 0 < cut F r s i k → ∃ x, stop K i k = .inl x := fun k hk => by
    cases hx : stop K i k with
    | inl x => exact ⟨x, rfl⟩
    | inr x => exact absurd (cut_eq_zero hx) hk.ne'
  have h1 := fun k => (hD.cut_lt i k).trans_le (min_le_right _ _)
  rcases lt_or_ge t (cut F r s i false) with h2 | h2
  · obtain ⟨x, hx⟩ := h0 false (ht.1.trans_lt h2)
    exact .inr ⟨i, false, x, rfl, hx, by simpa [level, abs_of_nonneg ht.1] using h2⟩
  rcases lt_or_ge (1 - cut F r s i true) t with h3 | h3
  · obtain ⟨x, hx⟩ := h0 true (by linarith [ht.2])
    refine .inr ⟨i, true, x, rfl, hx, ?_⟩
    rw [level, if_pos rfl, abs_of_nonpos (by linarith [ht.2])]
    linarith
  have h4 : 0 < 1 - cut F r s i true - cut F r s i false := by linarith [h1 true, h1 false]
  refine .inl ⟨(t - cut F r s i false) / (1 - cut F r s i true - cut F r s i false),
    ⟨div_nonneg (by linarith) h4.le, (div_le_one h4).2 (by linarith)⟩, ?_⟩
  simp only [param, Sum.elim_inr]
  field_simp
  ring

/-- In the square of a coupon the arcs of a drawn family run along the rays. -/
theorem IsDrawn.place_inner (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : |t - level k| < cut F r s i k) : ∃ l ∈ Ico (0 : ℝ) 1, l * cut F r s i k = |t - level k| ∧
      place F s (.inr i) t = square F r s x.1 (ray F r s x l) ∧
      ray F r s x l ∈ unitSquare ∧ (ray F r s x l).2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 : 0 < cut F r s i k := (abs_nonneg _).trans_lt hc
  obtain ⟨c, p⟩ := x
  obtain ⟨⟨b, j⟩, rfl⟩ := (sidePort _).surjective p
  obtain ⟨h1, -, h2⟩ := hD.feet h c b
  have hb : (sidePort (K.label c) ⟨b, j⟩).isRight = b := by cases b <;> rfl
  have h3 : |t - level k| / cut F r s i k ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one h0).2 hc⟩
  refine ⟨_, h3, div_mul_cancel₀ _ h0.ne', ?_, ray_mem (h2 j) h3⟩
  refine h.place_eq_ray hD.pos hx ?_ ht (hc.trans (hD.cut_lt i k) |>.le.trans (min_le_left _ _))
  rw [hb]
  exact h1 j

/-- Except for the ends at the levels, the curves of a drawn family lie inside the cube. -/
theorem IsDrawn.place_mem (h : IsTame F δ s) {e : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (he : ∀ i k x, e = .inr i → stop K i k = .inr x → t ≠ level k) :
    place F s e t ∈ openCube := by
  rcases hD.param_cases e ht with ⟨u, hu, rfl⟩ | ⟨i, k, x, rfl, hx, hc⟩
  · rw [← hD.strand_eq]
    refine hD.explicit.strand_mem_openCube _ _ hu fun k hk hu' => ?_
    rcases e with i | i
    · exact absurd hk.1 (by simp [IsDrawn.explicit, Diagram.ofShape, shape, strandGraph])
    · have h1 := (isFree_strandGraph_iff (stop K i k)).1 (by rw [stopBase_stop]; exact hk)
      obtain ⟨x, hx⟩ := Sum.isRight_iff.1 h1
      refine he i k x rfl hx ?_
      rw [hu', param_level, cut_eq_zero hx, mul_zero, sub_zero]
  · obtain ⟨l, -, -, h1, h2, -⟩ := hD.place_inner h hx ht hc
    exact h1 ▸ hD.square_mem _ h2

/-- A point of a curve of a drawn family that is the point of a coupon is an end of an arc. -/
theorem IsDrawn.eq_level_of_eq_coupon (h : IsTame F δ s) {e : Fin K.numLoops ⊕ Fin K.numEdges}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {c : Fin K.numCoupons}
    (he : (F.curve e s t).1 = F.coupon c s) : ∃ k, t = level k ∧ e.isRight = true := by
  have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
    constructor <;> constructor <;> norm_num
  have he' : place F s e t = square F r s c (1 / 2, 1 / 2) :=
    (congrArg (slabInv (-1) 1) he).trans (square_middle c).symm
  rcases hD.param_cases e ht with ⟨u, hu, rfl⟩ | ⟨i, k, x, rfl, hx, hc⟩
  · obtain ⟨top, h1⟩ := hD.eq_level_of_place_eq hu hm he'
    cases top <;> norm_num [level] at h1
  · obtain ⟨l, hl, h0, h1, h2, -⟩ := hD.place_inner h hx ht hc
    have h3 := congrArg Prod.snd (hD.eq_of_square_eq h2 hm (h1.symm.trans he')).2
    have h4 : l = 0 := by
      simp only [ray] at h3
      cases hb : x.2.isRight <;>
        simp only [hb, level, if_true, Bool.false_eq_true, if_false] at h3 <;> linarith
    rw [h4, zero_mul] at h0
    exact ⟨k, sub_eq_zero.1 (abs_eq_zero.1 h0.symm), rfl⟩

/-- The curves of a drawn family meet at coupons only. -/
theorem IsDrawn.embedded (h : IsTame F δ s) {e e' : Fin K.numLoops ⊕ Fin K.numEdges} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : (F.curve e s t).1 = (F.curve e' s t').1) :
    (e = e' ∧ (t = t' ∨ e.isLeft = true ∧ |t - t'| = 1)) ∨
      ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ ∃ c, (F.curve e s t).1 = F.coupon c s ∧
        e.isRight ∧ e'.isRight) := by
  have he' : place F s e t = place F s e' t' := congrArg (slabInv (-1) 1) he
  rcases hD.param_cases e ht with ⟨u, hu, rfl⟩ | ⟨i, k, x, rfl, hx, hc⟩ <;>
    rcases hD.param_cases e' ht' with ⟨u', hu', rfl⟩ | ⟨i', k', x', rfl, hx', hc'⟩
  · obtain ⟨rfl, h1⟩ := hD.eq_of_place_eq hu hu' he'
    refine .inl ⟨rfl, h1.imp (congrArg _) fun h1 => ⟨h1.1, ?_⟩⟩
    rcases e with i | i
    · exact h1.2
    · simp at h1
  · obtain ⟨l, -, -, h1, h2, h3⟩ := hD.place_inner h hx' ht' hc'
    obtain ⟨top, h4⟩ := hD.eq_level_of_place_eq hu h2 (he'.trans h1)
    rw [h4] at h3
    cases top <;> simp [level] at h3
  · obtain ⟨l, -, -, h1, h2, h3⟩ := hD.place_inner h hx ht hc
    obtain ⟨top, h4⟩ := hD.eq_level_of_place_eq hu' h2 (he'.symm.trans h1)
    rw [h4] at h3
    cases top <;> simp [level] at h3
  · obtain ⟨l, hl, h0, h1, h2, -⟩ := hD.place_inner h hx ht hc
    obtain ⟨l', hl', h0', h1', h2', -⟩ := hD.place_inner h hx' ht' hc'
    obtain ⟨c, p⟩ := x
    obtain ⟨c', p'⟩ := x'
    obtain ⟨h3, h4⟩ := hD.eq_of_square_eq h2 h2' (h1.symm.trans (he'.trans h1'))
    obtain rfl : c = c' := h3
    rcases ray_eq (fun top => (hD.feet h c top).2.1) hl.1 hl'.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := stop_injective (hx.trans hx'.symm)
      refine .inl ⟨rfl, .inl ?_⟩
      have h5 := h0.symm.trans h0'
      cases k
      · simpa [level, abs_of_nonneg ht.1, abs_of_nonneg ht'.1] using h5
      · rw [level, if_pos rfl, abs_of_nonpos (by linarith [ht.2]),
          abs_of_nonpos (by linarith [ht'.2])] at h5
        linarith
    · rw [zero_mul] at h0 h0'
      have h5 := sub_eq_zero.1 (abs_eq_zero.1 h0.symm)
      have h5' := sub_eq_zero.1 (abs_eq_zero.1 h0'.symm)
      have h6 : ∀ k, level k = 0 ∨ level k = 1 := by intro k; cases k <;> simp [level]
      refine .inr ⟨h5 ▸ h6 k, h5' ▸ h6 k', c, ?_, rfl, rfl⟩
      rw [h5]
      refine (congrArg Prod.fst (h.edge_level i k)).trans ?_
      rw [hx]
      rfl

/-- Velocity and framing vector of a curve of a drawn family are independent. -/
theorem IsDrawn.independent (h : IsTame F δ s) (e : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ ![F.velocity e s t, (F.curve e s t).2] := by
  rcases hD.param_cases e ht with ⟨u, hu, rfl⟩ | ⟨i, k, x, rfl, hx, hc⟩
  · have h1 := hD.front e u hu
    have h2 : det3 (speed F s e (param F r s e u)) (-n e u) (band F s e (param F r s e u)) ≠ 0 := by
      refine ne_of_gt (h1.trans_eq ?_)
      simp only [det3, Prod.fst_neg, Prod.snd_neg]
      ring
    refine LinearIndependent.of_comp (slabVector (-1) 1) ?_
    have h3 : ![speed F s e (param F r s e u), band F s e (param F r s e u)] = slabVector (-1) 1 ∘
        ![F.velocity e s (param F r s e u), (F.curve e s (param F r s e u)).2] := by
      ext1 k
      fin_cases k <;> rfl
    exact h3 ▸ RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero h2
  · have hδ := hc.trans ((hD.cut_lt i k).trans_le (min_le_left _ _))
    obtain ⟨h1, h2⟩ := h.velocity_near hx ht hδ
    have h3 : F.velocity (.inr i) s (level k) 1 ≠ 0 := fun h0 => by
      obtain ⟨c, p⟩ := x
      obtain ⟨⟨b, j⟩, rfl⟩ := (sidePort _).surjective p
      have h4 := (hD.feet h c b).1 j
      rw [← hx, outward_stop] at h4
      simp [h0] at h4
    rw [h1, h2, LinearIndependent.pair_iff]
    intro a b hab
    have e1 := congrArg (fun z : Point => z 1) hab
    have e0 := congrArg (fun z : Point => z 0) hab
    simp only [Strands.Family.stopData] at e1 e0
    obtain rfl : a = 0 := by simpa [h3] using e1
    refine ⟨rfl, ?_⟩
    simp at e0
    split_ifs at e0 <;> simpa using e0

/-- The curves of a drawn family stay between the two levels. -/
theorem IsDrawn.height_mem (h : IsTame F δ s) (e : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (place F s e t).2.2 ∈ Icc (0 : ℝ) 1 := by
  by_cases he : ∀ i k x, e = .inr i → stop K i k = .inr x → t ≠ level k
  · exact Ioo_subset_Icc_self (hD.place_mem h ht he).2
  · push Not at he
    obtain ⟨i, k, x, rfl, hx, rfl⟩ := he
    exact (congrArg (fun q => q.2.2) (h.place_level hx)).symm ▸ level_mem _

/-- An arc of a drawn family leaves the face at its end. -/
theorem IsDrawn.speed_pos (h : IsTame F δ s) {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    0 < outward (endAt K x).2 * (speed F s (.inr i) (level k)).2.2 := by
  have hx' : (place F s (.inr i) (level k)).2.2 = level x.isRight :=
    congrArg (fun q => q.2.2) (h.place_level hx)
  have hmax : IsLocalMaxOn (fun t => outward x.isRight * (place F s (.inr i) t).2.2) (Icc 0 1)
      (level k) := by
    refine eventually_mem_nhdsWithin.mono fun t ht => ?_
    have h1 := hD.height_mem h (.inr i) ht
    simp only [hx']
    cases x.isRight <;> simp [outward, level, h1.1, h1.2]
  have d := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _
      (h.hasDerivAt_place (.inr i) (level_mem k))).const_mul (outward x.isRight)
  have hy : level k + -outward k ∈ Icc (0 : ℝ) 1 := by
    cases k <;> simp [level, outward]
  have hy' : -outward k ∈ posTangentConeAt (Icc (0 : ℝ) 1) (level k) := by
    have := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) 1).segment_subset (level_mem k) hy)
    rwa [add_sub_cancel_left] at this
  have h1 := hmax.hasFDerivWithinAt_nonpos d.hasFDerivAt.hasFDerivWithinAt hy'
  have h2 : speed F s (.inr i) (level k) ≠ 0 := fun h0 =>
    (hD.independent h (.inr i) (level_mem k)).ne_zero 0 (LeftInverse.injective
      (RibbonGraph.slabLinear_slabVector (by norm_num : (-1 : ℝ) ≠ 1)) (h0.trans (map_zero _).symm))
  obtain ⟨h3, h4⟩ := h.speed_level hx
  have h5 : (speed F s (.inr i) (level k)).2.2 ≠ 0 := fun h0 =>
    h2 (Prod.ext h3 (Prod.ext h4 h0))
  rw [endAt_stop hx]
  refine lt_of_le_of_ne ?_ (mul_ne_zero ?_ h5).symm
  · have h6 : -outward k *
        (outward x.isRight * (speed F s (.inr i) (level k)).2.2) ≤ 0 := by
      simpa using h1
    revert h6
    cases k <;> cases x.isRight <;> simp [outward]
  · cases k <;> cases x.isRight <;> simp [outward]

/-- The points of the levels of a drawn family are framed. -/
theorem IsDrawn.levelAt_ne_zero (h : IsTame F δ s) (x : Fin K.numBottom ⊕ Fin K.numTop) :
    (levelAt F x).2 ≠ 0 := by
  obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr x)
  intro h0
  refine (hD.independent h (.inr i) (level_mem k)).ne_zero 1 (LeftInverse.injective
    (RibbonGraph.slabLinear_slabVector (by norm_num : (-1 : ℝ) ≠ 1)) ?_)
  exact ((h.band_level hx).trans (by simp [h0])).trans (map_zero _).symm

/-- The points of a level of a drawn family are distinct. -/
theorem IsDrawn.levelAt_injective (h : IsTame F δ s) {x y : Fin K.numBottom ⊕ Fin K.numTop}
    (hxy : x.isRight = y.isRight) (he : (levelAt F x).1 = (levelAt F y).1) : x = y := by
  obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr x)
  obtain ⟨j, l, hy⟩ := exists_stop_eq (K := K) (.inr y)
  have h0 : param F r s (.inr i) (level k) = level k := by
    rw [param_level, cut_eq_zero hx, mul_zero, sub_zero]
  have h0' : param F r s (.inr j) (level l) = level l := by
    rw [param_level, cut_eq_zero hy, mul_zero, sub_zero]
  obtain ⟨h1, h2⟩ := hD.eq_of_place_eq (e := .inr i) (e' := .inr j) (level_mem k) (level_mem l) (by
    rw [h0, h0', h.place_level hx, h.place_level hy, hxy]
    simp [levelPoint, he])
  obtain rfl := Sum.inr_injective h1
  have h3 : k = l := by
    rcases h2 with h2 | h2
    · cases k <;> cases l <;> simp [level] at h2 ⊢
    · exact absurd h2.1 (by simp)
  subst h3
  exact Sum.inr_injective (hx.symm.trans hy)

/-- **A family that draws a ribbon graph is a ribbon graph.** -/
theorem IsDrawn.isRibbon (h : IsTame F δ s) : F.IsRibbon s where
  edge_zero i := h.edge_level i false
  edge_one i := h.edge_level i true
  independent e t ht := hD.independent h e ht
  embedded e e' t ht t' ht' he := by
    have hsub : ∀ e : Fin K.numLoops ⊕ Fin K.numEdges,
        Strands.Family.paramSet e ⊆ Icc (0 : ℝ) 1 := by
      rintro (i | i)
      exacts [Ico_subset_Icc_self, Subset.rfl]
    refine (hD.embedded h (hsub e ht) (hsub e' ht') he).imp_left fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
    subst h1
    refine h2.resolve_right fun h2 => ?_
    rcases e with i | i
    · have h3 : t ∈ Ico (0 : ℝ) 1 := ht
      have h4 : t' ∈ Ico (0 : ℝ) 1 := ht'
      refine absurd h2.2 (abs_lt.2 ⟨?_, ?_⟩).ne <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · simp at h2
  loop_ne_coupon i t c he := by
    have h1 : Periodic (fun t => F.loop i (s, t)) 1 := fun t => F.periodic i s t
    have h2 := h1.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one, Int.self_sub_floor] at h2
    obtain ⟨-, -, h3⟩ := hD.eq_level_of_eq_coupon h (e := .inl i)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ((congrArg Prod.fst h2).trans he)
    simp at h3
  edge_ne_coupon i t ht c he := by
    obtain ⟨k, rfl, -⟩ := hD.eq_level_of_eq_coupon h (e := .inr i) (Ioo_subset_Icc_self ht) he
    cases k <;> simp [level] at ht
  coupon_injective c c' he := by
    have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
      constructor <;> constructor <;> norm_num
    refine (hD.eq_of_square_eq hm hm ?_).1
    rw [square_middle, square_middle]
    exact congrArg _ he
  isLevel_bottom := ⟨fun _ _ he => Sum.inl_injective (hD.levelAt_injective h (x := .inl _)
    (y := .inl _) rfl he), fun j => hD.levelAt_ne_zero h (.inl j)⟩
  isLevel_top := ⟨fun _ _ he => Sum.inr_injective (hD.levelAt_injective h (x := .inr _)
    (y := .inr _) rfl he), fun j => hD.levelAt_ne_zero h (.inr j)⟩
  loop_mem i t := by
    have h1 := (hD.place_mem h (e := .inl i) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      (by simp)).2
    have h2 := (periodic_place (F := F) (s := s) i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one, Int.self_sub_floor] at h2
    rw [h2] at h1
    exact height_mem_of_slabInv h1
  edge_mem i t ht := height_mem_of_slabInv (hD.place_mem h (e := .inr i) (Ioo_subset_Icc_self ht)
    fun _ k _ _ _ h1 => by subst h1; cases k <;> simp [level] at ht).2
  coupon_mem c := by
    have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
      constructor <;> constructor <;> norm_num
    have h1 := hD.square_mem c hm
    rw [square_middle] at h1
    exact height_mem_of_slabInv h1.2
  outward_bottom c i := by
    have h1 : 0 < outward false * F.outward s (.inl ⟨c, .inl i⟩) 1 := (hD.feet h c false).1 i
    simpa [outward] using h1
  outward_top c j := by
    have h1 : 0 < outward true * F.outward s (.inl ⟨c, .inr j⟩) 1 := (hD.feet h c true).1 j
    simpa [outward] using h1
  outward_start j := by
    obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr (.inl j))
    have h1 := hD.speed_pos h hx
    rw [outward_mul_speed hx] at h1
    simpa [outward] using h1
  outward_finish j := by
    obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr (.inr j))
    have h1 := hD.speed_pos h hx
    rw [outward_mul_speed hx] at h1
    simp [outward] at h1
    linarith
  order_bottom c i j hij := by
    obtain ⟨h1, h2, -⟩ := hD.feet h c false
    have h3 : foot F r s ⟨c, .inl i⟩ < foot F r s ⟨c, .inl j⟩ := h2 hij
    have h4 : ∀ i, F.outward s (.inl ⟨c, .inl i⟩) 1 < 0 := fun i => by
      have h5 : 0 < outward false * F.outward s (.inl ⟨c, .inl i⟩) 1 := h1 i
      simpa [outward] using h5
    rw [foot_lt_foot_iff hD.pos] at h3
    rwa [abs_of_neg (h4 i), abs_of_neg (h4 j)] at h3
  order_top c i j hij := by
    obtain ⟨h1, h2, -⟩ := hD.feet h c true
    have h3 : foot F r s ⟨c, .inr i⟩ < foot F r s ⟨c, .inr j⟩ := h2 hij
    have h4 : ∀ j, 0 < F.outward s (.inl ⟨c, .inr j⟩) 1 := fun j => by
      have h5 : 0 < outward true * F.outward s (.inl ⟨c, .inr j⟩) 1 := h1 j
      simpa [outward] using h5
    rw [foot_lt_foot_iff hD.pos] at h3
    rwa [abs_of_pos (h4 i), abs_of_pos (h4 j)] at h3

end Back

end Diagram

end Published2.Links.StrandFamily
