/-
Families of framed curves between points, at a time, as ribbon graphs in the cube.
-/
import Canon.Lemmas.Links2.Proofs.StrandFamily.Drawn

/-!
# Families of framed curves and ribbon graphs in the cube

The coupons of a ribbon graph are points in the proofs and squares in the official theory.  At a
time at which a family of framed curves is a ribbon graph for the proofs, small squares round the
points of its coupons meet only the arcs that end there.  The curves outside of the squares are the
ribbons, and the squares the coupons, of an official ribbon graph in the cube.

## Main definitions

* `Published2.Links.StrandFamily.IsFine F δ r s`: the squares of width `r` are small enough.
* `Published2.Links.StrandFamily.diagram`: the official ribbon graph.

## Main results

* `Published2.Links.StrandFamily.eventually_isFine`: all small squares are small enough.
* `Published2.Links.StrandFamily.isRibbon_iff`: a tame family is a ribbon graph at a time if and
  only if it draws an official ribbon graph in the cube.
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
open RibbonGraphB (det3 cross3 level outward openCube openSquare unitSquare Boundary Diagram Shape)
open RibbonSkein.OtherBridge (slabInv)

section Normal

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
  {K : Strands V Coupon} {F : K.Family} {δ r s : ℝ}

/-- The base of an arc at its end is free when the end is at a level. -/
theorem isFree_stop_iff (i : Fin K.numEdges) (k : Bool) :
    (strandGraph K).IsFree (finSumFinEquiv (.inr i), k) ↔ (stop K i k).isRight = true := by
  rw [← isFree_strandGraph_iff, stopBase_stop]
  rfl

/-- The base of an arc at its end at a coupon is a leg of the coupon. -/
theorem mem_legs {i : Fin K.numEdges} {k : Bool} {c : Fin K.numCoupons} {p : (K.label c).Port}
    (hx : stop K i k = .inl ⟨c, p⟩) :
    (finSumFinEquiv (.inr i), k) ∈ (strandGraph K).legs c p.isRight := by
  have h1 := stopBase_mem_legs c ((sidePort (K.label c)).symm p)
  rw [Equiv.apply_symm_apply, ← hx, stopBase_stop] at h1
  rcases p with j | j <;> exact h1

/-- The normal of the band at a point of a level, as a vector of space. -/
def normalAt (F : K.Family) (x : Fin K.numBottom ⊕ Fin K.numTop) : ℝ × ℝ × ℝ :=
  ((levelNormal (levelAt F x) (endAt K x).2).1, (levelNormal (levelAt F x) (endAt K x).2).2, 0)

/-- The normal of the band at an end of an arc: at a level it is that of the point there, and at a
coupon it points away from the viewer. -/
def endNormal (F : K.Family) (i : Fin K.numEdges) (k : Bool) : ℝ × ℝ × ℝ :=
  Sum.elim (fun _ => (1, 0, 0)) (normalAt F) (stop K i k)

variable (F δ r s) in
/-- The squares round the points of the coupons are inside the cube, disjoint, and so small that the
arcs run straight in them and leave them through their lower and upper sides, and that they meet
nothing else. -/
structure IsFine : Prop where
  pos : 0 < r
  cut_lt : ∀ i k, cut F r s i k < min δ (1 / 2)
  foot_mem : ∀ x, foot F r s x ∈ Ioo (0 : ℝ) 1
  square_mem : ∀ c, ∀ q ∈ unitSquare, square F r s c q ∈ openCube
  eq_of_square_eq : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    square F r s c q = square F r s c' q' → c = c'
  near : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, place F s e t = square F r s c q →
    ∃ i k p, e = .inr i ∧ stop K i k = .inl ⟨c, p⟩ ∧ |t - level k| ≤ δ

variable (F r s) in
/-- Normals of the bands outside of the squares, on their front sides, with given values near the
ends. -/
structure IsNormal (n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ∀ e, ContDiff ℝ ∞ (n e)
  periodic : ∀ i, Periodic (n (.inl i)) 1
  det_pos : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < det3 (speed F s e (param F r s e t)) (band F s e (param F r s e t)) (n e t)
  eventually_eq : ∀ i k, ∀ᶠ t in 𝓝 (level k), n (.inr i) t = endNormal F i k

/-- The arcs of a ribbon graph leave a coupon on the sides of their places. -/
theorem outward_coupon_pos (R : F.IsRibbon s) (x : Σ c, (K.label c).Port) :
    0 < outward x.2.isRight * F.outward s (.inl x) 1 := by
  obtain ⟨c, j | j⟩ := x
  · simpa [outward] using R.outward_bottom c j
  · simpa [outward] using R.outward_top c j

/-- An arc runs for a positive time in the square of a coupon. -/
theorem cut_pos (R : F.IsRibbon s) (hr : 0 < r) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x) : 0 < cut F r s i k := by
  rw [cut_eq hx]
  have h1 : 0 < |F.outward s (.inl x) 1| := abs_pos.2 fun h0 => by
    simpa [h0] using outward_coupon_pos R x
  positivity

/-- The time in a square is not negative. -/
theorem cut_nonneg (i : Fin K.numEdges) (k : Bool) : 0 ≤ cut F r s i k := by
  rw [cut]
  split_ifs <;> positivity

/-- Outside of the squares an arc is run through forwards. -/
theorem param_mem {i : Fin K.numEdges} (hc : ∀ k, cut F r s i k < 1 / 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : Bool) :
    cut F r s i k ≤ |param F r s (.inr i) t - level k| ∧
      (cut F r s i k = |param F r s (.inr i) t - level k| → t = level k) := by
  have h1 := hc true
  have h2 := hc false
  have h3 := cut_nonneg (F := F) (r := r) (s := s) i true
  have h4 := cut_nonneg (F := F) (r := r) (s := s) i false
  have h5 : 0 < 1 - cut F r s i true - cut F r s i false := by linarith
  simp only [param, Sum.elim_inr]
  cases k
  · rw [level, if_neg (by simp), sub_zero, abs_of_nonneg (by nlinarith [ht.1])]
    refine ⟨by nlinarith [ht.1], fun h => ?_⟩
    have h6 : (1 - cut F r s i true - cut F r s i false) * t = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left h5.ne'
  · have h7 : cut F r s i false + (1 - cut F r s i true - cut F r s i false) * t ≤
        1 - cut F r s i true := by nlinarith [ht.2]
    rw [level, if_pos rfl, abs_of_nonpos (by linarith)]
    refine ⟨by linarith, fun h => ?_⟩
    have h6 : (1 - cut F r s i true - cut F r s i false) * (1 - t) = 0 := by linarith
    linarith [(mul_eq_zero.1 h6).resolve_left h5.ne']

/-- The parameters outside of the squares are parameters of the curve. -/
theorem param_mem_Icc (hc : ∀ i k, cut F r s i k < 1 / 2) (e : Fin K.numLoops ⊕ Fin K.numEdges)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : param F r s e t ∈ Icc (0 : ℝ) 1 := by
  rcases e with i | i
  · exact ht
  have h1 := hc i true
  have h2 := hc i false
  have h3 := cut_nonneg (F := F) (r := r) (s := s) i true
  have h4 := cut_nonneg (F := F) (r := r) (s := s) i false
  simp only [param, Sum.elim_inr]
  constructor <;> nlinarith [ht.1, ht.2]

/-- At a time at which the family is a ribbon graph, velocity and framing vector in the cube are
independent. -/
theorem independent (R : F.IsRibbon s) (e : Fin K.numLoops ⊕ Fin K.numEdges)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ ![speed F s e t, band F s e t] := by
  have h1 := (R.independent e t ht).map' (slabVector (-1) 1) (LinearMap.ker_eq_bot.2
    (LeftInverse.injective (RibbonGraph.slabLinear_slabVector (by norm_num : (-1 : ℝ) ≠ 1))))
  have h2 : ![speed F s e t, band F s e t] =
      slabVector (-1) 1 ∘ ![F.velocity e s t, (F.curve e s t).2] := by
    ext1 k
    fin_cases k <;> rfl
  rw [h2]
  exact h1

/-- At an end of an arc at a level the normal at the point of the level is on the front side of the
band. -/
theorem det3_normalAt_pos (h : IsTame F δ s) (R : F.IsRibbon s) {i : Fin K.numEdges} {k : Bool}
    {x : Fin K.numBottom ⊕ Fin K.numTop} (hx : stop K i k = .inr x) :
    0 < det3 (speed F s (.inr i) (level k)) (band F s (.inr i) (level k)) (normalAt F x) := by
  have h1 : 0 < outward (endAt K x).2 * (speed F s (.inr i) (level k)).2.2 := by
    rw [outward_mul_speed hx]
    rcases x with j | j
    · have := R.outward_start j
      simp [outward]
      linarith
    · have := R.outward_finish j
      simp [outward]
      linarith
  have h2 : (levelAt F x).2 ≠ 0 := by
    rcases x with j | j
    exacts [R.isLevel_bottom.2 j, R.isLevel_top.2 j]
  have h3 : 0 < (levelAt F x).2.1 ^ 2 + (levelAt F x).2.2 ^ 2 := by
    by_contra hc
    have h4 := sq_nonneg (levelAt F x).2.1
    have h5 := sq_nonneg (levelAt F x).2.2
    exact h2 (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  obtain ⟨h4, h5⟩ := h.speed_level hx
  rw [h.band_level hx]
  simp only [det3, h4, h5, normalAt, levelNormal]
  nlinarith [mul_pos h1 h3]

/-- Near its end at a coupon the front side of the band of an arc is that of the coupon. -/
theorem det3_coupon_pos (h : IsTame F δ s) (R : F.IsRibbon s) {i : Fin K.numEdges} {k : Bool}
    {x : Σ c, (K.label c).Port} (hx : stop K i k = .inl x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : |t - level k| < δ) :
    0 < det3 (speed F s (.inr i) t) (band F s (.inr i) t) (1, 0, 0) := by
  obtain ⟨h1, h2⟩ := h.velocity_near hx ht hδ
  have h3 := outward_coupon_pos R x
  have h4 := stopArrives_stop (K := K) i k
  rw [← hx, outward_stop] at h3
  rw [hx] at h4
  rw [speed, band, h1, h2]
  generalize F.velocity (.inr i) s (level k) = v at *
  obtain ⟨c, j | j⟩ := x
  · have h5 : ((K.label c).portEnd (.inl j)).2 = k := h4
    simp only [Strands.Family.stopData, h5, slabVector, det3]
    cases k <;> simp [outward] at h3 ⊢ <;> linarith
  · have h5 : ((K.label c).portEnd (.inr j)).2 = !k := by
      rw [← h4]
      exact (Bool.not_not _).symm
    simp only [Strands.Family.stopData, h5, slabVector, det3]
    cases k <;> simp [outward] at h3 ⊢ <;> linarith

/-- At the ends outside of the squares the given normals are on the front sides. -/
theorem det3_endNormal_pos (h : IsTame F δ s) (R : F.IsRibbon s)
    (hc : ∀ i k, cut F r s i k < min δ (1 / 2)) (i : Fin K.numEdges) (k : Bool) :
    0 < det3 (speed F s (.inr i) (param F r s (.inr i) (level k)))
      (band F s (.inr i) (param F r s (.inr i) (level k))) (endNormal F i k) := by
  cases hx : stop K i k with
  | inl x =>
    rw [endNormal, hx]
    refine det3_coupon_pos h R hx
      (param_mem_Icc (fun i k => (hc i k).trans_le (min_le_right _ _)) _ (level_mem k)) ?_
    have h1 : |param F r s (.inr i) (level k) - level k| = cut F r s i k := by
      rw [param_level]
      cases k <;> simp [outward, abs_of_nonneg (cut_nonneg i _)]
    exact h1.trans_lt ((hc i k).trans_le (min_le_left _ _))
  | inr x =>
    rw [endNormal, hx, param_level, cut_eq_zero hx, mul_zero, sub_zero]
    exact det3_normalAt_pos h R hx

/-- The parameters outside of the squares depend smoothly on the parameter. -/
theorem contDiff_param (e : Fin K.numLoops ⊕ Fin K.numEdges) : ContDiff ℝ ∞ (param F r s e) := by
  rcases e with i | i
  · exact contDiff_id
  · exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- Along the curves of a ribbon graph there are normals of the bands. -/
theorem exists_isNormal (h : IsTame F δ s) (R : F.IsRibbon s)
    (hc : ∀ i k, cut F r s i k < min δ (1 / 2)) : ∃ n, IsNormal F r s n := by
  have hc' := fun i k => (hc i k).trans_le (min_le_right δ (1 / 2))
  have hd : ∀ e, ContDiff ℝ ∞ (deriv (place F s e)) := fun e =>
    (contDiff_infty_iff_deriv.1 (h.contDiff_place e)).2
  have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (place F s e) (param F r s e t) = speed F s e (param F r s e t) := fun e t ht =>
    (h.hasDerivAt_place e (param_mem_Icc hc' e ht)).deriv
  choose n hn using fun i => RibbonGraph.exists_normal
    (τ := fun t => deriv (place F s (.inr i)) (param F r s (.inr i) t))
    (β := fun t => band F s (.inr i) (param F r s (.inr i) t))
    ((hd (.inr i)).comp (contDiff_param (.inr i)))
    ((h.contDiff_band (.inr i)).comp (contDiff_param (.inr i)))
    (fun t ht => (he _ t ht).symm ▸ independent R _ (param_mem_Icc hc' _ ht)) (endNormal F i)
    fun k => (he _ _ (level_mem k)).symm ▸ det3_endNormal_pos h R hc i k
  refine ⟨Sum.elim (fun i t => cross3 (deriv (place F s (.inl i)) t)
    (band F s (.inl i) t)) n, ?_, fun i t => ?_, ?_, fun i k => (hn i).2.2 k⟩
  · rintro (i | i)
    exacts [RibbonGraphB.ContDiff.cross3 (hd _) (h.contDiff_band _), (hn i).1]
  · have h1 : deriv (place F s (.inl i)) (t + 1) = deriv (place F s (.inl i)) t := by
      rw [← deriv_comp_add_const (place F s (.inl i)) 1 t]
      exact congrArg (deriv · t) (funext (periodic_place i))
    simp only [Sum.elim_inl, h1, periodic_band i t]
  · rintro (i | i) t ht
    · have h1 := RibbonGraphB.det3_cross3_pos (independent R (.inl i) ht)
      rw [← he _ t ht]
      rwa [← (h.hasDerivAt_place _ ht).deriv] at h1
    · rw [← he _ t ht]
      exact (hn i).2.1 t ht

/-- The squares of the coupons are embedded. -/
theorem square_injective (hr : 0 < r) {c : Fin K.numCoupons} {q q' : ℝ × ℝ}
    (he : square F r s c q = square F r s c q') : q = q' := by
  have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (add_left_cancel he)
  have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (add_left_cancel he)
  exact Prod.ext (by simpa [hr.ne'] using h1) (by simpa [hr.ne'] using h2)

/-- Outside of the squares a curve of a ribbon graph meets a square only where it leaves it. -/
theorem IsFine.exists_end (hr : IsFine F δ r s) (h : IsTame F δ s) (R : F.IsRibbon s)
    {e : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {c : Fin K.numCoupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : place F s e (param F r s e t) = square F r s c q) : ∃ i k p, e = .inr i ∧
      stop K i k = .inl ⟨c, p⟩ ∧ t = level k ∧ q.2 = level p.isRight := by
  have hc' := fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))
  have ht' := param_mem_Icc hc' e ht
  obtain ⟨i, k, p, rfl, hx, hδ⟩ := hr.near e _ ht' c q hq he
  refine ⟨i, k, p, rfl, hx, ?_⟩
  have h0 := cut_pos R hr.pos hx
  obtain ⟨h1, h2⟩ := param_mem (hc' i) ht k
  have h3 : q = ray F r s ⟨c, p⟩ (|param F r s (.inr i) t - level k| / cut F r s i k) :=
    square_injective hr.pos
      (he.symm.trans (h.place_eq_ray hr.pos hx (outward_coupon_pos R _) ht' hδ))
  have h4 : 1 ≤ |param F r s (.inr i) t - level k| / cut F r s i k := (one_le_div h0).2 h1
  have h5 : |param F r s (.inr i) t - level k| / cut F r s i k = 1 := by
    refine le_antisymm ?_ h4
    obtain ⟨h6, h7⟩ := hq.2
    rw [h3] at h6 h7
    generalize |param F r s (.inr i) t - level k| / cut F r s i k = l at h6 h7 ⊢
    cases hb : p.isRight <;> simp [ray, hb, level] at h6 h7 <;> linarith
  refine ⟨h2 ((div_eq_one_iff_eq h0.ne').1 h5).symm, ?_⟩
  rw [h3, h5, ray]
  ring

/-- The derivative of the square of a coupon. -/
theorem hasFDerivAt_square (c : Fin K.numCoupons) (q : ℝ × ℝ) : HasFDerivAt (square F r s c)
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (r ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
  ((hasFDerivAt_const (0 : ℝ) q).prodMk (((hasFDerivAt_fst.sub_const _).const_mul r).prodMk
    ((hasFDerivAt_snd.sub_const _).const_mul (r ^ 2)))).const_add _

/-- The arcs of a ribbon graph leave each side of the square of a coupon in their order. -/
theorem strictMono_foot (R : F.IsRibbon s) (hr : 0 < r) (c : Fin K.numCoupons) (top : Bool) :
    StrictMono fun j => foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩ := fun i j hij => by
  refine (foot_lt_foot_iff hr).2 ?_
  cases top
  · have h1 := R.order_bottom c hij
    show F.outward s (.inl ⟨c, .inl i⟩) 0 / |F.outward s (.inl ⟨c, .inl i⟩) 1| <
      F.outward s (.inl ⟨c, .inl j⟩) 0 / |F.outward s (.inl ⟨c, .inl j⟩) 1|
    rwa [abs_of_neg (R.outward_bottom c i), abs_of_neg (R.outward_bottom c j)]
  · have h1 := R.order_top c hij
    show F.outward s (.inl ⟨c, .inr i⟩) 0 / |F.outward s (.inl ⟨c, .inr i⟩) 1| <
      F.outward s (.inl ⟨c, .inr j⟩) 0 / |F.outward s (.inl ⟨c, .inr j⟩) 1|
    rwa [abs_of_pos (R.outward_top c i), abs_of_pos (R.outward_top c j)]

/-- The squares of the coupons are smooth. -/
theorem contDiff_square (c : Fin K.numCoupons) : ContDiff ℝ ∞ (square F r s c) := by
  unfold square
  fun_prop

/-- Outside of the squares the curves of a ribbon graph do not meet. -/
theorem IsFine.injective (hr : IsFine F δ r s) (h : IsTame F δ s) (R : F.IsRibbon s)
    {e e' : Fin K.numLoops ⊕ Fin K.numEdges} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : place F s e (param F r s e t) = place F s e' (param F r s e' t')) :
    e = e' ∧ (t = t' ∨ e.isLeft = true ∧ |t - t'| = 1) := by
  have hc' := fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))
  have hp : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Strands.Family.paramSet e,
      F.curve e s u = F.curve e s (param F r s e t) ∧
        (u = param F r s e t ∨ e.isLeft = true ∧ u = 0 ∧ t = 1) := fun e t ht => by
    rcases e with i | i
    · rcases ht.2.eq_or_lt with rfl | h1
      · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_, .inr ⟨rfl, rfl, rfl⟩⟩
        have h := F.periodic i s 0
        rw [zero_add] at h
        exact h.symm
      · exact ⟨t, ⟨ht.1, h1⟩, rfl, .inl rfl⟩
    · exact ⟨_, param_mem_Icc hc' (.inr i) ht, rfl, .inl rfl⟩
  obtain ⟨u, hu, h1, h2⟩ := hp e t ht
  obtain ⟨u', hu', h1', h2'⟩ := hp e' t' ht'
  have he' : (F.curve e s u).1 = (F.curve e' s u').1 := by
    rw [h1, h1']
    exact LeftInverse.injective
      (RibbonSkein.OtherBridge.slabChart_slabInv (by norm_num : (-1 : ℝ) ≠ 1)) he
  rcases R.embedded e e' u hu u' hu' he' with ⟨rfl, rfl⟩ | ⟨-, -, c, h3, -⟩
  · refine ⟨rfl, ?_⟩
    rcases e with i | i
    · rcases h2 with h2 | ⟨-, h2, rfl⟩ <;> rcases h2' with h2' | ⟨-, h2', rfl⟩
      · exact .inl (h2.symm.trans h2')
      · exact .inr ⟨rfl, by simp [show t = 0 from h2.symm.trans h2']⟩
      · exact .inr ⟨rfl, by simp [show t' = 0 from h2'.symm.trans h2]⟩
      · exact .inl rfl
    · have h3 := (h2.resolve_right (by simp)).symm.trans (h2'.resolve_right (by simp))
      have h4 : 0 < 1 - cut F r s i true - cut F r s i false := by
        linarith [hc' i true, hc' i false]
      exact .inl (mul_left_cancel₀ h4.ne' (add_left_cancel h3))
  · have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
      constructor <;> constructor <;> norm_num
    obtain ⟨i, k, p, -, -, -, h4⟩ := hr.exists_end h R ht hm (c := c) (e := e) (by
      rw [square_middle, ← h3, h1]
      rfl)
    revert h4
    cases p.isRight <;> norm_num [level]

/-- The velocity of a ribbon is a positive multiple of that of its curve. -/
theorem IsTame.hasDerivAt_strand (h : IsTame F δ s) (hc : ∀ i k, cut F r s i k < 1 / 2)
    (e : Fin K.numLoops ⊕ Fin K.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a > (0 : ℝ),
    HasDerivAt (fun t => place F s e (param F r s e t)) (a • speed F s e (param F r s e t)) t := by
  have h1 := h.hasDerivAt_place e (param_mem_Icc hc e ht)
  rcases e with i | i
  · exact ⟨1, one_pos, (one_smul ℝ (speed F s (.inl i) t)).symm ▸ h1⟩
  · refine ⟨1 - cut F r s i true - cut F r s i false, by linarith [hc i true, hc i false],
      h1.scomp t ?_⟩
    exact (((hasDerivAt_id t).const_mul _).const_add (cut F r s i false)).congr_deriv (mul_one _)

/-- Small numbers are below a continuous positive function on a compact set. -/
theorem eventually_forall_lt {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsCompact Z)
    {f : X → ℝ} (hf : ContinuousOn f Z) (h0 : ∀ z ∈ Z, 0 < f z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, r < f z := by
  obtain ⟨a, ha, h1⟩ := hZ.exists_forall_le' hf h0
  exact nhdsWithin_le_nhds ((gt_mem_nhds ha).mono fun r hr z hz => hr.trans_le (h1 z hz))

/-- The velocity at an end of an arc depends continuously on the time. -/
theorem continuous_outward (x : Stop K.label K.numBottom K.numTop) :
    Continuous fun s => F.outward s x := by
  obtain ⟨i, k, rfl⟩ := exists_stop_eq x
  have h1 : Continuous fun s => F.velocity (.inr i) s (level k) :=
    continuousOn_univ.1 ((F.continuous_deriv_edge i).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s _ => ⟨mem_univ _, level_mem k⟩)
  simp only [outward_stop]
  exact (h1.const_smul (outward k)).neg

/-- **Small squares are fine**, at all times of a compact set. -/
theorem eventually_isFine {S : Set ℝ} (hS : IsCompact S) (hδ : 0 < δ) (h : ∀ s ∈ S, IsTame F δ s)
    (R : ∀ s ∈ S, F.IsRibbon s) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ S, IsFine F δ r s := by
  have hw : ∀ x : (Σ c, (K.label c).Port), ∀ s ∈ S, 0 < |F.outward s (.inl x) 1| := fun x s hs =>
    abs_pos.2 fun h0 => by simpa [h0] using outward_coupon_pos (R s hs) x
  have hwc : ∀ (x : Σ c, (K.label c).Port) (i : Fin 3),
      Continuous fun s => |F.outward s (.inl x) i| := fun x i =>
    ((PiLp.continuous_apply 2 _ i).comp (continuous_outward _)).abs
  have hcc : ∀ c, Continuous fun s => slabInv (-1) 1 (F.coupon c s) := fun c =>
    RibbonGraph.contDiff_slabInv.continuous.comp (F.continuous_coupon c)
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : (Σ c, (K.label c).Port), ∀ s ∈ S,
      r < min δ (1 / 2) * |F.outward s (.inl x) 1| := eventually_all.2 fun x =>
    eventually_forall_lt hS (continuous_const.mul (hwc x 1)).continuousOn fun s hs =>
      mul_pos (lt_min hδ (by norm_num)) (hw x s hs)
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : (Σ c, (K.label c).Port), ∀ s ∈ S,
      r < |F.outward s (.inl x) 1| / (|F.outward s (.inl x) 0| + 1) := eventually_all.2 fun x =>
    eventually_forall_lt hS ((hwc x 1).div ((hwc x 0).add continuous_const) fun s =>
      (by positivity : 0 < |F.outward s (.inl x) 0| + 1).ne').continuousOn fun s hs =>
        div_pos (hw x s hs) (by positivity)
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, ∀ s ∈ S, r < min
      (min (slabInv (-1) 1 (F.coupon c s)).2.1 (1 - (slabInv (-1) 1 (F.coupon c s)).2.1))
      (min (slabInv (-1) 1 (F.coupon c s)).2.2 (1 - (slabInv (-1) 1 (F.coupon c s)).2.2)) :=
    eventually_all.2 fun c => eventually_forall_lt hS
      (((hcc c).snd.fst.min (continuous_const.sub (hcc c).snd.fst)).min
        ((hcc c).snd.snd.min (continuous_const.sub (hcc c).snd.snd))).continuousOn fun s hs => by
        have h1 := ((h s hs).coupon_mem_square c).1
        have h2 := (R s hs).coupon_mem c
        simp only [slabInv]
        refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c c', c ≠ c' → ∀ s ∈ S,
      r < dist (slabInv (-1) 1 (F.coupon c s)) (slabInv (-1) 1 (F.coupon c' s)) :=
    eventually_all.2 fun c => eventually_all.2 fun c' => by
      by_cases hcc' : c = c'
      · exact .of_forall fun r h => absurd hcc' h
      · refine (eventually_forall_lt hS ((hcc c).dist (hcc c')).continuousOn fun s hs => ?_).mono
          fun r hr _ => hr
        refine dist_pos.2 fun he => hcc' ((R s hs).coupon_injective ?_)
        exact LeftInverse.injective
          (RibbonSkein.OtherBridge.slabChart_slabInv (by norm_num : (-1 : ℝ) ≠ 1)) he
  have e5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e c, ∀ z ∈ {z : ℝ × ℝ | z ∈ S ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ i k p, e = .inr i → stop K i k = .inl ⟨c, p⟩ → δ ≤ |z.2 - level k|},
      r < dist (place F z.1 e z.2) (slabInv (-1) 1 (F.coupon c z.1)) :=
    eventually_all.2 fun e => eventually_all.2 fun c => by
      have hZ : IsClosed {z : ℝ × ℝ | ∀ i k p, e = .inr i → stop K i k = .inl ⟨c, p⟩ →
          δ ≤ |z.2 - level k|} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun p =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_le continuous_const (continuous_snd.sub continuous_const).abs
      refine eventually_forall_lt ((hS.prod isCompact_Icc).inter_right hZ) ?_ ?_
      · have h1 : ContinuousOn (fun z : ℝ × ℝ => F.curve e z.1 z.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
          rcases e with i | i
          exacts [(F.continuous_loop i).continuousOn, F.continuous_edge i]
        have h2 : ContinuousOn (fun z : ℝ × ℝ => place F z.1 e z.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
          RibbonGraph.contDiff_slabInv.continuous.comp_continuousOn h1.fst
        exact continuous_dist.comp_continuousOn ((h2.mono fun z hz => ⟨mem_univ _, hz.1.2⟩).prodMk
          ((hcc c).comp continuous_fst).continuousOn)
      · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hz⟩
        refine dist_pos.2 fun he => ?_
        have he' : (F.curve e s t).1 = F.coupon c s := LeftInverse.injective
          (RibbonSkein.OtherBridge.slabChart_slabInv (by norm_num : (-1 : ℝ) ≠ 1)) he
        rcases e with i | i
        · exact (R s hs).loop_ne_coupon i t c he'
        by_cases hk : ∃ k, t = level k
        · obtain ⟨k, rfl⟩ := hk
          have h2 := (congrArg Prod.fst ((h s hs).edge_level i k)).symm.trans he'
          cases hx : stop K i k with
          | inl x =>
            rw [hx] at h2
            obtain ⟨c', p⟩ := x
            obtain rfl : c' = c := (R s hs).coupon_injective h2
            have h3 := hz i k p rfl hx
            simp at h3
            linarith
          | inr x =>
            have h3 := (R s hs).coupon_mem c
            rw [← h2, hx] at h3
            rcases x with j | j <;> simp [Strands.Family.stopData] at h3
        · push Not at hk
          exact (R s hs).edge_ne_coupon i t ⟨ht.1.lt_of_ne' (by simpa [level] using hk false),
            ht.2.lt_of_ne (by simpa [level] using hk true)⟩ c he'
  have e6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [e1, e2, e3, e4, e5, e6, self_mem_nhdsWithin] with r h1 h2 h3 h4 h5 h6 h0 s hs
  have h0 : 0 < r := h0
  have h7 : r ^ 2 ≤ r := by nlinarith
  have hd : ∀ c, ∀ q ∈ unitSquare,
      dist (square F r s c q) (slabInv (-1) 1 (F.coupon c s)) ≤ r / 2 := fun c q hq => by
      rw [square, dist_self_add_left]
      have h8 : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h9 : |q.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      refine norm_prod_le_iff.2 ⟨by simp; positivity, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
        nlinarith
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        nlinarith [abs_nonneg (q.2 - 1 / 2)]
  refine ⟨h0, fun i k => ?_, fun x => ?_, fun c q hq => ?_, fun c c' q hq q' hq' he => ?_,
    fun e t ht c q hq he => ?_⟩
  · cases hx : stop K i k with
    | inl x =>
      rw [cut_eq hx, div_lt_iff₀ (hw x s hs)]
      exact h7.trans_lt (h1 x s hs)
    | inr x =>
      rw [cut_eq_zero hx]
      exact lt_min hδ (by norm_num)
  · have h8 := hw x s hs
    have h9 := (lt_div_iff₀ (by positivity)).1 (h2 x s hs)
    have h10 : |r * F.outward s (.inl x) 0 / (2 * |F.outward s (.inl x) 1|)| < 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos h0, abs_of_pos (mul_pos two_pos h8),
        div_lt_iff₀ (mul_pos two_pos h8)]
      linarith
    rw [abs_lt] at h10
    constructor <;> rw [foot] <;> linarith [h10.1, h10.2]
  · have h8 := h3 c s hs
    simp only [lt_min_iff] at h8
    have h9 := ((h s hs).coupon_mem_square c).2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [square, Prod.fst_add, Prod.snd_add]
    · simp only [slabInv]
      linarith [h9.1]
    · simp only [slabInv]
      linarith [h9.2]
    all_goals nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, h8.1.1, h8.1.2, h8.2.1, h8.2.2]
  · by_contra hne
    have h8 := h4 c c' hne s hs
    have h9 := dist_triangle_left (slabInv (-1) 1 (F.coupon c s)) (slabInv (-1) 1 (F.coupon c' s))
      (square F r s c q)
    have h10 := hd c' q' hq'
    rw [← he] at h10
    linarith [hd c q hq]
  · by_contra! hne
    have h8 := h5 e c (s, t) ⟨⟨hs, ht⟩, fun i k p hi hx => (hne i k p hi hx).le⟩
    rw [he] at h8
    linarith [hd c q hq]

end Normal

section Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {K : Strands V (CouponColour V)} {F : K.Family} {δ r s : ℝ}
  {n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ × ℝ × ℝ}

/-- At a place of a coupon the ribbon of an arc is attached to the square of the coupon. -/
theorem IsFine.isLegAt (hr : IsFine F δ r s) (h : IsTame F δ s) (R : F.IsRibbon s)
    (hn : IsNormal F r s n) {i : Fin K.numEdges} {k : Bool} {x : Σ c, (K.label c).Port}
    (hx : stop K i k = .inl x) :
    RibbonGraphB.IsLegAt (fun t => place F s (.inr i) (param F r s (.inr i) t)) (n (.inr i))
      (square F r s x.1) k x.2.isRight (foot F r s x) := by
  have hc' := fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))
  have h0 := cut_pos R hr.pos hx
  have ht := param_mem_Icc hc' (.inr i) (level_mem k)
  have h1 : |param F r s (.inr i) (level k) - level k| = cut F r s i k := by
    rw [param_level]
    cases k <;> simp [outward, abs_of_nonneg h0.le]
  have hδ := (hr.cut_lt i k).trans_le (min_le_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · show place F s (.inr i) (param F r s (.inr i) (level k)) = _
    rw [h.place_eq_ray hr.pos hx (outward_coupon_pos R x) ht (h1.trans_le hδ.le), h1,
      div_self h0.ne', ray, one_mul, one_mul, add_sub_cancel, add_sub_cancel]
  · obtain ⟨a, ha, h6⟩ := h.hasDerivAt_strand hc' (.inr i) (level_mem k)
    have h7 : -outward k • deriv (fun t => place F s (.inr i) (param F r s (.inr i) t)) (level k) =
        a • slabVector (-1) 1 (F.outward s (.inl x)) := by
      rw [h6.deriv, speed, (h.velocity_near hx ht (h1.trans_lt hδ)).1, ← hx, outward_stop, map_neg,
        map_smul, smul_comm, neg_smul]
    have h8 := outward_coupon_pos R x
    have h9 : outward x.2.isRight * outward x.2.isRight = 1 := by
      cases x.2.isRight <;> simp [outward]
    have h10 : F.outward s (.inl x) 2 = 0 := by
      rw [← hx, outward_stop]
      simp [h.flat i k x hx]
    have h11 := hr.pos
    rw [h7, (hasFDerivAt_square _ _).fderiv]
    generalize F.outward s (.inl x) = w at *
    refine ⟨a * w 0 / (2 * r), a * (outward x.2.isRight * w 1) / (2 * r ^ 2), by positivity,
      Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [slabVector, h10]
    · simp [slabVector]
      field_simp
    · simp [slabVector]
      field_simp
      linear_combination -(2 * w 1) * h9
  · rw [(hasFDerivAt_square _ _).fderiv, (hn.eventually_eq i k).self_of_nhds, endNormal, hx]
    have := hr.pos
    simp [det3]
    positivity

/-- The ribbon graph that a family is at a time. -/
def diagram (hr : IsFine F δ r s) (h : IsTame F δ s) (R : F.IsRibbon s) (hn : IsNormal F r s n) :
    Diagram (lower h R.isLevel_bottom) (upper h R.isLevel_top) where
  graph := strandGraph K
  colouring := strandColouring K
  strand ρ t := place F s (finSumFinEquiv.symm ρ) (param F r s (finSumFinEquiv.symm ρ) t)
  framing ρ := n (finSumFinEquiv.symm ρ)
  plaque := square F r s
  boundary_covered top a ha := by
    obtain ⟨x, rfl, rfl⟩ := (mem_pts_iff h _ _ _ _).1 ha
    obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K) (.inr x)
    refine ⟨(finSumFinEquiv (.inr i), k), ?_, ?_⟩
    · exact (isFree_stop_iff i k).2 (by rw [hx]; rfl)
    · simp only [Equiv.symm_apply_apply]
      rw [param_level, cut_eq_zero hx, mul_zero, sub_zero]
      exact h.place_level hx
  plaque_upward c q _ := by
    have := hr.pos
    rw [(hasFDerivAt_square c q).fderiv]
    simp
    positivity
  strand_contDiff ρ := (h.contDiff_place _).comp (contDiff_param _)
  framing_contDiff ρ := hn.contDiff _
  plaque_contDiff := contDiff_square
  framing_independent ρ t ht := by
    obtain ⟨a, ha, h1⟩ := h.hasDerivAt_strand
      (fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))) (finSumFinEquiv.symm ρ) ht
    rw [h1.deriv]
    refine RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero
      (b := band F s (finSumFinEquiv.symm ρ) (param F r s (finSumFinEquiv.symm ρ) t))
      (ne_of_gt ((mul_pos ha (hn.det_pos (finSumFinEquiv.symm ρ) t ht)).trans_eq ?_))
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  plaque_immersion c q _ v w hvw := by
    rw [(hasFDerivAt_square c q).fderiv] at hvw
    have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hvw
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hvw
    exact Prod.ext (by simpa [hr.pos.ne'] using h1) (by simpa [hr.pos.ne'] using h2)
  annular_periodic ρ hρ := by
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply]
    rcases e with i | i
    · exact ⟨periodic_place i, hn.periodic i⟩
    · simp [strandGraph] at hρ
  strand_injective ρ ρ' t t' ht ht' he := by
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective ρ
    obtain ⟨e', rfl⟩ := finSumFinEquiv.surjective ρ'
    simp only [Equiv.symm_apply_apply] at he
    obtain ⟨rfl, h1⟩ := hr.injective h R ht ht' he
    exact ⟨rfl, h1.imp_right fun h1 => ⟨by simpa [strandGraph] using h1.1, h1.2⟩⟩
  plaque_injective c c' q q' hq hq' he := by
    obtain rfl := hr.eq_of_square_eq c c' q hq q' hq' he
    exact ⟨rfl, square_injective hr.pos he⟩
  strand_plaque ρ c t q ht hq he := by
    obtain ⟨i, k, p, h1, hx, rfl, h2⟩ := hr.exists_end h R ht hq he
    obtain rfl : ρ = finSumFinEquiv (.inr i) := (Equiv.symm_apply_eq _).1 h1
    exact ⟨k, p.isRight, mem_legs hx, rfl, h2⟩
  legs_attached c top := by
    have hb : ∀ j, (sidePort (K.label c) ⟨top, j⟩).isRight = top := by
      cases top <;> exact fun _ => rfl
    refine ⟨List.ofFn fun j => foot F r s ⟨c, sidePort _ ⟨top, j⟩⟩,
      StrictMono.sortedLT_ofFn (strictMono_foot R hr.pos c top), fun x hx => ?_,
      List.forall₂_iff_get.2 ⟨by simp [strandGraph], fun j h1 h2 => ?_⟩⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact hr.foot_mem _
    · obtain ⟨i, k, hx⟩ := exists_stop_eq (K := K)
        (.inl ⟨c, sidePort _ ⟨top, ⟨j, by simpa using h2⟩⟩⟩)
      have h3 : ((strandGraph K).legs c top).get ⟨j, h1⟩ = (finSumFinEquiv (.inr i), k) :=
        (List.get_ofFn _ _).trans ((congrArg (stopBase K) hx).symm.trans (stopBase_stop i k))
      have h4 := hr.isLegAt h R hn hx
      rw [hb] at h4
      simp only [h3, Equiv.symm_apply_apply]
      simpa using h4
  strand_mem_openCube ρ t ht hfree := by
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply]
    have hc := fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))
    have ht' := param_mem_Icc hc e ht
    have h1 := h.mem_square e _ ht'
    have h2 : (F.curve e s (param F r s e t)).1 1 ∈ Ioo (-1 : ℝ) 1 := by
      rcases e with i | i
      · exact R.loop_mem i t
      · have hf : ∀ k, param F r s (.inr i) t ≠ level k := fun k hk => by
          obtain ⟨h3, h4⟩ := param_mem (hc i) ht k
          rw [hk, sub_self, abs_zero] at h3 h4
          have h5 := le_antisymm h3 (cut_nonneg i k)
          refine hfree k ((isFree_stop_iff i k).2 ?_) (h4 h5)
          cases hx : stop K i k with
          | inl x => exact absurd h5 (cut_pos R hr.pos hx).ne'
          | inr x => rfl
        exact R.edge_mem i _ ⟨ht'.1.lt_of_ne' (by simpa [level] using hf false),
          ht'.2.lt_of_ne (by simpa [level] using hf true)⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> simp only [place, slabInv] <;>
      linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1, h2.2]
  plaque_mem_openCube := hr.square_mem
  free_end b hb := by
    obtain ⟨ρ, k⟩ := b
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective ρ
    rcases e with i | i
    · exact absurd hb.1 (by simp [strandGraph])
    obtain ⟨x, hx⟩ := Sum.isRight_iff.1 ((isFree_stop_iff i k).1 hb)
    have hc := fun i k => (hr.cut_lt i k).trans_le (min_le_right δ (1 / 2))
    have h0 : param F r s (.inr i) (level k) = level k := by
      rw [param_level, cut_eq_zero hx, mul_zero, sub_zero]
    refine ⟨x.isRight, _, (mem_pts_iff h _ _ _ _).2 ⟨x, rfl, rfl⟩, ?_, ?_, ?_⟩
    · refine (ribbon_strandColouring K (.inr i)).trans ?_
      rw [Sum.elim_inr, colour_stop i k, hx]
      rcases x with j | j <;> rfl
    · refine (endAt_stop hx).trans ?_
      simp [RibbonGraphB.upward, strandGraph]
    · simp only [Equiv.symm_apply_apply]
      have hk := hn.eventually_eq i k
      rw [endNormal, hx] at hk
      have hp : Tendsto (param F r s (.inr i)) (𝓝[Icc 0 1] (level k)) (𝓝[Icc 0 1] (level k)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
          param_mem_Icc hc _ ht⟩
        have h1 := (contDiff_param (F := F) (r := r) (s := s) (.inr i)).continuous.tendsto (level k)
        rw [h0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have h3 := h.place_level hx
      refine ⟨(congrArg _ h0).trans h3, hk.self_of_nhds, ?_⟩
      filter_upwards [hp.eventually (h.vertical i k x hx), nhdsWithin_le_nhds hk] with t h1 h2
      refine ⟨?_, ?_, h2.trans hk.self_of_nhds.symm⟩
      · exact (congrArg (fun x : ℝ => (x + 1) / 2) h1.2).trans (congrArg Prod.fst h3)
      · exact (congrArg (fun x : ℝ => (x + 1) / 2) h1.1).trans (congrArg (fun q => q.2.1) h3)

/-- **Families of framed curves and ribbon graphs in the cube.**  Let a family be tame at a time:
its curves are smooth, stay over the open square, run vertically near the two levels, and near the
coupons run straight in the plane that faces the viewer, with constant framings.  For the proofs it
is a ribbon graph at this time if and only if it draws an official ribbon graph in the cube, whose
coupons are small squares in place of points. -/
theorem isRibbon_iff (hδ : 0 < δ) (h : IsTame F δ s) : F.IsRibbon s ↔
    ∃ (r : ℝ) (n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ → ℝ × ℝ × ℝ) (A B : Boundary V)
      (D : Diagram A B), IsDrawn F δ r s n D := by
  refine ⟨fun R => ?_, fun ⟨r, n, A, B, D, hD⟩ => hD.isRibbon h⟩
  obtain ⟨r, hr⟩ := (eventually_isFine isCompact_singleton hδ (S := {s}) (by simpa using h)
    (by simpa using R)).exists
  have hr := hr s rfl
  obtain ⟨n, hn⟩ := exists_isNormal h R hr.cut_lt
  exact ⟨r, n, _, _, diagram hr h R hn, hr.pos, hr.cut_lt, hn.det_pos, rfl⟩

end Diagram

end Published2.Links.StrandFamily
