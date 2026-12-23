/-
Thickened graphs in a three-manifold are handlebodies.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartChange
import Canon.Published2.GraphHandlebody
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Thickened graphs in a three-manifold are handlebodies

A graph model (`Canon.Skein.GraphModel`) is a graph in an oriented three-manifold with coordinate
balls at the vertices and coordinate slabs along the edges, which enter the balls along horizontal
radii.  It is an official handlebody (`Published2.GraphHandlebody`) with the same vertices and
edges: the part of a slab outside the balls, its square cross-section replaced by a round disc
inside of it, is a standard handle.  Conversely a graph model is an official handlebody together
with slabs around its 1-handles, which enter the 0-handles straight and in one plane.  The tripod
(`Canon.Lemmas.Links2.Proofs.Skein.Tripod`) is an official handlebody without slabs, whose core is
not the spine of any graph model.

## Main definitions

* `Published2.Links.Skein.handlebody`: the official handlebodies of a graph model, one for every
  `R > 0`; the handles are thicker for larger `R`.
* `Published2.Links.Skein.Slabs`: what a graph model has in addition to its official handlebody.
* `Published2.Links.Skein.equivSlabs`: graph models and official handlebodies with slabs are the
  same thing.

## Main results

* `Published2.Links.Skein.core_handlebody`: the official core is the spine of the graph model.
* `Published2.Links.Skein.region_eq_iUnion`: the open thickening is the union of the growing
  official open handlebodies.
-/

open Function Metric Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open Canon.Skein (GraphModel IsPositiveEmbedding portMap endSign closedSlab openSlab radialVector)

/-! ### Rounded slabs -/

/-- An increasing function from the line onto the interval from `-1` to `1`, steeper for larger
`R`. -/
def squeeze (R t : ℝ) : ℝ := 2 / Real.pi * Real.arctan (R * t)

variable {R : ℝ}

/-- The values lie between `-1` and `1`. -/
theorem abs_squeeze_lt (t : ℝ) : |squeeze R t| < 1 := by
  have h : |Real.arctan (R * t)| < Real.pi / 2 :=
    abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (R * t)], Real.arctan_lt_pi_div_two _⟩
  rw [squeeze, abs_mul, abs_of_pos (by positivity)]
  refine (mul_lt_mul_of_pos_left h (by positivity)).trans_eq ?_
  field_simp

/-- The derivative is positive. -/
theorem hasDerivAt_squeeze (t : ℝ) :
    HasDerivAt (squeeze R) (2 / Real.pi * (1 / (1 + (R * t) ^ 2) * R)) t := by
  have h := ((Real.hasDerivAt_arctan (R * t)).comp t
    ((hasDerivAt_id t).const_mul R)).const_mul (2 / Real.pi)
  rwa [mul_one] at h

/-- No value is taken twice. -/
theorem squeeze_injective (hR : 0 < R) : Injective (squeeze R) := fun s t h => by
  have h1 : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hR.ne' (Real.arctan_injective (mul_left_cancel₀ h1 h))

/-- The function is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze R) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))

/-- Every number between `-1` and `1` is reached at a small argument, if `R` is large. -/
theorem exists_squeeze_eq {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ s t, s ^ 2 + t ^ 2 < 1 ∧ squeeze R s = x ∧ squeeze R t = y := by
  have key : ∀ {x : ℝ}, |x| < 1 → ∀ R : ℝ, 0 < R →
      squeeze R (Real.tan (Real.pi / 2 * x) / R) = x := fun {x} hx R hR => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have hpi := Real.pi_pos
    rw [squeeze, mul_div_cancel₀ _ hR.ne', Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
  set a := Real.tan (Real.pi / 2 * x)
  set b := Real.tan (Real.pi / 2 * y)
  have hR : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
  refine ⟨_, hR, a / _, b / _, ?_, key hx _ hR, key hy _ hR⟩
  rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2 + b ^ 2)]

/-- Half the length that the line over `x` of a slab has outside the balls, if the ports have the
half width `w`. -/
def reach (w : ℝ) (x : ℝ × ℝ) : ℝ := 4 - √(9 - w ^ 2 * (x.1 ^ 2 + x.2 ^ 2))

/-- The slab of an edge in the coordinates of the standard handle: the disc is squeezed into the
square, and the ends lie on the boundary spheres of the balls. -/
def roundSlab (R w : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 * reach w (squeeze R (p 1), squeeze R (p 2)), squeeze R (p 1), squeeze R (p 2)]

variable {w : ℝ}

/-- The radicand stays away from zero. -/
theorem seven_lt (hw : 0 < w) (hw4 : w ≤ 1 / 4) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    7 < 9 - w ^ 2 * (x ^ 2 + y ^ 2) := by
  have h1 := (sq_lt_one_iff_abs_lt_one x).2 hx
  have h2 := (sq_lt_one_iff_abs_lt_one y).2 hy
  nlinarith [mul_pos hw hw, sq_nonneg x, sq_nonneg y]

/-- Bounds of the half length, and the equation of the sphere of radius three. -/
theorem reach_bounds (hw : 0 < w) (hw4 : w ≤ 1 / 4) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    1 ≤ reach w (x, y) ∧ reach w (x, y) < 2 ∧
      (4 - reach w (x, y)) ^ 2 = 9 - w ^ 2 * (x ^ 2 + y ^ 2) := by
  have h := seven_lt hw hw4 hx hy
  have h1 : √(9 - w ^ 2 * (x ^ 2 + y ^ 2)) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by
    nlinarith [sq_nonneg (w * x), sq_nonneg (w * y)]⟩
  have h2 : 2 < √(9 - w ^ 2 * (x ^ 2 + y ^ 2)) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  refine ⟨by simp only [reach]; linarith, by simp only [reach]; linarith, ?_⟩
  simp only [reach, sub_sub_cancel]
  exact Real.sq_sqrt (by linarith)

/-- The change of coordinates is smooth. -/
theorem contDiff_roundSlab (hw : 0 < w) (hw4 : w ≤ 1 / 4) : ContDiff ℝ ∞ (roundSlab R w) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 := contDiff_squeeze (R := R).comp (h 1)
  have h2 := contDiff_squeeze (R := R).comp (h 2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (h 0).mul (contDiff_const.sub (ContDiff.sqrt (contDiff_const.sub
      (contDiff_const.mul ((h1.pow 2).add (h2.pow 2)))) fun p =>
        ((by norm_num : (0 : ℝ) < 7).trans
          (seven_lt hw hw4 (abs_squeeze_lt _) (abs_squeeze_lt _))).ne'))
  · exact h1
  · exact h2

/-- The change of coordinates is injective. -/
theorem roundSlab_injective (hR : 0 < R) (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    Injective (roundSlab R w) := fun p q h => by
  have h1 : p 1 = q 1 := squeeze_injective hR (congrArg (· 1) h)
  have h2 : p 2 = q 2 := squeeze_injective hR (congrArg (· 2) h)
  have h0 : p 0 * reach w (squeeze R (p 1), squeeze R (p 2)) =
    q 0 * reach w (squeeze R (q 1), squeeze R (q 2)) := congrArg (· 0) h
  rw [h1, h2] at h0
  have hr := (reach_bounds hw hw4 (abs_squeeze_lt (R := R) (q 1)) (abs_squeeze_lt (R := R) (q 2))).1
  ext i
  fin_cases i
  exacts [mul_right_cancel₀ (by linarith : (0 : ℝ) < _).ne' h0, h1, h2]

/-- The change of coordinates preserves orientation. -/
theorem det_roundSlab_pos (hR : 0 < R) (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    (q : EuclideanSpace ℝ (Fin 3)) : 0 < Matrix.det (Matrix.of fun i j =>
      fderiv ℝ (roundSlab R w) q (EuclideanSpace.single j 1) i) := by
  have key : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (d : ℝ),
      HasDerivAt (fun t : ℝ => roundSlab R w (q + t • v) i) d 0 →
        fderiv ℝ (roundSlab R w) q v i = d := fun v i d hd => by
    have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h2 := ((contDiff_roundSlab (R := R) hw hw4).differentiable (by simp) q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 h1 (by simp)
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h2).unique hd
  have hs : ∀ x, 0 < 2 / Real.pi * (1 / (1 + (R * x) ^ 2) * R) := fun x => by positivity
  have h00 := key (EuclideanSpace.single 0 1) 0 (reach w (squeeze R (q 1), squeeze R (q 2))) (by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).mul_const
      (reach w (squeeze R (q 1), squeeze R (q 2)))
    simpa [roundSlab] using h)
  have h1 : ∀ j, fderiv ℝ (roundSlab R w) q (EuclideanSpace.single j 1) 1 =
      if j = 1 then 2 / Real.pi * (1 / (1 + (R * q 1) ^ 2) * R) else 0 := fun j => key _ _ _ (by
    have h := ((hasDerivAt_squeeze (R := R) (q 1)).comp_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).mul_const (if j = 1 then (1 : ℝ) else 0)).const_add (q 1))
      (by simp))
    refine (h.congr_deriv (by split_ifs <;> simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [roundSlab, eq_comm])
  have h2 : ∀ j, fderiv ℝ (roundSlab R w) q (EuclideanSpace.single j 1) 2 =
      if j = 2 then 2 / Real.pi * (1 / (1 + (R * q 2) ^ 2) * R) else 0 := fun j => key _ _ _ (by
    have h := ((hasDerivAt_squeeze (R := R) (q 2)).comp_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).mul_const (if j = 2 then (1 : ℝ) else 0)).const_add (q 2))
      (by simp))
    refine (h.congr_deriv (by split_ifs <;> simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [roundSlab, eq_comm])
  have hr := (reach_bounds hw hw4 (abs_squeeze_lt (R := R) (q 1)) (abs_squeeze_lt (R := R) (q 2))).1
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, h00, h1, h2]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (mul_pos (by linarith) (hs _)) (hs _)

/-- The distance from the centre of a ball of a glued point of a slab. -/
theorem norm_sq_portMap (w θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖portMap w θ s p‖ ^ 2 = (4 - endSign s * p 0) ^ 2 + w ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := Canon.Skein.coord_portMap w θ s p
  rw [Canon.Skein.norm_sq_eq_coord θ, h0, h1, h2]
  linear_combination w ^ 2 * p 1 ^ 2 * (Canon.Skein.endSign_sq s).1

/-! ### The handlebody of a graph model -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A positive embedding is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_isPositiveEmbedding (hφ : IsPositiveEmbedding o φ)
    (q : EuclideanSpace ℝ (Fin 3)) : IsLocalDiffeomorphAt (𝓡 3) I ∞ φ q :=
  _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hφ.2.1.contMDiffAt)
    (hφ.bijective_mfderiv q)

/-- A positive embedding preserves the official orientations. -/
theorem preserves_of_isPositiveEmbedding (hφ : IsPositiveEmbedding o φ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.ofOther o) φ := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean,
    Manifold.Orientation.toOther_ofOther]
  exact hφ.isOrientationPreserving

variable (Γ : GraphModel o)

/-- The slab of an edge in the coordinates of the standard handle is a positive embedding. -/
theorem isPositiveEmbedding_tube_roundSlab (hR : 0 < R) (e : Γ.Edge) :
    IsPositiveEmbedding o (Γ.tube e ∘ roundSlab R Γ.width) :=
  (Γ.isPositiveEmbedding_tube e).comp_of_det_pos (contDiff_roundSlab Γ.width_pos Γ.width_le)
    (roundSlab_injective hR Γ.width_pos Γ.width_le)
    (det_roundSlab_pos hR Γ.width_pos Γ.width_le)

/-- The standard handle goes into the open slab. -/
theorem roundSlab_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 0| ≤ 1) :
    roundSlab R Γ.width p ∈ openSlab := by
  obtain ⟨h1, h2, -⟩ := reach_bounds Γ.width_pos Γ.width_le (abs_squeeze_lt (R := R) (p 1))
    (abs_squeeze_lt (R := R) (p 2))
  refine ⟨?_, abs_squeeze_lt _, abs_squeeze_lt _⟩
  change |p 0 * _| < 2
  rw [abs_mul, abs_of_pos (by linarith : 0 < reach Γ.width _)]
  nlinarith [abs_nonneg (p 0)]

/-- The open slab lies in the closed one. -/
theorem openSlab_subset : openSlab ⊆ closedSlab := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- A dilation carries the unit ball to the ball of radius three. -/
theorem three_smul_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedBall 0 1) :
    (3 : ℝ) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The end of a slab lies on the sphere of radius three, the rest outside of the ball. -/
theorem norm_sq_portMap_roundSlab (θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖portMap Γ.width θ s (roundSlab R Γ.width p)‖ ^ 2 =
      9 + (4 - endSign s * p 0 * reach Γ.width (squeeze R (p 1), squeeze R (p 2))) ^ 2 -
        (4 - reach Γ.width (squeeze R (p 1), squeeze R (p 2))) ^ 2 := by
  have h := (reach_bounds Γ.width_pos Γ.width_le (abs_squeeze_lt (R := R) (p 1))
    (abs_squeeze_lt (R := R) (p 2))).2.2
  rw [norm_sq_portMap, h]
  simp only [roundSlab, PiLp.toLp_apply, Matrix.cons_val]
  ring

/-- **A graph model as an official handlebody** with the same vertices, edges and ends: the balls of
radius three are the 0-handles, and the parts of the rounded slabs outside of them the 1-handles. -/
def handlebody (hR : 0 < R) :
    GraphHandlebody (Manifold.Orientation.ofOther o) Γ.Vertex Γ.Edge where
  ends e b := Γ.endPoint (e, b)
  ball v x := Γ.ball v ((3 : ℝ) • x)
  tube e := Γ.tube e ∘ roundSlab R Γ.width
  finite_vertices := inferInstance
  finite_edges := inferInstance
  isLocalDiffeomorphOn_ball v x := isLocalDiffeomorphAt_of_isPositiveEmbedding
    ((Γ.isPositiveEmbedding_ball v).comp_smul three_pos) x
  preservesAt_ball v x _ := preserves_of_isPositiveEmbedding
    ((Γ.isPositiveEmbedding_ball v).comp_smul three_pos) x
  ball_inj v v' x hx x' hx' h := by
    by_cases hv : v = v'
    · subst hv
      exact ⟨rfl, smul_right_injective _ three_ne_zero
        ((Γ.isPositiveEmbedding_ball v).1.injective h)⟩
    · exact ((Γ.disjoint_ball v v' hv).le_bot
        ⟨⟨_, three_smul_mem hx, rfl⟩, ⟨_, three_smul_mem hx', h.symm⟩⟩).elim
  isLocalDiffeomorphOn_tube e x := isLocalDiffeomorphAt_of_isPositiveEmbedding
    (isPositiveEmbedding_tube_roundSlab Γ hR e) x
  preservesAt_tube e x _ := preserves_of_isPositiveEmbedding
    (isPositiveEmbedding_tube_roundSlab Γ hR e) x
  tube_inj e e' p hp p' hp' h := by
    by_cases he : e = e'
    · subst he
      exact ⟨rfl, (isPositiveEmbedding_tube_roundSlab Γ hR e).1.injective h⟩
    · exact ((Γ.disjoint_tube e e' he).le_bot
        ⟨⟨_, openSlab_subset (roundSlab_mem Γ (by simpa using hp.1)), rfl⟩,
          ⟨_, openSlab_subset (roundSlab_mem Γ (by simpa using hp'.1)), h.symm⟩⟩).elim
  tube_end_mem e b p hp h := by
    have hb : endSign b * p 0 = 1 := by rw [h]; cases b <;> simp [endSign]
    have hr := (reach_bounds Γ.width_pos Γ.width_le (abs_squeeze_lt (R := R) (p 1))
      (abs_squeeze_lt (R := R) (p 2))).1
    have hn := norm_sq_portMap_roundSlab (R := R) Γ (Γ.angle (e, b)) b p
    rw [hb, one_mul, add_sub_cancel_right] at hn
    refine ⟨(3 : ℝ)⁻¹ • portMap Γ.width (Γ.angle (e, b)) b (roundSlab R Γ.width p), ?_, ?_⟩
    · have h3 : ‖portMap Γ.width (Γ.angle (e, b)) b (roundSlab R Γ.width p)‖ = 3 := by
        nlinarith [norm_nonneg (portMap Γ.width (Γ.angle (e, b)) b (roundSlab R Γ.width p))]
      rw [mem_sphere_zero_iff_norm, norm_smul, h3]
      norm_num
    · beta_reduce
      rw [smul_inv_smul₀ three_ne_zero]
      refine (Γ.tube_eq_ball e b _ (openSlab_subset (roundSlab_mem Γ (by simpa using hp.1)))
        ?_).symm
      change 1 / 2 ≤ endSign b * (p 0 * _)
      rw [← mul_assoc, hb, one_mul]
      linarith
  abs_eq_one_of_tube_eq_ball e v p hp x hx h := by
    have hp1 : |p 0| ≤ 1 := by simpa using hp.1
    obtain ⟨s, -, -, hs⟩ := Γ.eq_portMap_of_ball_eq_tube v e _ (three_smul_mem hx) _
      (openSlab_subset (roundSlab_mem (R := R) Γ hp1)) h.symm
    obtain ⟨hr1, hr2, -⟩ := reach_bounds Γ.width_pos Γ.width_le (abs_squeeze_lt (R := R) (p 1))
      (abs_squeeze_lt (R := R) (p 2))
    have hn := norm_sq_portMap_roundSlab (R := R) Γ (Γ.angle (e, s)) s p
    rw [← hs] at hn
    have h3 : ‖(3 : ℝ) • x‖ ≤ 3 := mem_closedBall_zero_iff.1 (three_smul_mem hx)
    have hc : |endSign s * p 0| = |p 0| := by
      rw [abs_mul, (Canon.Skein.endSign_sq s).2, one_mul]
    set r := reach Γ.width (squeeze R (p 1), squeeze R (p 2))
    have h4 : (4 - endSign s * p 0 * r) ^ 2 ≤ (4 - r) ^ 2 := by
      nlinarith [norm_nonneg ((3 : ℝ) • x)]
    have h5 := (abs_le.1 (abs_le_of_sq_le_sq h4 (by linarith))).2
    have h6 : 1 ≤ endSign s * p 0 := le_of_mul_le_mul_right (by linarith) (by linarith : 0 < r)
    exact hp1.antisymm (h6.trans ((le_abs_self _).trans hc.le))

/-- On its axis a slab keeps its coordinate. -/
theorem roundSlab_axis {p : EuclideanSpace ℝ (Fin 3)} (h1 : p 1 = 0) (h2 : p 2 = 0) :
    roundSlab R w p = !₂[p 0, 0, 0] := by
  have h : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h' : squeeze R 0 = 0 := by simp [squeeze]
  rw [roundSlab, h1, h2, h', reach]
  norm_num [h]

/-- The axis of a slab enters a ball at the end of a radius. -/
theorem tube_axis (e : Γ.Edge) (b : Bool) : Γ.tube e !₂[endSign b, 0, 0] =
    Γ.ball (Γ.endPoint (e, b)) ((3 : ℝ) • radialVector (Γ.angle (e, b))) := by
  have hb := (Canon.Skein.endSign_sq b).1
  have hb' := (Canon.Skein.endSign_sq b).2
  rw [Γ.tube_eq_ball e b _ ⟨by simp [hb'], by simp, by simp⟩ (by simp [hb]; norm_num), portMap]
  simp [hb]
  norm_num

/-- The vector of a direction has length one. -/
theorem norm_radialVector (θ : ℝ) : ‖radialVector θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [radialVector]

/-- **The core of the official handlebody is the spine of the graph model.** -/
theorem core_handlebody (hR : 0 < R) : (handlebody Γ hR).core = Γ.spine := by
  have hcentre : range (fun v => (handlebody Γ hR).ball v 0) = ⋃ v, {Γ.ball v 0} := by
    simp [handlebody, iUnion_singleton_eq_range]
  have hedge : (⋃ e, (handlebody Γ hR).tube e ''
      {p | p 0 ∈ closedBall 0 1 ∧ !₂[p 1, p 2] = (0 : EuclideanSpace ℝ (Fin 2))}) =
        ⋃ e, (fun t : ℝ => Γ.tube e !₂[t, 0, 0]) '' Icc (-1) 1 := by
    refine iUnion_congr fun e => Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨h0, h⟩, rfl⟩
      have h1 : p 1 = 0 := congrArg (· 0) h
      have h2 : p 2 = 0 := congrArg (· 1) h
      refine ⟨p 0, abs_le.1 (by simpa using h0), ?_⟩
      exact congrArg (Γ.tube e) (roundSlab_axis h1 h2).symm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨!₂[t, 0, 0], ⟨by simpa using abs_le.2 ht, by ext i; fin_cases i <;> rfl⟩, ?_⟩
      exact congrArg (Γ.tube e) (roundSlab_axis rfl rfl)
  have hend : ∀ e b, (handlebody Γ hR).tube e (EuclideanSpace.single 0 (if b then 1 else -1)) =
      Γ.ball (Γ.endPoint (e, b)) ((3 : ℝ) • radialVector (Γ.angle (e, b))) := fun e b => by
    rw [← tube_axis]
    exact congrArg (Γ.tube e) ((roundSlab_axis (by simp) (by simp)).trans (by simp [endSign]))
  have hradius : {m | ∃ e b, ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      (handlebody Γ hR).ball ((handlebody Γ hR).ends e b) x =
          (handlebody Γ hR).tube e (EuclideanSpace.single 0 (if b then 1 else -1)) ∧
        m = (handlebody Γ hR).ball ((handlebody Γ hR).ends e b) (s • x)} =
      ⋃ a, (fun r : ℝ => Γ.ball (Γ.endPoint a) (r • radialVector (Γ.angle a))) '' Icc 0 3 := by
    ext m
    simp only [mem_ofPred_eq, mem_iUnion, hend]
    constructor
    · rintro ⟨e, b, x, -, s, hs, hx, rfl⟩
      have hx' := smul_right_injective _ (three_ne_zero (α := ℝ))
        ((Γ.isPositiveEmbedding_ball _).1.injective hx)
      refine ⟨(e, b), 3 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp only [handlebody, hx', mul_smul]
    · rintro ⟨⟨e, b⟩, r, hr, rfl⟩
      refine ⟨e, b, radialVector (Γ.angle (e, b)), mem_sphere_zero_iff_norm.2 (norm_radialVector _),
        r / 3, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl, ?_⟩
      simp only [handlebody, smul_smul]
      rw [mul_div_cancel₀ _ three_ne_zero]
  rw [GraphHandlebody.core, hcentre, hedge, hradius, GraphModel.spine, union_right_comm]

/-- The points of the official open handlebody. -/
theorem mem_region_handlebody (hR : 0 < R) {m : M} : m ∈ (handlebody Γ hR).region ↔
    (∃ v, ∃ q ∈ Metric.ball 0 3, Γ.ball v q = m) ∨ ∃ e, ∃ p : EuclideanSpace ℝ (Fin 3),
      |p 0| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 < 1 ∧ Γ.tube e (roundSlab R Γ.width p) = m := by
  have hdisc : ∀ p : EuclideanSpace ℝ (Fin 3), !₂[p 1, p 2] ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ p 1 ^ 2 + p 2 ^ 2 < 1 := fun p => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
    simp
  simp only [GraphHandlebody.region, mem_union, mem_iUnion]
  refine or_congr (exists_congr fun v => ⟨?_, ?_⟩) (exists_congr fun e => exists_congr fun p => ?_)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(3 : ℝ) • x, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(3 : ℝ)⁻¹ • q, ?_, congrArg (Γ.ball v) (smul_inv_smul₀ three_ne_zero q)⟩
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · simp only [mem_ofPred_eq, hdisc, mem_closedBall_zero_iff, Real.norm_eq_abs, and_assoc]
    rfl

/-- The official open handlebodies of a graph model grow with `R`. -/
theorem region_handlebody_mono {R' : ℝ} (hR : 0 < R) (h : R ≤ R') :
    (handlebody Γ hR).region ⊆ (handlebody Γ (hR.trans_le h)).region := fun m hm => by
  rw [mem_region_handlebody] at hm ⊢
  refine hm.imp_right ?_
  rintro ⟨e, p, h0, h1, rfl⟩
  have hR' := hR.trans_le h
  have hs : ∀ t, squeeze R' (R / R' * t) = squeeze R t := fun t => by
    simp only [squeeze]
    congr 2
    field_simp
  refine ⟨e, !₂[p 0, R / R' * p 1, R / R' * p 2], h0, ?_, ?_⟩
  · have hq : (R / R') ^ 2 ≤ 1 :=
      (sq_le_one_iff₀ (by positivity)).2 ((div_le_one hR').2 h)
    refine lt_of_le_of_lt ?_ h1
    change (R / R' * p 1) ^ 2 + (R / R' * p 2) ^ 2 ≤ _
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  · refine congrArg (Γ.tube e) ?_
    simp only [roundSlab, Matrix.cons_val, hs]

/-- **The open thickening of a graph model is the union of the growing official open handlebodies
with its spine as their core.** -/
theorem region_eq_iUnion : Γ.region = ⋃ R : {R : ℝ // 0 < R}, (handlebody Γ R.2).region := by
  ext m
  simp only [mem_iUnion, mem_region_handlebody, GraphModel.region, mem_union]
  constructor
  · rintro (⟨v, q, hq, rfl⟩ | ⟨e, q, ⟨h0, h1, h2⟩, rfl⟩)
    · exact ⟨⟨1, one_pos⟩, .inl ⟨v, q, hq, rfl⟩⟩
    obtain ⟨R, hR, s, t, hst, hs, ht⟩ := exists_squeeze_eq h1 h2
    obtain ⟨hr1, hr2, hr3⟩ := reach_bounds Γ.width_pos Γ.width_le h1 h2
    set r := reach Γ.width (q 1, q 2) with hr
    rcases le_or_gt |q 0| r with h | h
    · refine ⟨⟨R, hR⟩, .inr ⟨e, !₂[q 0 / r, s, t], ?_, hst, congrArg (Γ.tube e) ?_⟩⟩
      · change |q 0 / r| ≤ 1
        rw [abs_div, abs_of_pos (by linarith : 0 < r), div_le_one (by linarith)]
        exact h
      · ext i
        fin_cases i
        · change q 0 / r * reach Γ.width (squeeze R s, squeeze R t) = q 0
          rw [hs, ht, ← hr, div_mul_cancel₀ _ (by linarith : 0 < r).ne']
        · exact hs
        · exact ht
    · obtain ⟨b, hb⟩ : ∃ b, endSign b * q 0 = |q 0| := by
        rcases abs_choice (q 0) with h' | h'
        · exact ⟨true, by simp [endSign, h']⟩
        · exact ⟨false, by simp [endSign, h']⟩
      refine ⟨⟨R, hR⟩, .inl ⟨Γ.endPoint (e, b), _, ?_, (Γ.tube_eq_ball e b q
        (openSlab_subset ⟨h0, h1, h2⟩) (by rw [hb]; linarith)).symm⟩⟩
      have hn := norm_sq_portMap Γ.width (Γ.angle (e, b)) b q
      rw [hb] at hn
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (portMap Γ.width (Γ.angle (e, b)) b q)]
  · rintro ⟨⟨R, hR⟩, ⟨v, q, hq, rfl⟩ | ⟨e, p, h0, h1, rfl⟩⟩
    · exact .inl ⟨v, q, hq, rfl⟩
    · exact .inr ⟨e, _, roundSlab_mem Γ h0, rfl⟩

/-! ### The official handlebodies of graph models -/

/-- Slabs for an official handlebody: what a graph model has in addition. The coordinates of the
0-handles are defined on all of space, and along every edge there are coordinates of space, a slab,
of which the 1-handle is the rounded part. The slabs are disjoint and meet the 0-handles, balls of
radius three in larger units, only where they enter them along horizontal radii. -/
structure Slabs {V W : Type} (R : ℝ)
    (G : GraphHandlebody (Manifold.Orientation.ofOther o) V W) where
  /-- The direction in which each end enters its 0-handle. -/
  angle : W × Bool → ℝ
  /-- The half width of the slabs there. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 4
  /-- The coordinates along an edge. -/
  slab : W → EuclideanSpace ℝ (Fin 3) → M
  isPositiveEmbedding_ball : ∀ v, IsPositiveEmbedding o (G.ball v)
  isPositiveEmbedding_slab : ∀ e, IsPositiveEmbedding o (slab e)
  tube_eq : ∀ e, G.tube e = slab e ∘ roundSlab R width
  disjoint_slab : ∀ e e', e ≠ e' → Disjoint (slab e '' closedSlab) (slab e' '' closedSlab)
  slab_eq_ball : ∀ e b, ∀ p ∈ closedSlab, 1 / 2 ≤ endSign b * p 0 →
    slab e p = G.ball (G.ends e b) ((3 : ℝ)⁻¹ • portMap width (angle (e, b)) b p)
  eq_portMap_of_ball_eq_slab : ∀ v e, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ p ∈ closedSlab, G.ball v x = slab e p → ∃ b, 1 / 2 ≤ endSign b * p 0 ∧
      G.ends e b = v ∧ (3 : ℝ) • x = portMap width (angle (e, b)) b p

/-- Slabs are determined by their data. -/
theorem Slabs.heq {V W : Type} {G G' : GraphHandlebody (Manifold.Orientation.ofOther o) V W}
    (h : G = G') (S : Slabs R G) (S' : Slabs R G') (h1 : S.angle = S'.angle)
    (h2 : S.width = S'.width) (h3 : S.slab = S'.slab) : HEq S S' := by
  subst h
  cases S
  cases S'
  subst h1 h2 h3
  rfl

/-- The graph model of an official handlebody with slabs. -/
def Slabs.graphModel {V W : Type} {G : GraphHandlebody (Manifold.Orientation.ofOther o) V W}
    (S : Slabs R G) : GraphModel o where
  Vertex := V
  Edge := W
  fintypeVertex := @Fintype.ofFinite V G.finite_vertices
  fintypeEdge := @Fintype.ofFinite W G.finite_edges
  endPoint a := G.ends a.1 a.2
  angle := S.angle
  width := S.width
  width_pos := S.width_pos
  width_le := S.width_le
  ball v q := G.ball v ((3 : ℝ)⁻¹ • q)
  tube := S.slab
  isPositiveEmbedding_ball v := (S.isPositiveEmbedding_ball v).comp_smul (by norm_num)
  isPositiveEmbedding_tube := S.isPositiveEmbedding_slab
  disjoint_ball v v' hv := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    have key : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3,
        (3 : ℝ)⁻¹ • q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q hq => by
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    exact hv (G.ball_inj v' v _ (key _ hq') _ (key _ hq) h).1.symm
  disjoint_tube := S.disjoint_slab
  tube_eq_ball := S.slab_eq_ball
  eq_portMap_of_ball_eq_tube v e q hq p hp h := by
    obtain ⟨b, h1, h2, h3⟩ := S.eq_portMap_of_ball_eq_slab v e ((3 : ℝ)⁻¹ • q) (by
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith) p hp h
    exact ⟨b, h1, h2, by rwa [smul_inv_smul₀ three_ne_zero] at h3⟩

/-- The slabs of a graph model. -/
def slabs (Γ : GraphModel o) (hR : 0 < R) : Slabs R (handlebody Γ hR) where
  angle := Γ.angle
  width := Γ.width
  width_pos := Γ.width_pos
  width_le := Γ.width_le
  slab := Γ.tube
  isPositiveEmbedding_ball v := (Γ.isPositiveEmbedding_ball v).comp_smul three_pos
  isPositiveEmbedding_slab := Γ.isPositiveEmbedding_tube
  tube_eq _ := rfl
  disjoint_slab := Γ.disjoint_tube
  slab_eq_ball e b p hp h := (Γ.tube_eq_ball e b p hp h).trans
    (congrArg (Γ.ball _) (smul_inv_smul₀ three_ne_zero _).symm)
  eq_portMap_of_ball_eq_slab v e _ hx p hp h :=
    Γ.eq_portMap_of_ball_eq_tube v e _ (three_smul_mem hx) p hp h

/-- An official handlebody is determined by its data. -/
theorem ext_handlebody {V W : Type} {G G' : GraphHandlebody (Manifold.Orientation.ofOther o) V W}
    (h1 : G.ends = G'.ends) (h2 : G.ball = G'.ball) (h3 : G.tube = G'.tube) : G = G' := by
  cases G
  cases G'
  subst h1 h2 h3
  rfl

/-- The handlebody of the graph model of a handlebody with slabs is the handlebody. -/
theorem handlebody_graphModel {V W : Type}
    {G : GraphHandlebody (Manifold.Orientation.ofOther o) V W} (S : Slabs R G) (hR : 0 < R) :
    handlebody S.graphModel hR = G := by
  have h1 : (fun v x => G.ball v ((3 : ℝ)⁻¹ • (3 : ℝ) • x)) = G.ball := by
    funext v x
    rw [inv_smul_smul₀ three_ne_zero]
  have h2 : (fun e => S.slab e ∘ roundSlab R S.width) = G.tube := funext fun e => (S.tube_eq e).symm
  exact ext_handlebody rfl h1 h2

/-- The graph model of the slabs of a graph model is the graph model. -/
theorem graphModel_slabs (Γ : GraphModel o) (hR : 0 < R) : (slabs Γ hR).graphModel = Γ := by
  have h : (fun v q => Γ.ball v ((3 : ℝ) • (3 : ℝ)⁻¹ • q)) = Γ.ball := by
    funext v q
    rw [smul_inv_smul₀ three_ne_zero]
  obtain @⟨V, W, fV, fW, ends, angle, w, hw, hw', ball, tube⟩ := Γ
  simp only [handlebody, slabs, Slabs.graphModel]
  congr!

/-- **A graph model is an official handlebody with slabs.** -/
def equivSlabs (hR : 0 < R) : GraphModel o ≃
    Σ (V W : Type) (G : GraphHandlebody (Manifold.Orientation.ofOther o) V W), Slabs R G where
  toFun Γ := ⟨_, _, _, slabs Γ hR⟩
  invFun S := S.2.2.2.graphModel
  left_inv Γ := graphModel_slabs Γ hR
  right_inv := by
    rintro ⟨V, W, G, S⟩
    have h := handlebody_graphModel S hR
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext h
      (Slabs.heq h _ _ rfl rfl rfl)))))

end Published2.Links.Skein
