/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfInputs
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# The round loop in the sphere

The complement of the round loop through one coupon in the 3-sphere has a map to the circle that
turns once along the loop around the arc.

## Main definitions

* `FurtherTheory.GraphHQFT.roundLoop`: the round loop through one coupon.
* `FurtherTheory.GraphHQFT.roundLoop.turn`: the map of its complement to the circle.

## Main results

* `FurtherTheory.GraphHQFT.roundLoop.fundamentalGroupEquiv_meridian`: it has winding number `1`
  along the meridian of the arc.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT DefectTQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The round loop through one coupon in the 3-sphere. -/
def roundLoop : RibbonGraph sphereBare.toCobordism :=
  .ofInputs loopGraph

namespace roundLoop

/-- The complex number `y₃ - i y₂` of a point `y` of the sphere. -/
def coord (q : SphereCobordism.Sphere) : ℂ :=
  ⟨((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm
      q : EuclideanSpace ℝ (Fin 4)) 3,
    -((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm
      q : EuclideanSpace ℝ (Fin 4)) 2⟩

theorem continuous_coord : Continuous coord := by
  have h := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm.continuous
  have h' : ∀ i : Fin 4, Continuous fun q : SphereCobordism.Sphere =>
      ((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        ∞).symm q : EuclideanSpace ℝ (Fin 4)) i := fun i => by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h' 3).prodMk (h' 2).neg)

theorem coord_spaceSphere (p : EuclideanSpace ℝ (Fin 3)) :
    coord (spaceSphere p) = ((‖p‖ ^ 2 + 1)⁻¹ : ℝ) * (⟨‖p‖ ^ 2 - 1, -(2 * p 2)⟩ : ℂ) := by
  have h : (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ∞).symm (spaceSphere p) = Knot.stereoInv p := Diffeomorph.symm_apply_apply _ _
  rw [coord, h, Knot.stereoInv_apply]
  apply Complex.ext <;> simp [div_eq_inv_mul, -ofReal_inv, -ofReal_add]

/-- The points of the unit circle are on the loop. -/
theorem cyl_mem_support (θ : ℝ) :
    spaceSphere (Braid.ClosedBraid.cyl (1, 0) θ) ∈ roundLoop.support := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (-(Real.pi / 4))
  rw [zsmul_eq_mul, show -(Real.pi / 4) + 2 * Real.pi = 7 * Real.pi / 4 by ring] at hm
  rw [roundLoop, RibbonGraph.support_ofInputs,
    ← Braid.ClosedBraid.cyl_add_int_mul_two_pi _ θ m]
  generalize θ + m * (2 * Real.pi) = θ at hm
  obtain h | h := le_total θ (Real.pi / 4)
  · refine .inl (mem_iUnion.2 ⟨(0 : Fin 1), (1 / 2, (Real.pi / 4 - θ) / (Real.pi / 2), 0),
      ⟨by norm_num, ⟨by apply div_nonneg <;> linarith,
        (div_le_one (by linarith)).2 (by linarith [hm.1])⟩, rfl⟩, ?_⟩)
    change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · norm_num
    · simp only
      field_simp
      ring
  · refine .inr (mem_iUnion.2 ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩,
      (1 / 2, (7 * Real.pi / 4 - θ) / (3 * Real.pi / 2), 0),
      ⟨rfl, ⟨by apply div_nonneg <;> linarith [hm.2],
        (div_le_one (by linarith)).2 (by linarith)⟩, rfl⟩, ?_⟩)
    change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · norm_num
    · simp only
      field_simp
      ring

/-- The loop is where the coordinate vanishes. -/
theorem coord_ne_zero {q : SphereCobordism.Sphere} (hq : q ∉ roundLoop.support) : coord q ≠ 0 := by
  set y := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm q with hy
  have hq' : q = Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ y := (Diffeomorph.apply_symm_apply _ _).symm
  intro h
  have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.re h
  have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := neg_eq_zero.1 (congrArg Complex.im h)
  have hn := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere, h2, h3] at hn
  set z : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ with hz
  have hz1 : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  refine hq ?_
  have hc : Braid.ClosedBraid.cyl (1, 0) (arg z) =
      !₂[(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1, 0] := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
    rw [Braid.ClosedBraid.cyl, Complex.cos_arg hz0, Complex.sin_arg, hz1]
    simp [hz]
  have hp : ‖Braid.ClosedBraid.cyl (1, 0) (arg z)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three, hc]
    simpa using hn.symm
  have hs : Knot.stereoInv (Braid.ClosedBraid.cyl (1, 0) (arg z)) = y := by
    refine Subtype.ext ((Knot.stereoInv_of_norm_eq_one hp).trans ?_)
    ext i
    fin_cases i <;> simp [hc, h2, h3]
  exact (hq'.trans (congrArg _ hs.symm)).symm ▸ cyl_mem_support (arg z)

/-- The arc of the loop. -/
abbrev arc : Fin roundLoop.arcs := (0 : Fin 1)

/-- The map of the complement of the loop to the circle: the direction of the coordinate, turned so
that the parallel copy of the arc goes to `1`. -/
def turn : C(↥roundLoop.supportᶜ, Circle) where
  toFun w := (arg (coord w.1) : Real.Angle).toCircle /
    (arg (coord (roundLoop.copy (.inl arc)).1) : Real.Angle).toCircle
  continuous_toFun := by
    have h : Continuous fun w : ↥roundLoop.supportᶜ => (arg (coord w.1) : Real.Angle) :=
      continuous_iff_continuousAt.2 fun w : ↥roundLoop.supportᶜ =>
        ContinuousAt.comp (f := fun w : ↥roundLoop.supportᶜ => coord w.1)
          (continuousAt_arg_coe_angle (coord_ne_zero w.2))
          (continuous_coord.comp continuous_subtype_val).continuousAt
    exact (AddCircle.homeomorphCircle'.continuous.comp h).div' continuous_const

theorem turn_copy : turn (roundLoop.copy (.inl arc)) = 1 :=
  div_self' _

/-- A curve of complex numbers near `1`. -/
def near (θ : ℝ) : ℂ :=
  1 + Complex.I / 16 * cexp (-θ * Complex.I)

theorem re_near_pos (θ : ℝ) : 0 < (near θ).re := by
  have h : ‖Complex.I / 16 * cexp (-θ * Complex.I)‖ = 1 / 16 := by
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_I]
    norm_num
  have := (abs_le.1 (h ▸ abs_re_le_norm (Complex.I / 16 * cexp (-θ * Complex.I)))).1
  rw [near, add_re, one_re]
  linarith

theorem near_ne_zero (θ : ℝ) : near θ ≠ 0 := fun h =>
  (re_near_pos θ).ne' (congrArg Complex.re h)

/-- The coordinate along the meridian of the arc. -/
theorem coord_meridian (s : I) : ∃ r : ℝ, 0 < r ∧ coord (roundLoop.meridian arc s).1 =
      r * (-Complex.I * (cexp ((2 * Real.pi * s : ℝ) * Complex.I) * near (2 * Real.pi * s))) := by
  set θ : ℝ := 2 * Real.pi * s with hθ
  have h : (roundLoop.meridian arc s).1 =
      spaceSphere (Braid.ClosedBraid.cyl (1 + Real.sin θ / 8, Real.cos θ / 8) Real.pi) := by
    change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · refine Prod.ext ?_ rfl
      simp only [← hθ]
      ring
    · ring
  have h₀ := Real.sin_sq_add_cos_sq θ
  have hn : ‖Braid.ClosedBraid.cyl (1 + Real.sin θ / 8, Real.cos θ / 8) Real.pi‖ ^ 2 =
      1 + Real.sin θ / 4 + 1 / 64 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp [Braid.ClosedBraid.cyl]
    linear_combination h₀ / 64
  refine ⟨(1 + Real.sin θ / 4 + 1 / 64 + 1)⁻¹ * 4⁻¹, ?_, ?_⟩
  · have := Real.neg_one_le_sin θ
    have : 0 < 1 + Real.sin θ / 4 + 1 / 64 + 1 := by linarith
    positivity
  rw [h, coord_spaceSphere, hn, ofReal_mul, mul_assoc]
  congr 1
  have he : cexp (θ * Complex.I) * near θ = cexp (θ * Complex.I) + Complex.I / 16 := by
    rw [near, mul_add, mul_one, mul_left_comm, ← Complex.exp_add]
    simp
  rw [he, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin, Braid.ClosedBraid.cyl] <;> ring

theorem turn_meridian (s : I) : turn (roundLoop.meridian arc s) =
    Circle.exp (2 * Real.pi * s + arg (near (2 * Real.pi * s)) - arg (near 0)) := by
  have h : ∀ s : I, (arg (coord (roundLoop.meridian arc s).1) : Real.Angle) =
      arg (-Complex.I) + ((2 * Real.pi * s : ℝ) + arg (near (2 * Real.pi * s))) := fun s => by
    obtain ⟨r, hr, h⟩ := coord_meridian s
    rw [h, arg_real_mul _ hr, arg_mul_coe_angle (neg_ne_zero.2 I_ne_zero)
      (mul_ne_zero (exp_ne_zero _) (near_ne_zero _)), arg_mul_coe_angle (exp_ne_zero _)
        (near_ne_zero _), ← Circle.coe_exp, ← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle]
  have h₀ := h 0
  rw [(roundLoop.meridian arc).source] at h₀
  change (arg (coord _) : Real.Angle).toCircle / _ = _
  rw [h, h₀, div_eq_iff_eq_mul, ← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_add,
    Real.Angle.coe_sub, Real.Angle.coe_add]
  congr 1
  simp only [Icc.coe_zero, mul_zero, Real.Angle.coe_zero]
  abel

/-- The map to the circle turns once along the meridian of the arc. -/
theorem fundamentalGroupEquiv_meridian (p : Path (1 : Circle) 1)
    (hp : ∀ s, p s = turn (roundLoop.meridian arc s)) :
    Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath (.mk p)) =
      Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff p
    ⟨fun s => 2 * Real.pi * s + arg (near (2 * Real.pi * s)) - arg (near 0), ?_⟩
    (fun s => ((hp s).trans (turn_meridian s)).symm) 1).2 ?_
  · refine .sub (.add (by fun_prop) ?_) continuous_const
    exact continuous_iff_continuousAt.2 fun s => ContinuousAt.comp
      (f := fun s : I => near (2 * Real.pi * s)) (continuousAt_arg (.inl (re_near_pos _)))
        (by unfold near; fun_prop)
  · have : near (2 * Real.pi) = near 0 := by
      simp [near, Complex.exp_neg]
    simp [this]

theorem connectedComponent_eq_univ (w : sphereBare.W) : connectedComponent w = univ := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have := isConnected_iff_connectedSpace.1
    (isConnected_sphere h (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  have : ConnectedSpace sphereBare.W :=
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ∞).surjective.connectedSpace (Manifold.OverHalfSpace.diffeomorph 3 _ ∞).continuous
  exact PreconnectedSpace.connectedComponent_eq_univ w

theorem boundary_eq_empty : (𝓡∂ (2 + 1)).boundary sphereBare.W = ∅ := by
  have h₀ : range sphereBare.incl₀ = ∅ :=
    range_eq_empty_iff.2 (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  have h₁ : range sphereBare.incl₁ = ∅ :=
    range_eq_empty_iff.2 (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  rw [← sphereBare.range_union, h₀, h₁, union_self]

/-- The point of the parallel copy of the arc as the base point of the sphere. -/
def points : Set sphereBare.W :=
  {(roundLoop.copy (.inl arc)).1}

/-- Every point off a graph can serve as the base point of the sphere. -/
theorem point_mem_of_mem {Γ : RibbonGraph sphereBare.toCobordism} {p q : sphereBare.W}
    (hp : p ∉ Γ.support) (hq : q ∈ Γ.support) :
    p ∉ Γ.support ∧ Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary sphereBare.W) ∧
      (connectedComponent p ∩ Γ.support).Nonempty := by
  rw [boundary_eq_empty, connectedComponent_eq_univ, univ_inter]
  exact ⟨hp, disjoint_empty _, q, hq⟩

theorem point_mem_of_notMem {p : sphereBare.W} (hp : p ∉ roundLoop.support) :
    p ∉ roundLoop.support ∧ Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary sphereBare.W) ∧
      (connectedComponent p ∩ roundLoop.support).Nonempty :=
  point_mem_of_mem hp (cyl_mem_support 0)

theorem point_mem : ∀ p ∈ points, p ∉ roundLoop.support ∧
    Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary sphereBare.W) ∧
      (connectedComponent p ∩ roundLoop.support).Nonempty := by
  rintro _ rfl
  exact point_mem_of_notMem (roundLoop.copy (.inl arc)).2

theorem existsUnique_point (w : sphereBare.W) : ∃! p, p ∈ points ∧ p ∈ connectedComponent w := by
  rw [connectedComponent_eq_univ]
  exact ⟨_, ⟨rfl, mem_univ _⟩, fun _ h => h.1⟩

/-- The sphere has only one base point. -/
theorem eq_copy {w : ↥roundLoop.supportᶜ}
    (hw : w.1 ∈ boundaryPoints sphereBare.toCobordism ∪ points) :
    w = roundLoop.copy (.inl arc) := by
  rcases hw with (⟨m, -, -⟩ | ⟨m, -, -⟩) | hw
  exacts [m.elim, m.elim, Subtype.ext hw]

section

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The map of the unit interval onto the circle. -/
def expMap : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩

theorem isQuotientMap_expMap : Topology.IsQuotientMap expMap := by
  refine expMap.continuous.isClosedMap.isQuotientMap expMap.continuous fun z =>
    ⟨⟨Int.fract (arg z / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have h : 2 * Real.pi * Int.fract (arg z / (2 * Real.pi)) =
      arg z - ⌊arg z / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [Int.fract]
    field_simp
  change Circle.exp (2 * Real.pi * Int.fract _) = z
  rw [h, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]

theorem factorsThrough_expMap (p : Path x x) :
    Function.FactorsThrough p.toContinuousMap expMap := fun s t h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm : (s : ℝ) = t + m := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans ?_)
    ring
  have h₁ : m ≤ 1 := by exact_mod_cast (by linarith [s.2.2, t.2.1] : (m : ℝ) ≤ 1)
  have h₂ : -1 ≤ m := by exact_mod_cast (by linarith [s.2.1, t.2.2] : (-1 : ℝ) ≤ m)
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hm
    obtain rfl : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
    obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [Icc.coe_zero (R := ℝ)])
    simp
  · obtain rfl : s = t := Subtype.ext (by simpa using hm)
    rfl
  · push_cast at hm
    obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])
    obtain rfl : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [Icc.coe_zero (R := ℝ)])
    simp

/-- The map of the circle given by a loop. -/
def circleMap (p : Path x x) : C(Circle, X) :=
  isQuotientMap_expMap.lift p.toContinuousMap (factorsThrough_expMap p)

theorem circleMap_exp (p : Path x x) (t : I) : circleMap p (Circle.exp (2 * Real.pi * t)) = p t :=
  DFunLike.congr_fun
    (isQuotientMap_expMap.lift_comp p.toContinuousMap (factorsThrough_expMap p)) t

theorem circleMap_one (p : Path x x) : circleMap p 1 = x := by
  simpa using circleMap_exp p 0

/-- The map of the complement of the loop that carries its meridian to a given loop. -/
def toTarget (p : Path x x) : C(↥roundLoop.supportᶜ, X) :=
  (circleMap p).comp turn

theorem toTarget_copy (p : Path x x) : toTarget p (roundLoop.copy (.inl arc)) = x :=
  (congrArg (circleMap p) turn_copy).trans (circleMap_one p)

theorem toTarget_eq (p : Path x x) (w : ↥roundLoop.supportᶜ)
    (hw : w.1 ∈ boundaryPoints sphereBare.toCobordism ∪ points) : toTarget p w = x :=
  eq_copy hw ▸ toTarget_copy p

theorem map_meridian (p : Path x x) :
    ((Path.Homotopic.Quotient.mk (roundLoop.meridian arc)).map (toTarget p)).cast
      (toTarget_copy p).symm (toTarget_copy p).symm = .mk p := by
  have h₀ : (1 : Circle) = Circle.exp 0 := Circle.exp_zero.symm
  set q : Path (1 : Circle) 1 := ((roundLoop.meridian arc).map turn.continuous).cast
    turn_copy.symm turn_copy.symm
  set l : Path (1 : Circle) 1 := (Circle.loop 0 1).cast h₀ h₀
  have hl : ∀ t : I, l t = Circle.exp (2 * Real.pi * t) := fun t => by
    change Circle.exp _ = _
    congr 1
    push_cast
    ring
  have h : Path.Homotopic.Quotient.mk q = .mk l := by
    have h' := (fundamentalGroupEquiv_meridian q fun _ => rfl).trans
      ((Circle.fundamentalGroupEquiv_apply_eq_iff l ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
        (fun t => (hl t).symm) 1).2 (by simp)).symm
    exact congrArg FundamentalGroup.toPath ((Circle.fundamentalGroupEquiv 1).injective h')
  have h' := congrArg (fun γ => (Path.Homotopic.Quotient.map γ (circleMap p)).cast
    (circleMap_one p).symm (circleMap_one p).symm) h
  refine Eq.trans ?_ (h'.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    (congrArg (circleMap p) (hl t)).trans (circleMap_exp p t)))))
  rfl

end

end roundLoop

end FurtherTheory.GraphHQFT
