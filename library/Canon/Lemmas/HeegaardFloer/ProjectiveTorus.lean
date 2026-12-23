/-
The image of the Clifford torus in real projective three-space in angle coordinates: the two
circles of the standard Heegaard diagram of genus one, charts at their two crossings, the arcs
between the crossings with their push-off curves, and the two regions.
-/
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.Manifold3.HeegaardProjective
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The torus of real projective three-space in angle coordinates

The Clifford torus of the unit sphere of `ℝ⁴` is invariant under the antipodal map, and its image
in real projective three-space is the Heegaard surface of the splitting of genus one. It is
parametrised by two angles: `HeegaardFloer.projectivePoint z` is the class of the point
`(exp (i z.re), exp (i z.im)) / √2`, and two numbers give the same point exactly when they differ
by `k π + l π i` with `k + l` even.

The standard Heegaard diagram of genus one of real projective three-space lives on this torus:
its lower circle is the line `z.im ∈ π ℤ`, its upper circle is the line `z.re ∈ π ℤ`. They cross
at the two points of `z = 0` and `z = π` and cut the torus into two squares, the images of
`(0, π) × (0, π)` and of `(π, 2π) × (0, π)`.

## Main results

* `HeegaardFloer.projectivePoint_eq_iff`: the fibres of the angle coordinates.
* `HeegaardFloer.projectivePoint_mem_range_lower`, `HeegaardFloer.projectivePoint_mem_range_upper`:
  the two circles in angle coordinates.
* `HeegaardFloer.isOpenMap_projectivePoint`: the angle coordinates are an open map onto the torus.
* `HeegaardFloer.exists_projectiveChart`: charts of the torus onto the open unit disc, centred at
  any point, in which the angle coordinates are translations.
* `HeegaardFloer.connectedComponentIn_projectivePoint_angleSquare`,
  `HeegaardFloer.nonempty_homeomorph_projectivePoint_angleSquare`: the two squares are the regions
  of the diagram, and they are open discs.
* `HeegaardFloer.projectiveArc`: the arcs of the circles from one crossing to the other, with
  their push-off curves.
-/

open Set Complex
open scoped Real

namespace HeegaardFloer

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The point of real projective three-space with the angles `z.re` and `z.im` on the image of
the Clifford torus: the class of the point `(exp (i z.re), exp (i z.im)) / √2` of the unit sphere
of `ℝ⁴`. -/
noncomputable def projectivePoint (z : ℂ) : Manifold3.SphereQuotient Quaternion.signSubgroup :=
  Manifold3.projectiveCover (Manifold3.cliffordLower (Circle.exp z.im) (Circle.exp z.re))

/-- The image of the Clifford torus in real projective three-space: the common part of the images
of the two solid tori `x₀² + x₁² ≤ x₂² + x₃²` and `x₂² + x₃² ≤ x₀² + x₁²`. -/
abbrev projectiveTorus : Set (Manifold3.SphereQuotient Quaternion.signSubgroup) :=
  Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
    Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The lower circle of the standard Heegaard diagram of genus one of real projective
three-space: the image of the circle `u ↦ (-i u, 1) / √2`. -/
noncomputable abbrev projectiveLower :
    Fin 1 × Circle → Manifold3.SphereQuotient Quaternion.signSubgroup :=
  Function.uncurry fun (_ : Fin 1) (u : Circle) =>
    Manifold3.projectiveCover (Manifold3.cliffordLower 1 (Circle.exp (-(π / 2)) * u))

/-- The upper circle of the standard Heegaard diagram of genus one of real projective
three-space: the image of the circle `u ↦ (1, -i u) / √2`. -/
noncomputable abbrev projectiveUpper :
    Fin 1 × Circle → Manifold3.SphereQuotient Quaternion.signSubgroup :=
  Function.uncurry fun (_ : Fin 1) (u : Circle) =>
    Manifold3.projectiveCover (Manifold3.cliffordUpper 1 (Circle.exp (-(π / 2)) * u))

/-- The point of real projective three-space with given angles depends continuously on the angles.
-/
theorem continuous_projectivePoint : Continuous projectivePoint := by
  have h : Continuous fun z : ℂ => ((Circle.exp z.re, Circle.exp z.im) : Circle × Circle) :=
    (Circle.exp.continuous.comp continuous_re).prodMk (Circle.exp.continuous.comp continuous_im)
  exact Manifold3.continuous_projectiveCover.comp (continuous_cliffordLower.comp h)

/-- The opposite of the point `(u, a) / √2` of the Clifford torus is the point `(-u, -a) / √2`. -/
theorem neg_cliffordLower (a u : Circle) : -Manifold3.cliffordLower a u =
    Manifold3.cliffordLower (a * Circle.exp π) (u * Circle.exp π) :=
  Manifold3.neg_cliffordUpper u a

/-- Two numbers give the same point of the torus exactly when their real parts differ by `k π`
and their imaginary parts by `l π` with `k + l` even. -/
theorem projectivePoint_eq_iff {z z' : ℂ} : projectivePoint z' = projectivePoint z ↔
    ∃ k l : ℤ, Even (k + l) ∧ z'.re = z.re + k * π ∧ z'.im = z.im + l * π := by
  rw [projectivePoint, projectivePoint, Manifold3.projectiveCover_eq_iff]
  constructor
  · rintro (h | h)
    · have h1 := @cliffordLower_injective (Circle.exp z.re, Circle.exp z.im)
        (Circle.exp z'.re, Circle.exp z'.im) h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h1)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1)
      refine ⟨-2 * m, -2 * n, ⟨-m - n, by ring⟩, ?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    · rw [neg_cliffordLower, ← Circle.exp_add, ← Circle.exp_add] at h
      have h1 := @cliffordLower_injective (Circle.exp z.re, Circle.exp z.im)
        (Circle.exp (z'.re + π), Circle.exp (z'.im + π)) h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h1)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1)
      refine ⟨-2 * m - 1, -2 * n - 1, ⟨-m - n - 1, by ring⟩, ?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
  · rintro ⟨k, l, ⟨r, hr⟩, hk, hl⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      have h1 : Circle.exp z.re = Circle.exp z'.re :=
        Circle.exp_eq_exp.2 ⟨-m, by rw [hk]; push_cast; ring⟩
      have h2 : Circle.exp z.im = Circle.exp z'.im :=
        Circle.exp_eq_exp.2 ⟨m - r, by
          have h3 : (l : ℝ) = r + r - 2 * m := by
            have : l = r + r - 2 * m := by omega
            exact_mod_cast this
          rw [hl, h3]
          push_cast
          ring⟩
      rw [h1, h2]
    · right
      rw [neg_cliffordLower, ← Circle.exp_add, ← Circle.exp_add]
      have h1 : Circle.exp z.re = Circle.exp (z'.re + π) :=
        Circle.exp_eq_exp.2 ⟨-m - 1, by rw [hk]; push_cast; ring⟩
      have h2 : Circle.exp z.im = Circle.exp (z'.im + π) :=
        Circle.exp_eq_exp.2 ⟨m - r, by
          have h3 : (l : ℝ) = r + r - 2 * m - 1 := by
            have : l = r + r - 2 * m - 1 := by omega
            exact_mod_cast this
          rw [hl, h3]
          push_cast
          ring⟩
      rw [h1, h2]

/-- The points of the angle coordinates lie on the torus. -/
theorem projectivePoint_mem (z : ℂ) : projectivePoint z ∈ projectiveTorus := by
  have h : Manifold3.cliffordLower (Circle.exp z.im) (Circle.exp z.re) ∈
      range (fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1) :=
    ⟨(Circle.exp z.re, Circle.exp z.im), rfl⟩
  rw [range_cliffordLower] at h
  exact ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2⟩

/-- Every point of the torus has angles in the interval `[-π, π]`. -/
theorem exists_projectivePoint_eq {y : Manifold3.SphereQuotient Quaternion.signSubgroup}
    (hy : y ∈ projectiveTorus) :
    ∃ z ∈ Icc (-π) π ×ℂ Icc (-π) π, projectivePoint z = y := by
  obtain ⟨⟨x, hx1, rfl⟩, hx2⟩ := hy
  have hx2' := (Manifold3.projectiveCover_mem_image_iff
    (fun x hx => Manifold3.neg_mem_cliffordUpperTorus hx)).1 hx2
  have hx : x ∈ range (fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1) := by
    rw [range_cliffordLower]
    exact ⟨hx1, hx2'⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := hx
  refine ⟨⟨arg u, arg v⟩, ⟨⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩, (neg_pi_lt_arg _).le,
    arg_le_pi _⟩, ?_⟩
  rw [projectivePoint]
  change Manifold3.projectiveCover
    (Manifold3.cliffordLower (Circle.exp (arg v)) (Circle.exp (arg u))) = _
  rw [Circle.exp_arg, Circle.exp_arg]

/-- The lower circle is the image of the real axis of the angle plane. -/
theorem range_projectiveLower :
    range projectiveLower = range fun x : ℝ => projectivePoint x := by
  ext y
  constructor
  · rintro ⟨⟨i, u⟩, rfl⟩
    refine ⟨arg (Circle.exp (-(π / 2)) * u : Circle), ?_⟩
    change Manifold3.projectiveCover (Manifold3.cliffordLower (Circle.exp (ofReal _).im)
      (Circle.exp (ofReal _).re)) = Manifold3.projectiveCover _
    rw [ofReal_im, ofReal_re, Circle.exp_zero, Circle.exp_arg]
  · rintro ⟨x, rfl⟩
    refine ⟨(0, (Circle.exp (-(π / 2)))⁻¹ * Circle.exp x), ?_⟩
    change Manifold3.projectiveCover _ = Manifold3.projectiveCover
      (Manifold3.cliffordLower (Circle.exp (ofReal x).im) (Circle.exp (ofReal x).re))
    rw [ofReal_im, ofReal_re, Circle.exp_zero, mul_inv_cancel_left]

/-- The upper circle is the image of the imaginary axis of the angle plane. -/
theorem range_projectiveUpper :
    range projectiveUpper = range fun y : ℝ => projectivePoint (y * I) := by
  ext q
  constructor
  · rintro ⟨⟨i, u⟩, rfl⟩
    refine ⟨arg (Circle.exp (-(π / 2)) * u : Circle), ?_⟩
    change Manifold3.projectiveCover (Manifold3.cliffordLower (Circle.exp (ofReal _ * I).im)
      (Circle.exp (ofReal _ * I).re)) = Manifold3.projectiveCover _
    rw [re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, Circle.exp_zero,
      Circle.exp_arg]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨(0, (Circle.exp (-(π / 2)))⁻¹ * Circle.exp y), ?_⟩
    change Manifold3.projectiveCover _ = Manifold3.projectiveCover
      (Manifold3.cliffordLower (Circle.exp (ofReal y * I).im) (Circle.exp (ofReal y * I).re))
    rw [re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, Circle.exp_zero,
      mul_inv_cancel_left]
    rfl

/-- The lower circle in angle coordinates: the second angle is a multiple of `π`. -/
theorem projectivePoint_mem_range_lower {z : ℂ} :
    projectivePoint z ∈ range projectiveLower ↔ ∃ l : ℤ, z.im = l * π := by
  rw [range_projectiveLower]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, l, -, -, hl⟩ := projectivePoint_eq_iff.1 hx
    rw [ofReal_im] at hl
    exact ⟨-l, by push_cast; linarith⟩
  · rintro ⟨l, hl⟩
    refine ⟨z.re + (-l : ℤ) * π, projectivePoint_eq_iff.2 ⟨-l, -l, ⟨-l, rfl⟩, ?_, ?_⟩⟩
    · rw [ofReal_re]
    · rw [ofReal_im, hl]
      push_cast
      ring

/-- The upper circle in angle coordinates: the first angle is a multiple of `π`. -/
theorem projectivePoint_mem_range_upper {z : ℂ} :
    projectivePoint z ∈ range projectiveUpper ↔ ∃ k : ℤ, z.re = k * π := by
  rw [range_projectiveUpper]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, l, -, hk, -⟩ := projectivePoint_eq_iff.1 hy
    rw [re_ofReal_mul, I_re, mul_zero] at hk
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨z.im + (-k : ℤ) * π, projectivePoint_eq_iff.2 ⟨-k, -k, ⟨-k, rfl⟩, ?_, ?_⟩⟩
    · rw [re_ofReal_mul, I_re, mul_zero, hk]
      push_cast
      ring
    · rw [im_ofReal_mul, I_im, mul_one]

/-! ### The topology of the torus in angle coordinates -/

/-- The angle coordinates are an open map onto the torus. -/
theorem isOpenMap_projectivePoint :
    IsOpenMap fun z : ℂ => (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus) := by
  have hfc : Continuous fun z : ℂ =>
      (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus) :=
    continuous_projectivePoint.subtype_mk _
  have hK : IsCompact (Icc (-π) π ×ℂ Icc (-π) π) := isCompact_Icc.reProdIm isCompact_Icc
  have : CompactSpace ↥(Icc (-π) π ×ℂ Icc (-π) π) := isCompact_iff_compactSpace.1 hK
  have hq : Topology.IsQuotientMap ((fun z : ℂ =>
      (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus)) ∘
        (Subtype.val : ↥(Icc (-π) π ×ℂ Icc (-π) π) → ℂ)) :=
    (hfc.comp continuous_subtype_val).isClosedMap.isQuotientMap
      (hfc.comp continuous_subtype_val) fun y => by
        obtain ⟨z, hz, h⟩ := exists_projectivePoint_eq y.2
        exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  have hq' := Topology.IsQuotientMap.of_comp continuous_subtype_val hfc hq
  intro U hU
  rw [← hq'.isOpen_preimage]
  have h1 : (fun z : ℂ => (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus)) ⁻¹'
      ((fun z : ℂ => (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus)) '' U) =
      ⋃ (k : ℤ) (l : ℤ) (_ : Even (k + l)),
        (fun z : ℂ => (⟨z.re + k * π, z.im + l * π⟩ : ℂ)) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z', hz', h⟩
      obtain ⟨k, l, hkl, hk, hl⟩ := projectivePoint_eq_iff.1 (Subtype.ext_iff.1 h)
      refine ⟨k, l, hkl, ?_⟩
      have h2 : (⟨z.re + k * π, z.im + l * π⟩ : ℂ) = z' := Complex.ext hk.symm hl.symm
      rwa [h2]
    · rintro ⟨k, l, hkl, h⟩
      exact ⟨_, h, Subtype.ext (projectivePoint_eq_iff.2 ⟨k, l, hkl, rfl, rfl⟩)⟩
  rw [h1]
  exact isOpen_iUnion fun k => isOpen_iUnion fun l => isOpen_iUnion fun _ =>
    hU.preimage (continuous_complex_mk (continuous_re.add continuous_const)
      (continuous_im.add continuous_const))

/-- The image of an open subset of the angle plane is open in the torus: it is the trace of an
open subset of real projective three-space. -/
theorem exists_isOpen_inter_eq_projectivePoint_image {Q : Set ℂ} (hQ : IsOpen Q) :
    ∃ U : Set (Manifold3.SphereQuotient Quaternion.signSubgroup), IsOpen U ∧
      U ∩ projectiveTorus = projectivePoint '' Q := by
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 (isOpenMap_projectivePoint Q hQ)
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyT⟩
    have h2 : (⟨y, hyT⟩ : projectiveTorus) ∈ Subtype.val ⁻¹' U := hyU
    rw [hU'] at h2
    obtain ⟨z, hz, hz'⟩ := h2
    exact ⟨z, hz, congrArg Subtype.val hz'⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, projectivePoint_mem z⟩
    have h2 : (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus) ∈
        Subtype.val ⁻¹' U := by
      rw [hU']
      exact ⟨z, hz, rfl⟩
    exact h2

/-- A multiple of `π` of absolute value less than `π` vanishes. -/
theorem int_eq_zero_of_abs_lt_pi {x : ℝ} (hx : |x| < π) {k : ℤ} (h : x = k * π) : k = 0 := by
  by_contra hk
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [h, abs_mul, abs_of_pos Real.pi_pos] at hx
  nlinarith [Real.pi_pos]

/-- Angles are determined by the point within a window of width less than `π`. -/
theorem eq_of_projectivePoint_eq {z z' : ℂ} (h : projectivePoint z' = projectivePoint z)
    (h1 : |z'.re - z.re| < π) (h2 : |z'.im - z.im| < π) : z' = z := by
  obtain ⟨k, l, -, hk, hl⟩ := projectivePoint_eq_iff.1 h
  have e1 := int_eq_zero_of_abs_lt_pi h1 (k := k) (by linarith)
  have e2 := int_eq_zero_of_abs_lt_pi h2 (k := l) (by linarith)
  subst e1 e2
  exact Complex.ext (by simpa using hk) (by simpa using hl)

/-- The angle coordinates are injective on every translate of the closed unit disc. -/
theorem projectivePoint_add_injOn (z₀ : ℂ) :
    InjOn (fun z => projectivePoint (z₀ + z)) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  have hpi := Real.pi_gt_three
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  refine add_left_cancel (eq_of_projectivePoint_eq h.symm ?_ ?_).symm
  · calc |(z₀ + w).re - (z₀ + z).re| = |w.re - z.re| := by rw [add_re, add_re]; ring_nf
      _ ≤ |w.re| + |z.re| := abs_sub _ _
      _ ≤ ‖w‖ + ‖z‖ := add_le_add (abs_re_le_norm w) (abs_re_le_norm z)
      _ < π := by linarith
  · calc |(z₀ + w).im - (z₀ + z).im| = |w.im - z.im| := by rw [add_im, add_im]; ring_nf
      _ ≤ |w.im| + |z.im| := abs_sub _ _
      _ ≤ ‖w‖ + ‖z‖ := add_le_add (abs_im_le_norm w) (abs_im_le_norm z)
      _ < π := by linarith

/-- A chart of the torus onto the open unit disc, centred at the point of `z₀`: its inverse is
`z ↦ projectivePoint (z₀ + z)`. -/
theorem exists_projectiveChart (z₀ : ℂ) :
    ∃ c : OpenPartialHomeomorph projectiveTorus ℂ, c.target = Metric.ball 0 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((c.symm z : projectiveTorus) : Manifold3.SphereQuotient Quaternion.signSubgroup) =
          projectivePoint (z₀ + z) := by
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hB : Nonempty B := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  let e : B → projectiveTorus := fun z => ⟨projectivePoint (z₀ + z), projectivePoint_mem _⟩
  have he : Topology.IsOpenEmbedding e := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuous_projectivePoint.comp
        (continuous_const.add continuous_subtype_val)).subtype_mk _
    · intro z z' h
      exact Subtype.ext (projectivePoint_add_injOn z₀ (Metric.ball_subset_closedBall z.2)
        (Metric.ball_subset_closedBall z'.2) (congrArg Subtype.val h))
    · have h1 : IsOpenMap (fun z : B => z₀ + (z : ℂ)) :=
        (Homeomorph.addLeft z₀).isOpenMap.comp B.2.isOpenMap_subtype_val
      exact isOpenMap_projectivePoint.comp h1
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans (B.openPartialHomeomorphSubtypeCoe hB),
    ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  · have h1 : (B.openPartialHomeomorphSubtypeCoe hB).symm z = ⟨z, hz⟩ :=
      (B.openPartialHomeomorphSubtypeCoe hB).left_inv (x := ⟨z, hz⟩) (mem_univ _)
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, h1]
    rfl

/-! ### The two regions -/

/-- The open square of side `π` of the angle plane with the lower left corner `a`. -/
def angleSquare (a : ℝ) : Set ℂ := Ioo a (a + π) ×ℂ Ioo 0 π

/-- The square of side `π` with the lower left corner `a` is open in the angle plane. -/
theorem isOpen_angleSquare (a : ℝ) : IsOpen (angleSquare a) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- The open square of side `π` with the lower left corner `a` is convex. -/
theorem convex_angleSquare (a : ℝ) : Convex ℝ (angleSquare a) := by
  have h : angleSquare a = ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < a + π}) ∩
      ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < π}) := by
    ext z
    simp only [angleSquare, mem_reProdIm, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
  rw [h]
  exact ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt _)).inter
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt _))

/-- The open square of side `π` with the lower left corner `a` lies in the closed square with the
same corners. -/
theorem angleSquare_subset (a : ℝ) : angleSquare a ⊆ Icc a (a + π) ×ℂ Icc 0 π :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

/-- The angle coordinates are injective on every open square of side `π`. -/
theorem injOn_projectivePoint_angleSquare (a : ℝ) : InjOn projectivePoint (angleSquare a) := by
  intro z hz w hw h
  refine (eq_of_projectivePoint_eq h.symm ?_ ?_).symm
  · exact abs_lt.2 ⟨by linarith [hz.1.2, hw.1.1], by linarith [hz.1.1, hw.1.2]⟩
  · exact abs_lt.2 ⟨by linarith [hz.2.2, hw.2.1], by linarith [hz.2.1, hw.2.2]⟩

/-- A number strictly between two consecutive multiples of `π` is not a multiple of `π`. -/
theorem ne_int_mul_pi_of_lt_of_lt {x : ℝ} {m : ℤ} (h1 : m * π < x) (h2 : x < m * π + π) (l : ℤ) :
    x ≠ l * π := by
  have hpi := Real.pi_pos
  rintro rfl
  have h3 : (m : ℝ) < l := lt_of_mul_lt_mul_right h1 hpi.le
  have h4 : (l : ℝ) < m + 1 := lt_of_mul_lt_mul_right (by linarith) hpi.le
  have h5 : m < l := by exact_mod_cast h3
  have h6 : l < m + 1 := by exact_mod_cast h4
  omega

/-- A square between consecutive multiples of `π` lies off the two circles. -/
theorem projectivePoint_notMem_of_mem_angleSquare {m : ℤ} {z : ℂ}
    (hz : z ∈ angleSquare (m * π)) :
    projectivePoint z ∉ range projectiveLower ∪ range projectiveUpper := by
  rintro (h | h)
  · obtain ⟨l, hl⟩ := projectivePoint_mem_range_lower.1 h
    exact ne_int_mul_pi_of_lt_of_lt (m := 0) (by simpa using hz.2.1) (by simpa using hz.2.2) l hl
  · obtain ⟨k, hk⟩ := projectivePoint_mem_range_upper.1 h
    exact ne_int_mul_pi_of_lt_of_lt hz.1.1 hz.1.2 k hk

/-- The boundary of a square between consecutive multiples of `π` lies on the two circles. -/
theorem projectivePoint_mem_of_notMem_angleSquare {m : ℤ} {z : ℂ}
    (hz : z ∈ Icc ((m : ℝ) * π) (m * π + π) ×ℂ Icc 0 π) (hz' : z ∉ angleSquare (m * π)) :
    projectivePoint z ∈ range projectiveLower ∪ range projectiveUpper := by
  by_contra hC
  rw [mem_union, not_or, projectivePoint_mem_range_lower, projectivePoint_mem_range_upper]
    at hC
  refine hz' ⟨⟨lt_of_le_of_ne hz.1.1 fun h => hC.2 ⟨m, h.symm⟩,
    lt_of_le_of_ne hz.1.2 fun h => hC.2 ⟨m + 1, ?_⟩⟩,
    lt_of_le_of_ne hz.2.1 fun h => hC.1 ⟨0, ?_⟩, lt_of_le_of_ne hz.2.2 fun h => hC.1 ⟨1, ?_⟩⟩
  · rw [h]
    push_cast
    ring
  · rw [← h]
    simp
  · rw [h]
    simp

/-- The image of a square between consecutive multiples of `π` is a region of the diagram: a
connected component of the complement of the two circles in the torus. -/
theorem connectedComponentIn_projectivePoint_angleSquare {m : ℤ}
    {y : Manifold3.SphereQuotient Quaternion.signSubgroup}
    (hy : y ∈ projectivePoint '' angleSquare (m * π)) :
    connectedComponentIn (projectiveTorus \ (range projectiveLower ∪ range projectiveUpper)) y =
      projectivePoint '' angleSquare (m * π) := by
  obtain ⟨U, hU, hUT⟩ := exists_isOpen_inter_eq_projectivePoint_image
    (isOpen_angleSquare (m * π))
  exact connectedComponentIn_eq_image_of_isOpen continuous_projectivePoint hU hUT
    projectivePoint_mem (convex_angleSquare _).isPreconnected
    (isCompact_Icc.reProdIm isCompact_Icc) (angleSquare_subset _)
    (fun z hz => projectivePoint_notMem_of_mem_angleSquare hz)
    (fun z hz hz' => projectivePoint_mem_of_notMem_angleSquare hz hz') hy

/-- The image of a convex bounded open subset of the angle plane on which the angle coordinates
are injective is an open disc. -/
theorem nonempty_homeomorph_projectivePoint_image {Q : Set ℂ} (hQo : IsOpen Q)
    (hQc : Convex ℝ Q) (hQne : Q.Nonempty) (hQb : Bornology.IsBounded Q)
    (hinj : InjOn projectivePoint Q) :
    Nonempty (↥(projectivePoint '' Q) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hemb : Topology.IsEmbedding (fun z : ↥Q => projectivePoint (z : ℂ)) := by
    have h1 : Topology.IsOpenEmbedding (fun z : ↥Q =>
        (⟨projectivePoint z, projectivePoint_mem z⟩ : projectiveTorus)) :=
      .of_continuous_injective_isOpenMap
        ((continuous_projectivePoint.comp continuous_subtype_val).subtype_mk _)
        (fun z w h => Subtype.ext (hinj z.2 w.2 (congrArg Subtype.val h)))
        (isOpenMap_projectivePoint.comp hQo.isOpenMap_subtype_val)
    exact Topology.IsEmbedding.subtypeVal.comp h1.isEmbedding
  have hrange : range (fun z : ↥Q => projectivePoint (z : ℂ)) = projectivePoint '' Q := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hQc
    (by rwa [hQo.interior_eq]) hQb
  rw [hQo.interior_eq] at he
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image Q).trans (Homeomorph.setCongr he))⟩

/-- The image of an open square of side `π` is an open disc. -/
theorem nonempty_homeomorph_projectivePoint_angleSquare (a : ℝ) :
    Nonempty (↥(projectivePoint '' angleSquare a) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hpi := Real.pi_pos
  refine nonempty_homeomorph_projectivePoint_image (isOpen_angleSquare a) (convex_angleSquare a)
    ⟨⟨a + π / 2, π / 2⟩, ⟨by change a < a + π / 2; linarith, by change a + π / 2 < a + π; linarith⟩,
      by change 0 < π / 2; linarith, by change π / 2 < π; linarith⟩
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
    (injOn_projectivePoint_angleSquare a)

/-- The product of the sines of the two angles depends only on the point of the torus. -/
theorem sin_mul_sin_eq_of_projectivePoint_eq {z z' : ℂ}
    (h : projectivePoint z' = projectivePoint z) :
    Real.sin z'.re * Real.sin z'.im = Real.sin z.re * Real.sin z.im := by
  obtain ⟨k, l, hkl, hk, hl⟩ := projectivePoint_eq_iff.1 h
  have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ l = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    exact hkl.neg_one_zpow
  rw [hk, hl, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi]
  calc (-1 : ℝ) ^ k * Real.sin z.re * ((-1 : ℝ) ^ l * Real.sin z.im)
      = (-1 : ℝ) ^ k * (-1 : ℝ) ^ l * (Real.sin z.re * Real.sin z.im) := by ring
    _ = Real.sin z.re * Real.sin z.im := by rw [h1, one_mul]

/-- Every point of the torus has a first angle in `[0, 2π)` and a second angle in `[0, π)`. -/
theorem exists_projectivePoint_eq_mem_Ico (z : ℂ) :
    ∃ z' : ℂ, projectivePoint z' = projectivePoint z ∧ z'.re ∈ Ico 0 (2 * π) ∧
      z'.im ∈ Ico 0 π := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have h1 := toIcoMod_mem_Ico' hpi z.im
  have h2 := toIcoMod_mem_Ico' h2pi (z.re - toIcoDiv hpi 0 z.im * π)
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h1 h2
  refine ⟨⟨z.re - toIcoDiv hpi 0 z.im * π -
      toIcoDiv h2pi 0 (z.re - toIcoDiv hpi 0 z.im * π) * (2 * π),
    z.im - toIcoDiv hpi 0 z.im * π⟩, projectivePoint_eq_iff.2
      ⟨-toIcoDiv hpi 0 z.im - 2 * toIcoDiv h2pi 0 (z.re - toIcoDiv hpi 0 z.im * π),
        -toIcoDiv hpi 0 z.im,
        ⟨-toIcoDiv hpi 0 z.im - toIcoDiv h2pi 0 (z.re - toIcoDiv hpi 0 z.im * π), by ring⟩,
        ?_, ?_⟩, h2, h1⟩
  · push_cast
    ring
  · push_cast
    ring

/-- The region of the square `(0, π) × (0, π)` consists of the points where the product of the
sines of the two angles is positive. -/
theorem projectivePoint_mem_image_angleSquare_zero_iff {z : ℂ} :
    projectivePoint z ∈ projectivePoint '' angleSquare 0 ↔
      0 < Real.sin z.re * Real.sin z.im := by
  constructor
  · rintro ⟨z', ⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    rw [← sin_mul_sin_eq_of_projectivePoint_eq h]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi h3 h4)
  · intro hz
    obtain ⟨z', h, ⟨h1, h2⟩, h3, h4⟩ := exists_projectivePoint_eq_mem_Ico z
    rw [← sin_mul_sin_eq_of_projectivePoint_eq h] at hz
    have h5 : 0 ≤ Real.sin z'.im := Real.sin_nonneg_of_nonneg_of_le_pi h3 h4.le
    have h6 : 0 < Real.sin z'.im := lt_of_le_of_ne h5 fun h0 => by
      rw [← h0, mul_zero] at hz
      exact lt_irrefl _ hz
    have h7 : 0 < Real.sin z'.re := (mul_pos_iff_of_pos_right h6).1 hz
    have h8 : 0 < z'.im := lt_of_le_of_ne h3 fun h0 => by
      rw [← h0, Real.sin_zero] at h6
      exact lt_irrefl _ h6
    have h9 : 0 < z'.re := lt_of_le_of_ne h1 fun h0 => by
      rw [← h0, Real.sin_zero] at h7
      exact lt_irrefl _ h7
    have h10 : z'.re < π := by
      by_contra hge
      have h11 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := z'.re - 2 * π) (by linarith)
        (by linarith)
      rw [Real.sin_sub_two_pi] at h11
      linarith
    exact ⟨z', ⟨⟨h9, by linarith⟩, h8, h4⟩, h⟩

/-- The region of the square `(π, 2π) × (0, π)` consists of the points where the product of the
sines of the two angles is negative. -/
theorem projectivePoint_mem_image_angleSquare_pi_iff {z : ℂ} :
    projectivePoint z ∈ projectivePoint '' angleSquare π ↔
      Real.sin z.re * Real.sin z.im < 0 := by
  constructor
  · rintro ⟨z', ⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    rw [← sin_mul_sin_eq_of_projectivePoint_eq h]
    have h5 := Real.sin_neg_of_neg_of_neg_pi_lt (x := z'.re - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h5
    exact mul_neg_of_neg_of_pos h5 (Real.sin_pos_of_pos_of_lt_pi h3 h4)
  · intro hz
    obtain ⟨z', h, ⟨h1, h2⟩, h3, h4⟩ := exists_projectivePoint_eq_mem_Ico z
    rw [← sin_mul_sin_eq_of_projectivePoint_eq h] at hz
    have h5 : 0 ≤ Real.sin z'.im := Real.sin_nonneg_of_nonneg_of_le_pi h3 h4.le
    have h6 : 0 < Real.sin z'.im := lt_of_le_of_ne h5 fun h0 => by
      rw [← h0, mul_zero] at hz
      exact lt_irrefl _ hz
    have h7 : Real.sin z'.re < 0 := neg_of_mul_neg_left hz h6.le
    have h8 : 0 < z'.im := lt_of_le_of_ne h3 fun h0 => by
      rw [← h0, Real.sin_zero] at h6
      exact lt_irrefl _ h6
    have h10 : π < z'.re := by
      by_contra hge
      have h11 := Real.sin_nonneg_of_nonneg_of_le_pi h1 (not_lt.1 hge)
      linarith
    exact ⟨z', ⟨⟨h10, by linarith⟩, h8, h4⟩, h⟩

/-- Every point of the torus off the two circles lies in one of the two squares. -/
theorem projectivePoint_mem_image_angleSquare_or {z : ℂ}
    (hz : projectivePoint z ∉ range projectiveLower ∪ range projectiveUpper) :
    projectivePoint z ∈ projectivePoint '' angleSquare 0 ∨
      projectivePoint z ∈ projectivePoint '' angleSquare π := by
  rw [projectivePoint_mem_image_angleSquare_zero_iff, projectivePoint_mem_image_angleSquare_pi_iff]
  rw [mem_union, not_or, projectivePoint_mem_range_lower, projectivePoint_mem_range_upper] at hz
  have h1 : Real.sin z.re ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hz.2 ⟨n, hn.symm⟩
  have h2 : Real.sin z.im ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hz.1 ⟨n, hn.symm⟩
  rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-! ### The two crossings and their corners -/

/-- The angle coordinate of the crossing `p` of the standard diagram: `0` and `π`. -/
noncomputable def projectiveCenter (p : Fin 2) : ℂ := ((p.val * π : ℝ) : ℂ)

/-- The real part of the angle coordinate of the crossing `p` is `p` times `π`. -/
theorem projectiveCenter_re (p : Fin 2) : (projectiveCenter p).re = p.val * π := ofReal_re _

/-- The imaginary part of the angle coordinate of a crossing is zero. -/
theorem projectiveCenter_im (p : Fin 2) : (projectiveCenter p).im = 0 := ofReal_im _

/-- Near a crossing the lower circle is the real axis of the angle plane. -/
theorem projectivePoint_center_add_mem_range_lower (p : Fin 2) {z : ℂ} (hz : |z.im| < π) :
    projectivePoint (projectiveCenter p + z) ∈ range projectiveLower ↔ z.im = 0 := by
  rw [projectivePoint_mem_range_lower, add_im, projectiveCenter_im, zero_add]
  constructor
  · rintro ⟨l, hl⟩
    rw [hl, int_eq_zero_of_abs_lt_pi hz hl]
    simp
  · intro h
    exact ⟨0, by simp [h]⟩

/-- Near a crossing the upper circle is the imaginary axis of the angle plane. -/
theorem projectivePoint_center_add_mem_range_upper (p : Fin 2) {z : ℂ} (hz : |z.re| < π) :
    projectivePoint (projectiveCenter p + z) ∈ range projectiveUpper ↔ z.re = 0 := by
  rw [projectivePoint_mem_range_upper, add_re, projectiveCenter_re]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := int_eq_zero_of_abs_lt_pi hz (k := k - p.val) (by push_cast; linarith)
    have h2 : (k : ℝ) = p.val := by exact_mod_cast sub_eq_zero.1 h1
    rw [h2] at hk
    linarith
  · intro h
    exact ⟨p.val, by rw [h]; push_cast; ring⟩

/-- The two crossings are different points of the torus. -/
theorem injective_projectivePoint_projectiveCenter :
    Function.Injective fun p : Fin 2 => projectivePoint (projectiveCenter p) := by
  intro p q h
  obtain ⟨k, l, ⟨r, hr⟩, hk, hl⟩ := projectivePoint_eq_iff.1 h
  rw [projectiveCenter_re, projectiveCenter_re] at hk
  rw [projectiveCenter_im, projectiveCenter_im, zero_add] at hl
  have hpi := Real.pi_pos
  have h1 : (l : ℝ) = 0 := by
    rcases mul_eq_zero.1 hl.symm with h | h
    · exact h
    · exact absurd h hpi.ne'
  have h2 : ((p.val : ℤ) : ℝ) = ((q.val + k : ℤ) : ℝ) := by
    push_cast
    have h3 : (p.val : ℝ) * π = (q.val + k) * π := by linarith
    exact mul_right_cancel₀ hpi.ne' h3
  have h3 : l = 0 := by exact_mod_cast h1
  have h4 : (p.val : ℤ) = q.val + k := by exact_mod_cast h2
  have h5 := p.2
  have h6 := q.2
  exact Fin.ext (by omega)

/-- The points common to the two circles are the two crossings. -/
theorem mem_range_projectiveCenter_iff (y : Manifold3.SphereQuotient Quaternion.signSubgroup) :
    y ∈ range (fun p : Fin 2 => projectivePoint (projectiveCenter p)) ↔
      y ∈ range projectiveLower ∧ y ∈ range projectiveUpper := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨projectivePoint_mem_range_lower.2 ⟨0, by rw [projectiveCenter_im]; simp⟩,
      projectivePoint_mem_range_upper.2 ⟨p.val, by rw [projectiveCenter_re]; simp⟩⟩
  · rintro ⟨h1, h2⟩
    rw [range_projectiveLower] at h1
    obtain ⟨x, rfl⟩ := h1
    obtain ⟨k, hk⟩ := projectivePoint_mem_range_upper.1 h2
    rw [ofReal_re] at hk
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine ⟨0, projectivePoint_eq_iff.2 ⟨-2 * m, 0, ⟨-m, by ring⟩, ?_, ?_⟩⟩
      · rw [projectiveCenter_re, ofReal_re, hk, Fin.val_zero]
        push_cast
        ring
      · rw [projectiveCenter_im, ofReal_im]
        simp
    · refine ⟨1, projectivePoint_eq_iff.2 ⟨-2 * m, 0, ⟨-m, by ring⟩, ?_, ?_⟩⟩
      · rw [projectiveCenter_re, ofReal_re, hk, Fin.val_one]
        push_cast
        ring
      · rw [projectiveCenter_im, ofReal_im]
        simp

/-- The quarters of the unit disc around the two crossings lie in the two regions: the quarter
`j` at the crossing `p` in the region of the square `(0, π) × (0, π)` when `p + j` is even, and
in the region of the square `(π, 2π) × (0, π)` when `p + j` is odd. -/
theorem projectivePoint_center_add_mem_of_quarter {d : Fin 2 × ZMod 4} {z : ℂ} (hz : ‖z‖ < 1)
    (hre : 0 < (z * (-I) ^ d.2.val).re) (him : 0 < (z * (-I) ^ d.2.val).im) :
    (d ∈ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset (Fin 2 × ZMod 4)) →
        projectivePoint (projectiveCenter d.1 + z) ∈ projectivePoint '' angleSquare 0) ∧
      (d ∉ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset (Fin 2 × ZMod 4)) →
        projectivePoint (projectiveCenter d.1 + z) ∈ projectivePoint '' angleSquare π) := by
  have hpi := Real.pi_gt_three
  obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  have hxp : 0 < z.re → 0 < Real.sin z.re := fun h =>
    Real.sin_pos_of_pos_of_lt_pi h (by linarith)
  have hxn : z.re < 0 → Real.sin z.re < 0 := fun h =>
    Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
  have hyp : 0 < z.im → 0 < Real.sin z.im := fun h =>
    Real.sin_pos_of_pos_of_lt_pi h (by linarith)
  have hyn : z.im < 0 → Real.sin z.im < 0 := fun h =>
    Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
  have h0 : ((0 : Fin 2).val : ℝ) * π + z.re = z.re := by simp
  have h1 : Real.sin (((1 : Fin 2).val : ℝ) * π + z.re) = -Real.sin z.re := by
    rw [Fin.val_one, Nat.cast_one, one_mul, add_comm, Real.sin_add_pi]
  have key : ∀ d : Fin 2 × ZMod 4, d ∉ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset _) →
      d = (0, 1) ∨ d = (0, 3) ∨ d = (1, 0) ∨ d = (1, 2) := by decide
  rw [projectivePoint_mem_image_angleSquare_zero_iff, projectivePoint_mem_image_angleSquare_pi_iff,
    add_re, add_im, projectiveCenter_re, projectiveCenter_im, zero_add]
  constructor
  · intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · obtain ⟨h2, h3⟩ := (quarter_zero_iff z).1 ⟨hre, him⟩
      rw [h0]
      exact mul_pos (hxp h2) (hyp h3)
    · obtain ⟨h2, h3⟩ := (quarter_one_iff z).1 ⟨hre, him⟩
      rw [h1]
      exact mul_pos (neg_pos.2 (hxn h2)) (hyp h3)
    · obtain ⟨h2, h3⟩ := (quarter_two_iff z).1 ⟨hre, him⟩
      rw [h0]
      exact mul_pos_of_neg_of_neg (hxn h2) (hyn h3)
    · obtain ⟨h2, h3⟩ := (quarter_three_iff z).1 ⟨hre, him⟩
      rw [h1]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hxp h2)) (hyn h3)
  · intro hd
    rcases key d hd with rfl | rfl | rfl | rfl
    · obtain ⟨h2, h3⟩ := (quarter_one_iff z).1 ⟨hre, him⟩
      rw [h0]
      exact mul_neg_of_neg_of_pos (hxn h2) (hyp h3)
    · obtain ⟨h2, h3⟩ := (quarter_three_iff z).1 ⟨hre, him⟩
      rw [h0]
      exact mul_neg_of_pos_of_neg (hxp h2) (hyn h3)
    · obtain ⟨h2, h3⟩ := (quarter_zero_iff z).1 ⟨hre, him⟩
      rw [h1]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hxp h2)) (hyp h3)
    · obtain ⟨h2, h3⟩ := (quarter_two_iff z).1 ⟨hre, him⟩
      rw [h1]
      exact mul_neg_of_pos_of_neg (neg_pos.2 (hxn h2)) (hyn h3)

/-! ### The arcs between the crossings -/

/-- A power of `i` is a Gaussian integer whose two coordinates have an odd sum. -/
theorem exists_int_I_pow_odd (n : ℕ) :
    ∃ k l : ℤ, Odd (k + l) ∧ (I ^ n).re = k ∧ (I ^ n).im = l := by
  induction n with
  | zero => exact ⟨1, 0, by decide, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, l, ⟨r, hr⟩, hk, hl⟩ := ih
    exact ⟨-l, k, ⟨r - l, by omega⟩, by simp [pow_succ, hl], by simp [pow_succ, hk]⟩

/-- Adding one in `Fin 2` exchanges the values `0` and `1`. -/
theorem fin_two_val_add_one : ∀ p : Fin 2, ((p + 1 : Fin 2).val : ℤ) = 1 - (p.val : ℤ) := by
  decide

/-- A step of length `π` in one of the four directions `1`, `i`, `-1`, `-i` leads from a
crossing to the other one. -/
theorem projectivePoint_center_add_pi_mul_I_pow (p : Fin 2) (n : ℕ) (z : ℂ) :
    projectivePoint (projectiveCenter p + (π : ℝ) * I ^ n + z) =
      projectivePoint (projectiveCenter (p + 1) + z) := by
  obtain ⟨k, l, ⟨r, hr⟩, hk, hl⟩ := exists_int_I_pow_odd n
  have hp := fin_two_val_add_one p
  have hp' : (((p + 1 : Fin 2).val : ℕ) : ℝ) = 1 - (p.val : ℝ) := by exact_mod_cast hp
  refine projectivePoint_eq_iff.2 ⟨(p.val : ℤ) - (p + 1 : Fin 2).val + k, l,
    ⟨p.val + r, by omega⟩, ?_, ?_⟩
  · rw [add_re, add_re, add_re, projectiveCenter_re, projectiveCenter_re, re_ofReal_mul, hk]
    push_cast
    ring
  · rw [add_im, add_im, add_im, projectiveCenter_im, projectiveCenter_im, im_ofReal_mul, hl]
    ring

/-- The arc that leaves the crossing `p` in the direction `i ^ j` and arrives at the other
crossing (`s = 0`), and its push-off curves to the left (`0 < s`), in angle coordinates. -/
noncomputable def projectiveArc (p : Fin 2) (j : ZMod 4) (t s : ℝ) : ℂ :=
  projectiveCenter p +
    (((π * t + s / 3 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val

/-- The arc that leaves a crossing and its push-off curves depend continuously on the two
parameters. -/
theorem continuous_projectiveArc (p : Fin 2) (j : ZMod 4) :
    Continuous (Function.uncurry (projectiveArc p j)) := by
  change Continuous fun q : ℝ × ℝ => projectiveCenter p +
    (((π * q.1 + q.2 / 3 * (1 - 2 * q.1) : ℝ) : ℂ) + ((q.2 / 3 : ℝ) : ℂ) * I) * I ^ j.val
  fun_prop

/-- The arc that leaves the crossing `p` starts at the crossing `p`. -/
theorem projectiveArc_zero_zero (p : Fin 2) (j : ZMod 4) :
    projectiveArc p j 0 0 = projectiveCenter p := by
  simp [projectiveArc]

/-- The arc that leaves the crossing `p` ends at the other crossing. -/
theorem projectivePoint_projectiveArc_one_zero (p : Fin 2) (j : ZMod 4) :
    projectivePoint (projectiveArc p j 1 0) = projectivePoint (projectiveCenter (p + 1)) := by
  have h := projectivePoint_center_add_pi_mul_I_pow p j.val 0
  rw [add_zero, add_zero] at h
  rw [← h, projectiveArc]
  congr 1
  push_cast
  ring

/-- Near its start the arc is the radius of direction `i ^ j` of the chart at its crossing. -/
theorem projectiveArc_eq_of_lt (p : Fin 2) (j : ZMod 4) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 8)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, projectiveArc p j t 0 = projectiveCenter p + r * I ^ j.val := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine ⟨π * t, ⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩, ?_⟩
  rw [projectiveArc]
  push_cast
  ring

/-- Near its end the arc is the radius of direction `i ^ (j + 2)` of the chart at the other
crossing. -/
theorem projectivePoint_projectiveArc_eq_of_gt (p : Fin 2) (j : ZMod 4) {t : ℝ}
    (ht : t ∈ Ioo (1 - 1 / 8 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, projectivePoint (projectiveArc p j t 0) =
      projectivePoint (projectiveCenter (p + 1) + r * I ^ (j + 2).val) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine ⟨π * (1 - t), ⟨mul_pos hpi (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩, ?_⟩
  have h2 : I ^ (j + 2).val = -I ^ j.val := by
    rw [pow_val_add_of_pow_four I_pow_four, show (2 : ZMod 4).val = 2 from rfl, I_sq]
    ring
  rw [h2, ← projectivePoint_center_add_pi_mul_I_pow p j.val, projectiveArc]
  congr 1
  push_cast
  ring

/-- A push-off curve starts in the quarter `j` of the chart at the crossing of the arc. -/
theorem projectiveArc_zero (p : Fin 2) (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ j.val).re ∧ 0 < (z * (-I) ^ j.val).im) ∧
      projectiveCenter p + z = projectiveArc p j 0 s := by
  have h1 : (((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val * (-I) ^ j.val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [mul_assoc, ← mul_pow]
    simp
  refine ⟨(((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [projectiveArc]
    push_cast
    ring

/-- A push-off curve ends in the quarter `j + 1` of the chart at the other crossing. -/
theorem projectiveArc_one (p : Fin 2) (j : ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z : ℂ, (‖z‖ < 1 ∧ 0 < (z * (-I) ^ (j + 1).val).re ∧ 0 < (z * (-I) ^ (j + 1).val).im) ∧
      projectivePoint (projectiveCenter (p + 1) + z) =
        projectivePoint (projectiveArc p j 1 s) := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have h1 : ((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val * (-I) ^ (j + 1).val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [pow_val_add_of_pow_four h4, show (1 : ZMod 4).val = 1 from rfl, pow_one,
      mul_assoc, ← mul_assoc (I ^ j.val), ← mul_pow]
    simp only [mul_neg, I_mul_I, neg_neg, one_pow, one_mul]
    ring_nf
    rw [I_sq]
    ring
  refine ⟨((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ j.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [← projectivePoint_center_add_pi_mul_I_pow p j.val, projectiveArc]
    congr 1
    push_cast
    ring

/-- Between its ends the arc runs on exactly one of the two circles. -/
theorem projectiveArc_mem_range (p : Fin 2) (j : ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (projectivePoint (projectiveArc p j t 0) ∈ range projectiveLower ∪ range projectiveUpper) ∧
      ¬ (projectivePoint (projectiveArc p j t 0) ∈ range projectiveLower ∧
        projectivePoint (projectiveArc p j t 0) ∈ range projectiveUpper) := by
  have hpi := Real.pi_pos
  have h0 : 0 < π * t := mul_pos hpi ht.1
  have h1 : π * t < π := by nlinarith [ht.2]
  have he : projectiveArc p j t 0 = projectiveCenter p + ((π * t : ℝ) : ℂ) * I ^ j.val := by
    rw [projectiveArc]
    push_cast
    ring
  rw [he]
  have h2 := abs_re_im_mul_I_pow ((π * t : ℝ) : ℂ) j.val
  rw [ofReal_re, ofReal_im, abs_zero, abs_of_pos h0] at h2
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 := projectivePoint_center_add_mem_range_lower p
      (z := ((π * t : ℝ) : ℂ) * I ^ j.val) (by rw [h4]; exact hpi)
    have h6 := projectivePoint_center_add_mem_range_upper p
      (z := ((π * t : ℝ) : ℂ) * I ^ j.val) (by rw [h3]; exact h1)
    refine ⟨Or.inl (h5.2 (abs_eq_zero.1 h4)), fun h => ?_⟩
    rw [h6.1 h.2, abs_zero] at h3
    linarith
  · have h5 := projectivePoint_center_add_mem_range_lower p
      (z := ((π * t : ℝ) : ℂ) * I ^ j.val) (by rw [h4]; exact h1)
    have h6 := projectivePoint_center_add_mem_range_upper p
      (z := ((π * t : ℝ) : ℂ) * I ^ j.val) (by rw [h3]; exact hpi)
    refine ⟨Or.inr (h6.2 (abs_eq_zero.1 h3)), fun h => ?_⟩
    rw [h5.1 h.1, abs_zero] at h4
    linarith

/-- The push-off curves run off the two circles. -/
theorem projectiveArc_notMem_range (p : Fin 2) (j : ZMod 4) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    projectivePoint (projectiveArc p j t s) ∉ range projectiveLower ∪ range projectiveUpper := by
  have hpi := Real.pi_gt_three
  have hA0 : 0 < π * t + s / 3 * (1 - 2 * t) := by
    nlinarith [ht.1, ht.2, hs.1, hs.2, mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ π - 1)]
  have hA1 : π * t + s / 3 * (1 - 2 * t) < π := by
    nlinarith [ht.1, ht.2, hs.1, hs.2,
      mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) (by linarith : (0 : ℝ) ≤ π - 1)]
  have hB0 : 0 < s / 3 := by linarith [hs.1]
  have hB1 : s / 3 < π := by linarith [hs.2]
  have h2 := abs_re_im_mul_I_pow
    (((π * t + s / 3 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) j.val
  rw [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
    mul_one, add_zero, zero_add, abs_of_pos hA0, abs_of_pos hB0] at h2
  rw [projectiveArc]
  rintro (h | h)
  · rcases h2 with ⟨-, h4⟩ | ⟨-, h4⟩
    · have h5 := (projectivePoint_center_add_mem_range_lower p (by rw [h4]; exact hB1)).1 h
      rw [h5, abs_zero] at h4
      linarith
    · have h5 := (projectivePoint_center_add_mem_range_lower p (by rw [h4]; exact hA1)).1 h
      rw [h5, abs_zero] at h4
      linarith
  · rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    · have h5 := (projectivePoint_center_add_mem_range_upper p (by rw [h3]; exact hA1)).1 h
      rw [h5, abs_zero] at h3
      linarith
    · have h5 := (projectivePoint_center_add_mem_range_upper p (by rw [h3]; exact hB1)).1 h
      rw [h5, abs_zero] at h3
      linarith

end HeegaardFloer
