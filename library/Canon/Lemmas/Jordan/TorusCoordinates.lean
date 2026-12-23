/-
Simple closed curves on the torus: an essential curve that misses a meridian is ambient isotopic
to it, a null-homotopic curve bounds a disc, and an essential curve is a standard circle after a
change of coordinates.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Topology.TorusUntwist
import Mathlib.Topology.Homotopy.Contractible
import Canon.Lemmas.Jordan.TorusCoordinates.Basic

/-!
# Simple closed curves on the torus

## Essential curves disjoint from a meridian

The torus `Circle × Circle` minus the meridian `{x | x.2 = b₀}` is an open annulus, and
`Jordan.torusChart b₀` identifies the punctured plane with it: circles about the origin go to
the meridians `{x | x.2 = b}`, `b ≠ b₀`.  A simple closed curve on the torus that misses the
meridian `b₀` is read in this chart as a Jordan curve in the punctured plane.  If the curve is
not null-homotopic, the origin lies inside that Jordan curve, so the curve is ambient isotopic
to a round circle by an isotopy supported in a compact annulus; transported back to the torus and
followed by a rotation, this isotopy carries the curve onto the meridian `b₀`.

### Main definitions and statements

* `Jordan.conjugate`, `Jordan.exists_isotopy_conjugate`: transport of a compactly supported
  isotopy of the plane through a chart.
* `Jordan.torusChart`, `Jordan.torusChartInv`: the chart of the torus minus a meridian.
* `Jordan.hasLogOn_id_of_zero_mem_outside`: the identity has a continuous logarithm on a compact
  set whose outside contains the origin.
* `Jordan.exists_isotopy_of_disjoint_meridian`: a simple closed curve on the torus that is not
  null-homotopic and misses the meridian `{x | x.2 = b₀}` is ambient isotopic to it.
* `Jordan.IsJordanCurve.disjoint_cell_translate`: if a Jordan curve in the plane does not meet
  its translate by a non-zero vector, neither does its cell.
* `Jordan.exists_lift_injOn_cell_torus`: a null-homotopic simple closed curve on the torus lifts
  to a Jordan curve of the plane, and the covering map is injective on the cell of the lift.
* `Jordan.exists_isEmbedding_closedBall_torus`: a null-homotopic simple closed curve on the torus
  bounds an embedded closed disc (the image of the Schoenflies disc of the lifted curve).

## Essential simple closed curves on the torus are standard circles

The torus is `Circle × Circle`.  The main result of this part is
`Jordan.exists_homeomorph_torus_meridian`: for every injective continuous map
`γ : Circle → Circle × Circle` that is not null-homotopic there is a homeomorphism `h` of the torus
with `h (ζ, 1) = γ ζ` for all `ζ`.  In words: every essential simple closed curve on the torus is
the image of the circle `Circle × {1}` under a homeomorphism of the torus.

### Steps of the proof

* `Circle.exists_homeomorph_torus_snd_eq_exp` gives an automorphism of the torus after which the
  second coordinate of the curve lifts to the real line, so that the curve lifts to a Jordan
  curve `c` in the punctured plane along the covering `Jordan.torusCover`, whose deck
  transformations are the dilations `Jordan.dilate n` of ratio `e ^ (2 π n)`.
* As the curve is essential, the origin lies inside `c`
  (`Jordan.nullhomotopic_of_zero_mem_outside`), and `c` is disjoint from its first dilate, so that
  the two curves are nested (`Jordan.subset_inside_dilation`).
* The closed region between `c` and its first dilate is a fundamental domain
  (`Jordan.exists_dilate_mem_annulus`, `Jordan.eq_one_of_dilate_mem_annulus`), and it is a closed
  annulus with prescribed parametrisation of the inner curve (`Jordan.exists_annulus_map_nested`,
  which rests on the Schoenflies theorem).
* The two boundary parametrisations differ by a homeomorphism of the circle of degree `1`, which
  `Circle.exists_untwist` removes; the resulting map of the fundamental annulus onto
  `Circle × [0, 1]` descends to the homeomorphism of the torus
  (`Jordan.exists_homeomorph_of_fibers`).
-/

open Set Metric

namespace Jordan

section Conjugate

variable {M : Type*}

open Classical in
/-- The self-map of `M` that is `K` read through the chart `k` with inverse `j` on the set `U`,
and the identity outside `U`. -/
noncomputable def conjugate (j : ℂ → M) (k : M → ℂ) (U : Set M) (K : ℂ → ℂ) (x : M) : M :=
  if x ∈ U then j (K (k x)) else x

variable {j : ℂ → M} {k : M → ℂ} {U : Set M} {E : Set ℂ}

/-- On the set `U` the conjugate of `K` is `K` read through the chart. -/
theorem conjugate_of_mem {K : ℂ → ℂ} {x : M} (hx : x ∈ U) :
    conjugate j k U K x = j (K (k x)) := if_pos hx

/-- Outside the set `U` the conjugate of `K` is the identity. -/
theorem conjugate_of_notMem {K : ℂ → ℂ} {x : M} (hx : x ∉ U) : conjugate j k U K x = x :=
  if_neg hx

/-- Conjugating two mutually inverse maps that preserve the domain of the chart gives mutually
inverse maps. -/
theorem conjugate_conjugate (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hkj : ∀ z ∈ E, k (j z) = z) (hjk : ∀ x ∈ U, j (k x) = x) {K K' : ℂ → ℂ}
    (hKE : MapsTo K E E) (hK : ∀ z, K' (K z) = z) (x : M) :
    conjugate j k U K' (conjugate j k U K x) = x := by
  by_cases hx : x ∈ U
  · have h1 : K (k x) ∈ E := hKE (hkU hx)
    rw [conjugate_of_mem hx, conjugate_of_mem (hjE h1), hkj _ h1, hK, hjk x hx]
  · rw [conjugate_of_notMem hx, conjugate_of_notMem hx]

variable [TopologicalSpace M]

/-- A continuous family of self-maps of the plane that fix every point outside a compact subset
of the domain `E` of a chart is continuous when read through the chart and extended by the
identity. -/
theorem continuous_conjugate [T2Space M] {P : Type*} [TopologicalSpace P] {K : P → ℂ → ℂ}
    (hK : Continuous fun q : P × ℂ => K q.1 q.2) (hU : IsOpen U) (hj : ContinuousOn j E)
    (hk : ContinuousOn k U) (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hjk : ∀ x ∈ U, j (k x) = x) {A : Set ℂ} (hA : IsCompact A) (hAE : A ⊆ E)
    (hKE : ∀ p, MapsTo (K p) E E) (hsupp : ∀ p z, z ∉ A → K p z = z) :
    Continuous fun q : P × M => conjugate j k U (K q.1) q.2 := by
  have hjA : IsClosed (j '' A) := (hA.image_of_continuousOn (hj.mono hAE)).isClosed
  rw [continuous_iff_continuousAt]
  rintro ⟨p, x⟩
  by_cases hx : x ∈ U
  · -- near a point of the chart domain
    have hopen : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod hU
    have hon : ContinuousOn (fun q : P × M => conjugate j k U (K q.1) q.2) (univ ×ˢ U) := by
      have h1 : ContinuousOn (fun q : P × M => K q.1 (k q.2)) (univ ×ˢ U) :=
        hK.comp_continuousOn (continuous_fst.continuousOn.prodMk
          (hk.comp continuous_snd.continuousOn fun q hq => hq.2))
      exact (hj.comp h1 fun q hq => hKE q.1 (hkU hq.2)).congr fun q hq => conjugate_of_mem hq.2
    exact hon.continuousAt (hopen.mem_nhds ⟨mem_univ _, hx⟩)
  · -- near a point outside the chart domain the maps are the identity
    have hopen : IsOpen ((univ : Set P) ×ˢ (j '' A)ᶜ) := isOpen_univ.prod hjA.isOpen_compl
    have hxA : x ∉ j '' A := fun ⟨z, hz, hzx⟩ => hx (hzx ▸ hjE (hAE hz))
    have hon : ContinuousOn (fun q : P × M => conjugate j k U (K q.1) q.2)
        (univ ×ˢ (j '' A)ᶜ) := by
      refine continuous_snd.continuousOn.congr fun q hq => ?_
      by_cases hq2 : q.2 ∈ U
      · have hkA : k q.2 ∉ A := fun h => hq.2 ⟨k q.2, h, hjk _ hq2⟩
        show conjugate j k U (K q.1) q.2 = q.2
        rw [conjugate_of_mem hq2, hsupp _ _ hkA, hjk _ hq2]
      · exact conjugate_of_notMem hq2
    exact hon.continuousAt (hopen.mem_nhds ⟨mem_univ _, hxA⟩)

/-- **Transport of an isotopy through a chart.** Let `j` and `k` be mutually inverse
homeomorphisms between a subset `E` of the plane and an open subset `U` of a Hausdorff space
`M`.  An isotopy of the plane that fixes every point outside a compact subset of `E` gives an
isotopy of `M`: its maps read through the chart on `U`, and the identity outside `U`. -/
theorem exists_isotopy_conjugate [T2Space M] (hU : IsOpen U) (hj : ContinuousOn j E)
    (hk : ContinuousOn k U) (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hkj : ∀ z ∈ E, k (j z) = z) (hjk : ∀ x ∈ U, j (k x) = x) {K : unitInterval → ℂ ≃ₜ ℂ}
    (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2) (h0 : K 0 = Homeomorph.refl ℂ)
    {A : Set ℂ} (hA : IsCompact A) (hAE : A ⊆ E) (hsupp : ∀ t z, z ∉ A → K t z = z) :
    ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
      h 0 = Homeomorph.refl M ∧ ∀ t, ∀ S ⊆ E, h t '' (j '' S) = j '' (K t '' S) := by
  -- the maps of the isotopy and their inverses preserve `E`
  have hsupp' : ∀ t z, z ∉ A → (K t).symm z = z := fun t z hz => by
    rw [Homeomorph.symm_apply_eq, hsupp t z hz]
  have hKA : ∀ t z, z ∈ A → K t z ∈ A := by
    intro t z hz
    by_contra hcon
    have h1 : K t (K t z) = K t z := hsupp t _ hcon
    have e : K t z = z := (K t).injective h1
    rw [e] at hcon
    exact hcon hz
  have hKA' : ∀ t z, z ∈ A → (K t).symm z ∈ A := by
    intro t z hz
    by_contra hcon
    have h1 : K t ((K t).symm z) = (K t).symm z := hsupp t _ hcon
    rw [Homeomorph.apply_symm_apply] at h1
    exact hcon (h1 ▸ hz)
  have hKE : ∀ t, MapsTo (K t) E E := fun t z hz => by
    by_cases hzA : z ∈ A
    · exact hAE (hKA t z hzA)
    · rwa [hsupp t z hzA]
  have hKE' : ∀ t, MapsTo (K t).symm E E := fun t z hz => by
    by_cases hzA : z ∈ A
    · exact hAE (hKA' t z hzA)
    · rwa [hsupp' t z hzA]
  have hcont : Continuous fun q : unitInterval × M => conjugate j k U (K q.1) q.2 :=
    continuous_conjugate hK hU hj hk hjE hkU hjk hA hAE hKE hsupp
  have hcont' : ∀ t : unitInterval, Continuous (conjugate j k U (K t).symm) := fun t =>
    (continuous_conjugate (P := Unit) (K := fun _ => (K t).symm)
      ((K t).symm.continuous.comp continuous_snd) hU hj hk hjE hkU hjk hA hAE
      (fun _ => hKE' t) fun _ => hsupp' t).comp (Continuous.prodMk_right ())
  refine ⟨fun t =>
    { toFun := conjugate j k U (K t)
      invFun := conjugate j k U (K t).symm
      left_inv := conjugate_conjugate hjE hkU hkj hjk (hKE t) (K t).symm_apply_apply
      right_inv := conjugate_conjugate hjE hkU hkj hjk (hKE' t) (K t).apply_symm_apply
      continuous_toFun := hcont.comp (Continuous.prodMk_right t)
      continuous_invFun := hcont' t }, hcont, ?_, ?_⟩
  · ext x
    show conjugate j k U (K 0) x = x
    by_cases hx : x ∈ U
    · rw [conjugate_of_mem hx, h0]
      exact hjk x hx
    · exact conjugate_of_notMem hx
  · intro t S hS
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨K t z, mem_image_of_mem _ hz, ?_⟩
      show j (K t z) = conjugate j k U (K t) (j z)
      rw [conjugate_of_mem (hjE (hS hz)), hkj z (hS hz)]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨j z, mem_image_of_mem _ hz, ?_⟩
      show conjugate j k U (K t) (j z) = j (K t z)
      rw [conjugate_of_mem (hjE (hS hz)), hkj z (hS hz)]

end Conjugate

section TorusChart

/-- The angle `arg (-e ^ (i θ))` is `θ - π` for `0 < θ < 2 π`. -/
theorem arg_neg_exp {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    Complex.arg (-(Circle.exp θ : ℂ)) = θ - Real.pi := by
  have h : -(Circle.exp θ : ℂ) = (Circle.exp (θ - Real.pi) : ℂ) := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]
  rw [h]
  exact Circle.arg_exp (by linarith) (by linarith)

/-- A point `w` of the circle is `e ^ (i (arg (-w) + π))`. -/
theorem exp_arg_neg_add_pi (w : Circle) :
    Circle.exp (Complex.arg (-(w : ℂ)) + Real.pi) = w := by
  apply Circle.ext
  have h := Complex.norm_mul_exp_arg_mul_I (-(w : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h]
  ring

/-- The angle `arg (-w)` of a point `w ≠ 1` of the circle is less than `π`. -/
theorem arg_neg_lt_pi {w : Circle} (hw : w ≠ 1) : Complex.arg (-(w : ℂ)) < Real.pi := by
  refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hw ?_
  have h1 := exp_arg_neg_add_pi w
  rw [h, ← two_mul, Circle.exp_two_pi] at h1
  exact h1.symm

/-- The chart of the torus minus the meridian `{x | x.2 = b₀}`: the point `z ≠ 0` of the plane
goes to the point with first coordinate the direction of `z` and second coordinate
`b₀ e ^ (4 i arctan ‖z‖)`. -/
noncomputable def torusChart (b₀ : Circle) (z : ℂ) : Circle × Circle :=
  (dir z, b₀ * Circle.exp (4 * Real.arctan ‖z‖))

/-- The inverse of `torusChart b₀`, on the torus minus the meridian `{x | x.2 = b₀}`. -/
noncomputable def torusChartInv (b₀ : Circle) (x : Circle × Circle) : ℂ :=
  (Real.tan ((Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4) : ℂ) * (x.1 : ℂ)

variable (b₀ : Circle)

/-- For `z ≠ 0` the angle `4 arctan ‖z‖` lies strictly between `0` and `2 π`. -/
theorem four_mul_arctan_norm_mem {z : ℂ} (hz : z ≠ 0) :
    0 < 4 * Real.arctan ‖z‖ ∧ 4 * Real.arctan ‖z‖ < 2 * Real.pi := by
  have h1 : 0 < Real.arctan ‖z‖ := Real.arctan_pos.2 (norm_pos_iff.2 hz)
  have h2 := Real.arctan_lt_pi_div_two ‖z‖
  constructor <;> linarith

/-- The angle used by the inverse chart lies strictly between `0` and `π / 2`. -/
theorem torusChartInv_angle_mem {x : Circle × Circle} (hx : x.2 ≠ b₀) :
    0 < (Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4 ∧
      (Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4 < Real.pi / 2 := by
  have h1 := Complex.neg_pi_lt_arg (-((x.2 / b₀ : Circle) : ℂ))
  have h2 : Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) < Real.pi :=
    arg_neg_lt_pi fun h => hx (div_eq_one.1 h)
  constructor <;> linarith

/-- The chart of the torus minus a meridian is continuous on the plane minus the origin. -/
theorem continuousOn_torusChart : ContinuousOn (torusChart b₀) {0}ᶜ :=
  continuousOn_dir.prodMk (continuous_const.mul (Circle.exp.continuous.comp
    (continuous_const.mul (Real.continuous_arctan.comp continuous_norm)))).continuousOn

/-- The inverse chart is continuous on the torus minus the meridian. -/
theorem continuousOn_torusChartInv : ContinuousOn (torusChartInv b₀) {x | x.2 ≠ b₀} := by
  intro x hx
  have hx' : x.2 ≠ b₀ := hx
  obtain ⟨h1, h2⟩ := torusChartInv_angle_mem b₀ hx'
  have hslit : -((x.2 / b₀ : Circle) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨(arg_neg_lt_pi fun h => hx' (div_eq_one.1 h)).ne,
      neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
  have hemb : Topology.IsEmbedding (fun ζ : Circle => (ζ : ℂ)) := Topology.IsEmbedding.subtypeVal
  have hc1 : ContinuousAt (fun y : Circle × Circle => -((y.2 / b₀ : Circle) : ℂ)) x :=
    (hemb.continuous.comp (continuous_snd.div_const b₀)).neg.continuousAt
  have hc2 : ContinuousAt (fun y : Circle × Circle =>
      (Complex.arg (-((y.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4) x :=
    (ContinuousAt.comp (f := fun y : Circle × Circle => -((y.2 / b₀ : Circle) : ℂ))
      (Complex.continuousAt_arg hslit) hc1).add continuousAt_const |>.div_const 4
  have hcos : Real.cos ((Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'
  have hc3 : ContinuousAt (fun y : Circle × Circle =>
      Real.tan ((Complex.arg (-((y.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4)) x :=
    ContinuousAt.comp (f := fun y : Circle × Circle =>
      (Complex.arg (-((y.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4) (Real.continuousAt_tan.2 hcos) hc2
  exact ((Complex.continuous_ofReal.continuousAt.comp hc3).mul
    (hemb.continuous.comp continuous_fst).continuousAt).continuousWithinAt

/-- The chart maps the plane minus the origin into the torus minus the meridian. -/
theorem mapsTo_torusChart : MapsTo (torusChart b₀) {0}ᶜ {x | x.2 ≠ b₀} := by
  intro z hz h
  obtain ⟨h0, h2⟩ := four_mul_arctan_norm_mem hz
  have h1 : Circle.exp (4 * Real.arctan ‖z‖) = 1 := by
    have h' : b₀ * Circle.exp (4 * Real.arctan ‖z‖) = b₀ := h
    exact mul_eq_left.1 h'
  have h3 := arg_neg_exp h0 h2
  rw [h1, Circle.coe_one, Complex.arg_neg_one] at h3
  linarith

/-- The inverse chart maps the torus minus the meridian into the plane minus the origin. -/
theorem mapsTo_torusChartInv : MapsTo (torusChartInv b₀) {x | x.2 ≠ b₀} {0}ᶜ := by
  intro x hx
  obtain ⟨h1, h2⟩ := torusChartInv_angle_mem b₀ hx
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2).ne')
    (Circle.coe_ne_zero _)

/-- The inverse chart undoes the chart on the plane minus the origin. -/
theorem torusChartInv_torusChart {z : ℂ} (hz : z ≠ 0) : torusChartInv b₀ (torusChart b₀ z) = z := by
  obtain ⟨h0, h2⟩ := four_mul_arctan_norm_mem hz
  have h1 : (b₀ * Circle.exp (4 * Real.arctan ‖z‖)) / b₀ = Circle.exp (4 * Real.arctan ‖z‖) :=
    mul_div_cancel_left _ _
  have h3 : (Complex.arg (-(Circle.exp (4 * Real.arctan ‖z‖) : ℂ)) + Real.pi) / 4 =
      Real.arctan ‖z‖ := by
    rw [arg_neg_exp h0 h2]
    ring
  show ((Real.tan ((Complex.arg (-((b₀ * Circle.exp (4 * Real.arctan ‖z‖) / b₀ : Circle) : ℂ))
    + Real.pi) / 4) : ℝ) : ℂ) * (dir z : ℂ) = z
  rw [h1, h3, Real.tan_arctan, norm_mul_dir hz]

/-- The chart undoes the inverse chart on the torus minus the meridian. -/
theorem torusChart_torusChartInv {x : Circle × Circle} (hx : x.2 ≠ b₀) :
    torusChart b₀ (torusChartInv b₀ x) = x := by
  obtain ⟨h1, h2⟩ := torusChartInv_angle_mem b₀ hx
  have hr := Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2
  have hnorm : ‖torusChartInv b₀ x‖ =
      Real.tan ((Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi) / 4) :=
    norm_ofReal_mul_circle hr.le _
  have h3 : 4 * Real.arctan ‖torusChartInv b₀ x‖ =
      Complex.arg (-((x.2 / b₀ : Circle) : ℂ)) + Real.pi := by
    rw [hnorm, Real.arctan_tan (by linarith) h2]
    ring
  refine Prod.ext (dir_ofReal_mul hr _) ?_
  show b₀ * Circle.exp (4 * Real.arctan ‖torusChartInv b₀ x‖) = x.2
  rw [h3, exp_arg_neg_add_pi, mul_div_cancel]

/-- The chart carries the circle of radius `ρ` about the origin onto a meridian. -/
theorem image_torusChart_sphere {ρ : ℝ} (hρ : 0 < ρ) :
    torusChart b₀ '' sphere 0 ρ = {x | x.2 = b₀ * Circle.exp (4 * Real.arctan ρ)} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    show b₀ * Circle.exp (4 * Real.arctan ‖z‖) = b₀ * Circle.exp (4 * Real.arctan ρ)
    rw [hz]
  · intro hx
    refine ⟨(ρ : ℂ) * x.1, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_ofReal_mul_circle hρ.le]
    · refine Prod.ext (dir_ofReal_mul hρ _) ?_
      show b₀ * Circle.exp (4 * Real.arctan ‖(ρ : ℂ) * x.1‖) = x.2
      rw [norm_ofReal_mul_circle hρ.le]
      exact hx.symm

end TorusChart

section Rotation

/-- The rotation of the second factor of the torus by a point `c` of the circle is isotopic to
the identity. -/
theorem exists_isotopy_rotation (c : Circle) :
    ∃ r : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => r p.1 p.2) ∧
      r 0 = Homeomorph.refl _ ∧ ∀ d : Circle, r 1 '' {x | x.2 = d} = {x | x.2 = d * c} := by
  refine ⟨fun t => (Homeomorph.refl Circle).prodCongr
    (Homeomorph.mulRight (Circle.exp (t * Complex.arg (c : ℂ)))), ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × (Circle × Circle) =>
      (p.2.1, p.2.2 * Circle.exp (p.1 * Complex.arg (c : ℂ)))
    exact (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).mul
      (Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
  · ext x
    · rfl
    · show ((x.2 * Circle.exp (((0 : unitInterval) : ℝ) * Complex.arg (c : ℂ)) : Circle) : ℂ) = x.2
      rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, mul_one]
  · intro d
    have h1 : Circle.exp (((1 : unitInterval) : ℝ) * Complex.arg (c : ℂ)) = c := by
      rw [Set.Icc.coe_one, one_mul, Circle.exp_arg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y.2 = d := hy
      show y.2 * Circle.exp (((1 : unitInterval) : ℝ) * Complex.arg (c : ℂ)) = d * c
      rw [h1, hy']
    · intro hx
      have hx' : x.2 = d * c := hx
      refine ⟨(x.1, d), rfl, Prod.ext rfl ?_⟩
      show d * Circle.exp (((1 : unitInterval) : ℝ) * Complex.arg (c : ℂ)) = x.2
      rw [h1, hx']

end Rotation

section Essential

open ContinuousLog

/-- The identity function has a continuous logarithm on a compact set whose outside contains
the origin. -/
theorem hasLogOn_id_of_zero_mem_outside {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∈ outside K) :
    HasLogOn (fun z : ℂ => z) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨w, hw⟩ := nonempty_compl_closedBall 0 R
  have hwout : w ∈ outside K := compl_closedBall_subset_outside hR hw
  rw [outside_eq_connectedComponentIn hK h0] at hwout
  have h1 : HasLogOn (fun z : ℂ => (z - 0) / (z - w)) K :=
    hasLogOn_div_of_mem_connectedComponentIn hK.isClosed hwout
  have hne : ∀ z ∈ closedBall (0 : ℂ) R, z - w ≠ 0 := fun z hz h =>
    hw (by rwa [sub_eq_zero.1 h] at hz)
  have h2 : HasLogOn (fun z : ℂ => z - w) K :=
    (hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) R) (convex_closedBall 0 R)
      (f := fun z : ℂ => z - w) (by fun_prop) hne).mono hR
  refine (h1.mul h2).congr fun z hz => ?_
  have := hne z (hR hz)
  field_simp
  ring

/-- A closed curve on the torus that misses the meridian `{x | x.2 = b₀}` is null-homotopic as
soon as the identity has a continuous logarithm on the curve read in the chart. -/
theorem nullhomotopic_of_hasLogOn {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (b₀ : Circle) (hdisj : ∀ ζ, (γ ζ).2 ≠ b₀)
    (hlog : HasLogOn (fun z : ℂ => z) (range fun ζ => torusChartInv b₀ (γ ζ))) :
    (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic := by
  obtain ⟨ℓ, hℓ, hexp⟩ := hlog
  have hγ' : Continuous fun ζ => torusChartInv b₀ (γ ζ) :=
    (continuousOn_torusChartInv b₀).comp_continuous hγ hdisj
  have hℓγ : Continuous fun ζ => ℓ (torusChartInv b₀ (γ ζ)) :=
    hℓ.comp_continuous hγ' fun ζ => mem_range_self ζ
  have hH : Continuous fun p : unitInterval × Circle =>
      torusChart b₀ (Complex.exp ((1 - (p.1 : ℂ)) * ℓ (torusChartInv b₀ (γ p.2)))) := by
    refine (continuousOn_torusChart b₀).comp_continuous ?_ fun p => Complex.exp_ne_zero _
    exact Complex.continuous_exp.comp ((continuous_const.sub
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
      (hℓγ.comp continuous_snd))
  refine ⟨torusChart b₀ 1, ⟨{
    toFun := fun p => torusChart b₀
      (Complex.exp ((1 - (p.1 : ℂ)) * ℓ (torusChartInv b₀ (γ p.2))))
    continuous_toFun := hH
    map_zero_left := fun ζ => ?_
    map_one_left := fun ζ => ?_ }⟩⟩
  · show torusChart b₀ (Complex.exp ((1 - (((0 : unitInterval) : ℝ) : ℂ)) *
      ℓ (torusChartInv b₀ (γ ζ)))) = γ ζ
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul,
      ← hexp _ (mem_range_self ζ), torusChart_torusChartInv b₀ (hdisj ζ)]
  · show torusChart b₀ (Complex.exp ((1 - (((1 : unitInterval) : ℝ) : ℂ)) *
      ℓ (torusChartInv b₀ (γ ζ)))) = torusChart b₀ 1
    rw [Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, Complex.exp_zero]

end Essential

section Meridian

/-- **An essential simple closed curve on the torus that misses a meridian is ambient isotopic
to it.** Let `γ` be a simple closed curve on the torus `Circle × Circle` that is not
null-homotopic and does not meet the meridian `{x | x.2 = b₀}`.  Then there is a continuous
family `h t`, `0 ≤ t ≤ 1`, of homeomorphisms of the torus with `h 0` the identity and `h 1`
carrying the curve onto that meridian. -/
theorem exists_isotopy_of_disjoint_meridian {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (b₀ : Circle) (hdisj : ∀ ζ, (γ ζ).2 ≠ b₀)
    (hess : ¬ (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) :
    ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧ h 1 '' range γ = {x | x.2 = b₀} := by
  -- the curve read in the chart is a Jordan curve in the punctured plane
  have hγ' : Continuous fun ζ => torusChartInv b₀ (γ ζ) :=
    (continuousOn_torusChartInv b₀).comp_continuous hγ hdisj
  have hinj' : Function.Injective fun ζ => torusChartInv b₀ (γ ζ) := by
    intro ζ ζ' h
    have h' := congrArg (torusChart b₀) h
    simp only [torusChart_torusChartInv b₀ (hdisj _)] at h'
    exact hinj h'
  have hcomp : IsCompact (range fun ζ => torusChartInv b₀ (γ ζ)) := isCompact_range hγ'
  have hE : (range fun ζ => torusChartInv b₀ (γ ζ)) ⊆ {0}ᶜ := by
    rintro _ ⟨ζ, rfl⟩
    exact mapsTo_torusChartInv b₀ (hdisj ζ)
  -- the origin lies inside it, since the curve is essential
  have h0 : (0 : ℂ) ∈ inside (range fun ζ => torusChartInv b₀ (γ ζ)) := by
    rcases mem_inside_or_mem_outside (fun h => hE h rfl) with h | h
    · exact h
    · exact (hess (nullhomotopic_of_hasLogOn hγ b₀ hdisj
        (hasLogOn_id_of_zero_mem_outside hcomp h))).elim
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (isOpen_inside hcomp.isClosed) 0 h0
  have hball : closedBall (0 : ℂ) (ε / 2) ⊆ inside (range fun ζ => torusChartInv b₀ (γ ζ)) :=
    (closedBall_subset_ball (by linarith)).trans hεsub
  obtain ⟨b, hb⟩ := hcomp.isBounded.subset_ball 0
  -- the isotopy of the plane onto a round circle, and its support
  obtain ⟨K, hKc, hK0, hK1, hKsupp⟩ :=
    exists_isotopy_sphere hγ' hinj' (half_pos hε) hball hb
  have hAcomp : IsCompact (closedBall (0 : ℂ) b \ ball 0 (ε / 2 / 2)) :=
    (isCompact_closedBall 0 b).diff isOpen_ball
  have hAE : closedBall (0 : ℂ) b \ ball 0 (ε / 2 / 2) ⊆ {0}ᶜ := by
    rintro z ⟨-, hz⟩ rfl
    exact hz (mem_ball_self (by positivity))
  have hU : IsOpen {x : Circle × Circle | x.2 ≠ b₀} :=
    isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨h₁, hh₁c, hh₁0, hh₁⟩ := exists_isotopy_conjugate hU (continuousOn_torusChart b₀)
    (continuousOn_torusChartInv b₀) (mapsTo_torusChart b₀) (mapsTo_torusChartInv b₀)
    (fun z hz => torusChartInv_torusChart b₀ hz) (fun x hx => torusChart_torusChartInv b₀ hx)
    hKc hK0 hAcomp hAE hKsupp
  have hρ : 0 < 17 * (ε / 2) / 18 := by positivity
  have hrange : range γ = torusChart b₀ '' range fun ζ => torusChartInv b₀ (γ ζ) := by
    rw [← range_comp]
    exact congrArg range (funext fun ζ => (torusChart_torusChartInv b₀ (hdisj ζ)).symm)
  have himg : h₁ 1 '' range γ =
      {x | x.2 = b₀ * Circle.exp (4 * Real.arctan (17 * (ε / 2) / 18))} := by
    rw [hrange, hh₁ 1 _ hE, hK1, image_torusChart_sphere b₀ hρ]
  -- the rotation onto the meridian
  obtain ⟨r, hrc, hr0, hr1⟩ :=
    exists_isotopy_rotation (Circle.exp (4 * Real.arctan (17 * (ε / 2) / 18)))⁻¹
  refine ⟨fun t => (h₁ t).trans (r t), ?_, ?_, ?_⟩
  · exact hrc.comp (continuous_fst.prodMk hh₁c)
  · show (h₁ 0).trans (r 0) = Homeomorph.refl _
    rw [hh₁0, hr0]
    rfl
  · show (fun x => r 1 (h₁ 1 x)) '' range γ = {x | x.2 = b₀}
    rw [← image_image (r 1) (h₁ 1), himg, hr1, mul_inv_cancel_right]

end Meridian

/-! ### Null-homotopic curves bound discs -/

/-- A bounded nonempty subset of the plane is not mapped into itself by a translation other than
the identity. -/
theorem not_forall_add_mem_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hne : S.Nonempty) {v : ℂ} (hv : v ≠ 0) : ¬ ∀ w ∈ S, w + v ∈ S := by
  intro h
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  obtain ⟨w, hw⟩ := hne
  have hn : ∀ n : ℕ, w + n • v ∈ S := by
    intro n
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      have := h _ ih
      rwa [add_assoc, ← succ_nsmul] at this
  obtain ⟨n, hn'⟩ := exists_nat_gt ((R + ‖w‖) / ‖v‖)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : R + ‖w‖ < n * ‖v‖ := (div_lt_iff₀ hv').1 hn'
  have h2 := hR _ (hn n)
  have h3 : ‖(n : ℕ) • v‖ ≤ ‖w + n • v‖ + ‖w‖ := by
    have := norm_sub_le (w + n • v) w
    rwa [add_sub_cancel_left] at this
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h3
  rw [nsmul_eq_mul] at h2
  linarith

/-- If a Jordan curve in the plane does not meet its translate by a vector `v ≠ 0`, then its
cell does not meet the translate of the cell either. -/
theorem IsJordanCurve.disjoint_cell_translate {J : Set ℂ} (hJ : IsJordanCurve J) {v : ℂ}
    (hv : v ≠ 0) (hdisj : Disjoint J ((fun z => z + v) '' J)) :
    Disjoint (cell J) ((fun z => z + v) '' cell J) := by
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight v with he
  have hev : ∀ z, e z = z + v := fun z => rfl
  change Disjoint J (e '' J) at hdisj
  change Disjoint (cell J) (e '' cell J)
  have hJ' : IsJordanCurve (e '' J) := hJ.image e
  have hcell : cell (e '' J) = e '' cell J := cell_image e J
  have hJc : IsPreconnected J := by
    obtain ⟨γ, hγ, -, rfl⟩ := hJ
    exact isPreconnected_range hγ
  have hJ'c : IsPreconnected (e '' J) := hJc.image _ e.continuous.continuousOn
  have hbdd : Bornology.IsBounded (cell J) := hJ.isCompact_cell.isBounded
  have hne : (cell J).Nonempty := hJ.nonempty.mono (subset_cell J)
  rcases subset_inside_or_subset_outside hJ'c hdisj.symm with h | h
  · exfalso
    have hsub : cell (e '' J) ⊆ cell J := hJ.cell_subset_of_subset_inside hJ' h
    rw [hcell] at hsub
    exact not_forall_add_mem_of_isBounded hbdd hne hv fun w hw => hsub ⟨w, hw, rfl⟩
  · rcases subset_inside_or_subset_outside hJc hdisj with h' | h'
    · exfalso
      have hsub : cell J ⊆ cell (e '' J) := hJ'.cell_subset_of_subset_inside hJ h'
      rw [hcell] at hsub
      refine not_forall_add_mem_of_isBounded hbdd hne (neg_ne_zero.2 hv) fun w hw => ?_
      obtain ⟨w', hw', hww'⟩ := hsub hw
      rw [hev] at hww'
      rw [← hww', add_neg_cancel_right]
      exact hw'
    · rw [← hcell, disjoint_left]
      intro w hw hw'
      have hwJ : w ∉ J := fun hwJ => (disjoint_cell_outside (e '' J)).le_bot ⟨hw', h' hwJ⟩
      have hwJ' : w ∉ e '' J := fun hwJ' => (disjoint_cell_outside J).le_bot ⟨hw, h hwJ'⟩
      have hw1 : w ∈ inside J := hw.resolve_right hwJ
      have hw2 : w ∈ inside (e '' J) := hw'.resolve_right hwJ'
      have h12 : inside J ⊆ inside (e '' J) :=
        subset_inside_of_isPreconnected hJ.isConnected_inside.isPreconnected
          ((disjoint_inside_outside J).mono_right h) hw1 hw2
      have h21 : inside (e '' J) ⊆ inside J :=
        subset_inside_of_isPreconnected hJ'.isConnected_inside.isPreconnected
          ((disjoint_inside_outside (e '' J)).mono_right h') hw2 hw1
      have heq : J = e '' J :=
        calc J = frontier (inside J) := hJ.frontier_inside.symm
          _ = frontier (inside (e '' J)) := by rw [Subset.antisymm h12 h21]
          _ = e '' J := hJ'.frontier_inside
      obtain ⟨x, hx⟩ := hJ.nonempty
      exact hdisj.le_bot ⟨hx, heq ▸ hx⟩

/-- **A null-homotopic simple closed curve on the torus lifts to a Jordan curve of the plane.**
Let `γ` be a continuous injective map of the circle into the torus `Circle × Circle` that is
homotopic to a constant.  Then `γ` is the composite of a continuous injective map `γ'` of the
circle into the plane with the covering `w ↦ (Circle.exp w.re, Circle.exp w.im)` of the torus by
the plane, and the covering is injective on the cell of the Jordan curve `range γ'`. -/
theorem exists_lift_injOn_cell_torus {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ)
    (hnull : (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) :
    ∃ γ' : Circle → ℂ, Continuous γ' ∧ Function.Injective γ' ∧
      (∀ ζ, (Circle.exp (γ' ζ).re, Circle.exp (γ' ζ).im) = γ ζ) ∧
      InjOn (fun w : ℂ => (Circle.exp w.re, Circle.exp w.im)) (cell (range γ')) := by
  -- the two coordinates of the curve have continuous logarithms
  have hclass := Torus.loopClass_eq_zero_iff.2 hnull
  obtain ⟨φ₁, hφ₁⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (f := ContinuousMap.fst.comp ⟨γ, hγ⟩) (congrFun hclass 0)
  obtain ⟨φ₂, hφ₂⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (f := ContinuousMap.snd.comp ⟨γ, hγ⟩) (congrFun hclass 1)
  have h1 : ∀ ζ, (γ ζ).1 = Circle.exp (φ₁ ζ) := hφ₁
  have h2 : ∀ ζ, (γ ζ).2 = Circle.exp (φ₂ ζ) := hφ₂
  -- the lifted curve and the covering map
  set γ' : Circle → ℂ := fun ζ => (φ₁ ζ : ℂ) + (φ₂ ζ : ℂ) * Complex.I with hγ'
  set p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im) with hp
  have hpγ : ∀ ζ, p (γ' ζ) = γ ζ := by
    intro ζ
    refine Prod.ext ?_ ?_
    · simp [hp, hγ', h1]
    · simp [hp, hγ', h2]
  have hγ'c : Continuous γ' := by
    have c1 : Continuous fun ζ => φ₁ ζ := φ₁.continuous
    have c2 : Continuous fun ζ => φ₂ ζ := φ₂.continuous
    fun_prop
  have hγ'inj : Function.Injective γ' := fun ζ ζ' h => hinj (by rw [← hpγ, ← hpγ, h])
  have hJ : IsJordanCurve (range γ') := ⟨γ', hγ'c, hγ'inj, rfl⟩
  refine ⟨γ', hγ'c, hγ'inj, hpγ, ?_⟩
  -- the covering map is injective on the cell of the lifted curve
  intro w hw w' hw' hww'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hww')
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hww')
  by_contra hne
  set v : ℂ := ((m * (2 * Real.pi) : ℝ) : ℂ) + ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
    with hv
  have hwv : w = w' + v := by
    apply Complex.ext
    · simp [hv, hm]
    · simp [hv, hn]
  have hv0 : v ≠ 0 := fun h0 => hne (by rw [hwv, h0, add_zero])
  have hdisj : Disjoint (range γ') ((fun z => z + v) '' range γ') := by
    rw [disjoint_left]
    rintro _ ⟨ζ, rfl⟩ ⟨_, ⟨ζ', rfl⟩, hζ⟩
    have hpv : ∀ z, p (z + v) = p z := by
      intro z
      refine Prod.ext ?_ ?_
      · simp only [hp, hv]
        rw [Circle.exp_eq_exp]
        exact ⟨m, by simp⟩
      · simp only [hp, hv]
        rw [Circle.exp_eq_exp]
        exact ⟨n, by simp⟩
    have hζζ' : ζ' = ζ := hinj (by rw [← hpγ, ← hpγ, ← hζ, hpv])
    rw [hζζ'] at hζ
    exact hv0 (by simpa using hζ)
  exact (hJ.disjoint_cell_translate hv0 hdisj).le_bot ⟨hw, w', hw', hwv.symm⟩

/-- **A null-homotopic simple closed curve on the torus bounds a disc.** Let `γ` be a continuous
injective map of the circle into the torus `Circle × Circle` that is homotopic to a constant.
Then there is a topological embedding of the closed unit disc into the torus that maps the unit
circle onto the curve. -/
theorem exists_isEmbedding_closedBall_torus {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ)
    (hnull : (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) :
    ∃ f : closedBall (0 : ℂ) 1 → Circle × Circle, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = range γ := by
  -- the lifted curve and the covering map, injective on the cell of the lifted curve
  obtain ⟨γ', hγ'c, hγ'inj, hpγ, hpinj⟩ := exists_lift_injOn_cell_torus hγ hinj hnull
  set p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im) with hp
  have hpc : Continuous p :=
    (Circle.exp.continuous.comp Complex.continuous_re).prodMk
      (Circle.exp.continuous.comp Complex.continuous_im)
  -- the disc of the lifted curve, pushed down
  obtain ⟨f₀, hf₀, hf₀img, hf₀range⟩ := exists_isEmbedding_closedBall hγ'c hγ'inj
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨p ∘ f₀, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding (hpc.comp hf₀.continuous) fun x y hxy => ?_).isEmbedding
    have hx : f₀ x ∈ cell (range γ') := hf₀range ▸ mem_range_self x
    have hy : f₀ y ∈ cell (range γ') := hf₀range ▸ mem_range_self y
    exact hf₀.injective (hpinj hx hy hxy)
  · rw [image_comp, hf₀img]
    ext x
    constructor
    · rintro ⟨_, ⟨ζ, rfl⟩, rfl⟩
      exact ⟨ζ, (hpγ ζ).symm⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨γ' ζ, mem_range_self ζ, hpγ ζ⟩

/-! ### Nested Jordan curves around the origin -/

section Nested

/-- A Jordan curve around the origin that is disjoint from its image under the dilation of ratio
`r > 1` lies, with its inside, in the inside of that image. -/
theorem subset_inside_dilation {J : Set ℂ} (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J)
    {r : ℝ} (hr : 1 < r) (hdisj : Disjoint J ((fun z : ℂ => (r : ℂ) * z) '' J)) :
    inside J ∪ J ⊆ inside ((fun z : ℂ => (r : ℂ) * z) '' J) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hD : (fun z : ℂ => (r : ℂ) * z) = Homeomorph.mulLeft₀ (r : ℂ) hr0 := rfl
  have hJ' : IsJordanCurve ((fun z : ℂ => (r : ℂ) * z) '' J) := by
    rw [hD]
    exact hJ.image _
  have hin : inside ((fun z : ℂ => (r : ℂ) * z) '' J) = (fun z : ℂ => (r : ℂ) * z) '' inside J := by
    rw [hD]
    exact inside_image _ J
  have hconn : IsPreconnected ((fun z : ℂ => (r : ℂ) * z) '' J) := by
    obtain ⟨γ', hγ', -, hrange⟩ := hJ'
    rw [← hrange]
    exact (isConnected_range hγ').isPreconnected
  -- the dilated curve lies outside the curve
  have hout : (fun z : ℂ => (r : ℂ) * z) '' J ⊆ outside J := by
    obtain ⟨w, hw⟩ := hJ'.nonempty
    have hwJ : w ∉ J := fun h => hdisj.le_bot ⟨h, hw⟩
    rcases mem_inside_or_mem_outside hwJ with hwi | hwo
    · exfalso
      have hsub : (fun z : ℂ => (r : ℂ) * z) '' J ⊆ inside J :=
        subset_inside_of_isPreconnected hconn hdisj.symm hw hwi
      have hcell : cell ((fun z : ℂ => (r : ℂ) * z) '' J) ⊆ cell J :=
        hJ.cell_subset_of_subset_inside hJ' hsub
      have hstep : ∀ z ∈ inside J ∪ J, (r : ℂ) * z ∈ inside J ∪ J := by
        intro z hz
        refine hcell ?_
        rw [hD, cell_image]
        exact mem_image_of_mem _ hz
      have hpow : ∀ n : ℕ, ∀ z ∈ inside J ∪ J, (r : ℂ) ^ n * z ∈ inside J ∪ J := by
        intro n
        induction n with
        | zero => intro z hz; simpa using hz
        | succ n ih =>
          intro z hz
          rw [pow_succ, mul_assoc]
          exact ih _ (hstep z hz)
      obtain ⟨R, hR⟩ :=
        ((isBounded_inside hJ.isCompact).union hJ.isCompact.isBounded).subset_closedBall (0 : ℂ)
      obtain ⟨z₀, hz₀⟩ := hJ.nonempty
      have hz₀0 : z₀ ≠ 0 := fun h => (disjoint_inside J).le_bot ⟨h ▸ h0, hz₀⟩
      have hn0 : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀0
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ‖z₀‖) hr
      have h1 := mem_closedBall_zero_iff.1 (hR (hpow n z₀ (Or.inr hz₀)))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      rw [div_lt_iff₀ hn0] at hn
      linarith
    · exact subset_outside_of_isPreconnected hconn hdisj.symm hw hwo
  -- hence the inside of the curve lies in the inside of the dilated curve
  have h0' : (0 : ℂ) ∈ inside ((fun z : ℂ => (r : ℂ) * z) '' J) := by
    rw [hin]
    exact ⟨0, h0, mul_zero _⟩
  have hinsub : inside J ⊆ inside ((fun z : ℂ => (r : ℂ) * z) '' J) := by
    refine subset_inside_of_isPreconnected hJ.isConnected_inside.isPreconnected ?_ h0 h0'
    exact disjoint_left.2 fun z hz hz' => (disjoint_inside_outside J).le_bot ⟨hz, hout hz'⟩
  intro z hz
  rcases hz with hz | hz
  · exact hinsub hz
  · have h1 : z ∈ closure (inside ((fun z : ℂ => (r : ℂ) * z) '' J)) :=
      closure_mono hinsub (hJ.closure_inside ▸ Or.inr hz)
    rw [hJ'.closure_inside] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 fun h => hdisj.le_bot ⟨hz, h⟩

end Nested

/-! ### The covering of the torus by the punctured plane -/

section Cover

/-- The covering of the torus by the punctured plane: a point `z ≠ 0` goes to its direction and
to the class of `log ‖z‖` modulo `2π`. -/
noncomputable def torusCover (z : ℂ) : Circle × Circle :=
  (dir z, Circle.exp (Real.log ‖z‖))

/-- The covering map in polar coordinates. -/
theorem torusCover_exp_mul (t : ℝ) (ζ : Circle) :
    torusCover ((Real.exp t : ℂ) * ζ) = (ζ, Circle.exp t) := by
  unfold torusCover
  rw [dir_ofReal_mul (Real.exp_pos t), norm_ofReal_mul_circle (Real.exp_pos t).le, Real.log_exp]

/-- The covering map is continuous on the punctured plane. -/
theorem continuousOn_torusCover : ContinuousOn torusCover {0}ᶜ :=
  continuousOn_dir.prodMk (Circle.exp.continuous.comp_continuousOn
    (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 hz))

/-- The dilation of the plane of ratio `e ^ (2 π n)`. -/
noncomputable def dilate (n : ℤ) (z : ℂ) : ℂ :=
  (Real.exp (2 * Real.pi * n) : ℂ) * z

/-- The dilation of index `0` is the identity. -/
theorem dilate_zero (z : ℂ) : dilate 0 z = z := by
  simp [dilate]

/-- The dilations compose by adding the indices. -/
theorem dilate_add (m n : ℤ) (z : ℂ) : dilate (m + n) z = dilate m (dilate n z) := by
  unfold dilate
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  push_cast
  ring_nf

/-- The norm of a dilate. -/
theorem norm_dilate (n : ℤ) (z : ℂ) : ‖dilate n z‖ = Real.exp (2 * Real.pi * n) * ‖z‖ := by
  unfold dilate
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The dilations are injective. -/
theorem dilate_injective (n : ℤ) : Function.Injective (dilate n) := fun _ _ h =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h

/-- The dilations are continuous. -/
theorem continuous_dilate (n : ℤ) : Continuous (dilate n) :=
  continuous_const.mul continuous_id

/-- A dilate of a non-zero complex number in polar form. -/
theorem dilate_eq_exp_mul_dir (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    dilate n z = (Real.exp (2 * Real.pi * n + Real.log ‖z‖) : ℂ) * dir z := by
  conv_lhs => rw [eq_exp_log_mul_dir hz]
  unfold dilate
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]

/-- The covering map is invariant under the dilations. -/
theorem torusCover_dilate (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    torusCover (dilate n z) = torusCover z := by
  have h2 : torusCover z = (dir z, Circle.exp (Real.log ‖z‖)) := rfl
  rw [dilate_eq_exp_mul_dir n hz, torusCover_exp_mul, h2, Circle.exp_add,
    mul_comm (2 * Real.pi) (n : ℝ), Circle.exp_int_mul_two_pi, one_mul]

/-- Two points of the punctured plane over the same point of the torus differ by a dilation. -/
theorem exists_dilate_eq_of_torusCover_eq {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (h : torusCover z = torusCover z') : ∃ n : ℤ, z' = dilate n z := by
  have h1 : dir z' = dir z := (congrArg Prod.fst h).symm
  have h2 : Circle.exp (Real.log ‖z'‖) = Circle.exp (Real.log ‖z‖) := (congrArg Prod.snd h).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  refine ⟨n, ?_⟩
  have e1 : z' = (Real.exp (Real.log ‖z‖ + n * (2 * Real.pi)) : ℂ) * dir z := by
    conv_lhs => rw [eq_exp_log_mul_dir hz']
    rw [hn, h1]
  rw [e1, dilate_eq_exp_mul_dir n hz]
  congr 3
  ring

/-- The covering map sends the punctured plane onto the torus. -/
theorem exists_torusCover_eq (x : Circle × Circle) : ∃ z : ℂ, z ≠ 0 ∧ torusCover z = x := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
  refine ⟨(Real.exp t : ℂ) * x.1, mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
    (Circle.coe_ne_zero _), ?_⟩
  rw [torusCover_exp_mul, ht]

end Cover

/-! ### The fundamental annulus between a curve and its first dilate -/

section FundamentalDomain

variable {J : Set ℂ}

/-- The first dilation is the multiplication by `e ^ (2 π)`. -/
theorem dilate_one_eq : dilate 1 = fun z : ℂ => ((Real.exp (2 * Real.pi) : ℝ) : ℂ) * z := by
  funext z
  simp [dilate]

/-- The ratio `e ^ (2 π)` of the first dilation is greater than `1`. -/
theorem one_lt_exp_two_pi : 1 < Real.exp (2 * Real.pi) :=
  Real.one_lt_exp_iff.2 (by positivity)

/-- The inside of the dilated curve is the dilated inside. -/
theorem inside_dilate_image (n : ℤ) (K : Set ℂ) : inside (dilate n '' K) = dilate n '' inside K :=
  inside_image (Homeomorph.mulLeft₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')) K

/-- The dilates of a Jordan curve are Jordan curves. -/
theorem isJordanCurve_dilate_image (hJ : IsJordanCurve J) (n : ℤ) :
    IsJordanCurve (dilate n '' J) :=
  hJ.image (Homeomorph.mulLeft₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'))

/-- If a Jordan curve around the origin is disjoint from its first dilate, a point whose first
dilate lies in the closed Jordan domain lies in the inside. -/
theorem mem_inside_of_dilate_one_mem (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J)
    (hdisj : Disjoint J (dilate 1 '' J)) {w : ℂ} (hw : dilate 1 w ∈ inside J ∪ J) :
    w ∈ inside J := by
  have h1 : inside J ∪ J ⊆ inside (dilate 1 '' J) := by
    rw [dilate_one_eq] at hdisj ⊢
    exact subset_inside_dilation hJ h0 one_lt_exp_two_pi hdisj
  have h2 := h1 hw
  rw [inside_dilate_image] at h2
  obtain ⟨w', hw', hww'⟩ := h2
  rwa [← dilate_injective 1 hww']

/-- If a Jordan curve around the origin is disjoint from its first dilate, a point one of whose
dilates of positive index lies in the closed Jordan domain lies in the inside. -/
theorem mem_inside_of_dilate_succ_mem (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J)
    (hdisj : Disjoint J (dilate 1 '' J)) (m : ℕ) {w : ℂ}
    (hw : dilate (m + 1) w ∈ inside J ∪ J) : w ∈ inside J := by
  induction m generalizing w with
  | zero =>
    exact mem_inside_of_dilate_one_mem hJ h0 hdisj (by simpa using hw)
  | succ m ih =>
    have h1 : dilate ((m + 1 : ℕ) + 1) w = dilate (m + 1) (dilate 1 w) := by
      push_cast
      exact dilate_add _ _ _
    rw [h1] at hw
    exact mem_inside_of_dilate_one_mem hJ h0 hdisj (Or.inl (ih hw))

/-- **The fundamental annulus meets every orbit.** For a Jordan curve `J` around the origin,
every point of the punctured plane has a dilate in the closed Jordan domain of the first dilate of
`J` and not in the inside of `J`. -/
theorem exists_dilate_mem_annulus (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J)
    {z : ℂ} (hz : z ≠ 0) :
    ∃ n : ℤ, dilate n z ∈ (inside (dilate 1 '' J) ∪ dilate 1 '' J) \ inside J := by
  have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside 0 h0
  obtain ⟨R, hR⟩ := ((isBounded_inside hJ.isCompact).union hJ.isCompact.isBounded).subset_closedBall
    (0 : ℂ)
  have hR0 : 0 < R := by
    have := mem_closedBall_zero_iff.1 (hR (Or.inl h0))
    obtain ⟨z₀, hz₀⟩ := hJ.nonempty
    have hz₀0 : z₀ ≠ 0 := fun h => (disjoint_inside J).le_bot ⟨h ▸ h0, hz₀⟩
    exact (norm_pos_iff.2 hz₀0).trans_le (mem_closedBall_zero_iff.1 (hR (Or.inr hz₀)))
  -- the integers `n` with `dilate n z` in the closed Jordan domain have a greatest element
  obtain ⟨n₀, hn₀, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => dilate n z ∈ inside J ∪ J)
    ⟨⌊Real.log (R / ‖z‖) / (2 * Real.pi)⌋, fun n hn => by
      have h1 := mem_closedBall_zero_iff.1 (hR hn)
      rw [norm_dilate] at h1
      have h2 : Real.exp (2 * Real.pi * n) ≤ R / ‖z‖ := (le_div_iff₀ hn0).2 h1
      have h3 := (Real.le_log_iff_exp_le (div_pos hR0 hn0)).2 h2
      rw [Int.le_floor, le_div_iff₀ hpi]
      linarith⟩
    ⟨⌊Real.log (ε / ‖z‖) / (2 * Real.pi)⌋ - 1, by
      refine Or.inl (hεsub ?_)
      rw [mem_ball_zero_iff, norm_dilate, ← lt_div_iff₀ hn0,
        ← Real.lt_log_iff_exp_lt (div_pos hε hn0)]
      have h1 := Int.floor_le (Real.log (ε / ‖z‖) / (2 * Real.pi))
      rw [le_div_iff₀ hpi] at h1
      push_cast
      linarith⟩
  refine ⟨n₀ + 1, ?_, fun h => ?_⟩
  · have h1 : dilate (n₀ + 1) z = dilate 1 (dilate n₀ z) := by
      rw [add_comm]
      exact dilate_add _ _ _
    rw [h1, inside_dilate_image, ← image_union]
    exact mem_image_of_mem _ hn₀
  · have := hmax (n₀ + 1) (Or.inl h)
    linarith

/-- **The fundamental annulus meets every orbit at most twice.** Two points of the closed region
between `J` and its first dilate that differ by a non-trivial dilation are a point of `J` and its
first dilate. -/
theorem eq_one_of_dilate_mem_annulus (hJ : IsJordanCurve J) (h0 : (0 : ℂ) ∈ inside J)
    (hdisj : Disjoint J (dilate 1 '' J)) {z : ℂ}
    (hz : z ∈ (inside (dilate 1 '' J) ∪ dilate 1 '' J) \ inside J) {n : ℤ} (hn : 1 ≤ n)
    (hzn : dilate n z ∈ (inside (dilate 1 '' J) ∪ dilate 1 '' J) \ inside J) :
    n = 1 ∧ z ∈ J := by
  have h1 := hzn.1
  rw [inside_dilate_image, ← image_union] at h1
  obtain ⟨w, hw, hwz⟩ := h1
  have h2 : dilate n z = dilate 1 (dilate (n - 1) z) := by
    rw [← dilate_add]
    congr 1
    ring
  rw [h2] at hwz
  have h3 : dilate (n - 1) z ∈ inside J ∪ J := by
    rw [← dilate_injective 1 hwz]
    exact hw
  rcases hn.eq_or_lt with rfl | hn'
  · refine ⟨rfl, ?_⟩
    have h4 : dilate (1 - 1) z = z := by
      rw [sub_self, dilate_zero]
    rw [h4] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 hz.2
    · exact h3
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n - 1 = (m : ℤ) + 1 := ⟨(n - 2).toNat, by omega⟩
    rw [hm] at h3
    exact hz.2 (mem_inside_of_dilate_succ_mem hJ h0 hdisj m h3)

end FundamentalDomain

/-! ### Descent of a map of a fundamental domain -/

section Descent

/-- Two maps that are continuous on a compact set, map it onto compact Hausdorff spaces and have
the same fibres there induce a homeomorphism between the two spaces. -/
theorem exists_homeomorph_of_fibers {X T T' : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [TopologicalSpace T'] [T2Space T']
    {A : Set X} (hA : IsCompact A) {p : X → T} {F : X → T'} (hp : ContinuousOn p A)
    (hF : ContinuousOn F A) (hpA : p '' A = univ) (hFA : F '' A = univ)
    (hfib : ∀ z ∈ A, ∀ z' ∈ A, p z = p z' ↔ F z = F z') :
    ∃ h : T ≃ₜ T', ∀ z ∈ A, h (p z) = F z := by
  have hex : ∀ x : T, ∃ z ∈ A, p z = x := fun x => by
    have hx : x ∈ p '' A := hpA ▸ mem_univ x
    exact hx
  choose s hsA hs using hex
  have hh : ∀ z ∈ A, F (s (p z)) = F z := fun z hz =>
    (hfib _ (hsA (p z)) z hz).1 (hs (p z))
  have hcont : Continuous fun x => F (s x) := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : (fun x => F (s x)) ⁻¹' C = p '' (A ∩ F ⁻¹' C) := by
      ext x
      constructor
      · intro hx
        exact ⟨s x, ⟨hsA x, hx⟩, hs x⟩
      · rintro ⟨z, ⟨hzA, hzC⟩, rfl⟩
        show F (s (p z)) ∈ C
        rw [hh z hzA]
        exact hzC
    rw [heq]
    have hcl : IsClosed (A ∩ F ⁻¹' C) := hF.preimage_isClosed_of_isClosed hA.isClosed hC
    exact ((hA.of_isClosed_subset hcl inter_subset_left).image_of_continuousOn
      (hp.mono inter_subset_left)).isClosed
  have hinj : Function.Injective fun x => F (s x) := fun x x' h => by
    have h1 := (hfib _ (hsA x) _ (hsA x')).2 h
    rwa [hs, hs] at h1
  have hsurj : Function.Surjective fun x => F (s x) := fun y => by
    obtain ⟨z, hz, rfl⟩ : y ∈ F '' A := hFA ▸ mem_univ y
    exact ⟨p z, hh z hz⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont,
    fun z hz => hh z hz⟩

end Descent

/-! ### Curves that are not essential -/

section Essential

/-- A closed curve on the torus both of whose coordinates lift to the real line is
null-homotopic. -/
theorem nullhomotopic_of_eq_exp {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    {φ₁ φ₂ : Circle → ℝ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (h : ∀ ζ, γ ζ = (Circle.exp (φ₁ ζ), Circle.exp (φ₂ ζ))) :
    (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic := by
  refine ⟨(1, 1), ⟨{
    toFun := fun p => (Circle.exp ((1 - (p.1 : ℝ)) * φ₁ p.2), Circle.exp ((1 - (p.1 : ℝ)) * φ₂ p.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun ζ => ?_
    map_one_left := fun ζ => ?_ }⟩⟩
  · show (Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * φ₁ ζ),
      Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * φ₂ ζ)) = γ ζ
    rw [Set.Icc.coe_zero, sub_zero, one_mul, one_mul, h ζ]
  · show (Circle.exp ((1 - ((1 : unitInterval) : ℝ)) * φ₁ ζ),
      Circle.exp ((1 - ((1 : unitInterval) : ℝ)) * φ₂ ζ)) = ((1 : Circle), (1 : Circle))
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul, Circle.exp_zero]

/-- A closed curve on the torus is null-homotopic as soon as it has a lift to the punctured
plane with the origin in the outside of the lift. -/
theorem nullhomotopic_of_zero_mem_outside {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    {c : Circle → ℂ} (hc : Continuous c) (hcγ : ∀ ζ, torusCover (c ζ) = γ ζ)
    (h0 : (0 : ℂ) ∈ outside (range c)) :
    (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic := by
  obtain ⟨ℓ, hℓ, hexp⟩ := hasLogOn_id_of_zero_mem_outside (isCompact_range hc) h0
  have hℓc : Continuous fun ζ => ℓ (c ζ) := hℓ.comp_continuous hc fun ζ => mem_range_self ζ
  have hH : Continuous fun p : unitInterval × Circle =>
      torusCover (Complex.exp ((1 - (p.1 : ℂ)) * ℓ (c p.2))) := by
    refine continuousOn_torusCover.comp_continuous ?_ fun p => Complex.exp_ne_zero _
    exact Complex.continuous_exp.comp ((continuous_const.sub
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
      (hℓc.comp continuous_snd))
  refine ⟨torusCover 1, ⟨{
    toFun := fun p => torusCover (Complex.exp ((1 - (p.1 : ℂ)) * ℓ (c p.2)))
    continuous_toFun := hH
    map_zero_left := fun ζ => ?_
    map_one_left := fun ζ => ?_ }⟩⟩
  · show torusCover (Complex.exp ((1 - (((0 : unitInterval) : ℝ) : ℂ)) * ℓ (c ζ))) = γ ζ
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, ← hexp _ (mem_range_self ζ),
      hcγ]
  · show torusCover (Complex.exp ((1 - (((1 : unitInterval) : ℝ) : ℂ)) * ℓ (c ζ))) =
      torusCover 1
    rw [Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, Complex.exp_zero]

end Essential

/-! ### The change of coordinates -/

section Straighten

/-- **Straightening an essential curve whose second coordinate lifts.** Let `γ` be a simple
closed curve on the torus that is not null-homotopic and whose second coordinate is
`Circle.exp ∘ φ` for a continuous real function `φ`.  Then there is a homeomorphism of the torus
that carries `γ ζ` to `(ζ, 1)` for every `ζ`. -/
theorem exists_homeomorph_torus_of_snd_eq_exp {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ)
    (hess : ¬ (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) {φ : Circle → ℝ}
    (hφ : Continuous φ) (h2 : ∀ ζ, (γ ζ).2 = Circle.exp (φ ζ)) :
    ∃ h : Circle × Circle ≃ₜ Circle × Circle, ∀ ζ, h (γ ζ) = (ζ, 1) := by
  -- the lift of the curve to the punctured plane
  obtain ⟨c, hc_def⟩ : ∃ c : Circle → ℂ, c = fun ζ => (Real.exp (φ ζ) : ℂ) * ((γ ζ).1 : ℂ) :=
    ⟨_, rfl⟩
  have hcγ : ∀ ζ, torusCover (c ζ) = γ ζ := fun ζ => by
    rw [hc_def, torusCover_exp_mul]
    exact Prod.ext rfl (h2 ζ).symm
  have hc : Continuous c := by
    rw [hc_def]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).mul
      (continuous_subtype_val.comp (continuous_fst.comp hγ))
  have hcinj : Function.Injective c := fun ζ ζ' h => hinj (by rw [← hcγ, ← hcγ, h])
  have hc0 : ∀ ζ, c ζ ≠ 0 := fun ζ => by
    rw [hc_def]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  have hJ : IsJordanCurve (range c) := ⟨c, hc, hcinj, rfl⟩
  -- the origin lies inside the lift, since the curve is essential
  have h0 : (0 : ℂ) ∈ inside (range c) := by
    have h0c : (0 : ℂ) ∉ range c := by
      rintro ⟨ζ, hζ⟩
      exact hc0 ζ hζ
    rcases mem_inside_or_mem_outside h0c with h | h
    · exact h
    · exact (hess (nullhomotopic_of_zero_mem_outside hγ hc hcγ h)).elim
  -- the lift is disjoint from its first dilate
  have hdisj : Disjoint (range c) (dilate 1 '' range c) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, rfl⟩ ⟨_, ⟨ζ', rfl⟩, h⟩
    have h1 : γ ζ' = γ ζ := by rw [← hcγ, ← hcγ, ← h, torusCover_dilate 1 (hc0 ζ')]
    have h3 : ζ' = ζ := hinj h1
    rw [h3] at h
    have h4 : ‖dilate 1 (c ζ)‖ = ‖c ζ‖ := by rw [h]
    rw [norm_dilate] at h4
    have h5 : Real.exp (2 * Real.pi * ((1 : ℤ) : ℝ)) = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.2 (hc0 ζ)) (by rw [h4, one_mul])
    have h6 := one_lt_exp_two_pi
    rw [Int.cast_one, mul_one] at h5
    linarith
  have hJ₁ : IsJordanCurve (dilate 1 '' range c) := isJordanCurve_dilate_image hJ 1
  have hnest : inside (range c) ∪ range c ⊆ inside (dilate 1 '' range c) := by
    have h1 := subset_inside_dilation hJ h0 one_lt_exp_two_pi (by rwa [← dilate_one_eq])
    rwa [← dilate_one_eq] at h1
  have h01 : range c ⊆ inside (dilate 1 '' range c) := subset_union_right.trans hnest
  -- the annulus map of the region between the lift and its first dilate
  obtain ⟨G, hGc, hGi, hGim, hGγ, hG1⟩ := exists_annulus_map_nested hc hcinj h0 hJ₁ h01
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Set ℂ,
      A₀ = (inside (dilate 1 '' range c) ∪ dilate 1 '' range c) \ inside (range c) := ⟨_, rfl⟩
  rw [← hA₀] at hGc hGi hGim
  have hA₀c : IsCompact A₀ := by
    rw [hA₀]
    exact hJ₁.isCompact_cell.diff hJ.isOpen_inside
  have hA₀0 : ∀ z ∈ A₀, z ≠ 0 := fun z hz h => by
    rw [hA₀] at hz
    exact hz.2 (h ▸ h0)
  have hcA : ∀ ζ, c ζ ∈ A₀ := fun ζ => by
    rw [hA₀]
    exact ⟨Or.inl (h01 (mem_range_self ζ)), fun h =>
      (disjoint_inside _).le_bot ⟨h, mem_range_self ζ⟩⟩
  have hdA : ∀ ζ, dilate 1 (c ζ) ∈ A₀ := fun ζ => by
    rw [hA₀]
    exact ⟨Or.inr (mem_image_of_mem _ (mem_range_self ζ)), fun h =>
      (disjoint_inside _).le_bot ⟨hnest (Or.inl h), mem_image_of_mem _ (mem_range_self ζ)⟩⟩
  have hGA : ∀ z ∈ A₀, G z ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun z hz =>
    hGim ▸ mem_image_of_mem G hz
  -- the twist between the two boundary parametrisations
  have hθG : ∀ ζ, G (dilate 1 (c ζ)) = ((G (dilate 1 (c ζ))).1, 1) := fun ζ => by
    have h1 : G (dilate 1 (c ζ)) ∈ G '' (dilate 1 '' range c) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self ζ))
    rw [hG1] at h1
    exact Prod.ext rfl h1.2
  have hθc : Continuous fun ζ => (G (dilate 1 (c ζ))).1 :=
    continuous_fst.comp (hGc.comp_continuous ((continuous_dilate 1).comp hc) hdA)
  have hθinj : Function.Injective fun ζ => (G (dilate 1 (c ζ))).1 := fun ζ ζ' h => by
    have h1 : G (dilate 1 (c ζ)) = G (dilate 1 (c ζ')) := by
      rw [hθG ζ, hθG ζ']
      exact Prod.ext h rfl
    exact hcinj (dilate_injective 1 (hGi (hdA ζ) (hdA ζ') h1))
  have hθsurj : Function.Surjective fun ζ => (G (dilate 1 (c ζ))).1 := fun ξ => by
    have h1 : ((ξ, 1) : Circle × ℝ) ∈ G '' (dilate 1 '' range c) := by
      rw [hG1]
      exact ⟨mem_univ _, rfl⟩
    obtain ⟨_, ⟨_, ⟨ζ, rfl⟩, rfl⟩, h⟩ := h1
    exact ⟨ζ, congrArg Prod.fst h⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Circle ≃ₜ Circle, ∀ ζ, θ ζ = (G (dilate 1 (c ζ))).1 :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hθinj, hθsurj⟩) hθc,
      fun ζ => rfl⟩
  have hθG' : ∀ ζ, G (dilate 1 (c ζ)) = (θ ζ, 1) := fun ζ => by
    rw [hθ]
    exact hθG ζ
  -- the twist has degree one
  have hdeg : Circle.degree (θ : C(Circle, Circle)) = 1 := by
    obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : C(Circle, Circle), ∀ ζ, γ₁ ζ = (γ ζ).1 :=
      ⟨⟨fun ζ => (γ ζ).1, continuous_fst.comp hγ⟩, fun ζ => rfl⟩
    have hdir : ∀ ζ, dir (c ζ) = γ₁ ζ := fun ζ => by
      rw [hγ₁]
      exact congrArg Prod.fst (hcγ ζ)
    have hdir' : ∀ ζ, dir (dilate 1 (c ζ)) = γ₁ ζ := fun ζ => by
      rw [← hdir]
      exact congrArg Prod.fst (torusCover_dilate 1 (hc0 ζ))
    have hne : Circle.degree γ₁ ≠ 0 := by
      intro h
      obtain ⟨φ₁, hφ₁⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h
      exact hess (nullhomotopic_of_eq_exp hγ φ₁.continuous hφ fun ζ =>
        Prod.ext ((hγ₁ ζ).symm.trans (hφ₁ ζ)) (h2 ζ))
    have hinv : ContinuousOn (Function.invFunOn G A₀) (univ ×ˢ Icc (0 : ℝ) 1) :=
      hGim ▸ continuousOn_invFunOn hA₀c hGc hGi
    have hinvA : ∀ q ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1,
        Function.invFunOn G A₀ q ∈ A₀ ∧ G (Function.invFunOn G A₀ q) = q := fun q hq =>
      Function.invFunOn_pos (hGim ▸ hq : q ∈ G '' A₀)
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hinv0 : ∀ ζ, Function.invFunOn G A₀ (ζ, 0) = c ζ := fun ζ =>
      hGi (hinvA _ ⟨mem_univ _, h0I⟩).1 (hcA ζ) (by rw [(hinvA _ ⟨mem_univ _, h0I⟩).2, hGγ])
    have hinv1 : ∀ ζ, Function.invFunOn G A₀ (θ ζ, 1) = dilate 1 (c ζ) := fun ζ =>
      hGi (hinvA _ ⟨mem_univ _, h1I⟩).1 (hdA ζ) (by rw [(hinvA _ ⟨mem_univ _, h1I⟩).2, hθG'])
    have hmem : ∀ p : unitInterval × Circle,
        ((θ p.2, (p.1 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun p =>
      ⟨mem_univ _, p.1.2⟩
    have hhom : (γ₁.comp (θ : C(Circle, Circle))).Homotopic γ₁ := by
      refine ⟨{
        toFun := fun p => dir (Function.invFunOn G A₀ (θ p.2, (p.1 : ℝ)))
        continuous_toFun := ?_
        map_zero_left := fun ζ => ?_
        map_one_left := fun ζ => ?_ }⟩
      · refine continuousOn_dir.comp_continuous (hinv.comp_continuous ?_ hmem) fun p =>
          hA₀0 _ (hinvA _ (hmem p)).1
        exact (θ.continuous.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst)
      · show dir (Function.invFunOn G A₀ (θ ζ, ((0 : unitInterval) : ℝ))) = γ₁ (θ ζ)
        rw [Set.Icc.coe_zero, hinv0, hdir]
      · show dir (Function.invFunOn G A₀ (θ ζ, ((1 : unitInterval) : ℝ))) = γ₁ ζ
        rw [Set.Icc.coe_one, hinv1, hdir']
    have h1 := Circle.degree_eq_of_homotopic hhom
    rw [Circle.degree_comp] at h1
    have h3 : Circle.degree γ₁ * (Circle.degree (θ : C(Circle, Circle)) - 1) = 0 := by
      rw [mul_sub, h1, mul_one, sub_self]
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hne
    · exact sub_eq_zero.1 h
  -- untwist
  obtain ⟨Θ, hΘc, hΘi, hΘim, hΘ0, hΘ1⟩ := Circle.exists_untwist θ hdeg
  have hG'c : ContinuousOn (fun z => Θ (G z)) A₀ := hΘc.comp hGc hGA
  have hG'i : InjOn (fun z => Θ (G z)) A₀ := fun z hz z' hz' h =>
    hGi hz hz' (hΘi (hGA z hz) (hGA z' hz') h)
  have hG'im : (fun z => Θ (G z)) '' A₀ = univ ×ˢ Icc (0 : ℝ) 1 := by
    rw [← image_image Θ G, hGim, hΘim]
  have hG'A : ∀ z ∈ A₀, Θ (G z) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun z hz =>
    hG'im ▸ mem_image_of_mem (fun z => Θ (G z)) hz
  have hG'0 : ∀ ζ, Θ (G (c ζ)) = (ζ, 0) := fun ζ => by rw [hGγ, hΘ0]
  have hG'1 : ∀ ζ, Θ (G (dilate 1 (c ζ))) = (ζ, 1) := fun ζ => by rw [hθG', hΘ1]
  -- the two quotient maps of the fundamental annulus onto the torus
  have hF0 : ∀ ζ, ((Θ (G (c ζ))).1, Circle.exp (2 * Real.pi * (Θ (G (c ζ))).2)) =
      ((ζ, 1) : Circle × Circle) := fun ζ => by
    rw [hG'0, mul_zero, Circle.exp_zero]
  have hF1 : ∀ ζ, ((Θ (G (dilate 1 (c ζ)))).1,
      Circle.exp (2 * Real.pi * (Θ (G (dilate 1 (c ζ)))).2)) = ((ζ, 1) : Circle × Circle) :=
    fun ζ => by rw [hG'1, mul_one, Circle.exp_two_pi]
  have key : ∀ z ∈ A₀, ∀ z' ∈ A₀, ∀ n : ℤ, 1 ≤ n → z' = dilate n z →
      ((Θ (G z)).1, Circle.exp (2 * Real.pi * (Θ (G z)).2)) =
        ((Θ (G z')).1, Circle.exp (2 * Real.pi * (Θ (G z')).2)) := by
    intro z hz z' hz' n hn hzz'
    rw [hA₀] at hz hz'
    rw [hzz'] at hz'
    obtain ⟨rfl, ⟨ζ, rfl⟩⟩ := eq_one_of_dilate_mem_annulus hJ h0 hdisj hz hn hz'
    rw [hzz', hF0, hF1]
  obtain ⟨h, hh⟩ := exists_homeomorph_of_fibers (T := Circle × Circle) (T' := Circle × Circle)
    (p := torusCover)
    (F := fun z => ((Θ (G z)).1, Circle.exp (2 * Real.pi * (Θ (G z)).2))) hA₀c
    (continuousOn_torusCover.mono fun z hz => hA₀0 z hz)
    ((continuous_fst.comp_continuousOn hG'c).prodMk (Circle.exp.continuous.comp_continuousOn
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hG'c))))
    (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨z, hz, rfl⟩ := exists_torusCover_eq x
      obtain ⟨n, hn⟩ := exists_dilate_mem_annulus hJ h0 hz
      rw [← hA₀] at hn
      exact ⟨dilate n z, hn, torusCover_dilate n hz⟩)
    (by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨t, ht⟩ := Circle.exp_surjective y.2
      have hmem : ((y.1, Int.fract (t / (2 * Real.pi))) : Circle × ℝ) ∈
          (fun z => Θ (G z)) '' A₀ := by
        rw [hG'im]
        exact ⟨mem_univ _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      obtain ⟨z, hz, hzy⟩ := hmem
      refine ⟨z, hz, ?_⟩
      show ((Θ (G z)).1, Circle.exp (2 * Real.pi * (Θ (G z)).2)) = y
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have h1 : 2 * Real.pi * Int.fract (t / (2 * Real.pi)) =
          t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        rw [← Int.self_sub_floor]
        field_simp
      have hzy' : Θ (G z) = (y.1, Int.fract (t / (2 * Real.pi))) := hzy
      rw [hzy', h1, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, ht])
    (by
      intro z hz z' hz'
      constructor
      · intro hzz'
        obtain ⟨n, hn⟩ := exists_dilate_eq_of_torusCover_eq (hA₀0 z hz) (hA₀0 z' hz') hzz'
        rcases lt_trichotomy n 0 with hneg | rfl | hpos
        · have h1 : z = dilate (-n) z' := by
            rw [hn, ← dilate_add, neg_add_cancel, dilate_zero]
          exact (key z' hz' z hz (-n) (le_neg_iff_add_nonpos_left.2 (Int.add_one_le_of_lt hneg))
              h1).symm
        · rw [hn, dilate_zero]
        · exact key z hz z' hz' n (Int.le_of_lt_add_one (lt_add_of_pos_left _ hpos)) hn
      · intro hzz'
        have hzz'' : ((Θ (G z)).1, Circle.exp (2 * Real.pi * (Θ (G z)).2)) =
            ((Θ (G z')).1, Circle.exp (2 * Real.pi * (Θ (G z')).2)) := hzz'
        have h1 : (Θ (G z)).1 = (Θ (G z')).1 := (Prod.mk.inj hzz'').1
        have h3 : Circle.exp (2 * Real.pi * (Θ (G z)).2) =
            Circle.exp (2 * Real.pi * (Θ (G z')).2) := (Prod.mk.inj hzz'').2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
        have hs := (hG'A z hz).2
        have hs' := (hG'A z' hz').2
        have hpi : 0 < 2 * Real.pi := by positivity
        have hm' : (Θ (G z)).2 = (Θ (G z')).2 + m := by
          have h4 : 2 * Real.pi * (Θ (G z)).2 = 2 * Real.pi * ((Θ (G z')).2 + m) := by
            rw [hm]
            ring
          exact mul_left_cancel₀ hpi.ne' h4
        have hmle : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
        have hmge : (-1 : ℝ) ≤ m := by linarith [hs.1, hs'.2]
        have hmle' : m ≤ 1 := by exact_mod_cast hmle
        have hmge' : -1 ≤ m := by exact_mod_cast hmge
        have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · -- `z` is on the inner curve and `z'` on the outer one
          have e1 : (Θ (G z)).2 = 0 := by
            push_cast at hm'
            linarith [hs.1, hs'.2]
          have e2 : (Θ (G z')).2 = 1 := by
            push_cast at hm'
            linarith [hs.1, hs'.2]
          have hz1 : z = c (Θ (G z)).1 := hG'i hz (hcA _) (by
            show Θ (G z) = Θ (G (c (Θ (G z)).1))
            rw [hG'0]
            exact Prod.ext rfl e1)
          have hz2 : z' = dilate 1 (c (Θ (G z)).1) := hG'i hz' (hdA _) (by
            show Θ (G z') = Θ (G (dilate 1 (c (Θ (G z)).1)))
            rw [hG'1]
            exact Prod.ext h1.symm e2)
          rw [hz2, torusCover_dilate 1 (hc0 _), ← hz1]
        · have e : Θ (G z) = Θ (G z') := Prod.ext h1 (by
            push_cast at hm'
            linarith)
          rw [hG'i hz hz' e]
        · have e1 : (Θ (G z)).2 = 1 := by
            push_cast at hm'
            linarith [hs.2, hs'.1]
          have e2 : (Θ (G z')).2 = 0 := by
            push_cast at hm'
            linarith [hs.2, hs'.1]
          have hz1 : z' = c (Θ (G z')).1 := hG'i hz' (hcA _) (by
            show Θ (G z') = Θ (G (c (Θ (G z')).1))
            rw [hG'0]
            exact Prod.ext rfl e2)
          have hz2 : z = dilate 1 (c (Θ (G z')).1) := hG'i hz (hdA _) (by
            show Θ (G z) = Θ (G (dilate 1 (c (Θ (G z')).1)))
            rw [hG'1]
            exact Prod.ext h1 e1)
          rw [hz2, torusCover_dilate 1 (hc0 _), ← hz1])
  refine ⟨h, fun ζ => ?_⟩
  rw [← hcγ, hh _ (hcA ζ)]
  exact hF0 ζ

/-- **Change of coordinates on the torus.** Every simple closed curve `γ` on the torus that is
not null-homotopic is the image of the standard curve `ζ ↦ (ζ, 1)` under a homeomorphism of the
torus, parametrisation included. -/
theorem exists_homeomorph_torus_meridian {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ)
    (hess : ¬ (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) :
    ∃ h : Circle × Circle ≃ₜ Circle × Circle, ∀ ζ, h (ζ, 1) = γ ζ := by
  obtain ⟨A, φ, hφ, hA⟩ := Circle.exists_homeomorph_torus_snd_eq_exp hγ
  have hγ' : Continuous fun ζ => A (γ ζ) := A.continuous.comp hγ
  have hess' : ¬ (⟨fun ζ => A (γ ζ), hγ'⟩ : C(Circle, Circle × Circle)).Nullhomotopic := by
    intro hnull
    apply hess
    have h1 := hnull.comp_right (A.symm : C(Circle × Circle, Circle × Circle))
    have h2 : (A.symm : C(Circle × Circle, Circle × Circle)).comp
        (⟨fun ζ => A (γ ζ), hγ'⟩ : C(Circle, Circle × Circle)) = ⟨γ, hγ⟩ :=
      ContinuousMap.ext fun ζ => A.symm_apply_apply (γ ζ)
    rwa [h2] at h1
  obtain ⟨h', hh'⟩ := exists_homeomorph_torus_of_snd_eq_exp hγ' (A.injective.comp hinj) hess'
    hφ hA
  refine ⟨(A.trans h').symm, fun ζ => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  exact (hh' ζ).symm

/-- **Change of coordinates on the torus**, for the curve as a set: the image of a simple closed
curve on the torus that is not null-homotopic is the image of the circle `Circle × {1}` under a
homeomorphism of the torus. -/
theorem exists_homeomorph_torus_image_meridian {γ : Circle → Circle × Circle} (hγ : Continuous γ)
    (hinj : Function.Injective γ)
    (hess : ¬ (⟨γ, hγ⟩ : C(Circle, Circle × Circle)).Nullhomotopic) :
    ∃ h : Circle × Circle ≃ₜ Circle × Circle, h '' (univ ×ˢ {1}) = range γ := by
  obtain ⟨h, hh⟩ := exists_homeomorph_torus_meridian hγ hinj hess
  refine ⟨h, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨ζ, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_singleton_iff] at hw
    subst hw
    exact ⟨ζ, (hh ζ).symm⟩
  · rintro _ ⟨ζ, rfl⟩
    exact ⟨(ζ, 1), ⟨mem_univ _, rfl⟩, hh ζ⟩

end Straighten

end Jordan
