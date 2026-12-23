import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspLattice
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelAtlas
import Canon.Lemmas.Hyperbolic.PinchedFilling.Transitions
import Canon.Lemmas.Hyperbolic.PinchedFilling.TubeTransitions

/-!
# The changes of parameter of the model of a filled manifold

Let `D` be filling data for a complete hyperbolic structure `S`, and `D.Model` the model of the
filled manifold.  The model is covered by parametrisations of three kinds
(`Canon/Lemmas/Hyperbolic/PinchedFilling/ModelParam.lean`): `D.paramThick` for the thick part,
`D.paramTube i` for the tube of the `i`-th filled cusp and `D.paramCore i` for the core of the
`i`-th solid torus.  The first and the last carry the hyperbolic metric `dr² + e^{2r} (dx² + dy²)`
of horospherical coordinates, the tube of the `i`-th cusp the metric
`dr² + c² tubeF ρ (r)² dx² + c² tubeH ρ (r)² dy²` with `c` the angular scale of the cusp.

This file shows that two parametrisations that take the same value at two points are related,
near the first point, by a smooth change of parameter that sends the first point to the second,
commutes with the parametrisations and pulls the metric of the second back to the metric of the
first (`Riemannian.PullsBackNear`): one statement for each ordered pair of kinds,
`exists_transition_paramThick_paramThick`, …, `exists_transition_paramCore_paramCore`.  The
thick part and the cores of the solid tori do not meet (`paramThick_ne_inr`).  Together these
give the compatibility of the family of all the parametrisations
(`Canon/Lemmas/Hyperbolic/PinchedFilling/ModelAtlas.lean`) with its metrics:
`exists_atlasTransition`.

The changes of parameter are: isometries of hyperbolic space between thick part and thick part
and between core and core; the affine map of the cusp followed by an isometry between tube and
thick part, where the metric of the tube is that of the cusp (`ρ + 1 ≤ R₁`, the radius of the
seam); translations by the periods between tube and tube; Fermi coordinates followed by an
isometry between tube and core, where the metric of the tube is hyperbolic (radius less than
`ρ`).
-/

open scoped Topology ContDiff
open Riemannian Set Metric

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace CuspChart

variable (C : S.CuspChart)

/-- The point of the cusp of height `e^{R - r}` over the point of the torus with the angles of
`(r, x, y)` is the class of the point with horospherical coordinates `cuspAffine ê R (r, x, y)`
in the coordinate of the cusp. -/
theorem proj_cuspAffine_eq_apply (R : ℝ) {y : E3} (hy : y 0 ≤ R) :
    S.proj (C.g • UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine C.dir R y)) =
      C.E ((C.angles y).1, (C.angles y).2,
        ⟨Real.exp (R - y 0), mem_Ici.2 (Real.one_le_exp (sub_nonneg.2 hy))⟩) := by
  rw [C.apply_angles, PinchedFilling.horo_symm_cuspAffine]

/-- Two points at the same distance from the core over the same point of the torus differ by a
period of the tube. -/
theorem exists_int_of_angles_eq {y y' : E3} (h0 : y' 0 = y 0) (h : C.angles y = C.angles y') :
    ∃ m n : ℤ, y' 1 = y 1 + m * ‖C.w‖ + n * C.shear ∧ y' 2 = y 2 + n * C.width := by
  refine (PinchedFilling.exists_int_of_proj_cuspAffine_eq C C.w_eq C.v_eq (y 0) le_rfl h0.le
    ?_).2
  rw [C.proj_cuspAffine_eq_apply (y 0) le_rfl, C.proj_cuspAffine_eq_apply (y 0) h0.le, h]
  congr 3
  exact Subtype.ext (show Real.exp (y 0 - y 0) = Real.exp (y 0 - y' 0) by rw [h0])

/-- The point of the torus under a point of the tube does not change under the periods of the
tube. -/
theorem angles_add (m n : ℤ) (y : E3) :
    C.angles (y + !₂[0, m * ‖C.w‖ + n * C.shear, n * C.width]) = C.angles y := by
  have hs0 : (y + !₂[0, m * ‖C.w‖ + n * C.shear, n * C.width]) 0 = y 0 := by simp
  have h := PinchedFilling.proj_cuspAffine_add C C.w_eq C.v_eq (y 0) m n le_rfl
  rw [C.proj_cuspAffine_eq_apply (y 0) hs0.le, C.proj_cuspAffine_eq_apply (y 0) le_rfl] at h
  have h' := C.isClosedEmbedding.injective h
  rw [Prod.mk.injEq, Prod.mk.injEq] at h'
  exact Prod.ext h'.1 h'.2.1

end CuspChart

namespace FillingData

variable {ι : Type} (D : S.FillingData ι)

/-! ### The seam -/

/-- A point of the core at height `2` that the gluing identifies with a point of the `i`-th
solid torus lies on the torus of height `2` of the `i`-th cusp, and the point of the solid torus
on its boundary. -/
theorem exists_of_inl_eq_inr {x : D.core 2} {i : ι} {q : closedBall (0 : ℂ) 1 × Circle}
    (h : GluedSpace.inl D.seamCore seamTorus x = GluedSpace.inr D.seamCore seamTorus (i, q)) :
    (∃ u : Circle × Circle, (x : X) = (D.chart i).E (u.1, u.2, rayTwo)) ∧ ‖(q.1 : ℂ)‖ = 1 := by
  obtain ⟨p, hx, hq⟩ := (GluedSpace.inl_eq_inr_iff D.seamCore_injective seamTorus_injective).1 h
  rw [seamTorus, Prod.mk.injEq] at hq
  obtain ⟨rfl, hq⟩ := hq
  refine ⟨⟨p.2, ?_⟩, ?_⟩
  · rw [hx]
    rfl
  · have : q ∈ range Manifold3.torusToSolidTorus := ⟨p.2, hq.symm⟩
    rw [Manifold3.range_torusToSolidTorus] at this
    exact this

/-- The thick part does not meet the solid tori: over its domain, the parametrisation of the
thick part takes no value in a solid torus. -/
theorem paramThick_ne_inr {y : E3} (hy : y ∈ D.domThick) (i : ι)
    (q : closedBall (0 : ℂ) 1 × Circle) :
    D.paramThick y ≠ GluedSpace.inr D.seamCore seamTorus (i, q) := by
  intro h
  rw [D.paramThick_of_mem (D.thick_subset_core hy)] at h
  obtain ⟨⟨u, hu⟩, -⟩ := D.exists_of_inl_eq_inr h
  exact hy i ⟨_, (show (2 : ℝ) ≤ _ from le_refl 2), hu.symm⟩

/-- Strictly inside the seam the parametrisation of the tube takes no value in the core at
height `2`. -/
theorem paramTube_ne_inl {i : ι} (hR : 0 < (D.chart i).seamRadius) {y : E3} (hy0 : 0 ≤ y 0)
    (hy : y 0 < (D.chart i).seamRadius) (x : D.core 2) :
    D.paramTube i y ≠ GluedSpace.inl D.seamCore seamTorus x := by
  intro h
  rw [D.paramTube_of_le hy.le] at h
  have h1 := (D.exists_of_inl_eq_inr h.symm).2
  rw [Tube.norm_polar_fst hR ⟨hy0, hy.le⟩, div_eq_one_iff_eq hR.ne'] at h1
  exact hy.ne h1

/-- The parametrisation of the core of a solid torus takes no value in the core at height
`2`. -/
theorem paramCore_ne_inl {i : ι} (hR : 0 < (D.chart i).seamRadius) {ρ : ℝ}
    (hρ : ρ ≤ (D.chart i).seamRadius) {y : E3} (hy : y ∈ PinchedFilling.domCore ρ)
    (x : D.core 2) : D.paramCore i y ≠ GluedSpace.inl D.seamCore seamTorus x := by
  intro h
  have hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ <
      (D.chart i).seamRadius := lt_of_lt_of_le hy hρ
  have h1 := (D.exists_of_inl_eq_inr h.symm).2
  rw [Tube.norm_core_fst hR hy'.le, div_eq_one_iff_eq hR.ne'] at h1
  exact hy'.ne h1

/-! ### The fibres of the parametrisations -/

/-- A point of the thick part and a point of the tube of the `i`-th cusp with the same image in
the model: the point of the tube lies strictly outside the seam, and the two points have the
same projection to the manifold. -/
theorem proj_eq_of_paramThick_eq_paramTube {i : ι} (hR : 0 < (D.chart i).seamRadius) {y y' : E3}
    (hy : y ∈ D.domThick) (hy' : y' ∈ D.domTube i) (h : D.paramThick y = D.paramTube i y') :
    (D.chart i).seamRadius < y' 0 ∧ S.proj (UpperHalfSpace.horo.symm y) =
      S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
        (PinchedFilling.cuspAffine (D.chart i).dir (D.chart i).outerRadius y')) := by
  have hmem := D.thick_subset_core hy
  have hge : (D.chart i).seamRadius ≤ y' 0 := by
    by_contra hlt
    exact D.paramTube_ne_inl hR hy'.1.le (not_le.1 hlt) _
      (h.symm.trans (D.paramThick_of_mem hmem))
  rw [D.paramThick_of_mem hmem, D.paramTube_eq_inl_proj hR hge hy'.2.le] at h
  have hproj : S.proj (UpperHalfSpace.horo.symm y) =
      S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
        (PinchedFilling.cuspAffine (D.chart i).dir (D.chart i).outerRadius y')) :=
    congrArg Subtype.val
      (GluedSpace.inl_injective D.seamCore_injective seamTorus_injective h)
  refine ⟨lt_of_not_ge fun hle => hy i ?_, hproj⟩
  rw [hproj, (D.chart i).proj_cuspAffine_eq_apply _ hy'.2.le]
  refine ⟨_, ?_, rfl⟩
  change (2 : ℝ) ≤ Real.exp ((D.chart i).outerRadius - y' 0)
  rw [← (D.chart i).exp_outerRadius_sub_seamRadius]
  exact Real.exp_le_exp.2 (by linarith)

/-- Two points of the tubes of the `i`-th and of the `j`-th cusp with the same image in the
model: the cusps are the same, the points are at the same distance from the core, and their
other two coordinates differ by a period of the tube. -/
theorem eq_of_paramTube_eq_paramTube [TopologicalSpace ι] [DiscreteTopology ι] {i j : ι}
    (hRi : 0 < (D.chart i).seamRadius) (hRj : 0 < (D.chart j).seamRadius) {y y' : E3}
    (hy : y ∈ D.domTube i) (hy' : y' ∈ D.domTube j) (h : D.paramTube i y = D.paramTube j y') :
    i = j ∧ y' 0 = y 0 ∧ ∃ m n : ℤ,
      y' 1 = y 1 + m * ‖(D.chart i).w‖ + n * (D.chart i).shear ∧
        y' 2 = y 2 + n * (D.chart i).width := by
  rw [D.paramTube_eq_seamChart hRi hy, D.paramTube_eq_seamChart hRj hy'] at h
  have h' := D.isOpenEmbedding_seamChart.injective h
  rw [Prod.mk.injEq, Prod.mk.injEq] at h'
  obtain ⟨hs, rfl, ha⟩ := h'
  have h0 : y' 0 = y 0 := by
    have hlt : y 0 < (D.chart i).seamRadius + Real.log 2 := (D.chart i).outerRadius_eq ▸ hy.2
    have hlt' : y' 0 < (D.chart i).seamRadius + Real.log 2 := (D.chart i).outerRadius_eq ▸ hy'.2
    rw [← PinchedFilling.seamRadius_seamCoord hRi hy'.1 hlt', ← hs,
      PinchedFilling.seamRadius_seamCoord hRi hy.1 hlt]
  exact ⟨rfl, h0, (D.chart i).exists_int_of_angles_eq h0 ha⟩

/-- The parametrisation of the tube of a cusp is invariant under the periods of the tube. -/
theorem paramTube_add {i : ι} (hR : 0 < (D.chart i).seamRadius) (m n : ℤ) {z : E3}
    (hz : z ∈ D.domTube i) :
    D.paramTube i (z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
      n * (D.chart i).width]) = D.paramTube i z := by
  have hs0 : (z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
      n * (D.chart i).width]) 0 = z 0 := by simp
  have hz' : z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear, n * (D.chart i).width] ∈
      D.domTube i := ⟨hs0.symm ▸ hz.1, hs0.trans_lt hz.2⟩
  rw [D.paramTube_eq_seamChart hR hz, D.paramTube_eq_seamChart hR hz', (D.chart i).angles_add,
    hs0]

/-- A point of the tube of the `i`-th cusp and a point of the core of the `j`-th solid torus
with the same image in the model: the cusps are the same, the point of the tube lies at
distance less than `ρ` from the core, and the two points have the same image in the solid
torus. -/
theorem polar_eq_core_of_paramTube_eq_paramCore {i j : ι} (hRi : 0 < (D.chart i).seamRadius)
    (hRj : 0 < (D.chart j).seamRadius) {ρ : ℝ} (hρ : ρ ≤ (D.chart j).seamRadius) {y y' : E3}
    (hy : y ∈ D.domTube i) (hy' : y' ∈ PinchedFilling.domCore ρ)
    (h : D.paramTube i y = D.paramCore j y') :
    i = j ∧ y 0 < ρ ∧
      Tube.polar (D.chart i).seamRadius (D.chart i).scale (D.chart i).shear (D.chart i).width y =
        Tube.core (D.chart i).seamRadius (D.chart i).scale (D.chart i).shear (D.chart i).width
          (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y')) := by
  have h1 : y 0 < (D.chart i).seamRadius := by
    by_contra hge
    rw [D.paramTube_eq_inl_proj hRi (not_lt.1 hge) hy.2.le] at h
    exact D.paramCore_ne_inl hRj hρ hy' _ h.symm
  rw [D.paramTube_of_le h1.le, paramCore] at h
  have h' := GluedSpace.inr_injective D.seamCore_injective seamTorus_injective h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_, h'⟩
  have hn := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖) h'
  rw [Tube.norm_polar_fst hRi ⟨hy.1.le, h1.le⟩,
    Tube.norm_core_fst hRi (lt_of_lt_of_le hy' hρ).le, div_left_inj' hRi.ne'] at hn
  rw [hn]
  exact hy'

/-! ### The changes of parameter -/

/-- **Thick part to thick part.**  Two points of the domain of the parametrisation of the thick
part with the same image in the model are related by a smooth change of parameter that preserves
the hyperbolic metric. -/
theorem exists_transition_paramThick_paramThick [Finite ι] {y y' : E3}
    (hy : y ∈ D.domThick) (hy' : y' ∈ D.domThick) (h : D.paramThick y = D.paramThick y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramThick (τ z) = D.paramThick z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) τ y := by
  rw [D.paramThick_of_mem (D.thick_subset_core hy),
    D.paramThick_of_mem (D.thick_subset_core hy')] at h
  have hproj : S.proj (UpperHalfSpace.horo.symm y) = S.proj (UpperHalfSpace.horo.symm y') :=
    congrArg Subtype.val (GluedSpace.inl_injective D.seamCore_injective seamTorus_injective h)
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := PinchedFilling.exists_transition_horo S hproj
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, hτm y⟩
  filter_upwards [D.isOpen_domThick.mem_nhds hy] with z hz
  have hmem := D.thick_subset_core hz
  rw [D.paramThick_of_mem hmem, D.paramThick_of_mem ((hτp z).symm ▸ hmem)]
  congr 1
  exact Subtype.ext (hτp z)

/-- **Thick part to tube.**  A point of the thick part and a point of the tube of a cusp with
the same image in the model are related by a smooth change of parameter that pulls the metric of
the tube back to the hyperbolic metric, provided that the metric of the tube is that of the cusp
outside the seam. -/
theorem exists_transition_paramThick_paramTube {i : ι} (hR : 0 < (D.chart i).seamRadius)
    {ρ : ℝ} (hρ : ρ + 1 ≤ (D.chart i).seamRadius) {y y' : E3} (hy : y ∈ D.domThick)
    (hy' : y' ∈ D.domTube i) (h : D.paramThick y = D.paramTube i y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramTube i (τ z) = D.paramThick z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp)
        (warpedMetric (fun r => (D.chart i).scale * tubeF ρ r)
          fun r => (D.chart i).scale * tubeH ρ r) τ y := by
  obtain ⟨hlt, hproj⟩ := D.proj_eq_of_paramThick_eq_paramTube hR hy hy' h
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := PinchedFilling.exists_transition_horo_cuspAffine S
    (D.chart i).g (D.chart i).norm_dir ρ (D.chart i).scale_eq hproj
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, hτm y (by rw [hτy]; linarith)⟩
  have hopen : IsOpen {z : E3 | (D.chart i).seamRadius < z 0 ∧ z 0 < (D.chart i).outerRadius} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hτ.continuous.continuousAt.eventually_mem
    (hopen.mem_nhds (by rw [hτy]; exact ⟨hlt, hy'.2⟩))] with z hz
  have hmem := D.proj_cuspAffine_mem_core hz.1.le hz.2.le
  rw [D.paramTube_eq_inl_proj hR hz.1.le hz.2.le, D.paramThick_of_mem ((hτp z) ▸ hmem)]
  congr 1
  exact Subtype.ext (hτp z)

/-- **Tube to thick part.**  A point of the tube of a cusp and a point of the thick part with
the same image in the model are related by a smooth change of parameter that pulls the
hyperbolic metric back to the metric of the tube, provided that the metric of the tube is that
of the cusp outside the seam. -/
theorem exists_transition_paramTube_paramThick {i : ι} (hR : 0 < (D.chart i).seamRadius)
    {ρ : ℝ} (hρ : ρ + 1 ≤ (D.chart i).seamRadius) {y y' : E3} (hy : y ∈ D.domTube i)
    (hy' : y' ∈ D.domThick) (h : D.paramTube i y = D.paramThick y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramThick (τ z) = D.paramTube i z) ∧
      PullsBackNear (warpedMetric (fun r => (D.chart i).scale * tubeF ρ r)
        fun r => (D.chart i).scale * tubeH ρ r) (warpedMetric Real.exp Real.exp) τ y := by
  obtain ⟨hlt, hproj⟩ := D.proj_eq_of_paramThick_eq_paramTube hR hy' hy h.symm
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := PinchedFilling.exists_transition_cuspAffine_horo S
    (D.chart i).g (D.chart i).norm_dir ρ (D.chart i).scale_eq hproj.symm
  refine ⟨τ, hτ.contDiffAt, hτy, ?_, hτm y (by linarith)⟩
  have hopen : IsOpen {z : E3 | (D.chart i).seamRadius < z 0 ∧ z 0 < (D.chart i).outerRadius} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hlt, hy.2⟩] with z hz
  have hmem := D.proj_cuspAffine_mem_core hz.1.le hz.2.le
  rw [D.paramTube_eq_inl_proj hR hz.1.le hz.2.le, D.paramThick_of_mem ((hτp z).symm ▸ hmem)]
  congr 1
  exact Subtype.ext (hτp z)

/-- **Tube to tube.**  Two points of the tubes of two cusps with the same image in the model
lie in the tube of one cusp and are related by a translation by a period of the tube, which
preserves the metric of the tube. -/
theorem exists_transition_paramTube_paramTube [TopologicalSpace ι] [DiscreteTopology ι]
    {i j : ι} (hRi : 0 < (D.chart i).seamRadius) (hRj : 0 < (D.chart j).seamRadius) (ρ : ℝ)
    {y y' : E3} (hy : y ∈ D.domTube i) (hy' : y' ∈ D.domTube j)
    (h : D.paramTube i y = D.paramTube j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramTube j (τ z) = D.paramTube i z) ∧
      PullsBackNear (warpedMetric (fun r => (D.chart i).scale * tubeF ρ r)
          fun r => (D.chart i).scale * tubeH ρ r)
        (warpedMetric (fun r => (D.chart j).scale * tubeF ρ r)
          fun r => (D.chart j).scale * tubeH ρ r) τ y := by
  obtain ⟨rfl, h0, m, n, hm, hn⟩ := D.eq_of_paramTube_eq_paramTube hRi hRj hy hy' h
  refine ⟨fun z => z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
    n * (D.chart i).width], (contDiff_id.add contDiff_const).contDiffAt, ?_, ?_,
    PinchedFilling.pullsBackNear_add_const _ _ (by simp) y⟩
  · ext k
    fin_cases k
    · simp [h0]
    · simp [hm]
      ring
    · simp [hn]
  · filter_upwards [(D.isOpen_domTube i).mem_nhds hy] with z hz
    exact D.paramTube_add hRi m n hz

/-- **Tube to core.**  A point of the tube of a cusp and a point of the core of a solid torus
with the same image in the model are related by a smooth change of parameter that pulls the
hyperbolic metric back to the metric of the tube, provided that the metric of the tube is
hyperbolic on the core. -/
theorem exists_transition_paramTube_paramCore {i j : ι} (hRi : 0 < (D.chart i).seamRadius)
    (hRj : 0 < (D.chart j).seamRadius) {ρ ρ' : ℝ} (hρ' : ρ' ≤ ρ)
    (hρ : ρ' ≤ (D.chart j).seamRadius) {y y' : E3} (hy : y ∈ D.domTube i)
    (hy' : y' ∈ PinchedFilling.domCore ρ') (h : D.paramTube i y = D.paramCore j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramCore j (τ z) = D.paramTube i z) ∧
      PullsBackNear (warpedMetric (fun r => (D.chart i).scale * tubeF ρ r)
        fun r => (D.chart i).scale * tubeH ρ r) (warpedMetric Real.exp Real.exp) τ y := by
  obtain ⟨rfl, hlt, heq⟩ := D.polar_eq_core_of_paramTube_eq_paramCore hRi hRj hρ hy hy' h
  have hyR : y 0 < (D.chart i).seamRadius := lt_of_lt_of_le hlt hρ
  obtain ⟨T, hT, hTy, hTp, -, hTm⟩ := PinchedFilling.exists_transition_polar_core (ρ := ρ) hRi
    (D.chart i).scale_pos (D.chart i).width_ne_zero hy.1 hyR (lt_of_lt_of_le hy' hρ) heq
  refine ⟨T, hT.contDiffAt, hTy, ?_, hTm y (lt_of_lt_of_le hlt hρ')⟩
  have hopen : IsOpen {z : E3 | 0 < z 0 ∧ z 0 < (D.chart i).seamRadius} :=
    (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_lt (coord 0).continuous continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hy.1, hyR⟩] with z hz
  rw [D.paramTube_of_le hz.2.le, paramCore, hTp z hz.1]

/-- **Core to tube.**  A point of the core of a solid torus and a point of the tube of a cusp
with the same image in the model are related by a smooth change of parameter that pulls the
metric of the tube back to the hyperbolic metric, provided that the metric of the tube is
hyperbolic on the core. -/
theorem exists_transition_paramCore_paramTube {i j : ι} (hRi : 0 < (D.chart i).seamRadius)
    (hRj : 0 < (D.chart j).seamRadius) {ρ ρ' : ℝ} (hρ' : ρ' ≤ ρ)
    (hρ : ρ' ≤ (D.chart i).seamRadius) {y y' : E3} (hy : y ∈ PinchedFilling.domCore ρ')
    (hy' : y' ∈ D.domTube j) (h : D.paramCore i y = D.paramTube j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramTube j (τ z) = D.paramCore i z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp)
        (warpedMetric (fun r => (D.chart j).scale * tubeF ρ r)
          fun r => (D.chart j).scale * tubeH ρ r) τ y := by
  obtain ⟨rfl, hlt, heq⟩ := D.polar_eq_core_of_paramTube_eq_paramCore hRj hRi hρ hy' hy h.symm
  have hyR : y' 0 < (D.chart j).seamRadius := lt_of_lt_of_le hlt hρ
  obtain ⟨σ, hσ, hσy, hσp, hσm⟩ := PinchedFilling.exists_transition_core_polar (ρ := ρ) hRj
    (D.chart j).scale_pos (D.chart j).width_ne_zero hy'.1 hyR (lt_of_lt_of_le hlt hρ')
    (lt_of_lt_of_le hy hρ) heq.symm
  refine ⟨σ, hσ, hσy, ?_, hσm⟩
  have hopen : IsOpen {z : E3 | z 0 < (D.chart j).seamRadius} :=
    isOpen_lt (coord 0).continuous continuous_const
  filter_upwards [hσp, hσ.continuousAt.eventually_mem
    (hopen.mem_nhds (by rw [hσy]; exact hyR))] with z hz hz1
  rw [D.paramTube_of_le (le_of_lt hz1), hz, paramCore]

/-- **Core to core.**  Two points of the cores of two solid tori with the same image in the
model lie in the core of one solid torus and are related by a smooth change of parameter that
preserves the hyperbolic metric. -/
theorem exists_transition_paramCore_paramCore {i j : ι} (hR : 0 < (D.chart i).seamRadius)
    {ρ : ℝ} (hρ : ρ ≤ (D.chart i).seamRadius) {y y' : E3} (hy : y ∈ PinchedFilling.domCore ρ)
    (hy' : y' ∈ PinchedFilling.domCore ρ) (h : D.paramCore i y = D.paramCore j y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.paramCore j (τ z) = D.paramCore i z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) τ y := by
  have h' := GluedSpace.inr_injective D.seamCore_injective seamTorus_injective h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  obtain ⟨T, hT, hTy, hTp, -, hTm⟩ := PinchedFilling.exists_transition_core_core hR
    (D.chart i).scale_pos (D.chart i).width_ne_zero (lt_of_lt_of_le hy hρ)
    (lt_of_lt_of_le hy' hρ) h'
  exact ⟨T, hT.contDiffAt, hTy, Filter.Eventually.of_forall fun z => by
    rw [paramCore, paramCore, hTp z], hTm y⟩

/-- **The changes of parameter of the model.**  Let the radius `ρ` be positive and let the
seam of every filled cusp lie at distance at least `ρ + 1` from the core.  If two
parametrisations of the family take the same value at points `y` and `y'` of their domains,
then a smooth change of parameter sends `y` to `y'`, commutes with the two parametrisations
near `y`, and pulls the metric of the second back to the metric of the first. -/
theorem exists_atlasTransition [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] {ρ : ℝ}
    (hρ : 0 < ρ) (hR : ∀ i, ρ + 1 ≤ (D.chart i).seamRadius) (a b : Unit ⊕ (ι ⊕ ι)) {y y' : E3}
    (hy : y ∈ D.atlasDom ρ a) (hy' : y' ∈ D.atlasDom ρ b)
    (h : D.atlasParam a y = D.atlasParam b y') :
    ∃ τ : E3 → E3, ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧
      (∀ᶠ z in 𝓝 y, D.atlasParam b (τ z) = D.atlasParam a z) ∧
      PullsBackNear (D.atlasMetric ρ a) (D.atlasMetric ρ b) τ y := by
  have hR' : ∀ i, 0 < (D.chart i).seamRadius := fun i => by linarith [hR i]
  have hρR : ∀ i, ρ ≤ (D.chart i).seamRadius := fun i => by linarith [hR i]
  rcases a with _ | i | i <;> rcases b with _ | j | j
  · exact D.exists_transition_paramThick_paramThick hy hy' h
  · exact D.exists_transition_paramThick_paramTube (hR' j) (hR j) hy hy' h
  · exact (D.paramThick_ne_inr hy j _ h).elim
  · exact D.exists_transition_paramTube_paramThick (hR' i) (hR i) hy hy' h
  · exact D.exists_transition_paramTube_paramTube (hR' i) (hR' j) ρ hy hy' h
  · exact D.exists_transition_paramTube_paramCore (hR' i) (hR' j) le_rfl (hρR j) hy hy' h
  · exact (D.paramThick_ne_inr hy' i _ h.symm).elim
  · exact D.exists_transition_paramCore_paramTube (hR' i) (hR' j) le_rfl (hρR i) hy hy' h
  · exact D.exists_transition_paramCore_paramCore (hR' i) (hρR i) hy hy' h

end FillingData

end CompleteStructure

end Hyperbolic
