/-
The traces along triangles are affine functions of the determinant of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Values

/-!
# The traces along triangles as functions of three values

On a surface of genus two the trace of `S(p, q) S(q, r) S(r, p)` is an affine function of three
values of the determinant of the Szegő kernel, with coefficients that do not depend on the
representation.

## Main results

* `FurtherTheory.Faithful.Szego.exists_trace_eq_add_sum`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q r z : ℂ}

/-- The trace along a triangle changes its sign with the orientation. -/
theorem trace_triangle_swap (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) :
    Matrix.trace (triangle S r p q) = -Matrix.trace (triangle S p r q) := by
  rw [triangle, triangle, hS.swap h hfree hq hr, hS.swap h hfree hp hq, hS.swap h hfree hr hp]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

/-- The determinant of a difference. -/
theorem trace_mul_adjugate (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (x * y.adjugate) = x.det + y.det - (x - y).det := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.det_fin_two]
  ring

/-- The pole and the constant term of the trace along a triangle at the first point. -/
theorem tendsto_trace_triangle (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p) :
    Tendsto (fun q => Matrix.trace (triangle S p r q) -
      ((S q r).det + (S p r).det) / (q - p)) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨B, hB, hB0, hBS⟩ := exists_constantTerm hS h hfree hp
  have hSr : ∀ i j, AnalyticAt ℂ (fun q => S q r i j) p := hS.analyticAt_left h hp hr hpr
  have h1 : Tendsto (fun q => Matrix.trace (B q * S q r * S r p)) (𝓝[≠] p) (𝓝 0) := by
    have h2 := (analyticAt_linear (analyticAt_mul (N := fun _ => S r p) (analyticAt_mul hB hSr)
      fun _ _ => analyticAt_const) (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).continuousAt.tendsto
    simp only [Matrix.traceLinearMap_apply] at h2
    rw [mul_assoc, mul_swap hS h hfree hp hr, mul_smul_comm, mul_one, Matrix.trace_smul,
      Matrix.trace_fin_two, hB0, add_neg_cancel, smul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 : ∀ i j k l, Tendsto
      (fun q => (S q r i j - S p r i j) * (q - p)⁻¹ * (S q r k l - S p r k l)) (𝓝[≠] p) (𝓝 0) :=
      fun i j k l => by
    have h4 := hasDerivAt_iff_tendsto_slope.1 (hSr i j).differentiableAt.hasDerivAt
    have h5 := ((hSr k l).continuousAt.tendsto.sub_const (S p r k l)).mono_left
      (nhdsWithin_le_nhds (s := {p}ᶜ))
    rw [sub_self] at h5
    have h6 := h4.mul h5
    rw [mul_zero] at h6
    refine h6.congr fun q => ?_
    rw [slope_def_field, div_eq_mul_inv]
  have h7 := h1.add ((h3 0 0 1 1).sub (h3 0 1 1 0)).neg
  rw [sub_zero, neg_zero, add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hBS, self_mem_nhdsWithin] with q hq hne
  have h8 : q - p ≠ 0 := sub_ne_zero.2 hne
  have h9 : Matrix.trace (S q r * S r p) =
      -((S q r).det + (S p r).det - (S q r - S p r).det) := by
    rw [hS.swap h hfree hp hr, mul_neg, Matrix.trace_neg, trace_mul_adjugate]
  rw [triangle, hq, add_mul, add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, one_mul,
    Matrix.trace_smul, h9, Matrix.det_fin_two (S q r - S p r), ← neg_sub q p, inv_neg]
  simp only [Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The slope of a holomorphic function at a zero. -/
private theorem tendsto_div_sub {a : ℂ → ℂ} (ha : AnalyticAt ℂ a p) (h0 : a p = 0) :
    Tendsto (fun q => a q / (q - p)) (𝓝[≠] p) (𝓝 (deriv a p)) := by
  refine (hasDerivAt_iff_tendsto_slope.1 ha.differentiableAt.hasDerivAt).congr fun q => ?_
  rw [slope_def_field, h0, sub_zero]

/-- The constant term of a combination of two traces without poles. -/
private theorem apply_eq_sum (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ} (hx : IsTriple ι x m)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (hne : (S' p r).det ≠ 0) {w : ℂ}
    (hw : Tendsto (fun q => Matrix.trace (triangle S p r q) -
      (S p r).det / (S' p r).det * Matrix.trace (triangle S' p r q)) (𝓝[≠] p) (𝓝 w)) :
    w = ∑ k, (values x S k - values x S' k) * deriv (fun q => m k q * m k r + m k p * m k r -
      m k p * m k r / (S' p r).det * ((S' q r).det + (S' p r).det)) p := by
  have hSp := analyticAt_det (hS'.analyticAt_left h hp hr hpr)
  have hdet := fun q hq hn => det_eq_add_sum hS hS' h hfree hx (z := q) (q := r) hq hr hn
  have ha : ∀ k, Tendsto (fun q => (m k q * m k r + m k p * m k r -
      m k p * m k r / (S' p r).det * ((S' q r).det + (S' p r).det)) / (q - p)) (𝓝[≠] p)
      (𝓝 (deriv (fun q => m k q * m k r + m k p * m k r -
        m k p * m k r / (S' p r).det * ((S' q r).det + (S' p r).det)) p)) := fun k => by
    refine tendsto_div_sub ?_ ?_
    · have := analyticOnNhd_of_mem (hx.mem_differentials k) p hp
      fun_prop
    · field_simp
      ring
  have h1 := (tendsto_trace_triangle hS h hfree hp hr hpr).sub
    ((tendsto_trace_triangle hS' h hfree hp hr hpr).const_mul ((S p r).det / (S' p r).det))
  have h2 := h1.add (tendsto_finsetSum Finset.univ fun k _ =>
    (ha k).const_mul (values x S k - values x S' k))
  rw [mul_zero, sub_zero, zero_add] at h2
  refine tendsto_nhds_unique (hw.congr' ?_) h2
  have hev := eventually_nhdsNE_forall_moebius_ne (F := {r}) h (by simpa using hr) hp
  filter_upwards [hev, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hp),
    self_mem_nhdsWithin] with q hq hqU hne'
  have h3 : q - p ≠ 0 := sub_ne_zero.2 hne'
  rw [hdet q hqU (forall_moebius_ne_comm hqU (by simpa using hq)),
    hdet p hp (forall_moebius_ne_comm hp hpr)]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- **The traces along triangles are affine functions of three values of the determinant**, with
coefficients that do not depend on the representation. -/
theorem exists_trace_eq_add_sum (hS' : IsSzegoKernel ι ρ' S') (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2) {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}
    (hx : IsTriple ι x m) (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hne : (S' p r).det ≠ 0) (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) :
    ∃ T : Fin 3 → ℂ → ℂ, ∀ (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ), IsSzegoKernel ι ρ S → ∀ q ∈ upperHalfPlaneSet,
        (∀ y ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) y ≠ q) →
          Matrix.trace (triangle S p r q) = Matrix.trace (triangle S' p r q) +
            ∑ k, (values x S k - values x S' k) * T k q := by
  have hpr : ∀ γ, moebius (ι γ) r ≠ p := fun γ he => hne (by rw [← he, hS'.orbit γ r hr]; simp)
  have hrp := forall_moebius_ne_comm hp hpr
  obtain ⟨e, he, f, hf, e1, e2, f1, f2, hef⟩ := exists_dualBasis hdim hbase
  refine ⟨fun k q => m k p * m k r / (S' p r).det * Matrix.trace (triangle S' p r q) +
    deriv (fun q => m k q * m k r + m k p * m k r -
      m k p * m k r / (S' p r).det * ((S' q r).det + (S' p r).det)) p * e q -
    deriv (fun q => m k q * m k p + m k r * m k p -
      m k r * m k p / (S' r p).det * ((S' q p).det + (S' r p).det)) r * f q,
    fun ρ S hS q hq hn => ?_⟩
  set c := (S p r).det / (S' p r).det with hc
  obtain ⟨w, hw, hw'⟩ := exists_differential_triangle hS hS' h hfree hp hr hpr
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (-c • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    (by simp [hc]; field_simp; ring)
  simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul, neg_mul,
    ← sub_eq_add_neg] at hw'
  have hwp := apply_eq_sum hS hS' h hfree hx hp hr hpr hne (hw' p hp).1
  have hwr := apply_eq_sum hS hS' h hfree hx hr hp hrp (w := -w r)
    (by rwa [det_comm hS' h hfree hp hr]) (by
      rw [det_comm hS h hfree hp hr, det_comm hS' h hfree hp hr]
      refine (hw' r hr).1.neg.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hr)] with v hv
      rw [trace_triangle_swap hS h hfree hp hr hv, trace_triangle_swap hS' h hfree hp hr hv]
      ring)
  have h1 := (hw' q hq).2 hn
  rw [hef w hw q, hwp, ← neg_neg (w r), hwr] at h1
  have h2 : c = 1 + ∑ k, (values x S k - values x S' k) * (m k p * m k r / (S' p r).det) := by
    rw [hc, det_eq_add_sum hS hS' h hfree hx hp hr hrp]
    simp only [Fin.sum_univ_three]
    field_simp
  rw [h2] at h1
  simp only [Fin.sum_univ_three] at h1 ⊢
  linear_combination -h1

end FurtherTheory.Faithful.Szego
