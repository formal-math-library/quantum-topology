/-
The determinant of the Szegő kernel determines the representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Intertwiner
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Maximum
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Triangle

/-!
# The determinant of the Szegő kernel determines the representation

On a surface of genus two, two representations in `SU(2)` whose Szegő kernels have one determinant
are conjugate.

## Main results

* `FurtherTheory.Faithful.Szego.trace_triangle_eq`: the determinant determines the traces along
  triangles.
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

/-- The square of the part of a matrix without trace. -/
def discriminant (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0

/-- It is the discriminant of the characteristic polynomial. -/
theorem discriminant_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    discriminant M = Matrix.trace M ^ 2 - 4 * M.det := by
  rw [discriminant, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The difference of the diagonal entries. -/
def diagonalPart : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ 0 0 - Matrix.entryLinearMap ℂ ℂ 1 1

/-- The determinant of a triangle. -/
theorem det_triangle (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (p r q : ℂ) :
    (triangle S p r q).det = (S p q).det * (S q r).det * (S r p).det := by
  rw [triangle, Matrix.det_mul, Matrix.det_mul]

/-- The part without trace of a triangle is a holomorphic differential. -/
theorem exists_traceFree (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p) :
    ∃ X : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, (fun q => X q i j) ∈ differentials ι) ∧
      (∀ q, X q 1 1 = -X q 0 0) ∧ ∀ q ∈ upperHalfPlaneSet,
        (∀ i j, Tendsto
          (fun q => (triangle S p r q - (Matrix.trace (triangle S p r q) / 2) • 1) i j)
          (𝓝[≠] q) (𝓝 (X q i j))) ∧
        ((∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
          triangle S p r q = (Matrix.trace (triangle S p r q) / 2) • 1 + X q) := by
  obtain ⟨U, hU, hU'⟩ := exists_differential_triangle hS hS h hfree hp hr hpr
    ((2⁻¹ : ℂ) • diagonalPart) 0 (by simp [diagonalPart])
  obtain ⟨V, hV, hV'⟩ := exists_differential_triangle hS hS h hfree hp hr hpr
    (Matrix.entryLinearMap ℂ ℂ 0 1) 0 (by simp)
  obtain ⟨W, hW, hW'⟩ := exists_differential_triangle hS hS h hfree hp hr hpr
    (Matrix.entryLinearMap ℂ ℂ 1 0) 0 (by simp)
  simp only [diagonalPart, LinearMap.smul_apply, LinearMap.sub_apply, Matrix.entryLinearMap_apply,
    LinearMap.zero_apply, add_zero, smul_eq_mul] at hU' hV' hW'
  refine ⟨fun q => !![U q, V q; W q, -U q], fun i j => ?_, fun q => by simp,
    fun q hq => ⟨fun i j => ?_, fun hn => ?_⟩⟩
  · fin_cases i <;> fin_cases j
    exacts [hU, hV, hW, (differentials ι).neg_mem hU]
  · fin_cases i <;> fin_cases j
    · refine (hU' q hq).1.congr fun q => ?_
      simp [Matrix.trace_fin_two]
      ring
    · refine (hV' q hq).1.congr fun q => ?_
      simp
    · refine (hW' q hq).1.congr fun q => ?_
      simp
    · refine (hU' q hq).1.neg.congr fun q => ?_
      simp [Matrix.trace_fin_two]
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two, (hU' q hq).2 hn, (hV' q hq).2 hn, (hW' q hq).2 hn] <;> ring

/-- A function with a simple pole, multiplied by the distance to the pole. -/
private theorem tendsto_of_pole {a s : ℂ → ℂ} {c x : ℂ} (hs : AnalyticAt ℂ s x)
    (ha : ∀ᶠ q in 𝓝[≠] x, a q = c / (q - x) + s q) :
    Tendsto (fun q => (q - x) * a q) (𝓝[≠] x) (𝓝 c) := by
  have h1 : Tendsto (fun q => c + (q - x) * s q) (𝓝[≠] x) (𝓝 c) := by
    have h0 := hs.continuousAt
    have : ContinuousAt (fun q => c + (q - x) * s q) x := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  refine h1.congr' ?_
  filter_upwards [ha, self_mem_nhdsWithin] with q hq hne
  rw [hq, mul_add, mul_div_cancel₀ _ (sub_ne_zero.2 hne)]

/-- Two functions with the same pole whose squares differ by a bounded function agree at the
pole. -/
private theorem eq_zero_of_sq {a a' : ℂ → ℂ} {c d e x : ℂ} (hc : c ≠ 0)
    (h1 : Tendsto (fun q => (q - x) * a q) (𝓝[≠] x) (𝓝 c))
    (h2 : Tendsto (fun q => (q - x) * a' q) (𝓝[≠] x) (𝓝 c))
    (h3 : Tendsto (fun q => a q - a' q) (𝓝[≠] x) (𝓝 d))
    (h4 : Tendsto (fun q => a q ^ 2 - a' q ^ 2) (𝓝[≠] x) (𝓝 e)) : d = 0 := by
  have h5 : Tendsto (fun q => q - x) (𝓝[≠] x) (𝓝 0) := by
    have : ContinuousAt (fun q => q - x) x := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have h6 := tendsto_nhds_unique ((h1.add h2).mul h3)
    ((h5.mul h4).congr fun q => show (q - x) * (a q ^ 2 - a' q ^ 2) =
      ((q - x) * a q + (q - x) * a' q) * (a q - a' q) by ring)
  rw [zero_mul, ← two_mul] at h6
  exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero two_ne_zero hc)

/-- The discriminant of a triangle has no poles. -/
theorem exists_tendsto_discriminant (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (hq : q ∈ upperHalfPlaneSet) :
    ∃ e, Tendsto (fun q => discriminant (triangle S p r q)) (𝓝[≠] q) (𝓝 e) := by
  obtain ⟨X, -, -, hX⟩ := exists_traceFree hS h hfree hp hr hpr
  have hXq := (hX q hq).1
  refine ⟨_, ((((hXq 0 0).sub (hXq 1 1)).pow 2).add
    (((hXq 0 1).const_mul 4).mul (hXq 1 0))).congr fun q => ?_⟩
  simp [discriminant]

/-- **The determinant determines the traces along triangles.** -/
theorem trace_triangle_eq (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (hdet : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (S z w).det = (S' z w).det)
    (hne : (S p r).det ≠ 0) (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0)
    (hq : q ∈ upperHalfPlaneSet) (hn : ∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) :
    Matrix.trace (triangle S p r q) = Matrix.trace (triangle S' p r q) := by
  obtain ⟨D, hD, hD'⟩ := exists_differential_triangle hS hS' h hfree hp hr hpr
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (-Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    (by simp [hdet p hp r hr])
  simp only [LinearMap.neg_apply, Matrix.traceLinearMap_apply, ← sub_eq_add_neg] at hD'
  have hsq : ∀ x ∈ upperHalfPlaneSet, ∃ e, Tendsto (fun q => Matrix.trace (triangle S p r q) ^ 2 -
      Matrix.trace (triangle S' p r q) ^ 2) (𝓝[≠] x) (𝓝 e) := fun x hx => by
    obtain ⟨e, he⟩ := exists_tendsto_discriminant hS h hfree hp hr hpr hx
    obtain ⟨e', he'⟩ := exists_tendsto_discriminant hS' h hfree hp hr hpr hx
    refine ⟨e - e', (he.sub he').congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with v hv
    rw [discriminant_eq, discriminant_eq, det_triangle, det_triangle, hdet p hp v hv,
      hdet v hv r hr, hdet r hr p hp]
    ring
  have h2 : (S p r).det * Matrix.traceLinearMap (Fin 2) ℂ ℂ 1 ≠ 0 := mul_ne_zero hne (by simp)
  have hDp : D p = 0 := by
    obtain ⟨s, hs, hs1⟩ :=
      exists_pole_triangle hS h hfree hp hr hpr (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    obtain ⟨s', hs', hs1'⟩ :=
      exists_pole_triangle hS' h hfree hp hr hpr (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    obtain ⟨e, he⟩ := hsq p hp
    rw [← hdet p hp r hr] at hs1'
    exact eq_zero_of_sq h2 (tendsto_of_pole hs hs1) (tendsto_of_pole hs' hs1') (hD' p hp).1 he
  have hDr : D r = 0 := by
    obtain ⟨s, hs, hs1⟩ :=
      exists_pole_triangle' hS h hfree hp hr hpr (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    obtain ⟨s', hs', hs1'⟩ :=
      exists_pole_triangle' hS' h hfree hp hr hpr (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    obtain ⟨e, he⟩ := hsq r hr
    rw [← hdet p hp r hr] at hs1'
    exact eq_zero_of_sq (neg_ne_zero.2 h2) (tendsto_of_pole hs hs1) (tendsto_of_pole hs' hs1')
      (hD' r hr).1 he
  have h3 := (hD' q hq).2 hn
  rw [hbase D hD hDp hDr, Pi.zero_apply] at h3
  exact sub_eq_zero.1 h3.symm

/-- A basis of the differentials of a surface of genus two that is dual to two points. -/
theorem exists_dualBasis (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) :
    ∃ e ∈ differentials ι, ∃ f ∈ differentials ι, e p = 1 ∧ e r = 0 ∧ f p = 0 ∧ f r = 1 ∧
      ∀ w ∈ differentials ι, ∀ z, w z = w p * e z + w r * f z := by
  have : Module.Finite ℂ (differentials ι) := Module.finite_of_finrank_pos (by omega)
  set ev : differentials ι →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun w => (w.1 p, w.1 r), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun w hw =>
    Subtype.ext (hbase w.1 w.2 (congrArg Prod.fst hw) (congrArg Prod.snd hw))
  have hsurj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hinj
  obtain ⟨e, he⟩ := hsurj (1, 0)
  obtain ⟨f, hf⟩ := hsurj (0, 1)
  have e1 : e.1 p = 1 := congrArg Prod.fst he
  have e2 : e.1 r = 0 := congrArg Prod.snd he
  have f1 : f.1 p = 0 := congrArg Prod.fst hf
  have f2 : f.1 r = 1 := congrArg Prod.snd hf
  refine ⟨e.1, e.2, f.1, f.2, e1, e2, f1, f2, fun w hw z => ?_⟩
  have := hbase (w - (w p • e.1 + w r • f.1)) (sub_mem hw (add_mem (Submodule.smul_mem _ _ e.2)
    (Submodule.smul_mem _ _ f.2))) (by simp [e1, f1]) (by simp [e2, f2])
  simpa [sub_eq_zero] using congrFun this z

/-- A holomorphic differential is analytic on the half-plane. -/
theorem analyticOnNhd_of_mem {w : ℂ → ℂ} (hw : w ∈ differentials ι) :
    AnalyticOnNhd ℂ w upperHalfPlaneSet :=
  hw.1.analyticOnNhd isOpen_upperHalfPlaneSet

/-- **The triangles of two kernels with one determinant have a common intertwiner.** -/
theorem exists_intertwiner_triangle (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (hdet : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (S z w).det = (S' z w).det)
    (hne : (S p r).det ≠ 0) (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) :
    ∃ a ≠ 0, ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      a * triangle S p r q = triangle S' p r q * a := by
  have hU := forall_mem_pair hp hr
  obtain ⟨e, he, f, hf, e1, e2, f1, f2, hef⟩ := exists_dualBasis hdim hbase
  obtain ⟨X, hX, hX0, hX1⟩ := exists_traceFree hS h hfree hp hr hpr
  obtain ⟨X', hX', hX0', hX1'⟩ := exists_traceFree hS' h hfree hp hr hpr
  have hXa := fun i j => analyticOnNhd_of_mem (hX i j)
  have hXa' := fun i j => analyticOnNhd_of_mem (hX' i j)
  have hsq : ∀ q ∈ upperHalfPlaneSet, X q 0 0 * X q 0 0 + X q 0 1 * X q 1 0 =
      X' q 0 0 * X' q 0 0 + X' q 0 1 * X' q 1 0 := fun q hq => by
    have hc : ContinuousAt (fun q => X q 0 0 * X q 0 0 + X q 0 1 * X q 1 0) q :=
      (((hXa 0 0 q hq).mul (hXa 0 0 q hq)).add ((hXa 0 1 q hq).mul (hXa 1 0 q hq))).continuousAt
    have hc' : ContinuousAt (fun q => X' q 0 0 * X' q 0 0 + X' q 0 1 * X' q 1 0) q :=
      (((hXa' 0 0 q hq).mul (hXa' 0 0 q hq)).add ((hXa' 0 1 q hq).mul (hXa' 1 0 q hq))).continuousAt
    refine tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := {q}ᶜ))).congr' ?_)
    filter_upwards [eventually_nhdsNE_forall_moebius_ne h hU hq, nhdsWithin_le_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds hq)] with v hv hvU
    have h1 := discriminant_eq (triangle S p r v)
    have h2 := discriminant_eq (triangle S' p r v)
    rw [trace_triangle_eq hS hS' h hfree hp hr hpr hdet hne hbase hvU hv, det_triangle,
      hdet p hp v hvU, hdet v hvU r hr, hdet r hr p hp, ← det_triangle, ← h2,
      (hX1 v hvU).2 hv, (hX1' v hvU).2 hv] at h1
    simp [discriminant, hX0, hX0'] at h1
    linear_combination -h1 / 4
  have hm : ∀ q, X q = e q • X p + f q • X r := fun q => by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      hef _ (hX i j) q]
    ring
  have hm' : ∀ q, X' q = e q • X' p + f q • X' r := fun q => by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      hef _ (hX' i j) q]
    ring
  have hmix : 2 * X p 0 0 * X r 0 0 + X p 0 1 * X r 1 0 + X r 0 1 * X p 1 0 =
      2 * X' p 0 0 * X' r 0 0 + X' p 0 1 * X' r 1 0 + X' r 0 1 * X' p 1 0 := by
    by_contra hne'
    have hzero : ∀ q ∈ upperHalfPlaneSet, e q * f q = 0 := fun q hq => by
      have h1 := hsq q hq
      have h2 := hsq p hp
      have h3 := hsq r hr
      rw [hm q, hm' q] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
      refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hne')
      linear_combination h1 - e q ^ 2 * h2 - f q ^ 2 * h3
    rcases (analyticOnNhd_of_mem he).eq_zero_or_eq_zero_of_mul_eq_zero (analyticOnNhd_of_mem hf)
      hzero convex_upperHalfPlaneSet.isPreconnected with h0 | h0
    · exact one_ne_zero (e1.symm.trans (h0 p hp))
    · exact one_ne_zero (f2.symm.trans (h0 r hr))
  obtain ⟨a, ha, hap, har⟩ := exists_intertwiner (hX0 p) (hX0 r) (hX0' p) (hX0' r)
    (by rw [mul_self_eq (hX0 p), mul_self_eq (hX0' p), hsq p hp])
    (by rw [mul_self_eq (hX0 r), mul_self_eq (hX0' r), hsq r hr])
    (by rw [mul_add_mul_eq (hX0 p) (hX0 r), mul_add_mul_eq (hX0' p) (hX0' r), hmix])
  refine ⟨a, ha, fun q hq hn => ?_⟩
  rw [(hX1 q hq).2 hn, (hX1' q hq).2 hn,
    trace_triangle_eq hS hS' h hfree hp hr hpr hdet hne hbase hq hn, hm q, hm' q]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hap, har]

/-- The Szegő kernel vanishes at translates, in the other order. -/
theorem orbit_right (hS : IsSzegoKernel ι ρ S) (hp : p ∈ upperHalfPlaneSet) (γ : Γ) :
    S p (moebius (ι γ) p) = 0 := by
  have := hS.orbit γ⁻¹ _ (moebius_mem (ι γ) hp)
  rwa [map_inv, moebius_inv_moebius _ hp] at this

/-- The determinant of a matrix with holomorphic entries is holomorphic. -/
theorem analyticAt_det {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) : AnalyticAt ℂ (fun z => (M z).det) z := by
  simp only [Matrix.det_fin_two]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

/-- A multiple of a matrix with holomorphic entries has holomorphic entries. -/
theorem analyticAt_smul {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ → ℂ} (hc : AnalyticAt ℂ c z)
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => (c z • M z) i j) z :=
  hc.mul (hM i j)

/-- The determinant of the Szegő kernel is symmetric. -/
theorem det_comm (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) : (S r p).det = (S p r).det := by
  rw [hS.swap h hfree hp hr, Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul,
    Matrix.det_adjugate, Fintype.card_fin, pow_one]

/-- Two points are not translates of each other if the determinant is not zero at one of them. -/
theorem det_ne_zero_of_forall_or (hS : IsSzegoKernel ι ρ S) (hp : p ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0) : (S p r).det ≠ 0 := by
  have hpp : S p p = 0 := by
    have := orbit_right hS hp 1
    rwa [map_one, moebius_one hp] at this
  exact (hcov p hp).resolve_left (by simp [hpp])

/-- A matrix is recovered from its transport along the Szegő kernels. -/
theorem mul_mul_mul_eq (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hdet : (S p r).det = (S' p r).det)
    (a : Matrix (Fin 2) (Fin 2) ℂ) :
    S' p r * (S' r p * a * S p r) * S r p = ((S p r).det * (S p r).det) • a := by
  rw [show S' p r * (S' r p * a * S p r) * S r p = S' p r * S' r p * a * (S p r * S r p) by
    simp only [mul_assoc], mul_swap hS h hfree hp hr, mul_swap hS' h hfree hp hr, ← hdet,
    smul_mul_assoc, one_mul, smul_mul_smul_comm, mul_one, neg_mul_neg]

/-- **A matrix that intertwines the triangles gives an intertwiner of the representations.** -/
theorem mul_eq_mul_of_triangle (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdet : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (S z w).det = (S' z w).det)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0)
    {a : Matrix (Fin 2) (Fin 2) ℂ}
    (hat : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      a * triangle S p r q = triangle S' p r q * a) (γ : Γ) :
    (ρ' γ).1 * (S' r p * a * S p r) = S' r p * a * S p r * (ρ γ).1 := by
  have hd0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by simp
  have hne : (S p r).det ≠ 0 := det_ne_zero_of_forall_or hS hp hcov
  set b : Matrix (Fin 2) (Fin 2) ℂ := -(S p r).det⁻¹ • (S' r p * a * S p r) with hb
  have hab : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      a * (S p q * S q r) = S' p q * S' q r * b := fun q hq hn => by
    have h1 := congrArg (fun x => x * S p r) (hat q hq hn)
    simp only [triangle, mul_assoc] at h1
    rw [mul_swap hS h hfree hr hp, det_comm hS h hfree hp hr] at h1
    simp only [mul_smul_comm, mul_one] at h1
    have h2 : S' p q * S' q r * b =
        -(S p r).det⁻¹ • (S' p q * (S' q r * (S' r p * (a * S p r)))) := by
      rw [hb, mul_smul_comm]
      simp only [mul_assoc]
    rw [h2, ← h1, smul_smul, neg_mul_neg, inv_mul_cancel₀ hne, one_smul]
  set H₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => -(S' q p * a * S p q) with hH₁
  set H₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => -(S' q r * b * S r q) with hH₂
  have hH : ∀ q ∈ upperHalfPlaneSet, (S q r).det • H₁ q = (S p q).det • H₂ q := fun q hq => by
    by_cases hqp : ∃ γ, moebius (ι γ) p = q
    · obtain ⟨γ, rfl⟩ := hqp
      rw [hH₁]
      simp [orbit_right hS hp γ]
    by_cases hqr : ∃ γ, moebius (ι γ) r = q
    · obtain ⟨γ, rfl⟩ := hqr
      rw [hH₂]
      simp [orbit_right hS hr γ, hS.orbit γ r hr]
    push Not at hqp hqr
    have h1 := congrArg (fun x => S' q p * x * S r q) (hab q hq (by simpa using ⟨hqp, hqr⟩))
    have h2 : S' q p * (a * (S p q * S q r)) * S r q = (S q r).det • H₁ q := by
      rw [show S' q p * (a * (S p q * S q r)) * S r q = S' q p * a * S p q * (S q r * S r q) by
        simp only [mul_assoc], mul_swap hS h hfree hq hr, hH₁, mul_smul_comm, mul_one, neg_smul,
        smul_neg]
    have h3 : S' q p * (S' p q * S' q r * b) * S r q = (S p q).det • H₂ q := by
      rw [show S' q p * (S' p q * S' q r * b) * S r q = S' q p * S' p q * (S' q r * b * S r q) by
        simp only [mul_assoc], mul_swap hS' h hfree hq hp, hH₂, smul_mul_assoc, one_mul, neg_smul,
        smul_neg, ← hdet q hq p hp, det_comm hS h hfree hp hq]
    rw [← h2, ← h3]
    exact h1
  set H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    if (S p q).det ≠ 0 then (S p q).det⁻¹ • H₁ q else (S q r).det⁻¹ • H₂ q with hHdef
  have hHp : ∀ q, (S p q).det ≠ 0 → H q = (S p q).det⁻¹ • H₁ q := fun q hq => if_pos hq
  have hHr : ∀ q ∈ upperHalfPlaneSet, (S q r).det ≠ 0 → H q = (S q r).det⁻¹ • H₂ q :=
      fun q hq hq' => by
    by_cases hqp : (S p q).det ≠ 0
    · rw [hHp q hqp, inv_smul_eq_iff₀ hqp, smul_comm, ← hH q hq, inv_smul_smul₀ hq']
    · exact if_neg hqp
  have hHa : ∀ q ∈ upperHalfPlaneSet, ∀ i j, AnalyticAt ℂ (fun q => H q i j) q := fun q hq i j => by
    rcases hcov q hq with h0 | h0
    · have hn : ∀ γ, moebius (ι γ) p ≠ q := fun γ he => h0 (by rw [← he, orbit_right hS hp γ, hd0])
      have h1 := hS.analyticAt_right h hp hq (forall_moebius_ne_comm hq hn)
      have h2 := hS'.analyticAt_left h hq hp hn
      refine (analyticAt_smul (M := H₁) ((analyticAt_det h1).inv h0) (fun i j => ?_) i j).congr ?_
      · exact (analyticAt_mul (analyticAt_mul h2 (N := fun _ => a) fun _ _ => analyticAt_const) h1
          i j).neg
      · filter_upwards [(analyticAt_det h1).continuousAt.eventually_ne h0] with v hv
        rw [hHp v hv]
        rfl
    · have hn : ∀ γ, moebius (ι γ) r ≠ q := fun γ he => h0 (by rw [← he, hS.orbit γ r hr, hd0])
      have h1 := hS.analyticAt_left h hq hr hn
      have h2 := hS'.analyticAt_left h hq hr hn
      have h3 := hS.analyticAt_right h hr hq (forall_moebius_ne_comm hq hn)
      refine (analyticAt_smul (M := H₂) ((analyticAt_det h1).inv h0) (fun i j => ?_) i j).congr ?_
      · exact (analyticAt_mul (analyticAt_mul h2 (N := fun _ => b) fun _ _ => analyticAt_const) h3
          i j).neg
      · filter_upwards [(analyticAt_det h1).continuousAt.eventually_ne h0,
          isOpen_upperHalfPlaneSet.mem_nhds hq] with v hv hvU
        rw [hHr v hvU hv]
        rfl
  have hHeq : ∀ γ, ∀ q ∈ upperHalfPlaneSet,
      H (moebius (ι γ) q) = (ρ' γ).1 * H q * star (ρ γ).1 := fun γ q hq => by
    have hj := pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hq)
    have hdρ : (ρ γ).1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2
    have hdρ' : (star (ρ γ).1).det = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdρ, star_one]
    have hd1 : (S p (moebius (ι γ) q)).det = automorphyFactor (ι γ) q ^ 2 * (S p q).det := by
      rw [hS.right γ p hp q hq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdρ', mul_one]
    have hd2 : (S (moebius (ι γ) q) r).det = automorphyFactor (ι γ) q ^ 2 * (S q r).det := by
      rw [hS.left γ q hq r hr, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdρ, one_mul]
    have hc : ∀ (x y c : Matrix (Fin 2) (Fin 2) ℂ) (j d : ℂ), j ^ 2 ≠ 0 →
        (j ^ 2 * d)⁻¹ • -(j • ((ρ' γ).1 * x) * c * j • (y * star (ρ γ).1)) =
          (ρ' γ).1 * d⁻¹ • -(x * c * y) * star (ρ γ).1 := fun x y c j d hj => by
      have e : (j ^ 2 * d)⁻¹ * (j * j) = d⁻¹ := by
        rw [← sq, mul_inv, mul_right_comm, inv_mul_cancel₀ hj, one_mul]
      simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_neg, smul_smul, mul_assoc]
      rw [← e]
    rcases hcov q hq with h0 | h0
    · rw [hHp _ (by rw [hd1]; exact mul_ne_zero hj h0), hHp q h0, hd1, hH₁]
      simp only [hS'.left γ q hq p hp, hS.right γ p hp q hq]
      exact hc _ _ _ _ _ hj
    · rw [hHr _ (moebius_mem _ hq) (by rw [hd2]; exact mul_ne_zero hj h0), hHr q hq h0, hd2, hH₂]
      simp only [hS'.left γ q hq r hr, hS.right γ r hr q hq]
      exact hc _ _ _ _ _ hj
  have hHb : H r = b := by
    rw [hHp r hne, hb, hH₁, smul_neg, neg_smul]
  have h1 := hHeq γ r hr
  rw [eq_of_equivariant h hHa hHeq (moebius_mem _ hr) hr, hHb] at h1
  have h2 : (ρ' γ).1 * b = b * (ρ γ).1 := by
    nth_rw 2 [h1]
    rw [mul_assoc, Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1,
      mul_one]
  rw [hb, mul_smul_comm, smul_mul_assoc] at h2
  exact smul_right_injective _ (neg_ne_zero.2 (inv_ne_zero hne)) h2

/-- **Two representations whose Szegő kernels have one determinant are conjugate**, with two points
in general position. -/
theorem exists_conj_of_pair (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hdet : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (S z w).det = (S' z w).det)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0)
    (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) :
    ∃ u, ∀ γ, ρ' γ = u * ρ γ * u⁻¹ := by
  have hne : (S p r).det ≠ 0 := det_ne_zero_of_forall_or hS hp hcov
  have hpr : ∀ γ, moebius (ι γ) r ≠ p := fun γ he => hne (by simp [← he, hS.orbit γ r hr])
  obtain ⟨a, ha, hat⟩ := exists_intertwiner_triangle hS hS' h hfree hdim hp hr hpr hdet hne hbase
  refine exists_conj_of_intertwiner (a := S' r p * a * S p r) (fun h0 => ha ?_)
    (mul_eq_mul_of_triangle hS hS' h hfree hdet hp hr hcov hat)
  have h2 := mul_mul_mul_eq hS hS' h hfree hp hr (hdet p hp r hr) a
  rw [h0, mul_zero, zero_mul] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero hne hne)

end FurtherTheory.Faithful.Szego
