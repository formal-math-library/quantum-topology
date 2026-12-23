/-
The variation of the determinant of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsForm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Factor
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Removable
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Triangle
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Variation

/-!
# The variation of the determinant of the Szegő kernel

For two points `z` and `w` the composition `S(x, w) S(w, z) S(z, x)` of the Szegő kernel is a form
of weight two in `x` with values in the endomorphisms of the flat bundle.  Its poles are scalars, so
its trace-free part is holomorphic.  The derivative of `det S(z, w)` in a family of representations
is the pairing of this form with the variation.

## Main definitions

* `FurtherTheory.Faithful.traceFreePart`: the trace-free part of a matrix of size two.
* `FurtherTheory.Faithful.szegoHiggs`: the trace-free part of the composition.

## Main results

* `FurtherTheory.Faithful.IsSzegoKernel.szegoHiggs_moebius`,
  `FurtherTheory.Faithful.IsSzegoKernel.analyticAt_szegoHiggs`,
  `FurtherTheory.Faithful.IsSzegoKernel.szegoHiggs_eq`: its properties.
* `FurtherTheory.Faithful.IsSzegoFamily.fderiv_det`: the variation of the determinant.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

/-! ### The trace-free part -/

/-- The trace-free part of a matrix of size two. -/
def traceFreePart : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.id - ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight 1)

theorem traceFreePart_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceFreePart M = M - ((2 : ℂ)⁻¹ * M.trace) • 1 :=
  rfl

theorem traceFreePart_smul_one (c : ℂ) :
    traceFreePart (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have h2 : c - (2 : ℂ)⁻¹ * (c * ((2 : ℕ) : ℂ)) = 0 := by
    push_cast
    ring
  rw [traceFreePart_apply, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← sub_smul, h2, zero_smul]

theorem trace_traceFreePart (M : Matrix (Fin 2) (Fin 2) ℂ) : (traceFreePart M).trace = 0 := by
  rw [traceFreePart_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

/-- It does not matter of which factor one takes the trace-free part. -/
theorem trace_traceFreePart_mul_comm (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (traceFreePart M * N).trace = (M * traceFreePart N).trace := by
  simp only [traceFreePart_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Conjugation by unitary matrices commutes with taking the trace-free part. -/
theorem traceFreePart_conj {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * star U = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceFreePart (U * M * star U) = U * traceFreePart M * star U := by
  have hU' : star U * U = 1 := mul_eq_one_comm.1 hU
  rw [traceFreePart_apply, traceFreePart_apply, Matrix.trace_mul_comm, ← mul_assoc, hU', one_mul,
    mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU]

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {χ : ℂ → ℝ} {z w x : ℂ}
  {f g : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The form -/

/-- A twisted form that is holomorphic up to a removable singularity at a point is so at its
translates. -/
theorem exists_analyticAt_moebius (γ : Γ) (hf : ∀ᶠ y in 𝓝[≠] x, f (moebius (ι γ) y) =
      automorphyFactor (ι γ) y ^ 2 • ((ρ γ).1 * f y * star (ρ γ).1)) (hx : x ∈ upperHalfPlaneSet)
    (hg : AnalyticAt ℂ g x) (hfg : ∀ᶠ y in 𝓝[≠] x, f y = g y) :
    ∃ g' : ℂ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticAt ℂ g' (moebius (ι γ) x) ∧
      (∀ᶠ y in 𝓝[≠] (moebius (ι γ) x), f y = g' y) ∧
        g' (moebius (ι γ) x) = automorphyFactor (ι γ) x ^ 2 • ((ρ γ).1 * g x * star (ρ γ).1) := by
  have hxU := moebius_mem (ι γ) hx
  have hx' : moebius (ι γ⁻¹) (moebius (ι γ) x) = x := by rw [map_inv, moebius_inv_moebius _ hx]
  have hm : AnalyticAt ℂ (moebius (ι γ⁻¹)) (moebius (ι γ) x) :=
    (differentiableOn_halfPlane_moebius (ι γ⁻¹)).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hxU)
  have ht : Tendsto (moebius (ι γ⁻¹)) (𝓝[≠] moebius (ι γ) x) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hm.continuousAt.tendsto
      rw [hx'] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isOpen_upperHalfPlaneSet.mem_nhds hxU)] with v hv hvU he
      refine hv ?_
      rw [mem_singleton_iff, ← (mem_singleton_iff.1 he : moebius (ι γ⁻¹) v = x), map_inv,
        moebius_moebius_inv _ hvU]
  refine ⟨fun v => automorphyFactor (ι γ) (moebius (ι γ⁻¹) v) ^ 2 •
    ((ρ γ).1 * g (moebius (ι γ⁻¹) v) * star (ρ γ).1), ?_, ?_, by simp only [hx']⟩
  · exact (((Szego.analyticAt_automorphyFactor (ι γ) _).comp hm).pow 2).smul
      ((analyticAt_const.mul (hg.comp_of_eq hm hx')).mul analyticAt_const)
  · filter_upwards [ht.eventually hfg, ht.eventually hf,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hxU)] with v hv hv' hvU
    rw [← hv, ← hv', map_inv, moebius_moebius_inv _ hvU]

/-- The trace-free part of the composition `S(x, w) S(w, z) S(z, x)` of the Szegő kernel, as a form
in `x`, with its removable singularities removed. -/
def szegoHiggs (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  regularise fun x => traceFreePart (S x w * S w z * S z x)

/-- The quotient of a holomorphic function by its zero at a point is holomorphic. -/
theorem exists_analyticAt_inv_smul {n : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hn : AnalyticAt ℂ n x)
    (h0 : n x = 0) : ∃ m : ℂ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticAt ℂ m x ∧
      ∀ y, y ≠ x → (y - x)⁻¹ • n y = m y :=
  ⟨dslope n x, hn.elim fun _ hs => ⟨_, hs.has_fpower_series_dslope_fslope⟩, fun y hy => by
    rw [dslope_of_ne _ hy, slope_def_module, h0, sub_zero]⟩

namespace IsSzegoKernel

variable (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
  (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
  (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z)

include hS in
/-- The composition is a twisted form. -/
theorem traceFreePart_moebius (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (γ : Γ)
    (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ x in 𝓝[≠] x,
      traceFreePart (S (moebius (ι γ) x) w * S w z * S z (moebius (ι γ) x)) =
        automorphyFactor (ι γ) x ^ 2 •
          ((ρ γ).1 * traceFreePart (S x w * S w z * S z x) * star (ρ γ).1) := by
  have hu : (ρ γ).1 * star (ρ γ).1 = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
  filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with x hx
  rw [hS.left γ x hx w hw, hS.right γ z hz x hx, smul_mul_assoc, smul_mul_smul_comm, ← sq, map_smul,
    ← traceFreePart_conj hu]
  simp only [mul_assoc]

include hS h hz hw

/-- The form off the poles. -/
theorem szegoHiggs_eq (hx : x ∈ upperHalfPlaneSet) (hxw : ∀ γ, moebius (ι γ) w ≠ x)
    (hxz : ∀ γ, moebius (ι γ) z ≠ x) :
    szegoHiggs S z w x = traceFreePart (S x w * S w z * S z x) :=
  regularise_eq (g := fun y => traceFreePart (S y w * S w z * S z y))
    (Eventually.of_forall fun _ => rfl) ((traceFreePart.analyticAt _).comp
      (((analyticAt_matrix (hS.analyticAt_left h hx hw hxw)).mul analyticAt_const).mul
        (analyticAt_matrix
          (hS.analyticAt_right h hz hx (forall_moebius_ne_comm hx hxz))))).continuousAt

include hfree hn

/-- The trace-free part of the composition has removable singularities. -/
theorem exists_analyticAt_traceFreePart (hx : x ∈ upperHalfPlaneSet) :
    ∃ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝[≠] x, traceFreePart (S y w * S w z * S z y) = g y := by
  have hn' := forall_moebius_ne_comm hz hn
  by_cases hxw : ∃ γ, moebius (ι γ) w = x
  · obtain ⟨γ, rfl⟩ := hxw
    obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hw
    have hN : AnalyticAt ℂ (fun y => S w z * S z y) w :=
      analyticAt_const.mul (analyticAt_matrix (hS.analyticAt_right h hz hw hn))
    obtain ⟨m, hm, hm'⟩ := exists_analyticAt_inv_smul (n := fun y => traceFreePart (S w z * S z y))
      ((traceFreePart.analyticAt _).comp hN) (by
        rw [Szego.mul_swap hS h hfree hw hz, traceFreePart_smul_one])
    obtain ⟨g', hg', hfg, -⟩ := exists_analyticAt_moebius
      (f := fun y => traceFreePart (S y w * S w z * S z y)) γ
      (hS.traceFreePart_moebius hz hw γ hw) hw
      (hm.add ((traceFreePart.analyticAt _).comp ((analyticAt_matrix hB).mul hN))) (by
        filter_upwards [hBS, self_mem_nhdsWithin] with y hy hyw
        rw [Pi.add_apply, ← hm' y hyw, hy, Function.comp_apply, mul_assoc, add_mul, smul_mul_assoc,
          one_mul, map_add, map_smul]
        rfl)
    exact ⟨g', hg', hfg⟩
  by_cases hxz : ∃ γ, moebius (ι γ) z = x
  · obtain ⟨γ, rfl⟩ := hxz
    obtain ⟨B, hB, hBS⟩ := hS.exists_pole_right hz
    have hN : AnalyticAt ℂ (fun y => S y w * S w z) z :=
      (analyticAt_matrix (hS.analyticAt_left h hz hw hn)).mul analyticAt_const
    obtain ⟨m, hm, hm'⟩ := exists_analyticAt_inv_smul (n := fun y => traceFreePart (S y w * S w z))
      ((traceFreePart.analyticAt _).comp hN) (by
        rw [Szego.mul_swap hS h hfree hz hw, traceFreePart_smul_one])
    obtain ⟨g', hg', hfg, -⟩ := exists_analyticAt_moebius
      (f := fun y => traceFreePart (S y w * S w z * S z y)) γ
      (hS.traceFreePart_moebius hz hw γ hz) hz
      (hm.neg.add ((traceFreePart.analyticAt _).comp (hN.mul (analyticAt_matrix hB)))) (by
        filter_upwards [hBS, self_mem_nhdsWithin] with y hy hyz
        rw [Pi.add_apply, Pi.neg_apply, ← hm' y hyz, hy, Function.comp_apply, mul_add,
          mul_smul_comm, mul_one, map_add, map_smul, ← neg_sub y z, inv_neg, neg_smul]
        rfl)
    exact ⟨g', hg', hfg⟩
  push Not at hxw hxz
  refine ⟨fun y => traceFreePart (S y w * S w z * S z y), ?_, Eventually.of_forall fun _ => rfl⟩
  exact (traceFreePart.analyticAt _).comp
    (((analyticAt_matrix (hS.analyticAt_left h hx hw hxw)).mul analyticAt_const).mul
      (analyticAt_matrix (hS.analyticAt_right h hz hx (forall_moebius_ne_comm hx hxz))))

/-- The form is holomorphic. -/
theorem analyticAt_szegoHiggs (hx : x ∈ upperHalfPlaneSet) : AnalyticAt ℂ (szegoHiggs S z w) x := by
  obtain ⟨g, hg, hfg⟩ := hS.exists_analyticAt_traceFreePart h hfree hz hw hn hx
  exact hg.congr (EventuallyEq.symm (regularise_eventuallyEq hfg
    (hg.eventually_analyticAt.mono fun _ h => h.continuousAt)))

/-- The form near a point. -/
theorem eventually_szegoHiggs_eq (hx : x ∈ upperHalfPlaneSet) :
    ∀ᶠ y in 𝓝[≠] x, szegoHiggs S z w y = traceFreePart (S y w * S w z * S z y) := by
  obtain ⟨g, hg, hfg⟩ := hS.exists_analyticAt_traceFreePart h hfree hz hw hn hx
  exact regularise_eventuallyEq_nhdsNE hfg
    ((hg.eventually_analyticAt.mono fun _ h => h.continuousAt).filter_mono nhdsWithin_le_nhds)

/-- The form is equivariant. -/
theorem szegoHiggs_moebius (γ : Γ) (hx : x ∈ upperHalfPlaneSet) :
    szegoHiggs S z w (moebius (ι γ) x) =
      automorphyFactor (ι γ) x ^ 2 • ((ρ γ).1 * szegoHiggs S z w x * star (ρ γ).1) := by
  obtain ⟨g, hg, hfg⟩ := hS.exists_analyticAt_traceFreePart h hfree hz hw hn hx
  obtain ⟨g', hg', hfg', he⟩ := exists_analyticAt_moebius γ
    (hS.traceFreePart_moebius hz hw γ hx) hx hg hfg
  rw [szegoHiggs, regularise_eq hfg' hg'.continuousAt, regularise_eq hfg hg.continuousAt, he]

/-- The form is trace-free. -/
theorem trace_szegoHiggs (hx : x ∈ upperHalfPlaneSet) : (szegoHiggs S z w x).trace = 0 := by
  have h1 : ContinuousAt (fun y => (szegoHiggs S z w y).trace) x :=
    continuous_id.matrix_trace.continuousAt.comp
      (hS.analyticAt_szegoHiggs h hfree hz hw hn hx).continuousAt
  refine tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) (Tendsto.congr' ?_
    (tendsto_const_nhds (f := 𝓝[≠] x)))
  filter_upwards [hS.eventually_szegoHiggs_eq h hfree hz hw hn hx] with y hy
  rw [hy, trace_traceFreePart]

end IsSzegoKernel

/-! ### The variation -/

section Variation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q₀ v : P}

/-- The derivative of the entries. -/
theorem hasFDerivAt_entry {A : P → Matrix (Fin 2) (Fin 2) ℂ} (hA : DifferentiableAt ℝ A q₀)
    (i j : Fin 2) : HasFDerivAt (fun q => A q i j) ((LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ i j)).comp (fderiv ℝ A q₀)) q₀ :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp q₀
    hA.hasFDerivAt

/-- The determinant of a differentiable matrix is differentiable. -/
theorem differentiableAt_det {A : P → Matrix (Fin 2) (Fin 2) ℂ} (hA : DifferentiableAt ℝ A q₀) :
    DifferentiableAt ℝ (fun q => (A q).det) q₀ := by
  have he := fun i j => (hasFDerivAt_entry hA i j).differentiableAt
  simp only [Matrix.det_fin_two]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))

/-- The derivative of the determinant. -/
theorem fderiv_det_apply {A : P → Matrix (Fin 2) (Fin 2) ℂ} (hA : DifferentiableAt ℝ A q₀) :
    fderiv ℝ (fun q => (A q).det) q₀ v = ((A q₀).adjugate * fderiv ℝ A q₀ v).trace := by
  have he := hasFDerivAt_entry hA
  have h1 := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have h2 : (fun q => (A q).det) = fun q => A q 0 0 * A q 1 1 - A q 0 1 * A q 1 0 :=
    funext fun q => Matrix.det_fin_two _
  rw [h2]
  refine (congrArg (fun L : P →L[ℝ] ℂ => L v) h1.fderiv).trans ?_
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.adjugate_fin_two]
  simp
  ring

variable {F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The `∂̄` of the trace-free part. -/
theorem dzbar_traceFreePart {x : ℂ} (hp : DifferentiableAt ℝ p x) :
    dzbar (fun y => traceFreePart (p y)) x = traceFreePart (dzbar p x) :=
  (dz_clm traceFreePart hp).2

/-- The logarithmic derivative of unitary matrices with determinant one is trace-free. -/
theorem trace_fderiv_mul_star {U : P → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : DifferentiableAt ℝ (fun q => (U q).1) q₀) :
    (fderiv ℝ (fun q => (U q).1) q₀ v * star (U q₀).1).trace = 0 := by
  have h1 := fderiv_det_apply (v := v) hU
  have h2 : (fun q => (U q).1.det) = fun _ => 1 := funext fun q => (U q).2.2
  rw [Matrix.trace_mul_comm, star_eq_adjugate, ← h1, h2]
  simp

/-- The trace-free part of a change of gauge is a change of gauge. -/
theorem traceFreePart_gauge {U : P → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : DifferentiableAt ℝ (fun q => (U q).1) q₀) {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hMN : M * (U q₀).1 = fderiv ℝ (fun q => (U q).1) q₀ v + (U q₀).1 * N) :
    traceFreePart M * (U q₀).1 =
      fderiv ℝ (fun q => (U q).1) q₀ v + (U q₀).1 * traceFreePart N := by
  have hu : (U q₀).1 * star (U q₀).1 = 1 := Matrix.mem_unitaryGroup_iff.1 (U q₀).2.1
  have hu' : star (U q₀).1 * (U q₀).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (U q₀).2.1
  have h1 : M = fderiv ℝ (fun q => (U q).1) q₀ v * star (U q₀).1 +
      (U q₀).1 * N * star (U q₀).1 := by
    rw [← add_mul, ← hMN, mul_assoc, hu, mul_one]
  have h2 : traceFreePart (fderiv ℝ (fun q => (U q).1) q₀ v * star (U q₀).1) =
      fderiv ℝ (fun q => (U q).1) q₀ v * star (U q₀).1 := by
    rw [traceFreePart_apply, trace_fderiv_mul_star hU, mul_zero, zero_smul, sub_zero]
  rw [h1, map_add, h2, traceFreePart_conj hu, add_mul, mul_assoc, hu', mul_one, mul_assoc, hu',
    mul_one]

/-- **The variation of the determinant of the Szegő kernel** with the representation. -/
theorem IsSzegoFamily.fderiv_det (hS : IsSzegoFamily (fun _ => ι) F S q₀) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hF : ∀ γ, DifferentiableAt ℝ (fun q => (F q γ).1) q₀)
    (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet)
    (hpF : ∀ γ, ∀ x ∈ upperHalfPlaneSet, p (moebius (ι γ) x) * (F q₀ γ).1 =
      fderiv ℝ (fun q => (F q γ).1) q₀ v + (F q₀ γ).1 * p x)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z) :
    fderiv ℝ (fun q => (S q z w).det) q₀ v = higgsPairing χ (szegoHiggs (S q₀) z w) p := by
  have hS0 := hS.isSzegoKernel.self_of_nhds
  obtain ⟨hi, hd⟩ := hS.fderiv_kernel h hχ hfree hF (p := fun x => traceFreePart (p x))
    ((traceFreePart.restrictScalars ℝ).contDiff.comp_contDiffOn hp)
    (fun γ x hx => traceFreePart_gauge (hF γ) (hpF γ x hx)) hz hw hn
  have hA : DifferentiableAt ℝ (fun q => S q z w) q₀ :=
    (ContDiffAt.comp (g := fun y : P × ℂ × ℂ => S y.1 y.2.1 y.2.2) (f := fun q : P => (q, z, w)) q₀
      (hS.contDiffAt z hz w hw hn) (by fun_prop)).differentiableAt (by simp)
  have hs := hS0.swap h hfree hz hw
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulLeft ℂ (S q₀ w z)))
  have hL : ∀ M, L M = (S q₀ w z * M).trace := fun M => rfl
  have h1 := L.integral_comp_comm hi
  have h2 : (fun x => L (χ x • (S q₀ z x * dzbar (fun x => traceFreePart (p x)) x * S q₀ x w)))
      =ᵐ[volume] fun x => χ x • (szegoHiggs (S q₀) z w x * dzbar p x).trace := by
    have h3 : (fun x => L (χ x • (S q₀ z x * dzbar (fun x => traceFreePart (p x)) x * S q₀ x w))) =
        fun x => χ x • L (S q₀ z x * dzbar (fun x => traceFreePart (p x)) x * S q₀ x w) :=
      funext fun x => by simp only [← Complex.coe_smul, map_smul]
    rw [h3]
    refine hχ.smul_ae_eq fun x hx => ?_
    filter_upwards [hS0.eventually_szegoHiggs_eq h hfree hz hw hn hx,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with y hy hyU
    have hpy := hp.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hyU)
    rw [hy, dzbar_traceFreePart (hpy.differentiableAt (by simp)), trace_traceFreePart_mul_comm, hL,
      ← mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have e1 : ((S q₀ z w).adjugate * (traceFreePart (p z) * S q₀ z w)).trace = 0 := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc,
      one_mul, Matrix.trace_smul, trace_traceFreePart, smul_zero]
  have e2 : ((S q₀ z w).adjugate * (S q₀ z w * traceFreePart (p w))).trace = 0 := by
    rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul, Matrix.trace_smul,
      trace_traceFreePart, smul_zero]
  rw [fderiv_det_apply hA, hd, higgsPairing, ← integral_congr_ae h2, h1, hL, mul_sub, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, e1, e2, mul_smul_comm, Matrix.trace_smul, hs, neg_mul,
    Matrix.trace_neg, smul_eq_mul]
  ring

end Variation

end FurtherTheory.Faithful
