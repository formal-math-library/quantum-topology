/-
The constant term of the Szegő kernel on the diagonal.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Existence
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.SmoothFamily

/-!
# The Szegő kernel on the diagonal

What remains of the Szegő kernel on the diagonal without its pole is a holomorphic one-form with
values in the trace-free endomorphisms of the flat bundle.

## Main definition

* `FurtherTheory.Faithful.szegoDiagonal`: the constant term.

## Main results

* `FurtherTheory.Faithful.IsSzegoKernel.differentiableAt_szegoDiagonal`,
  `FurtherTheory.Faithful.IsSzegoKernel.szegoDiagonal_moebius`,
  `FurtherTheory.Faithful.IsSzegoKernel.trace_szegoDiagonal`: its properties.
* `FurtherTheory.Faithful.IsSzegoFamily.contDiffAt_szegoDiagonal`: its smoothness in families.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- The constant term of a kernel with the pole `(x - z)⁻¹` on the diagonal. -/
def szegoDiagonal (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  limUnder (𝓝[≠] z) fun x => S x z - (x - z)⁻¹ • 1

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}

/-- The constant term is the value of the regular part. -/
theorem szegoDiagonal_eq {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hB : ContinuousAt B z)
    (hBS : ∀ᶠ x in 𝓝[≠] z, S x z = (x - z)⁻¹ • 1 + B x) :
    Tendsto (fun x => S x z - (x - z)⁻¹ • 1) (𝓝[≠] z) (𝓝 (B z)) ∧ szegoDiagonal S z = B z := by
  have h : Tendsto (fun x => S x z - (x - z)⁻¹ • 1) (𝓝[≠] z) (𝓝 (B z)) :=
    (hB.tendsto.mono_left nhdsWithin_le_nhds).congr' (hBS.mono fun x hx => by
      beta_reduce
      rw [hx, add_sub_cancel_left])
  exact ⟨h, h.limUnder_eq⟩

/-- The constant term in a family of kernels. -/
theorem eventually_szegoDiagonal_eq {P : Type*} [TopologicalSpace P] {q₀ : P}
    {S B : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ∀ᶠ p : P × ℂ × ℂ in 𝓝 (q₀, z, z), ContinuousAt (fun p : P × ℂ × ℂ => B p.1 p.2.1 p.2.2) p)
    (hBS : ∀ᶠ p : P × ℂ × ℂ in 𝓝 (q₀, z, z), p.2.1 ≠ p.2.2 →
      S p.1 p.2.1 p.2.2 = (p.2.1 - p.2.2)⁻¹ • 1 + B p.1 p.2.1 p.2.2) :
    ∀ᶠ p : P × ℂ in 𝓝 (q₀, z), szegoDiagonal (S p.1) p.2 = B p.1 p.2 p.2 := by
  have hc : Continuous fun p : P × ℂ => (p.1, p.2, p.2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (hB.and hBS.eventually_nhds)] with p hp
  have hp' : ContinuousAt (fun x : ℂ => (p.1, x, p.2)) p.2 := by fun_prop
  exact (szegoDiagonal_eq (B := fun x => B p.1 x p.2) (ContinuousAt.comp_of_eq hp.1 hp' rfl)
    (eventually_nhdsWithin_iff.2 (hp'.eventually hp.2))).2

/-- The regular part of the Szegő kernel gives the constant term at all points near a point. -/
theorem IsSzegoKernel.exists_eventually_eq (hS : IsSzegoKernel ι ρ S) (hz : z ∈ upperHalfPlaneSet) :
    ∃ B : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableAt ℂ (fun p : ℂ × ℂ => B p.1 p.2) (z, z) ∧
        (∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), p.1 ≠ p.2 → S p.1 p.2 = (p.1 - p.2)⁻¹ • 1 + B p.1 p.2) ∧
          ∀ᶠ x in 𝓝 z, szegoDiagonal S x = B x x := by
  obtain ⟨B, hB, hBS⟩ := hS.pole z hz
  have hB' : ∀ᶠ p in 𝓝 (z, z), DifferentiableAt ℂ (fun p : ℂ × ℂ => B p.1 p.2) p := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (hB i)] with p hp
    exact differentiableAt_of_entries hp
  have h1 : Continuous fun p : Unit × ℂ × ℂ => p.2 := continuous_snd
  have h2 := (h1.tendsto ((), z, z)).eventually hBS
  have h3 := eventually_szegoDiagonal_eq (S := fun _ => S) (B := fun _ => B)
    (((h1.tendsto ((), z, z)).eventually hB').mono fun p hp =>
      hp.continuousAt.comp h1.continuousAt) h2
  exact ⟨B, hB'.self_of_nhds, hBS, (Continuous.prodMk_right ()).continuousAt.eventually h3⟩

/-- The constant term is holomorphic. -/
theorem IsSzegoKernel.differentiableAt_szegoDiagonal (hS : IsSzegoKernel ι ρ S)
    (hz : z ∈ upperHalfPlaneSet) : DifferentiableAt ℂ (szegoDiagonal S) z := by
  obtain ⟨B, hB, -, hBS⟩ := hS.exists_eventually_eq hz
  exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => B p.1 p.2) (f := fun x => (x, x)) z hB
    (by fun_prop)).congr_of_eventuallyEq hBS

/-- The constant term is the limit of the kernel without its pole. -/
theorem IsSzegoKernel.tendsto_szegoDiagonal (hS : IsSzegoKernel ι ρ S)
    (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun x => S x z - (x - z)⁻¹ • 1) (𝓝[≠] z) (𝓝 (szegoDiagonal S z)) := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hz
  have h := szegoDiagonal_eq
    (differentiableAt_of_entries fun i j => (hB i j).differentiableAt).continuousAt hBS
  exact h.2 ▸ h.1

/-- The constant terms at two translates of a kernel that is automorphic in both points. -/
theorem eq_of_tendsto_moebius {γ : Γ} {a b : Matrix (Fin 2) (Fin 2) ℂ} (hz : z ∈ upperHalfPlaneSet)
    (ha : Tendsto (fun x => S x z - (x - z)⁻¹ • 1) (𝓝[≠] z) (𝓝 a))
    (hb : Tendsto (fun x => S x (moebius (ι γ) z) - (x - moebius (ι γ) z)⁻¹ • 1)
      (𝓝[≠] moebius (ι γ) z) (𝓝 b))
    (hS : ∀ᶠ x in 𝓝[≠] z, S (moebius (ι γ) x) (moebius (ι γ) z) =
      (automorphyFactor (ι γ) x * automorphyFactor (ι γ) z) •
        ((ρ γ).1 * S x z * star (ρ γ).1)) :
    b = automorphyFactor (ι γ) z ^ 2 • ((ρ γ).1 * a * star (ρ γ).1) := by
  have hj : Tendsto (fun x => automorphyFactor (ι γ) x * automorphyFactor (ι γ) z) (𝓝[≠] z)
      (𝓝 (automorphyFactor (ι γ) z ^ 2)) := by
    have : ContinuousAt (fun x => automorphyFactor (ι γ) x * automorphyFactor (ι γ) z) z := by
      unfold automorphyFactor
      fun_prop
    rw [sq]
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hu : (ρ γ).1 * star (ρ γ).1 = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
  refine tendsto_nhds_unique (hb.comp (tendsto_moebius_nhdsNE (ι γ) hz))
    ((hj.smul (((tendsto_const_nhds (x := (ρ γ).1)).mul ha).mul
      (tendsto_const_nhds (x := star (ρ γ).1)))).congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz), hS]
    with x hx hxS
  have hx0 := automorphyFactor_ne_zero (ι γ) hx
  have hz0 := automorphyFactor_ne_zero (ι γ) hz
  rw [Function.comp_apply, hxS, moebius_sub _ hx0 hz0, mul_sub, sub_mul, smul_sub, mul_smul_comm,
    mul_one, smul_mul_assoc, hu, smul_smul (automorphyFactor (ι γ) x * _), inv_div,
    div_eq_mul_inv]
  rfl

/-- The constant term is a one-form with values in the endomorphisms of the flat bundle. -/
theorem IsSzegoKernel.szegoDiagonal_moebius (hS : IsSzegoKernel ι ρ S) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) : szegoDiagonal S (moebius (ι γ) z) =
      automorphyFactor (ι γ) z ^ 2 • ((ρ γ).1 * szegoDiagonal S z * star (ρ γ).1) := by
  refine eq_of_tendsto_moebius hz (hS.tendsto_szegoDiagonal hz)
    (hS.tendsto_szegoDiagonal (moebius_mem (ι γ) hz)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with x hx
  rw [hS.right γ _ (moebius_mem (ι γ) hx) z hz, hS.left γ x hx z hz, smul_mul_assoc, smul_smul,
    mul_comm (automorphyFactor (ι γ) z)]

/-- The constant term is trace-free. -/
theorem IsSzegoKernel.trace_szegoDiagonal (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) : (szegoDiagonal S z).trace = 0 := by
  obtain ⟨B, hB, hBS, hd⟩ := hS.exists_eventually_eq hz
  have ht : ContinuousAt (fun p : ℂ × ℂ => (B p.1 p.2).trace) (z, z) :=
    continuous_id.matrix_trace.continuousAt.comp hB.continuousAt
  have h1 : ContinuousAt (fun x => (B x z).trace) z :=
    ContinuousAt.comp_of_eq (f := fun x : ℂ => (x, z)) ht (by fun_prop) rfl
  have h2 : ContinuousAt (fun x => (B z x).trace) z :=
    ContinuousAt.comp_of_eq (f := fun x : ℂ => (z, x)) ht (by fun_prop) rfl
  have h3 : ∀ᶠ x in 𝓝[≠] z, -(B x z).trace = (B z x).trace := by
    have c1 : ContinuousAt (fun x : ℂ => (x, z)) z := by fun_prop
    have c2 : ContinuousAt (fun x : ℂ => (z, x)) z := by fun_prop
    filter_upwards [self_mem_nhdsWithin, (c1.eventually hBS).filter_mono nhdsWithin_le_nhds,
      (c2.eventually hBS).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with x hx e1 e2 hxU
    have e3 := congrArg Matrix.trace (hS.swap h hfree hxU hz)
    rw [e1 hx, e2 (Ne.symm hx), ← neg_sub x z, inv_neg] at e3
    simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at e3 ⊢
    linear_combination -e3
  have h4 := tendsto_nhds_unique ((h1.neg.tendsto.mono_left nhdsWithin_le_nhds).congr' h3)
    (h2.tendsto.mono_left nhdsWithin_le_nhds)
  replace h4 : -(B z z).trace = (B z z).trace := h4
  rw [hd.self_of_nhds]
  linear_combination -h4 / 2

/-- In a smooth family of kernels the constant term is smooth. -/
theorem IsSzegoFamily.contDiffAt_szegoDiagonal {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q₀ : P} {ι : P → Γ →* SL(2, ℝ)} {F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSzegoFamily ι F S q₀)
    (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : P × ℂ => szegoDiagonal (S p.1) p.2) (q₀, z) := by
  obtain ⟨B, hB, hBS⟩ := hS.pole z hz
  refine (ContDiffAt.comp (g := fun p : P × ℂ × ℂ => B p.1 p.2.1 p.2.2)
    (f := fun p : P × ℂ => (p.1, p.2, p.2)) (q₀, z) hB (by fun_prop)).congr_of_eventuallyEq ?_
  exact eventually_szegoDiagonal_eq (((hB.of_le (by norm_cast) : ContDiffAt ℝ 1 _ _).eventually
    (by simp)).mono fun p hp => hp.continuousAt) hBS

end FurtherTheory.Faithful
