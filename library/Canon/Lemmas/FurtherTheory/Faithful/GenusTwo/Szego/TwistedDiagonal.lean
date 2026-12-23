/-
The constant term of the Szegő kernels with a second pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.DetVariation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedSymmetry

/-!
# The Szegő kernel with a second pole on the diagonal

The trace-free part of the constant term of the kernel with a second pole on the diagonal is a
holomorphic one-form with values in the endomorphisms of the flat bundle.  It exists for all bundles
with the given separating pair of points, also for those with spinors.

## Main definition

* `FurtherTheory.Faithful.twistedDiagonal`

## Main results

* `FurtherTheory.Faithful.IsTwistedKernel.twistedDiagonal_eq`: it does not depend on the kernel;
* `FurtherTheory.Faithful.IsTwistedKernel.traceFreePart_szegoDiagonal`: the two points can be
  exchanged;
* `FurtherTheory.Faithful.IsTwistedKernel.szegoDiagonal_moebius`: the constant term is a one-form.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {T T' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q x z : ℂ}

/-- The trace-free part of the constant term of the kernel with a second pole, with its removable
singularities removed. -/
def twistedDiagonal (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p q : ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  regularise fun z => traceFreePart (szegoDiagonal (Classical.epsilon (IsTwistedKernel ι ρ p q)) z)

/-- Near every point the other points are off the orbits of `p` and `q`. -/
theorem IsSeparatingPair.eventually_nhdsNE_moebius_ne (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι) (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ y in 𝓝[≠] x,
      y ∈ upperHalfPlaneSet ∧ (∀ γ, moebius (ι γ) q ≠ y) ∧ ∀ γ, moebius (ι γ) y ≠ p := by
  filter_upwards [Faithful.eventually_moebius_ne h hpq.right_mem hx,
    Faithful.eventually_moebius_ne h hpq.left_mem hx] with y h1 h2
  exact ⟨h1.1, moebius_ne_of_forall_ne hpq.right_mem h1.2, h2.2⟩

/-- The constant term does not depend on the choice of the kernel. -/
theorem IsTwistedKernel.szegoDiagonal_eq (hT : IsTwistedKernel ι ρ p q T)
    (hT' : IsTwistedKernel ι ρ p q T') (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z) (hzp : ∀ γ, moebius (ι γ) z ≠ p) :
    szegoDiagonal T z = szegoDiagonal T' z := by
  have h1 : (fun x => T x z - (x - z)⁻¹ • 1) =ᶠ[𝓝[≠] z] fun x => T' x z - (x - z)⁻¹ • 1 := by
    filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hz, eventually_moebius_ne h hz hz]
      with x hx hx'
    rw [hT.eq hT' hpq h hx.1 hz hx.2.1 hqz hzp (moebius_ne_of_forall_ne hz hx'.2)]
  exact congrArg lim (Filter.map_congr h1)

/-- The field in terms of any kernel. -/
theorem IsTwistedKernel.twistedDiagonal_eq (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι) (hx : x ∈ upperHalfPlaneSet) :
    twistedDiagonal ι ρ p q x = regularise (fun z => traceFreePart (szegoDiagonal T z)) x := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hx] with z hz
  rw [IsTwistedKernel.szegoDiagonal_eq (Classical.epsilon_spec ⟨T, hT⟩) hT hpq h hz.1 hz.2.1 hz.2.2]

/-- The negative of the adjugate has the same trace-free part. -/
theorem traceFreePart_negAdjugate (a : Matrix (Fin 2) (Fin 2) ℂ) :
    traceFreePart (negAdjugate a) = traceFreePart a := by
  have h : negAdjugate a = a - a.trace • 1 := rfl
  rw [h, map_sub, traceFreePart_smul_one, sub_zero]

/-- The constant term as the value of the regular part. -/
theorem IsTwistedKernel.exists_eventually_eq (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) : ∃ B : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableAt ℂ B (z, z) ∧
        (∀ᶠ y : ℂ × ℂ in 𝓝 (z, z), y.1 ≠ y.2 → T y.1 y.2 = (y.1 - y.2)⁻¹ • 1 + B y) ∧
          ∀ᶠ x in 𝓝 z, szegoDiagonal T x = B (x, x) := by
  obtain ⟨B, hB, hTB⟩ := hT.exists_differentiableAt hpq h hfree hz hqz hzp
  have h1 : Continuous fun p : Unit × ℂ × ℂ => p.2 := continuous_snd
  have h2 := eventually_szegoDiagonal_eq (q₀ := ()) (S := fun _ => T) (B := fun _ z w => B (z, w))
    (((h1.tendsto ((), z, z)).eventually hB).mono fun p hp =>
      hp.continuousAt.comp h1.continuousAt) ((h1.tendsto ((), z, z)).eventually hTB)
  exact ⟨B, hB.self_of_nhds, hTB, (Continuous.prodMk_right ()).continuousAt.eventually h2⟩

/-- The trace-free parts of the constant terms for the two orders of the points agree. -/
theorem IsTwistedKernel.traceFreePart_szegoDiagonal (hT : IsTwistedKernel ι ρ p q T)
    (hT' : IsTwistedKernel ι ρ q p T') (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) :
    traceFreePart (szegoDiagonal T' z) = traceFreePart (szegoDiagonal T z) := by
  obtain ⟨B, hB, hTB, hd⟩ := hT.exists_eventually_eq hpq h hfree hz hqz hzp
  have h1 : ContinuousAt (fun x : ℂ => (z, x)) z := by fun_prop
  have h2 : szegoDiagonal T' z = negAdjugate (B (z, z)) := by
    refine (Faithful.szegoDiagonal_eq (B := fun x => negAdjugate (B (z, x)))
      (negAdjugate.continuous.continuousAt.comp
        (ContinuousAt.comp_of_eq hB.continuousAt h1 rfl)) ?_).2
    filter_upwards [(h1.eventually hTB).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hpq.eventually_nhdsNE_moebius_ne h hz, eventually_moebius_ne h hz hz] with x hx hxz hxU hxU'
    have h3 : negAdjugate (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rw [negAdjugate_apply, Matrix.adjugate_one]
    rw [hT.swap hT' hpq h hfree hz hxU.1 hqz hzp hxU.2.1 hxU.2.2 hxU'.2, ← negAdjugate_apply,
      hx (Ne.symm hxz), map_add, map_smul, h3, smul_neg, ← neg_smul, ← inv_neg, neg_sub]
  rw [h2, traceFreePart_negAdjugate, hd.self_of_nhds]

/-- The constant term is the limit of the kernel without its pole. -/
theorem IsTwistedKernel.tendsto_szegoDiagonal (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) :
    Tendsto (fun x => T x z - (x - z)⁻¹ • 1) (𝓝[≠] z) (𝓝 (szegoDiagonal T z)) := by
  obtain ⟨B, hB, hTB, -⟩ := hT.exists_eventually_eq hpq h hfree hz hqz hzp
  have h1 : ContinuousAt (fun x : ℂ => (x, z)) z := by fun_prop
  have h2 := Faithful.szegoDiagonal_eq (S := T) (B := fun x => B (x, z))
    (ContinuousAt.comp_of_eq hB.continuousAt h1 rfl) (by
      filter_upwards [(h1.eventually hTB).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with x hx hxz using hx hxz)
  exact h2.2 ▸ h2.1

/-- The constant term is a one-form with values in the endomorphisms of the flat bundle. -/
theorem IsTwistedKernel.szegoDiagonal_moebius (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) : szegoDiagonal T (moebius (ι γ) z) =
      automorphyFactor (ι γ) z ^ 2 • ((ρ γ).1 * szegoDiagonal T z * star (ρ γ).1) := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hγz := moebius_mem (ι γ) hz
  have hγq := moebius_ne_moebius (δ := γ) hz hq hqz
  have hγp := moebius_ne_of_forall_ne hγz
    (moebius_ne_moebius (δ := γ) hz hp (moebius_ne_of_forall_ne hp hzp))
  refine eq_of_tendsto_moebius hz (hT.tendsto_szegoDiagonal hpq h hfree hz hqz hzp)
    (hT.tendsto_szegoDiagonal hpq h hfree hγz hγq hγp) ?_
  filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hz, eventually_moebius_ne h hz hz]
    with x hx hx'
  rw [hT.moebius_left γ hx.1 hγz hγq hγp, hT.moebius_right hpq h hfree γ hx.1 hz hx.2.1 hx.2.2 hqz
    hzp (moebius_ne_of_forall_ne hz hx'.2), mul_smul_comm, smul_smul, mul_assoc]

end FurtherTheory.Faithful

end
