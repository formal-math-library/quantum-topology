/-
The Szegő kernels with a second pole of conjugate representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedDiagonal

/-!
# The Szegő kernel with a second pole of a conjugate representation

Isomorphic flat bundles have conjugate kernels, and so the constant terms on the diagonal are
conjugate, too.

## Main results

* `FurtherTheory.Faithful.IsTwistedKernel.conjugate`
* `FurtherTheory.Faithful.twistedDiagonal_conjugate`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {T : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {k : Matrix (Fin 2) (Fin 2) ℂ} {p q x z : ℂ}

/-- The kernel of a conjugate representation. -/
theorem IsTwistedKernel.conjugate (hT : IsTwistedKernel ι ρ p q T) (hk : k * star k = 1)
    (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) :
    IsTwistedKernel ι ρ' p q fun z w => k * T z w * star k := by
  have hk' : star k * k = 1 := mul_eq_one_comm.1 hk
  set L := ((ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).flip (star k)).comp
    (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) k)
  have hL : ∀ a, L a = k * a * star k := fun _ => rfl
  refine ⟨fun w hw hqw hwp => ?_, fun w hw hqw hwp => ?_⟩
  · obtain ⟨c, hc⟩ := hT.exists_isTwoPoleForm w hw hqw hwp
    refine ⟨L c, fun γ z hz => ?_, fun z hz hqz hwz => L.differentiableAt.comp z
      (hc.differentiableAt z hz hqz hwz), hc.hasResidue_left.clm L, ?_⟩
    · have h1 := congrArg L (hc.isAutomorphic γ z hz)
      simp only [hL, spinorFactor, hρ, star_mul, star_star, smul_mul_assoc, mul_smul_comm] at h1 ⊢
      rw [← h1]
      simp only [mul_assoc, ← mul_assoc (star k) k, hk', one_mul]
    · have h1 := hc.hasResidue_right.clm L
      rwa [hL, mul_one, hk] at h1
  · rw [hT.apply_left w hw hqw hwp, mul_zero, zero_mul]

/-- Off the orbits of `p` and `q` the constant term is the value of the regular part. -/
theorem IsTwistedKernel.exists_szegoDiagonal_eq (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) : ∃ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContinuousAt B z ∧
      (∀ᶠ x in 𝓝[≠] z, T x z = (x - z)⁻¹ • 1 + B x) ∧
        twistedDiagonal ι ρ p q z = traceFreePart (B z) := by
  obtain ⟨B, hB, hBT⟩ := hT.exists_differentiableAt hpq h hfree hz hqz hzp
  have hc : Continuous fun x : ℂ => (x, z) := by fun_prop
  have hd : Continuous fun x : ℂ => (x, x) := by fun_prop
  have h1 : Continuous fun p : Unit × ℂ × ℂ => p.2 := continuous_snd
  have h2 := eventually_szegoDiagonal_eq (S := fun _ => T) (B := fun _ x y => B (x, y))
    (((h1.tendsto ((), z, z)).eventually hB).mono fun p hp =>
      hp.continuousAt.comp h1.continuousAt) ((h1.tendsto ((), z, z)).eventually hBT)
  have h3 : ∀ᶠ x in 𝓝 z, szegoDiagonal T x = B (x, x) :=
    (Continuous.prodMk_right ()).continuousAt.eventually h2
  have hBc := hB.self_of_nhds.continuousAt
  refine ⟨fun x => B (x, z), hBc.comp_of_eq hc.continuousAt rfl,
    eventually_nhdsWithin_iff.2 (hc.continuousAt.eventually hBT), ?_⟩
  rw [hT.twistedDiagonal_eq hpq h hz]
  exact regularise_eq (g := fun x => traceFreePart (B (x, x)))
    ((h3.filter_mono nhdsWithin_le_nhds).mono fun x hx => by rw [hx])
    (traceFreePart.continuous.continuousAt.comp (hBc.comp_of_eq hd.continuousAt rfl))

/-- **The constant terms of conjugate representations** are conjugate. -/
theorem twistedDiagonal_conjugate (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hx : x ∈ upperHalfPlaneSet) (hc : ContinuousAt (twistedDiagonal ι ρ p q) x)
    (hk : k * star k = 1) (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) :
    twistedDiagonal ι ρ' p q x = k * twistedDiagonal ι ρ p q x * star k := by
  obtain ⟨T, hT⟩ := hpq.exists_isTwistedKernel h hfree
  rw [(hT.conjugate hk hρ).twistedDiagonal_eq (hpq.conjugate hk hρ) h hx]
  refine regularise_eq (g := fun z => k * twistedDiagonal ι ρ p q z * star k) ?_
    ((continuousAt_const.mul hc).mul continuousAt_const)
  filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hx] with z hz
  obtain ⟨B, hB, hBT, hBz⟩ := hT.exists_szegoDiagonal_eq hpq h hfree hz.1 hz.2.1 hz.2.2
  rw [hBz, ← traceFreePart_conj hk, (szegoDiagonal_eq (B := fun x => k * B x * star k)
    ((continuousAt_const.mul hB).mul continuousAt_const) (hBT.mono fun x hx => by
      rw [hx, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hk])).2]

end FurtherTheory.Faithful

end
