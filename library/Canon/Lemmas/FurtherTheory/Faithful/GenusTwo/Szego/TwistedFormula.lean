/-
The constant term of the Szegő kernels with a second pole for bundles without spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Diagonal
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedDiagonal

/-!
# The kernel with a second pole for bundles without spinors

## Main result

* `FurtherTheory.Faithful.IsSzegoKernel.twistedDiagonal_eq`: the constant term of the kernel with a
  second pole in terms of the Szegő kernel.
-/

open Filter Topology
open UpperHalfPlane (upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- **The constant term of the kernel with a second pole** where there is a Szegő kernel. -/
theorem IsSzegoKernel.twistedDiagonal_eq {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {p q x : ℂ} (hS : IsSzegoKernel ι ρ S) (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hx : x ∈ upperHalfPlaneSet) : twistedDiagonal ι ρ p q x =
      szegoDiagonal S x + (S p q).det⁻¹ • szegoHiggs S p q x := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hinv : (S p q)⁻¹ = -((S p q).det⁻¹ • S q p) := by
    rw [hS.swap h hfree hp hq, smul_neg, neg_neg, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [(hS.isTwistedKernel hpq h).twistedDiagonal_eq hpq h hx]
  refine regularise_eq (g := fun x => szegoDiagonal S x + (S p q).det⁻¹ • szegoHiggs S p q x) ?_
    ((hS.differentiableAt_szegoDiagonal hx).continuousAt.add ((hS.analyticAt_szegoHiggs h hfree hp
      hq hpq.moebius_ne hx).continuousAt.const_smul (S p q).det⁻¹))
  filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hx] with z ⟨hz, hqz, hzp⟩
  have h1 : ContinuousAt (fun y => S y q) z :=
    (analyticAt_matrix (hS.analyticAt_left h hz hq hqz)).continuousAt
  have h2 : szegoDiagonal (fun z w => S z w - S z q * (S p q)⁻¹ * S p w) z =
      szegoDiagonal S z - S z q * (S p q)⁻¹ * S p z :=
    (((hS.tendsto_szegoDiagonal hz).sub (((h1.mul continuousAt_const).mul
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)).congr fun y =>
        sub_right_comm _ _ _).limUnder_eq
  rw [h2, map_sub, traceFreePart_apply (szegoDiagonal S z), hS.trace_szegoDiagonal h hfree hz,
    hS.szegoHiggs_eq h hp hq hz hqz (moebius_ne_of_forall_ne hp hzp), hinv]
  simp

end FurtherTheory.Faithful

end
