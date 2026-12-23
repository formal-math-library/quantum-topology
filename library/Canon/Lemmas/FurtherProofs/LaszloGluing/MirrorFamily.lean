/-
The conjugates of the curves of a smooth family of markings.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror

/-!
# The conjugates of a smooth family of marked curves

## Main results

* `LaszloRoute.contDiffAt_mirrorHom`, `LaszloRoute.contDiffAt_moebius_mirrorHom`: the surface group
  of the conjugate curve and its action depend smoothly on the marking.
-/

open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups ContDiff

namespace LaszloRoute

variable {g : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}

/-- The matrices of the conjugates of a smooth family of markings are smooth. -/
theorem contDiffAt_mirrorHom (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀)
    (γ : RelatorGroup g) (i k : Fin 2) : ContDiffAt ℝ ∞ (fun t => mirrorHom (h t) γ i k) t₀ := by
  change ContDiffAt ℝ ∞ (fun t => (reflection * (markingHom (h t) γ).1 * reflection) i k) t₀
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => contDiffAt_const.mul
    (contDiffAt_markingHom hg hh hs γ b a)).mul contDiffAt_const

/-- The action on the half-plane is smooth in the marking and the point. -/
theorem contDiffAt_moebius_mirrorHom (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀)
    (γ : RelatorGroup g) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun y : T × ℂ => moebius (mirrorHom (h y.1) γ) y.2) (t₀, z) := by
  have h1 : ∀ i k, ContDiffAt ℝ ∞ (fun y : T × ℂ => (mirrorHom (h y.1) γ i k : ℂ)) (t₀, z) :=
    fun i k => Complex.ofRealCLM.contDiff.contDiffAt.comp (t₀, z)
      ((contDiffAt_mirrorHom hg hh hs γ i k).comp (t₀, z) (f := Prod.fst) contDiffAt_fst)
  exact ((((h1 0 0).mul contDiffAt_snd).add (h1 0 1)).mul
    ((((h1 1 0).mul contDiffAt_snd).add (h1 1 1)).inv (denom_moebius_ne_zero _ hz))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => div_eq_mul_inv _ _)

end LaszloRoute
