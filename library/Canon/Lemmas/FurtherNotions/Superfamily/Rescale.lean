/-
Families of maps from the odd line, with the odd coordinate rescaled.
-/
import Canon.Supergeometry.OddPath.Operations

/-!
# Rescaling the odd coordinate

The numbers `c` act on the odd line by `θ ↦ c θ`, so on the families of maps from it. On the
universal family this action multiplies the forms of degree `k` by `c ^ k`.

## Main definition

* `FurtherNotions.Superfamily.rescale c P`: the family `P` with the odd coordinate multiplied by `c`.

## Main results

* `FurtherNotions.Superfamily.rescale_comp`: rescaling commutes with the change of parameters.
* `FurtherNotions.Superfamily.rescale_reparam`: rescaling takes isometric families to isometric ones;
  the translation is divided by `c`.
-/

open TopologicalSpace
open scoped Manifold ContDiff
open Supermanifold
open SuperCommAlgebra (OddIsometry ThetaPair)

noncomputable section

universe u

namespace FurtherNotions.Superfamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T : Supermanifold.{u}}

/-- A family of maps from the odd line with the odd coordinate multiplied by `c`. -/
def rescale (c : ℝ) (P : OddPath I X S) : OddPath I X S where
  toContinuousMap := P.toContinuousMap
  pullback V :=
    { toFun := fun f => ThetaPair.mk (P.pullback V f).const (c • (P.pullback V f).coeff)
      map_one' := by rw [map_one]; exact ThetaPair.ext rfl (smul_zero _)
      map_mul' := fun f g => by
        rw [map_mul]
        exact ThetaPair.ext rfl ((smul_add _ _ _).trans
          (congrArg₂ (· + ·) (smul_mul_assoc _ _ _).symm (mul_smul_comm _ _ _).symm))
      map_zero' := by rw [map_zero]; exact ThetaPair.ext rfl (smul_zero _)
      map_add' := fun f g => by rw [map_add]; exact ThetaPair.ext rfl (smul_add _ _ _)
      commutes' := fun r => by rw [AlgHom.commutes]; exact ThetaPair.ext rfl (smul_zero _) }
  parity_pullback V f := by
    have h0 : (S.functions _).parity (P.pullback V f).const = (P.pullback V f).const :=
      congrArg ThetaPair.const (P.parity_pullback V f)
    have h1 : -(S.functions _).parity (P.pullback V f).coeff = (P.pullback V f).coeff :=
      congrArg ThetaPair.coeff (P.parity_pullback V f)
    refine ThetaPair.ext h0 ?_
    change -(S.functions _).parity (c • (P.pullback V f).coeff) = c • _
    rw [map_smul, ← smul_neg, h1]
  pullback_restrict {U V} h f := by
    have e := P.pullback_restrict h f
    have e0 := congrArg ThetaPair.const e
    refine ThetaPair.ext e0 ?_
    exact (congrArg (fun x => c • ThetaPair.coeff x) e).trans
      (map_smul (S.restrict _).toAlgHom _ _).symm

/-- Rescaling commutes with the change of parameters. -/
theorem rescale_comp (c : ℝ) (P : OddPath I X S) (f : Supermanifold.Hom T S) :
    rescale c (P.comp f) = (rescale c P).comp f := by
  unfold rescale OddPath.comp
  congr 1
  funext V
  exact AlgHom.ext fun g => ThetaPair.ext rfl (map_smul (f.pullback _).toAlgHom _ _).symm

/-- An isometry of the odd line between the rescaled families: the translation is divided by `c`. -/
def rescaleIsometry {A : SuperCommAlgebra.{u}} (c : ℝ) (g : OddIsometry A) : OddIsometry A :=
  OddIsometry.ofParts g.sign (c⁻¹ • g.translation) g.parity_sign g.sign_mul_sign
    (by rw [map_smul, g.parity_translation, smul_neg])

/-- Rescaling takes isometric families to isometric ones. -/
theorem rescale_reparam {c : ℝ} (hc : c ≠ 0) (P : OddPath I X S)
    (g : OddIsometry (S.functions ⊤)) :
    rescale c (P.reparam g) = (rescale c P).reparam (rescaleIsometry c g) := by
  unfold rescale OddPath.reparam
  congr 1
  funext V
  refine AlgHom.ext fun f => ThetaPair.ext ?_ (mul_smul_comm _ _ _).symm
  refine congrArg (_ + ·) ?_
  change S.restrict le_top g.translation * _ =
    (S.restrict le_top).toAlgHom (c⁻¹ • g.translation) * (c • _)
  rw [map_smul, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
  rfl

end FurtherNotions.Superfamily
