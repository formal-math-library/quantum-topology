/-
A sector between two defects over the trivial net that are not isomorphic.
-/
import Canon.Lemmas.ConformalNet.Dual.ConstantSector
import Canon.Lemmas.ConformalNet.SmallActions
import Canon.Lemmas.FurtherTheory.ConformalNets.TrivialComposites
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DefectModels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointFusion

/-!
# A sector between defects that are not isomorphic

Over the trivial net the diagonal operators of `ℂ²` are a constant defect, and `ℂ²` is a sector
from it to the identity defect. There is no isomorphism between these defects, so no morphism of
sectors goes from `ℂ²` to a sector of the identity defect.

## Main definitions

* `FurtherTheory.ConformalNets.pointsDefect`: the constant defect `ℂ²`.
* `FurtherTheory.ConformalNets.pointsSector`: `ℂ²` as a sector to the identity defect.

## Main results

* `FurtherTheory.ConformalNets.isEmpty_pointsIso`: the two defects are not isomorphic.
* `FurtherTheory.ConformalNets.nontrivial_vertical_points`: its composite with a vacuum sector.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets TopologicalSpace

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The constant defect `ℂ²` over the trivial net. -/
def pointsDefect : Defect FiniteNet.trivial FiniteNet.trivial where
  net := LineTensor.twoPoint
  isDefect := isDefect_of_surjective_map (fun _ y => ⟨y, rfl⟩) fun _ =>
    inferInstanceAs (SeparableSpace Plane.Space)
  separable _ := inferInstanceAs (SeparableSpace Plane.Space)

/-- `ℂ²` as a sector from the constant defect to the identity defect. -/
def pointsSector : DefectSector pointsDefect (Defect.identity FiniteNet.trivial) where
  sector := BicolouredNet.constantSector (G := LineTensor.twoPoint) (M := Exchange.alg)
    (fun _ => LinearMap.id)
    (fun _ => ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => Plane.diag_mul_comm x y,
      (NormalStarAlgHom.id Exchange.alg.alg).isNormal⟩)
    (LineTensor.plane false) (fun _ _ => rfl) (LineTensor.isNormalMap_plane false)
  separable := inferInstanceAs (SeparableSpace Plane.Space)

/-- **The two defects are not isomorphic**: the one has scalars only. -/
theorem isEmpty_pointsIso : IsEmpty (DefectIsoOver (NetIso.id _) (NetIso.id _) pointsDefect.net
    (Defect.identity FiniteNet.trivial).net) := ⟨fun δ => by
  let e : NormalStarAlgHom Plane.diag scalarAlgebra.alg := δ.hom BiInterval.standard
  let x : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  obtain ⟨c, hc⟩ := ScalarBimodule.isScalar (e x)
  have h : e (c • 1) = c • 1 :=
    (map_smul e.toStarAlgHom c 1).trans (congrArg (c • ·) (map_one e.toStarAlgHom))
  exact SmallNets.first_ne_smul_one c (congrArg Subtype.val
    ((δ.bijective BiInterval.standard).1 (hc.trans h.symm) : x = c • 1))⟩

variable (O : FieldTheoryResults.ConformalNets.Operations)

/-- `ℂ²` composed with a vacuum sector is nonzero. -/
theorem nontrivial_vertical_points :
    Nontrivial
      (O.vertical pointsSector (O.vacuum (Defect.identity FiniteNet.trivial))).sector.space :=
  have : Nontrivial pointsSector.sector.space := inferInstanceAs (Nontrivial Plane.Space)
  nontrivial_of_iso (O.exists_isBottomUnit pointsSector).choose

end FurtherTheory.ConformalNets

end
