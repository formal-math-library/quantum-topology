import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Monoidal
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SameStates
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SphericalStates
import Canon.Lemmas.FurtherTheory.TrivialRT.ZeroPoints

/-!
# The point labels of a spherical category in both theories

The balls around the points of the orbifold datum of a spherical category have, in the theory of
state sums, the states that these points have as labels of the trivial theory.

## Main results

* `DefectTQFT.exists_coordinates_sphericalPoint`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory DefectTQFT.StratifiedComplex FurtherTheory

noncomputable section

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i))

/-- On bordisms without points the theory of state sums is the trivial theory, and a label with the
states of a point of the datum in the former is the point label of the datum. -/
theorem exists_coordinates_sphericalPoint {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k}
    [Z.Braided] (hZ : Prebordism.IsTrivialRTTheory Z) :
    ∃ ι, IsEulerRTTheory ((TrivialRT.toPointed k).functor ⋙ Z) ι ∧
      ∀ ψ φ ε (p : PointLabel k) (x : SignedPointDefect k), IsSphericalPointLabel S hS ψ φ ε p →
        HasStates ι p x → IsSphericalPointDefect S hS ψ φ ε (x.1 ε) ∧
          ∀ T hT μ, (x.1 (-ε)).state T hT μ = 0 := by
  obtain ⟨ι, hι, hsum⟩ := EulerRT.exists_isEulerRTTheory hZ
  refine ⟨ι, hι, fun ψ φ ε p x hp H => ⟨?_, fun T hT μ => ?_⟩⟩
  · let K := (if ε = 1 then id else .reverse) (DatumSphere.datumSphere S ψ φ)
    have hK : IsDefectSphere (eulerRTData k).adjacency (i := 0) K := by
      have h := DatumSphere.isDefectSphere_datumSphere S ψ φ
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [h, h.reverse]
    let T : DefectObj (eulerRTData k) := ⟨K, hK.1⟩
    obtain ⟨B, hB, hstate⟩ := exists_ball_stateSum hp T rfl
    obtain ⟨R, hR, hadj⟩ := H.exists_sphere ε
    have hT : .mk T.complex = (x.1 ε).sphere := by
      refine (class_mk_eq_mk_iff.2
        (equivalent_of_mapLabel TrivialRT.toPointed_injective ?_)).trans hR
      exact class_mk_eq_mk_iff.1 ((class_mk_eq_of_isPointBall hB).trans hadj.symm)
    refine ⟨T, hT, rfl, fun μ a => ?_⟩
    obtain ⟨m⟩ := nonempty_objectMarking (DefectObj.empty (_root_.trivialRTData k))
    obtain ⟨d⟩ := nonempty_decoration B.isDecorated m
      (endFraming EulerRT.fixesStrata_higherLabel T.complex μ)
    let i := (nonempty_objectColouring_empty (k := k)).some
    exact (congrFun (H.state_eq ε T B hB hT μ) a).trans
      ((hsum T μ B m d i a).trans (hstate μ m d i a))
  · obtain ⟨R, hR, hadj⟩ := H.exists_sphere (-ε)
    obtain ⟨B, hB⟩ := exists_isPointBall ((TrivialRT.toPointed k).obj T) p (-ε)
      ((class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 (hT.trans hR.symm)).mapLabel _)).trans hadj)
    exact (H.state_eq _ T B hB hT μ).trans
      ((congrArg (ι T μ) (stateOf_eq_zero hZ hB hp.2.2.1)).trans (map_zero _))

end DefectTQFT
