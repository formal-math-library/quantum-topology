import Canon.AlgebraicTopology.Spectrum.SModule.SAlg
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProductValues

/-!
# Exchanging the two summands of `U ⊕ U`
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- An isometry with its summands exchanged, on a pair. -/
theorem permRight_swap_toLp (g : Iso2 U) (a : Fin 2 → U) :
    g.permRight (Equiv.swap 0 1) (toLp 2 a) = g (toLp 2 fun i => a (Equiv.swap 0 1 i)) := by
  refine congrArg g.toLinearIsometry (PiLp.ext fun i => ?_)
  fin_cases i <;> rfl

/-- The exchange of the summands is an involution of `ℒ(2)`. -/
theorem permRight_swap_permRight (g : Iso2 U) :
    (g.permRight (Equiv.swap 0 1)).permRight (Equiv.swap 0 1) = g := by
  obtain ⟨g⟩ := g
  refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun x => congrArg g ?_)
  refine PiLp.ext fun i => ?_
  fin_cases i <;> rfl

/-- Exchanging the summands and the two subspaces gives the same image. -/
theorem imageLevel_permRight_swap (g : Iso2 U) (V : Fin 2 → allLevels U) :
    (imageLevel (g.permRight (Equiv.swap 0 1)) fun i => V (Equiv.swap 0 1 i)).1 =
      (imageLevel g V).1 := by
  ext z
  simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
  constructor <;> rintro ⟨_, ⟨a, rfl⟩, rfl⟩
  · refine ⟨_, ⟨fun i => ⟨(a (Equiv.swap 0 1 i)).1, ?_⟩, rfl⟩, ?_⟩
    · have h := (a (Equiv.swap 0 1 i)).2
      simpa using h
    · exact (permRight_swap_toLp g fun i => (a i : U)).symm
  · refine ⟨_, ⟨fun i => a (Equiv.swap 0 1 i), rfl⟩, ?_⟩
    refine (permRight_swap_toLp g fun i => (a (Equiv.swap 0 1 i) : U)).trans
      (congrArg g.toLinearIsometry (PiLp.ext fun i => ?_))
    fin_cases i <;> rfl

/-- The exchange of the summands is continuous on `ℒ(2)`. -/
theorem continuous_permRight_swap :
    Continuous fun g : Iso2 U => g.permRight (Equiv.swap 0 1) :=
  continuous_induced_rng.2 (((@ContinuousMap.continuous_precomp _ _ _
    (colimitTopology _) (colimitTopology _) (colimitTopology U)
    (LinearIsometrySpace.toContinuousMap
      ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ U (Equiv.swap 0 1)).toLinearIsometry⟩)).comp
    (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))).congr fun _ => rfl)

/-- The exchange of the summands, as a homeomorphism of `ℒ(2)`. -/
def swapIso2 : Iso2 U ≃ₜ Iso2 U where
  toFun g := g.permRight (Equiv.swap 0 1)
  invFun g := g.permRight (Equiv.swap 0 1)
  left_inv := permRight_swap_permRight
  right_inv := permRight_swap_permRight
  continuous_toFun := continuous_permRight_swap
  continuous_invFun := continuous_permRight_swap

end FoundationalLemmas.SAlgebra
