/-
Mapping classes conjugate the action of skeins on the space of a surface with banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Conjugation
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointMap

/-!
# The quantum representation conjugates the operators of skeins

The operator of an extended ribbon mapping class on the space of a surface with banded points
conjugates the operator of a skein to that of the skein moved by the mapping class.

## Main results

* `FurtherNotions.PointAction.pointMap_map_thickenedHomeo`: the conjugation.
-/

open scoped Manifold ContDiff
open BordismB Set StatementNotions WRT

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The links of the thickened surface without the intervals in the cylinder over the surface. -/
theorem squeeze_image_shadow
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    QuantumAction.squeeze S.surface '' QuantumRep.shadow L = offSqueeze P '' L :=
  image_image _ _ _

/-- **Mapping classes conjugate the operators of skeins.**  The operator of an extended ribbon
mapping class conjugates the operator of a skein to that of its image. -/
theorem pointMap_map_thickenedHomeo (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : IsRibbonQuantumRepresentation p A P ρ) (f : PreservingDiffeo P) (n : ℤ)
    (x : Skein.SkeinModule (offOrientation P) ℂ A) :
    pointMap hp hA P (Skein.SkeinModule.map (offOrientation P) (offOrientation P) ℂ A
        (QuantumRep.thickenedHomeo f.1.1.toHomeomorph (mem_diffeoGroup f).2) x) =
      (ρ (RibbonClass.mk f, n)).conj (pointMap hp hA P x) := by
  refine map_thickenedHomeo_eq_conj (fun L F => ?_) (fun L F X LX hLX j₁ j₂ hX hset => ?_) hρ f n x
  · obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
    refine ⟨F.2.1, j₁, j₂, hj, ?_⟩
    rw [squeeze_image_shadow, ← image_union_union j₂ (offSqueeze P '' L) hjT]
    exact isTangle_collar hj hjc L
  · rw [squeeze_image_shadow] at hset
    rw [pointMap_mk, pointOperator_mk hp hA hX L hLX hset]

end FurtherNotions.PointAction
