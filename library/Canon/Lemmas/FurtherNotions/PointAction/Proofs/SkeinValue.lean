/-
The invariant of a closed 3-manifold as a linear functional on its skein module.
-/
import Canon.Bridge.Proofs.Export.TQFT.SkeinVectorMap
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Lemmas.FurtherNotions.PointAction.CollarInsertion

/-!
# The invariant of a closed 3-manifold on skeins

At a root of unity of order `2p` every framed link of a closed extended 3-manifold `X` has exactly
one value of the invariant `θ_p`.  These values satisfy the Kauffman bracket relations: they are
the values of one linear functional on the skein module of `X`.

## Main results

* `FurtherNotions.PointAction.exists_skeinValue`: the functional.
-/

open scoped Manifold ContDiff
open BordismB Set WRT

noncomputable section

namespace FurtherNotions.PointAction

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {E E' : ExtendedSurface} [IsEmpty E'.surface.carrier]
include hp hA

/-- The vector of a closed 3-manifold with a framed link determines the value of the invariant
linearly. -/
theorem exists_valueFunctional (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] :
    ∃ u : StateSpace p A E' →ₗ[ℂ] ℂ, ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
      (X : ExtendedBordismB E E') (J : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X J z → u (StateSpace.mk p A X J) = z := by
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace E' p A
  let t : PointFilling.Test (BandedPoints.empty E') :=
    ⟨⟨E', ‹_›⟩, ExtendedBordismB.cylinder E'.surface E'.isLagrangian E'.isLagrangian, ∅,
      (PointStateSpace.isTangle_empty_inCollar_iff _ _).2 ⟨∅, rfl⟩⟩
  obtain ⟨Y, hY⟩ := PointStateSpace.exists_functional (p := p) (A := A) (fun _ : Fin 1 => 1)
    (fun _ => t) fun F ⟨i, _⟩ => i.elim0
  refine ⟨Y.comp e.toLinearMap, fun E _ X J z hz => ?_⟩
  let F : PointFilling (BandedPoints.empty E') :=
    ⟨⟨E, ‹_›⟩, X, J, (PointStateSpace.isTangle_empty_outCollar_iff X J).2 ⟨J, rfl⟩⟩
  have hv : PointFilling.testValue p A t F = z := by
    obtain ⟨j₁, j₂, hj, hJ, -, -⟩ := exists_isGluing_collar F
    refine PointFilling.testValue_eq hp hA ⟨X, J, j₁, j₂, hj, hJ.symm.trans ?_, hz⟩
    refine congrArg (j₁ '' J ∪ j₂ '' ·) (eq_empty_iff_forall_notMem.2 ?_)
    rintro w ⟨j, -⟩
    exact (finSigmaFinEquiv.symm j).1.elim0
  have h := hY (Finsupp.single F 1)
  rw [PointStateSpace.mkLinear_single, one_smul] at h
  refine (congrArg Y (he E ‹_› X J)).trans (h.trans ?_)
  simp [hv]

/-- **The invariant on skeins.**  The values of the framed links of a closed extended 3-manifold are
the values of one linear functional on its skein module. -/
theorem exists_skeinValue [IsEmpty E.surface.carrier] (X : ExtendedBordismB E E') :
    ∃ Φ : Skein.SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ,
      ∀ J, IsExtendedValue p A X J (Φ (Skein.SkeinModule.mk X.toBordismB.orientation ℂ A J)) := by
  obtain ⟨u, hu⟩ := exists_valueFunctional hp hA E'
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp hA X
  refine ⟨u.comp q, fun J => ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_isExtendedValue hp hA X J
  exact (congrArg u (hq J)).trans (hu E X J z hz) ▸ hz

end FurtherNotions.PointAction
