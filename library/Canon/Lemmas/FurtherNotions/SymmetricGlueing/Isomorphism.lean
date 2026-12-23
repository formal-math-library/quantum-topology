/-
Isomorphisms onto a rescaled modular functor as isomorphisms onto the functor.
-/
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Criterion
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.RescaledGlueing

/-!
# Rescalings by equal scalars at dual labels

Scaling the spaces of the labelled surfaces takes a rescaling by equal scalars at dual labels back.
So modular functors with symmetric glueing are isomorphic as soon as one is isomorphic to a
rescaling of the other.

## Main result

* `FurtherNotions.nonempty_isomorphism_of_rescale`
-/

open BordismB BordismB.MarkedSurface CategoryTheory FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold TensorProduct

noncomputable section

namespace FurtherNotions

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- **Modular functors with symmetric glueing are isomorphic** when one is isomorphic to a rescaling
of the other. -/
theorem nonempty_isomorphism_of_rescale (hV : HasSymmetricGlueing V) (hW : HasSymmetricGlueing W)
    {a : Λ → ℂˣ} (e : BordismB.ModularFunctor.Isomorphism V (rescale a W)) :
    Nonempty (BordismB.ModularFunctor.Isomorphism V W) := by
  obtain ⟨I⟩ := QuantisationTheory.SkeinFunctor.nonempty_isomorphism_rescale (rescale a W)
    (r := fun μ => (a μ)⁻¹) fun μ => congrArg _ (eq_dual_of_isomorphism_rescale hV hW e μ)
  refine ⟨⟨e.natIso ≪≫ I.natIso, fun X Y x => ?_, fun {S S' p q c} G l x μ => ?_⟩⟩
  · refine (I.unionIso_app X Y _).trans ((congrArg _ (e.unionIso_app X Y x)).trans ?_)
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm
  · have h := I.glueIso_app G l (e.natIso.hom.app _ x) μ
    rw [e.glueIso_app] at h
    refine Eq.trans ?_ h
    show _ = ((a μ)⁻¹ : ℂˣ).1 • (a μ).1 • W.glueIso G l _ μ
    rw [smul_smul, Units.inv_mul, one_smul]
    rfl

end FurtherNotions

end
