/-
Linear subspaces as complex submanifolds.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.LagrangianSubmanifold
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeForm

/-!
# Linear subspaces as complex submanifolds

## Main results

* `FurtherTheory.LagrangianFloer.exists_linear_submanifold`
-/

open Set Function Filter Manifold Topology FurtherTheory.SkeinFloer
open FarTopology.SkeinFloer (IsParametrisation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {e : (Fin n → ℂ) →L[ℂ] V}
  {r : V →L[ℂ] (Fin n → ℂ)}

/-- The derivative of the parametrisation of a linear subspace from one of its points. -/
theorem hasFDerivAt_linearParam (e : (Fin n → ℂ) →L[ℂ] V) (a : Fin n → ℂ) :
    HasFDerivAt (fun u => e (a + u)) e 0 :=
  e.hasFDerivAt.comp (0 : Fin n → ℂ) ((hasFDerivAt_id _).const_add _)

/-- A linear subspace is parametrised from each of its points. -/
theorem isParametrisation_linear (h : LeftInverse r e) (x : range e) :
    IsParametrisation (id '' range e) (id x.1) fun u => e (r x.1 + u) := by
  have hr : ∀ y ∈ range e, e (r y) = y := by
    rintro _ ⟨u, rfl⟩
    rw [h u]
  refine ⟨(e.analyticAt _).comp (analyticAt_const.add analyticAt_id), by simpa using hr x x.2, ?_,
    .of_forall fun u => ⟨_, mem_range_self _, rfl⟩, fun A hA => ?_⟩
  · rw [(hasFDerivAt_linearParam e _).fderiv]
    exact h.injective
  · have ht : Tendsto (fun y => r y - r x.1) (𝓝 x.1) (𝓝 0) :=
      (r.continuous.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [nhdsWithin_le_nhds (ht hA), self_mem_nhdsWithin] with y hy hy'
    rw [image_id] at hy'
    simpa [hr y hy'] using hy

/-- **Linear subspaces**: the range of an injective linear map is a complex submanifold with the
range as its tangent spaces, and it has a volume form. -/
theorem exists_linear_submanifold [FiniteDimensional ℂ V] (h : LeftInverse r e) :
    ∃ (_ : ChartedSpace (Fin n → ℂ) (range e)) (_ : IsManifold 𝓘(ℂ, Fin n → ℂ) ω (range e)),
      IsSmoothEmbedding 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) ω (Subtype.val : range e → V) ∧
      (∀ (x : range e) (u : Fin n → ℂ),
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) (Subtype.val : range e → V) x u : V) = e u) ∧
      ∃ η : ∀ x : range e, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin n]→L[ℂ] ℂ, IsVolumeForm η := by
  obtain ⟨c, hM, -, hS, hd⟩ := exists_parametrised_submanifold (V := V) .id (range e)
    (isParametrisation_linear h)
  have hd' : ∀ (x : range e) (u : Fin n → ℂ),
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) (Subtype.val : range e → V) x u : V) = e u := fun x u =>
    (hd x u).trans (congrArg (fun f : (Fin n → ℂ) →L[ℂ] V => f u)
      (hasFDerivAt_linearParam e _).fderiv)
  have hη : ContinuousOn (fun p : V × (Fin n → V) =>
      (coordVolume n).toAlternatingMap.compLinearMap r.toLinearMap p.2) (univ ×ˢ univ) :=
    ((coordVolume n).cont.comp (by fun_prop)).continuousOn
  refine ⟨c, hM, hS, hd', _, isVolumeForm_restrictVolume (η := fun _ => _) hη (fun _ => trivial)
    hS.contMDiff fun x => ⟨fun i => (Pi.single i 1 : Fin n → ℂ), ?_⟩⟩
  show (Matrix.of fun i => r _).det ≠ 0
  simp only [hd', h _, det_coordVectors]
  exact one_ne_zero

end FurtherTheory.LagrangianFloer

end
