/-
Surfaces with embedded boundary on a thickened surface have a boundary link.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.SkeinCount.Bands.Loops
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Existence of the boundary link

Let `u` be a smooth map of a compact surface whose boundary is embedded in the threefold `F × ℝ`,
and is nowhere tangent to a smooth vector field.  The boundary of `u`, framed by this field, is a
link in the sense of `SkeinCount.IsBoundaryLink`.

## Main results

* `SkeinCount.exists_isBoundaryLink`: the boundary link exists.
* `SkeinCount.Brane.exists_isBoundaryLink`: transverse curves have a boundary link.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinCount

/-- A smooth vector field on an open subset of three-space is a smooth function. -/
theorem contMDiff_field_opens {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {v : ∀ m : U, TangentSpace (𝓡 3) m}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) U)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun m => (show EuclideanSpace ℝ (Fin 3) from v m) := by
  intro x₀
  have h := (Bundle.contMDiffAt_totalSpace.1 (hv x₀)).2
  have e : (fun x : U => (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3)) x₀ ⟨x, v x⟩).2) = fun x => (show EuclideanSpace ℝ (Fin 3) from v x) :=
    funext fun x => (DFunLike.congr_fun (Manifold.tangentCoordChange_opens U x x₀)
      (show EuclideanSpace ℝ (Fin 3) from v x)).trans (by simp [tangentCoordChange]; rfl)
  exact e ▸ h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {F : Set ℂ} {i : thickening F → X} {u : S → X}

/-- **The boundary link exists**: if the boundary of a compact surface is embedded in a thickened
surface, nowhere tangent to a vector field, then with this field it is a framed link. -/
theorem exists_isBoundaryLink {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) (thickening F)))
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hinj : InjOn u ((𝓡∂ 2).boundary S))
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v m))]) :
    ∃ D : Homfly.ClosedLink F, IsBoundaryLink i v u D := by
  obtain ⟨n, γ, hγ, hγ'⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation S) fun _ => rfl
  choose c hc hlin using fun (j : Fin n) (t : ℝ) => hb (γ j t) ((hγ j).2 t).2.1
  have hper : ∀ j, Function.Periodic (c j) 1 := fun j t =>
    hi.isEmbedding.injective ((hc j _).trans ((congrArg u ((hγ j).2 t).1).trans (hc j t).symm))
  have hcs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j) := fun j => by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (i ∘ c j) := by
      rw [show i ∘ c j = u ∘ γ j from funext (hc j)]
      exact hu.comp (hγ j).1
    exact (ContMDiff.iff_comp_isImmersion hi.isImmersion).2
      ⟨hi.isEmbedding.continuous_iff.2 h.continuous, h⟩
  have hcd : ∀ j, ContDiff ℝ ∞ fun t => (c j t : EuclideanSpace ℝ (Fin 3)) := fun j =>
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (hcs j))
  have hvel : ∀ j t, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)
      (deriv (fun t => (c j t : EuclideanSpace ℝ (Fin 3))) t)) =
      BorderedRiemannSurface.boundarySpeed (γ j) univ t •
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ j t) (EuclideanSpace.single 1 (1 : ℝ))) :=
    fun j t => mfderiv_of_boundaryLoop (hi.contMDiff.mdifferentiable (by norm_num))
      (hu.mdifferentiable (by norm_num)) ((hγ j).1.mdifferentiable (by norm_num))
      (fun t => ((hγ j).2 t).2.1) ((hcd j).differentiable (by norm_num)) (hc j) t
  refine ⟨⟨⟨0, n, Fin.elim0, fun j => (fun t => c j t, fun t => v (c j t))⟩, fun j => j.elim0,
    fun j => ⟨hcd j, ?_, fun t => congrArg Subtype.val (hper j t), fun t => ?_, fun t => ⟨?_, ?_⟩⟩,
    fun j => j.elim0, fun j j' t ht t' ht' h => ?_, fun j => j.elim0, fun j => j.elim0,
    fun j t => (c j t).2, by simp, by simp, fun j => j.elim0⟩, γ, fun j => ⟨(hγ j).1, fun t =>
      ((hγ j).2 t).1⟩, fun j t => ((hγ j).2 t).2, hγ', fun j t => ⟨c j t, hc j t, rfl, rfl⟩⟩
  · exact contMDiff_iff_contDiff.1 ((contMDiff_field_opens hv).comp (hcs j))
  · exact congrArg (fun m => (show EuclideanSpace ℝ (Fin 3) from v m)) (hper j t)
  · intro h0
    have h1 := (hvel j t).symm.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) h0).trans
      (map_zero _))
    exact (smul_ne_zero ((hγ j).2 t).2.2.ne' ((hlin j t).ne_zero 0)) h1
  · intro a ha
    have h1 : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t) (v (c j t))) =
        a • BorderedRiemannSurface.boundarySpeed (γ j) univ t •
          (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ j t) (EuclideanSpace.single 1 (1 : ℝ))) :=
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) ha).trans
        ((map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) a _).trans (congrArg (a • ·) (hvel j t)))
    exact (LinearIndependent.pair_iff' ((hlin j t).ne_zero 0)).1 (hlin j t) _
      ((mul_smul a _ _).trans h1.symm)
  · have h1 : γ j t = γ j' t' := hinj ((hγ j).2 t).2.1 ((hγ j').2 t').2.1
      ((hc j t).symm.trans ((congrArg i (Subtype.ext h)).trans (hc j' t')))
    exact Prod.mk.inj ((hγ' _ ((hγ j).2 t).2.1).unique (y₁ := (j, t)) (y₂ := (j', t')) ⟨ht, rfl⟩
      ⟨ht', h1.symm⟩)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  [ConnectedSpace (thickening F)] {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)}
  {𝔰 : Manifold.SpinStructureB _ p₀}

/-- A transverse curve with embedded boundary on a brane has a boundary link. -/
theorem Brane.exists_isBoundaryLink (B : Brane J i 𝔰)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hu : B.chain.IsTransverse u)
    (hinj : InjOn u ((𝓡∂ 2).boundary S)) :
    ∃ D : Homfly.ClosedLink F, IsBoundaryLink i B.field u D :=
  SkeinCount.exists_isBoundaryLink hi B.chain.isFourChain.contMDiff_field hu.contMDiff hinj
    hu.exists_linearIndependent

end SkeinCount
