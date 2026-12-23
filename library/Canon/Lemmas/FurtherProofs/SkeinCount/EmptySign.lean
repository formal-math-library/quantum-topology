/-
The sign of the empty curve.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# The sign of the empty curve

## Main results

* `SkeinCount.hasSign_iff_of_isEmpty`: the empty curve is cut out transversally, with the sign `1`.
-/

open Filter Manifold Set SingularInstanton
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [IsEmpty S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {o : Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}

/-- The empty curve is cut out transversally and has the sign `1`. -/
theorem hasSign_iff_of_isEmpty
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
    {η : SymplecticForm 𝓘(ℝ, E) X} (hJ : IsAlmostComplexStructure J) (hη : η.IsTamed J)
    (hi : η.IsLagrangianEmbedding (𝓡 3) i) (u : S → X) (s : SpinStructureB o p₀) (σ : ℤˣ) :
    HasSign J u i s σ ↔ σ = 1 := by
  have hU : ∀ I : S → E →L[ℝ] E, normalSections u i I = (⊤ : Submodule ℝ (S → E)) := fun I =>
    eq_univ_of_forall fun w => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p,
      fun p => isEmptyElim p⟩
  have hT : ∀ I : S → E →L[ℝ] E, normalForms J u I =
      (⊤ : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) := fun I =>
    eq_univ_of_forall fun w => ⟨fun p => isEmptyElim p.1, fun p => isEmptyElim p,
      Filter.Eventually.of_forall fun p => isEmptyElim p⟩
  have hD : ∀ I : S → E →L[ℝ] E, normalOperator J u I = fun _ => normalOperator J u I 1 := fun I =>
    funext fun _ => funext fun _ => funext fun p => isEmptyElim p
  have hlin : ∀ I : S → E →L[ℝ] E, IsLinearMap ℝ fun w : (⊤ : Submodule ℝ (S → E)) =>
      normalOperator J u I 1 w := fun I =>
    ⟨fun _ _ => funext fun p => isEmptyElim p, fun _ _ => funext fun p => isEmptyElim p⟩
  constructor
  · rintro ⟨-, -, -, -, -, I, f, c, -, -, -, -, hc, ht⟩
    rw [hU, hT] at hc ht
    rw [hD] at ht
    have hJ : (fun (h : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) p => (I p).comp (h p)) =
        (LinearMap.id : (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →ₗ[ℝ] _) :=
      funext fun _ => funext fun p => isEmptyElim p
    rw [hJ] at hc
    have h1 := (FarFloer.Taubes.transportSign_const_iff (hlin I) (Units.ne_zero σ)).1 ht
    have h2 := isFraming_of_relSign_ne_zero (h1.trans_ne (Units.ne_zero σ))
    have h3 := FarFloer.Taubes.relSign_eq_one_of_isComplexFraming (hlin I)
      (fun _ _ => Submodule.mem_top) (fun _ _ => funext fun p => isEmptyElim p)
      (fun _ _ => Submodule.mem_top)
      (fun _ => funext fun p => isEmptyElim p) (isComplexFraming_noBorder h2.1) hc h2.2.2
    exact Units.ext (h1.symm.trans h3)
  · rintro rfl
    let I : S → E →L[ℝ] E := fun p => isEmptyElim p
    obtain ⟨h1, h2⟩ := transportSign_noBorder (Q0 := pointForms S E) (normalOperator J u I)
    refine ⟨I, hJ, ⟨η, hη, hi⟩, inferInstance, fun p => isEmptyElim p, I, ⟨fun p =>
      isEmptyElim p.1, continuous_of_const fun p => isEmptyElim p.1⟩, noBorder,
      fun p => isEmptyElim p, ⟨fun _ _ p => isEmptyElim p, fun p => isEmptyElim p⟩,
      ⟨fun p => isEmptyElim p.1, fun γ => isEmptyElim (γ 1).1⟩,
      ⟨fun p => isEmptyElim p, fun p => isEmptyElim p.1, fun p => isEmptyElim p,
        fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p.1⟩, ?_, ?_⟩
    · rw [hU, hT]
      exact isComplexFraming_noBorder (h1 1)
    · rw [hU, hT]
      exact h2

/-- The empty curve has no other sign. -/
theorem HasSign.eq_one_of_isEmpty
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
    {s : SpinStructureB o p₀} {σ : ℤˣ} (h : HasSign J u i s σ) : σ = 1 := by
  obtain ⟨-, hJ, ⟨η, hη, hi⟩, -⟩ := id h
  exact (hasSign_iff_of_isEmpty hJ hη hi u s σ).1 h

end SkeinCount
