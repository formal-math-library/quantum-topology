/-
Closed holomorphic curves in the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.LineModel
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatPair

/-!
# Closed holomorphic curves in the resolved conifold

A holomorphic map of a compact Riemann surface to `ℂ³` with boundary on `ℝ³` is locally constant,
since its area is zero.  So the closed holomorphic curves in the resolved conifold lie in the zero
section.

## Main results

* `SkeinCount.isLocallyConstant_of_mapsTo_real`: maps to `ℂ³`.
* `SkeinCount.mem_zeroSection_of_isHolomorphic`: curves in the resolved conifold.
-/

open ConifoldTransition Manifold Set SkeinsOnBranes.Flat
open scoped Manifold ContDiff

namespace SkeinCount

/-- A holomorphic map of a compact Riemann surface to `ℂ³` with boundary on `ℝ³` is locally
constant. -/
theorem isLocallyConstant_of_mapsTo_real {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {f : S → Fin 3 → ℂ} (hS : MapsTo f ((𝓡∂ 2).boundary S) (range real))
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ f)
    (h : ∀ p, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f p (EuclideanSpace.single 0 (1 : ℝ)) =
      mulI (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f p (EuclideanSpace.single 1 (1 : ℝ)))) :
    IsLocallyConstant f := by
  let v : SkeinsOnBranes.NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
    { carrier := S
      orientation := BorderedRiemannSurface.orientation S
      orientation_eq := fun _ => rfl
      toFun := f
      contMDiff_toFun := hf
      nodes := ∅
      isNodeSet := SkeinsOnBranes.isNodeSet_empty _ }
  have hpos : ∀ q, v.partialDeriv q 1 ≠ 0 →
      0 < symplectic.toFun (v.toFun q) ![v.partialDeriv q 1, v.partialDeriv q 0] := fun q hq => by
    rw [show v.partialDeriv q 0 = mulI (v.partialDeriv q 1) from h q]
    exact isTamed (f q) _ hq
  have hv : ∀ q, v.partialDeriv q 1 = 0 := by
    by_contra! hq
    obtain ⟨q, hq⟩ := hq
    refine (StatementNotions.CurveArea.integral_pullback_pos
      (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero symplectic).1 v (fun q => ?_)
      ⟨q, hpos q hq⟩).ne' ?_
    · by_cases h0 : v.partialDeriv q 1 = 0
      · rw [h0]
        exact ((symplectic.toFun (v.toFun q)).map_coord_zero 0 rfl).ge
      · exact (hpos q h0).le
    · rw [FlatPair.extDeriv_liouville]
      exact integral_pullback_extDeriv_eq_zero _ FlatPair.isSmoothForm_liouville
        (FlatPair.vanishesOn_liouville subset_rfl) hf hS
  refine isLocallyConstant_of_mfderiv_eq_zero hf fun q => ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
  have hi : v.partialDeriv q i = 0 := by
    fin_cases i
    exacts [(h q).trans ((congrArg mulI (hv q)).trans (map_zero _)), hv q]
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact hi

/-- **Closed holomorphic curves in the resolved conifold lie in the zero section**, for the complex
structure. -/
theorem mem_zeroSection_of_isHolomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hinj : Function.Injective e) (hr : range e ⊆ resolvedConifold)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (J x v) =
      complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v))
    {u : BareMap (∅ : Set X)} (hu : u.IsHolomorphic fun _ => J) (p : u.carrier) :
    e (u.toFun p) ∈ zeroSection := by
  have hS : (𝓡∂ 2).boundary u.carrier = ∅ := subset_empty_iff.1 u.mapsTo_boundary
  have hc : ∀ i j, IsLocallyConstant fun q => (e (u.toFun q)).2 i j := fun i j => by
    let A : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] Fin 3 → ℂ :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 0).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).comp
            (ContinuousLinearMap.snd ℝ _ _))
    have hA : ∀ q w, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => A (e (u.toFun q))) q w =
        A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e (u.toFun q)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q w)) := fun q w => by
      have h1 := ((he (u.toFun q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := (A.hasFDerivAt (x := e (u.toFun q))).hasMFDerivAt.comp q h1
      exact DFunLike.congr_fun h2.mfderiv w
    have hAc : ∀ y v, A (ConifoldTransition.complexStructure y v) = mulI (A v) := fun y v => by
      ext k
      simp [A, ConifoldTransition.complexStructure, mulI_apply, Pi.single_apply]
    exact (isLocallyConstant_of_mapsTo_real (f := fun q => A (e (u.toFun q)))
      (hS ▸ mapsTo_empty _ _) (A.contDiff.contMDiff.comp (he.comp hu.1)) fun q => (hA q _).trans
        ((congrArg (fun w => A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e
          (u.toFun q) w)) (hu.2 q)).trans ((congrArg A (hJ _ _)).trans ((hAc _ _).trans
            (congrArg mulI (hA q _).symm))))).comp fun z => z 0
  by_contra h0
  obtain ⟨q, hq, hne⟩ := u.isBare p
  have h2 : (e (u.toFun q)).2 = (e (u.toFun p)).2 := funext fun i => funext fun j =>
    (hc i j).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
  have hm := fun x => hr (mem_range_self x)
  have h0' : (e (u.toFun p)).2 ≠ 0 := fun h => h0 ⟨hm _, h⟩
  exact hne (hinj (injOn_snd_resolvedConifold ⟨hm _, fun h => h0' (h2 ▸ h.2)⟩ ⟨hm _, h0⟩ h2))

end SkeinCount
