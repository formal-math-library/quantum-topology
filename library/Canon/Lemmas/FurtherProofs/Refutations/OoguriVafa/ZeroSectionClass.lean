/-
Holomorphic curves with the class of a curve in the zero section of the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Curves with a class of the zero section

Let a solid torus in the resolved conifold be Lagrangian for two Kähler forms `σ` and `σ'` such that
`2σ' - σ` is the form of the cone.  The area of the cone form is then determined by the relative
class of a curve.  It vanishes for the curves in the zero section, and a holomorphic curve for which
it vanishes lies in the zero section.

## Main results

* `FurtherProofs.OoguriVafa.exists_coneArea`: the area of the cone form.
* `FurtherProofs.OoguriVafa.mem_zeroSection_of_hasClass`: holomorphic curves with boundary on the
  solid torus and the class of a curve in the zero section.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Manifold Set SkeinCount
open scoped ContDiff Manifold

namespace FurtherProofs.OoguriVafa

/-- The cone form on a complex line is half the square of the length of the matrix part. -/
theorem coneForm_complexStructure (y v : Coord) :
    coneForm ![v, complexStructure y v] = 1 / 2 * ∑ i, ∑ j, Complex.normSq (v.2 i j) := by
  rw [coneForm_apply]
  simp [complexStructure, Complex.normSq_apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A holomorphic curve on which the cone form vanishes lies in the zero section. -/
theorem mem_zeroSection_of_coneForm {L : Set X}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hinj : Function.Injective e)
    (hr : range e ⊆ resolvedConifold)
    (hJ : ∀ x v, mvfderiv 𝓘(ℝ, E) e x (J x v) = complexStructure (e x) (mvfderiv 𝓘(ℝ, E) e x v))
    {u : BareMap L} (hu : u.IsHolomorphic fun _ => J)
    (h0 : ∀ p, (mvfderiv 𝓘(ℝ, E) e (u.toFun p)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))).2 = 0)
    (p : u.carrier) : e (u.toFun p) ∈ zeroSection := by
  let A : Coord →L[ℝ] Fin 2 → Fin 2 → ℂ := ContinuousLinearMap.snd ℝ _ _
  have hA : ∀ q w, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q => A (e (u.toFun q))) q w =
      A (mvfderiv 𝓘(ℝ, E) e (u.toFun q) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q w)) := fun q w => by
    have h1 := ((he (u.toFun q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (A.hasFDerivAt (x := e (u.toFun q))).hasMFDerivAt.comp q h1
    exact DFunLike.congr_fun h2.mfderiv w
  have h1 : ∀ q, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q => A (e (u.toFun q))) q = 0 :=
    fun q => ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => by
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        refine (hA q _).trans ?_
        fin_cases i
        · refine (congrArg (fun w => A (mvfderiv 𝓘(ℝ, E) e (u.toFun q) w)) (hu.2 q)).trans
            ((congrArg A (hJ _ _)).trans ?_)
          exact (congrArg (Complex.I • ·) (h0 q)).trans (smul_zero _)
        · exact h0 q)
  have hc : IsLocallyConstant fun q => A (e (u.toFun q)) :=
    isLocallyConstant_of_mfderiv_eq_zero (A.contDiff.contMDiff.comp (he.comp hu.1)) h1
  by_contra hp
  obtain ⟨q, hq, hne⟩ := u.isBare p
  have h2 : (e (u.toFun q)).2 = (e (u.toFun p)).2 := hc.apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hq mem_connectedComponent
  have hm := fun x => hr (mem_range_self x)
  have hp' : (e (u.toFun p)).2 ≠ 0 := fun h => hp ⟨hm _, h⟩
  exact hne (hinj (injOn_snd_resolvedConifold ⟨hm _, fun h => hp' (h2 ▸ h.2)⟩ ⟨hm _, hp⟩ h2))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The values of the form of the cone on an embedded copy of the resolved conifold. -/
theorem pullback_coneForm_apply (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (fun _ => coneForm) x ![v, w] =
      coneForm ![mvfderiv 𝓘(ℝ, E) e x v, mvfderiv 𝓘(ℝ, E) e x w] :=
  congrArg coneForm (funext fun k => by fin_cases k <;> rfl)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

omit [FiniteDimensional ℝ E] in
/-- The area of the form of the cone vanishes for the curves in the zero section. -/
theorem integral_coneForm_eq_zero (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) {v : S → X}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) (h0 : ∀ q, e (v q) ∈ zeroSection) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (pullback (𝓡∂ 2) 𝓘(ℝ, E) v
      (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm)) = 0 := by
  have hv' : ∀ q (b : EuclideanSpace ℝ (Fin 2)),
      (mvfderiv 𝓘(ℝ, E) e (v q) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v q b)).2 = 0 := fun q b => by
    have h1 := ((he (v q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hv q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)).hasFDerivAt
      (x := e (v q))).hasMFDerivAt.comp q h1
    have h3 : (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)) ∘ e ∘ v =
        fun _ => 0 := funext fun q => (h0 q).2
    rw [h3] at h2
    exact (DFunLike.congr_fun ((hasMFDerivAt_const _ _).mfderiv.symm.trans h2.mfderiv) b).symm
  have hz : ∀ a b : Coord, a.2 = 0 → coneForm ![a, b] = 0 := fun a b ha => by
    rw [coneForm_apply, ha]
    simp
  have hγ : IsSmoothForm 𝓘(ℝ, E) (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm) :=
    ((isSmoothForm_self_iff _).2 contDiff_const).pullback he
  have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
    (hγ.pullback hv).continuousInCharts (hγ.pullback hv).continuousInCharts
    finrank_euclideanSpace_fin.symm
  refine left_eq_add.1 (Eq.trans (congrArg _ (funext fun q => ContinuousAlternatingMap.ext
    fun b => ?_)) h1)
  have hb : pullback (𝓡∂ 2) 𝓘(ℝ, E) v (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm) q b =
      0 := by
    exact (congrArg (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (fun _ => coneForm) (v q)) (funext fun k => by
      fin_cases k <;> rfl)).trans ((pullback_coneForm_apply _ (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v q (b 0))
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v q (b 1))).trans (hz _ _ (hv' q (b 0))))
  exact hb.trans ((congrArg₂ (· + ·) hb hb).trans (add_zero _)).symm

/-- **The area of the form of the cone** is determined by the class of a curve, if its boundary lies
on a solid torus that is Lagrangian for two symplectic forms `σ` and `σ'` such that `2σ' - σ` is the
form of the cone. -/
theorem exists_coneArea
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    {i : thickening Homfly.Annulus.region → X} (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
    (h : ∀ x v w, σ.toFun x ![v, w] +
        coneForm ![mvfderiv 𝓘(ℝ, E) e x v, mvfderiv 𝓘(ℝ, E) e x w] =
      σ'.toFun x ![v, w] + σ'.toFun x ![v, w])
    (hσ : pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0) (hσ' : pullback (𝓡 3) 𝓘(ℝ, E) i σ'.toFun = 0) :
    ∃ a : AlgebraicTopology.relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℝ,
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (u : S → X) (A),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u → HasClass (range i) u A →
          integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (pullback (𝓡∂ 2) 𝓘(ℝ, E) u
            (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm)) = a A := by
  obtain ⟨a, ha⟩ := exists_area_conifold σ he hr hi hσ
  obtain ⟨a', ha'⟩ := exists_area_conifold σ' he hr hi hσ'
  refine ⟨a' + a' - a, fun S _ _ _ _ u A hu hA => ?_⟩
  have hs := fun τ : SymplecticForm 𝓘(ℝ, E) X =>
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero τ).1.pullback
      hu).continuousInCharts
  have hγ : IsSmoothForm 𝓘(ℝ, E) (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm) :=
    ((isSmoothForm_self_iff _).2 contDiff_const).pullback he.contMDiff
  have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
    (hs σ) (hγ.pullback hu).continuousInCharts finrank_euclideanSpace_fin.symm
  have h2 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
    (hs σ') (hs σ') finrank_euclideanSpace_fin.symm
  rw [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, ← ha S u A hu hA, ← ha' S u A hu hA,
    eq_sub_iff_add_eq']
  refine h1.symm.trans (Eq.trans (congrArg _ (funext fun q => ?_)) h2)
  refine ContinuousAlternatingMap.ext fun b => ?_
  have hb : ∀ τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ,
      pullback (𝓡∂ 2) 𝓘(ℝ, E) u τ q b = τ (u q)
        ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u q (b 0), mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u q (b 1)] :=
    fun τ => congrArg (τ (u q)) (funext fun k => by fin_cases k <;> rfl)
  refine (congrArg₂ (· + ·) (hb _) ((hb _).trans (pullback_coneForm_apply _ _ _))).trans
    ((h _ _ _).trans ?_)
  exact (congrArg₂ (· + ·) (hb _) (hb _)).symm

/-- **Holomorphic curves with the class of a curve in the zero section** lie in the zero section, if
their boundary lies on a solid torus that is Lagrangian for two symplectic forms `σ` and `σ'` such
that `2σ' - σ` is the cone form. -/
theorem mem_zeroSection_of_hasClass
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hJ : ∀ x v, mvfderiv 𝓘(ℝ, E) e x (J x v) = complexStructure (e x) (mvfderiv 𝓘(ℝ, E) e x v))
    {i : thickening Homfly.Annulus.region → X} (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
    (h : ∀ x v w, σ.toFun x ![v, w] +
        coneForm ![mvfderiv 𝓘(ℝ, E) e x v, mvfderiv 𝓘(ℝ, E) e x w] =
      σ'.toFun x ![v, w] + σ'.toFun x ![v, w])
    (hσ : pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0) (hσ' : pullback (𝓡 3) 𝓘(ℝ, E) i σ'.toFun = 0)
    {u v : BareMap (range i)} (hu : u.IsHolomorphic fun _ => J)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (hv0 : ∀ q, e (v.toFun q) ∈ zeroSection)
    {A : AlgebraicTopology.relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : HasClass (range i) u.toFun A) (hA' : HasClass (range i) v.toFun A) (p : u.carrier) :
    e (u.toFun p) ∈ zeroSection := by
  obtain ⟨a, ha⟩ := exists_coneArea he hr hi h hσ hσ'
  refine mem_zeroSection_of_coneForm he.contMDiff he.isEmbedding.injective hr.subset hJ hu
    (fun q => ?_) p
  by_contra hq
  let w : SkeinsOnBranes.NodalMap E X :=
    { carrier := u.carrier
      orientation := BorderedRiemannSurface.orientation u.carrier
      orientation_eq := fun _ => rfl
      toFun := u.toFun
      contMDiff_toFun := hu.1
      nodes := ∅
      isNodeSet := SkeinsOnBranes.isNodeSet_empty _ }
  have hw : ∀ q, pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (fun _ => coneForm) (w.toFun q)
      ![w.partialDeriv q 1, w.partialDeriv q 0] =
      1 / 2 * ∑ j, ∑ k, Complex.normSq ((mvfderiv 𝓘(ℝ, E) e (u.toFun q)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)))).2 j k) :=
    fun q => (pullback_coneForm_apply _ _ _).trans (Eq.trans (congrArg (fun b => coneForm ![_, b])
      ((congrArg _ (hu.2 q)).trans (hJ _ _))) (coneForm_complexStructure _ _))
  refine (StatementNotions.CurveArea.integral_pullback_pos (((isSmoothForm_self_iff _).2
    contDiff_const).pullback he.contMDiff) w (fun q => ?_) ⟨q, ?_⟩).ne' ((ha _ _ A hu.1 hA).trans
      ((ha _ _ A hv hA').symm.trans (integral_coneForm_eq_zero he.contMDiff hv hv0)))
  · rw [hw]
    exact mul_nonneg one_half_pos.le (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Complex.normSq_nonneg _)
  · rw [hw]
    refine mul_pos one_half_pos (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Finset.sum_nonneg
      fun k _ => Complex.normSq_nonneg _) fun h => hq (funext fun j => funext fun k => ?_))
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Complex.normSq_nonneg _).1 h.symm j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Complex.normSq_nonneg _).1 h1 k (Finset.mem_univ k))

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
