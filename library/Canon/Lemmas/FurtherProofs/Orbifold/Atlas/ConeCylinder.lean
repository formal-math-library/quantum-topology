/-
Cylinders over orbifolds along submanifolds of codimension two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Diffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Tangent

/-!
# Cylinders over orbifolds as manifolds with local equations

A collar of a manifold with local equations on which the equations do not depend on the time is the
cylinder over an orbifold.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.isLocalDiffeomorphAt_coneSphere`: cylinders over the
  3-sphere with cone angle `π` along a link.
* `FurtherProofs.Orbifold.ConeManifold.isLocalDiffeomorphAt_prod`: cylinders over a manifold with
  local equations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Module Manifold Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {p : N → M} {f : M → ℂ} {w : N → ℂ} {y : N}

/-- Square roots on cylinders. -/
theorem IsRootAt.prod (h : IsRootAt I J p f w y) (t : ℝ) :
    IsRootAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (Prod.map id p) (f ∘ Prod.snd) (w ∘ Prod.snd)
      (t, y) where
  eventually_contMDiffAt_proj := by
    filter_upwards [continuousAt_snd.eventually h.eventually_contMDiffAt_proj] with z hz
    exact contMDiffAt_id.prodMap' hz
  eventually_contMDiffAt := by
    filter_upwards [continuousAt_snd.eventually h.eventually_contMDiffAt] with z hz
    exact hz.comp z contMDiffAt_snd
  eventually_sq := (continuous_snd.tendsto (t, y)).eventually h.eventually_sq
  eq_zero v hv hv' := by
    have hp := h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
    have hw := h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id hp] at hv
    rw [mfderiv_comp (t, y) hw mdifferentiableAt_snd, mfderiv_snd] at hv'
    have h1 := congrArg Prod.fst hv
    have h2 := h.eq_zero v.2 (congrArg Prod.snd hv) hv'
    rw [mfderiv_id] at h1
    exact Prod.ext h1 h2

end

/-- The root of a double cover of the 3-sphere is a square root. -/
theorem DoubleCover.isRootAt {ζ : SimpleFunction} (y : DoubleCover ζ) :
    IsRootAt (𝓡 3) (𝓡 3) ((toConeSphere ζ).symm ∘ proj) (fun x => ζ.toFun (toQuaternion x)) root
      y := by
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ ((toConeSphere ζ).symm ∘ proj) :=
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_point).codRestrict_sphere _
  refine ⟨.of_forall hc, .of_forall contMDiff_root, .of_forall fun z => ?_, fun v hv hv' => ?_⟩
  · rw [root_sq]
    exact congrArg ζ.toFun (congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply z.proj)).symm
  · have h1 : (point : DoubleCover ζ → ℍ[ℝ]) =
        (fun x => toQuaternion x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ]) ∘
          ((toConeSphere ζ).symm ∘ proj) := funext fun z =>
      (congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply z.proj)).symm
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x :=
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
      Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere
    have h3 := (contMDiff_pair.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    refine (injective_iff_map_eq_zero _).1 (injective_ambient y) v (Prod.ext ?_ ?_)
    · refine (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ).hasMFDerivAt.comp y h3).mfderiv
        v).symm.trans ?_
      change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y v = 0
      rw [h1, mfderiv_comp y (h2.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
      exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) _ _) hv).trans (map_zero _)
    · exact (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).hasMFDerivAt.comp y h3).mfderiv
        v).symm.trans hv'

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
  [ChartedSpace K N]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K' M] [IsManifold J' ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J' M}

open OrbifoldSpace in
/-- **Collars** on which the equations do not depend on the time are cylinders over orbifolds. -/
theorem ConeManifold.isLocalDiffeomorphAt_cylinder (hX : IsSharp I X) (q : X ≃ₜ N) {f : N → ℂ}
    {x : X} {w : Cover I X → ℂ} (hw : IsRootAt I J (q ∘ proj) f w (lift x))
    (hE : finrank ℝ E = finrank ℝ F) {ψ : ℝ × N → M} {t : ℝ}
    (hψ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) J' ∞ ψ (t, q x)) {l : D.Index}
    (hl : ψ (t, q x) ∈ D.source l)
    (h : IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation l ∘ ψ) (f ∘ Prod.snd) (t, q x)) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F')
      (ψ ∘ Prod.map id q) (t, x) := by
  have hF : finrank ℝ (ℝ × F) = finrank ℝ F' :=
    (hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have h1 := hw.prod t
  obtain ⟨w', h2⟩ := h1.exists_of_isConformalAt (by
    simpa only [Prod.map_apply, comp_apply, proj_lift, id] using h)
  have h3 := h2.postcomp (by
    simpa only [Prod.map_apply, comp_apply, proj_lift, id] using hψ)
  obtain ⟨Φ, hx, hΦ⟩ := hψ
  let j : OpenPartialHomeomorph (ℝ × X) (ConeManifold D) :=
    ((Homeomorph.refl ℝ).prodCongr q).toOpenPartialHomeomorph.trans Φ.toOpenPartialHomeomorph
  have hj : (t, x) ∈ j.source := ⟨mem_univ _, hx⟩
  refine (D.isLocalDiffeomorphAt hX.prod isSharp hj (π := ψ ∘ Prod.map id q) (π' := id)
    (fun u hu => (hΦ hu.2).symm) (injOn_id _) ⟨l, w', ?_, h3⟩ (isCoverAt _)
    ((finrank_prod ..).trans ((congrArg _ hE).trans (finrank_prod ..).symm) |>.trans hF)
    rfl).congr_of_eventuallyEq ?_
  · simpa only [comp_apply, proj_lift, Prod.map_apply, id] using hl
  · filter_upwards [j.open_source.mem_nhds hj] with u hu using hΦ hu.2

/-- **Collars of the 3-sphere** with cone angle `π` along a link. -/
theorem ConeManifold.isLocalDiffeomorphAt_coneSphere {ζ : SimpleFunction} {x : ConeSphere ζ}
    {ψ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {t : ℝ}
    (hψ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) J' ∞ ψ (t, (toConeSphere ζ).symm x))
    {l : D.Index} (hl : ψ (t, (toConeSphere ζ).symm x) ∈ D.source l)
    (h : IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation l ∘ ψ)
      (fun p => ζ.toFun (toQuaternion p.2)) (t, (toConeSphere ζ).symm x)) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F')
      (ψ ∘ Prod.map id (toConeSphere ζ).symm) (t, x) :=
  isLocalDiffeomorphAt_cylinder DoubleCover.isFiniteQuotient.isSharp _ (DoubleCover.isRootAt _) rfl
    hψ hl h

end

/-- **Cylinders** over a manifold with local equations. -/
theorem ConeManifold.isLocalDiffeomorphAt_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [J.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N] {C : ConeStructure J N}
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
    [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M : Type}
    [TopologicalSpace M] [ChartedSpace K' M] [IsManifold J' ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : ConeStructure J' M} {ψ : ℝ × N → M} {t : ℝ} {x : N}
    (hψ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) J' ∞ ψ (t, x)) {k : C.Index} {l : D.Index}
    (hk : x ∈ C.source k) (hl : ψ (t, x) ∈ D.source l)
    (h : IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation l ∘ ψ) (C.equation k ∘ Prod.snd) (t, x)) :
    OrbifoldSpace.IsLocalDiffeomorphAt (X := ℝ × ConeManifold C) (Y := ConeManifold D)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F') ψ (t, x) := by
  have h1 (y : OrbifoldSpace.Cover 𝓘(ℝ, F) (ConeManifold C)) (hy : OrbifoldSpace.proj y = x) :
      ∃ w, IsRootAt (M := N) 𝓘(ℝ, F) J (OrbifoldSpace.proj (X := ConeManifold C)) (C.equation k) w
        y := by
    subst hy
    obtain ⟨k', w, hk', hw⟩ := isCoverAt y
    exact hw.exists_of_isConformalAt (C.isEquationSystem.isConformalAt hk hk')
  obtain ⟨w, hw⟩ := h1 _ (OrbifoldSpace.proj_lift _)
  exact isLocalDiffeomorphAt_cylinder (X := ConeManifold C) isSharp (.refl N) hw rfl hψ hl h

end FurtherProofs.Orbifold
