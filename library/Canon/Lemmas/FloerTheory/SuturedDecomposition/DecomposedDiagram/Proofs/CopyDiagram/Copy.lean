/-
Pulling fields and their zeros back to a copy of the cut model.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.ModelCopy
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The copy of the cut model

The identification of a copy with the region of a cut model is a local diffeomorphism inside, so
it pulls back fields, their standard zeros and their integral curves.

## Main results

* `FarFloer.Sutured.CutData.IsModelCopy.isInteriorPoint_iff`
* `FarFloer.Sutured.CutData.IsModelCopy.hasStandardZero_pull`
* `FarFloer.Sutured.CutData.IsModelCopy.isMIntegralCurveOn_lift`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured.CutData.IsModelCopy

open _root_.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ} {K : CutData D C S}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}
  (hK : K.IsModelCopy γN e a)

include hK

theorem mem_region (q : MN) : e q ∈ K.region :=
  hK.range_eq.subset (mem_range_self q)

theorem mem_domain (q : MN) : e q ∈ K.domain :=
  K.region_subset_domain (hK.mem_region q)

theorem abs_level_le (q : MN) : |K.level (e q)| ≤ 3 / 4 := by
  have h := hK.mem_region q
  exact ((K.isBandProfile.steepProfile_le_iff (K.radius_mem h) _).1 h.2).trans
    (K.isBandProfile.profileHeight_spec (K.radius_mem h)).1.2

/-- The interior is strictly above the profile. -/
theorem isInteriorPoint_iff (q : MN) : (𝓡∂ 3).IsInteriorPoint q ↔
    steepProfile K.width K.profile (K.level (e q)) < K.radius (e q) := by
  rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint, lt_iff_le_and_ne, ne_eq,
    ← hK.mem_boundary_iff q]
  exact ⟨fun h => ⟨(hK.mem_region q).2, h⟩, And.right⟩

/-- A point strictly above the profile is the image of an interior point. -/
theorem exists_preimage {x : M} (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier)
    (h : steepProfile K.width K.profile (K.level x) < K.radius x) :
    ∃ q, (𝓡∂ 3).IsInteriorPoint q ∧ e q = x := by
  obtain ⟨q, rfl⟩ := hK.range_eq.superset (show x ∈ K.region from ⟨hx, h.le⟩)
  exact ⟨q, (hK.isInteriorPoint_iff q).2 h, rfl⟩

theorem bijective_mfderiv (q : MN) : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q) := by
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) e q
  have hA : Injective A := hK.injective_mfderiv q
  exact ⟨hA, LinearMap.surjective_of_injective (f := A.toLinearMap) hA⟩

theorem isInvertible_mfderiv (q : MN) : (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q).IsInvertible := by
  have hb := hK.bijective_mfderiv q
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) e q
  obtain ⟨L, hL⟩ : ∃ L : E3 ≃L[ℝ] E3, (L : E3 →L[ℝ] E3) = A :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact ⟨L, hL⟩

theorem mfderiv_mpullback (X : ∀ x : M, TangentSpace (𝓡∂ 3) x) (q : MN) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e X q) = X (e q) :=
  (hK.isInvertible_mfderiv q).self_apply_inverse _

theorem isLocalDiffeomorphAt {q : MN} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e q :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hq
    (Eventually.of_forall hK.contMDiff) (hK.bijective_mfderiv q)

/-- A function on the domain composed with the map has the composed differential. -/
theorem mfderiv_comp_apply {u : M → ℝ} (hu : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u K.domain) (q : MN)
    (v : TangentSpace (𝓡∂ 3) q) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (u ∘ e) q v) =
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u (e q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q v)) :=
  _root_.mfderiv_comp_apply q
    ((hu.contMDiffAt (K.isOpen_domain.mem_nhds (hK.mem_domain q))).mdifferentiableAt (by simp))
    ((hK.contMDiff q).mdifferentiableAt (by simp)) v

/-- The standard zeros are pulled back. -/
theorem hasStandardZero_pull {X : ∀ x : M, TangentSpace (𝓡∂ 3) x} {q : MN}
    (hq : (𝓡∂ 3).IsInteriorPoint q) {k : ℕ} (hz : HasStandardZero X (e q) k) :
    HasStandardZero (VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e X) q k := by
  obtain ⟨-, ψ, hψ, hqψ, hread⟩ := hz
  obtain ⟨Ψ, hqΨ, hΨ⟩ := hK.isLocalDiffeomorphAt hq
  let φ := Ψ.toOpenPartialHomeomorph.trans ψ
  have hval : ∀ r ∈ φ.source, φ r = ψ (e r) := fun r hr => congrArg ψ (hΨ hr.1).symm
  have hsub : ∀ r ∈ φ.source, e r ∈ ψ.source := fun r hr => (hΨ hr.1).symm ▸ hr.2
  have hmem : φ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ MN := φ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hψ).comp (Ψ.contMDiffOn_toFun.mono inter_subset_left)
      fun r hr => hr.2)
    ((Ψ.contMDiffOn_invFun.mono fun z hz => hz).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left) fun z hz => hz.2)
  have hqφ : q ∈ φ.source :=
    ⟨hqΨ, (show Ψ.toPartialEquiv q ∈ ψ.source from (hΨ hqΨ).symm ▸ hqψ)⟩
  refine ⟨hq, φ, hmem, hqφ, fun r hr => ?_⟩
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) (fun x => (ψ x).1) (e r) :=
    ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hψ)).contMDiffAt
      (ψ.open_source.mem_nhds (hsub r hr))).mdifferentiableAt (n := ∞) (by simp)
  have hev : (fun x => (φ x).1) =ᶠ[𝓝 r] (fun x => (ψ x).1) ∘ e := by
    filter_upwards [φ.open_source.mem_nhds hr] with x hx
    rw [Function.comp_apply, hval x hx]
  rw [hev.mfderiv_eq, hval r hr, hval q hqφ,
    _root_.mfderiv_comp_apply r hd ((hK.contMDiff r).mdifferentiableAt (by simp)),
    hK.mfderiv_mpullback]
  exact hread (e r) (hsub r hr)

/-- A curve strictly inside the region lifts to a curve of a field over it. -/
theorem isMIntegralCurveOn_lift {X : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    {w : ∀ q : MN, TangentSpace (𝓡∂ 3) q} {c : ℝ → MN} {s : Set ℝ}
    (hc : IsMIntegralCurveOn (e ∘ c) X s) (hcc : ContinuousOn c s)
    (hint : ∀ t ∈ s, (𝓡∂ 3).IsInteriorPoint (c t))
    (hw : ∀ t ∈ s, mfderiv (𝓡∂ 3) (𝓡∂ 3) e (c t) (w (c t)) = X (e (c t))) :
    IsMIntegralCurveOn c w s := by
  intro t ht
  obtain ⟨Ψ, hqΨ, hΨ⟩ := hK.isLocalDiffeomorphAt (hint t ht)
  have hΨe : Ψ (c t) = e (c t) := (hΨ hqΨ).symm
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) Ψ.symm (e (c t)) := by
    rw [← hΨe]
    exact (Ψ.symm.contMDiffOn_toFun.contMDiffAt
      (Ψ.open_target.mem_nhds (Ψ.map_source hqΨ))).mdifferentiableAt (by simp)
  have h1 := hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hc t ht)
  have hev : (fun r => Ψ.symm (e (c r))) =ᶠ[𝓝[s] t] c := by
    filter_upwards [(hcc t ht).eventually (Ψ.open_source.mem_nhds hqΨ)] with r hr
    rw [hΨ hr]
    exact Ψ.left_inv hr
  have hback : ∀ v : TangentSpace (𝓡∂ 3) (c t),
      (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) Ψ.symm (e (c t))
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) e (c t) v)) = v := fun v => by
    have hev' : Ψ.symm ∘ e =ᶠ[𝓝 (c t)] id := by
      filter_upwards [Ψ.open_source.mem_nhds hqΨ] with r hr
      rw [Function.comp_apply, hΨ hr]
      exact Ψ.left_inv hr
    have h2 := _root_.mfderiv_comp_apply (c t) hd
      ((hK.contMDiff (c t)).mdifferentiableAt (by simp)) v
    rw [hev'.mfderiv_eq, mfderiv_id] at h2
    exact h2.symm
  refine (h1.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ht).symm).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun b => ?_
  show (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) Ψ.symm (e (c t)) ((show ℝ from b) • X (e (c t)))) =
    (show ℝ from b) • (show E3 from w (c t))
  rw [map_smul, ← hw t ht]
  exact congrArg ((show ℝ from b) • ·) (hback _)

end FarFloer.Sutured.CutData.IsModelCopy

end
