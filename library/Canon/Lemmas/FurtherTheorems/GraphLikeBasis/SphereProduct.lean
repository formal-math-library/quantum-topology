/-
Products of a planar surface and an interval in the three-sphere.
-/
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ChartCut
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# Rounded products in the three-sphere

The product of a surface with boundary in the plane and an interval lies in space.  With its edges
rounded it is one piece of the three-sphere, and its exterior is the other one.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_sphereProduct`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace Manifold

/-- A lift of a smooth map through an injective local diffeomorphism is smooth. -/
theorem contMDiff_of_isLocalDiffeomorph_comp {E E' E'' H H' H'' M N X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace X] [ChartedSpace H'' X]
    {Ψ : N → X} (hΨ : IsLocalDiffeomorph I' I'' ∞ Ψ) (hi : Injective Ψ) {κ : M → N} {j : M → X}
    (hj : ContMDiff I I'' ∞ j) (h : ∀ w, Ψ (κ w) = j w) : ContMDiff I I' ∞ κ := by
  have hc : Continuous κ := (hΨ.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding
    |>.continuous_iff.2 (by rw [show Ψ ∘ κ = j from funext h]; exact hj.continuous)
  intro w
  obtain ⟨Φ, hw, hΦ⟩ := hΨ (κ w)
  have h1 : ∀ᶠ w' in 𝓝 w, κ w' = Φ.symm (j w') := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hw)] with w' hw'
    rw [← h, hΦ hw']
    exact (Φ.left_inv hw').symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  refine ContMDiffAt.comp w ?_ (hj w)
  refine Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ?_)
  rw [← h, hΦ hw]
  exact Φ.map_source hw

end Manifold

namespace FurtherTheorems.GraphLikeBasis

/-- **Rounded products in the three-sphere.**  Let `ρ` be a function on an open part of the plane
which shows the surface `ρ ≥ 0` as a compact surface with an open collar.  The product of this
surface and an interval, with its edges rounded, is a piece of the three-sphere. -/
theorem exists_sphereProduct (R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    [ConnectedSpace R] {ρ : R → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ (o : Manifold.Orientation (𝓡 2) R) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S) (N : ExtendedBordismB S ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (κ : H.toBordismB.carrier → R × ℝ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧
      ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ ∧ Injective κ ∧
      H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) κ ∧
      range κ = {q | q.2 ^ 2 ≤ ρ q.1} := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let N : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{q | (L.symm q).1 ∈ R}, R.isOpen.preimage (by fun_prop)⟩
  let e : N ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ R × ℝ :=
    { toFun := fun q => (⟨(L.symm q).1, q.2⟩, (L.symm q).2)
      invFun := fun p => ⟨L (p.1, p.2), by
        show (L.symm (L _)).1 ∈ R
        rw [L.symm_apply_apply]
        exact p.1.2⟩
      left_inv := fun q => Subtype.ext (L.apply_symm_apply q)
      right_inv := fun p => Prod.ext (Subtype.ext (by simp)) (by simp)
      contMDiff_toFun := fun q => by
        refine ContMDiffAt.prodMk ?_ ?_
        · rw [← ContMDiffAt.subtypeVal_comp_iff]
          exact (contDiff_fst.comp L.symm.contDiff).contMDiff.contMDiffAt.comp q
            (contMDiff_subtype_val q)
        · exact (contDiff_snd.comp L.symm.contDiff).contMDiff.contMDiffAt.comp q
            (contMDiff_subtype_val q)
      contMDiff_invFun := fun p => by
        rw [← ContMDiffAt.subtypeVal_comp_iff]
        exact L.contDiff.contMDiff.contMDiffAt.comp p
          (((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd) p) }
  let ψ : N → (BordismB.sphere 2).carrier := fun q => CGP.UnitBall.s3Diffeo (Knot.stereoInv q)
  have hψ : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ := fun q =>
    ((Manifold.isLocalDiffeomorph_subtype_val N q).comp _ _
      (Manifold.isLocalDiffeomorph_stereoInv _)).comp _ _
        (CGP.UnitBall.s3Diffeo.isLocalDiffeomorph _)
  have hψi : Injective ψ := fun q q' h =>
    Subtype.ext (Knot.stereoInv_injective (CGP.UnitBall.s3Diffeo.injective h))
  let f : R × ℝ → ℝ := fun p => ρ p.1 - p.2 ^ 2
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f := contMDiff_sub_sq hρ
  -- the product is cut out of the three-sphere
  obtain ⟨T, W₁, W₂, j₁, j₂, hG, h₁, -⟩ := exists_isGluing_domain (m := 2) (W := BordismB.sphere 2)
    (s := 0) (ρ := fun q => -f (e q)) hψ hψi (hf.comp e.contMDiff).neg
    (by
      have h := (isCompact_le_sub_sq hρ.continuous hc (-1)).image e.symm.continuous
      refine h.of_isClosed_subset (isClosed_le (hf.comp e.contMDiff).neg.continuous
        continuous_const) fun q hq => ⟨e q, ?_, e.symm_apply_apply q⟩
      have hq : -f (e q) ≤ 1 := hq
      show -1 ≤ f (e q)
      linarith) zero_lt_one fun q hq hcrit => by
        have hq : -f (e q) = 0 := hq
        have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e) q = 0 :=
          neg_eq_zero.1 (mfderiv_neg.symm.trans hcrit.2)
        refine mfderiv_sub_sq_ne_zero hρ h0 (e q) (neg_nonneg.1 hq.ge)
          (ContinuousLinearMap.ext fun v => ?_)
        obtain ⟨w, rfl⟩ :=
          ((e.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).surjective v
        exact DFunLike.congr_fun ((mfderiv_comp q (hf.mdifferentiableAt (by simp))
          (e.contMDiff.mdifferentiableAt (by simp))).symm.trans h1) w
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℝ T
  obtain ⟨β₀, hβ₀, hL₀⟩ := ExtendedSurface.empty.isLagrangian
  let S : ExtendedSurface := ⟨T, W₁.pushLagrangian ExtendedSurface.empty.lagrangian, β, hβ,
    W₁.isLagrangianB_pushLagrangian hβ₀ hβ hL₀⟩
  -- the coordinates on the product
  have hex : ∀ w, ∃ q, -f (e q) ≤ 0 ∧ ψ q = j₁ w := fun w => h₁.subset (mem_range_self w)
  choose κ' hκ' hκ using hex
  let Ψ : R × ℝ → (BordismB.sphere 2).carrier := ψ ∘ e.symm
  have hΨ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ Ψ := fun p =>
    (e.symm.isLocalDiffeomorph p).comp _ _ (hψ _)
  have hΨi : Injective Ψ := hψi.comp e.symm.injective
  have hΨκ : ∀ w, Ψ (e (κ' w)) = j₁ w := fun w => by
    show ψ (e.symm (e (κ' w))) = _
    rw [e.symm_apply_apply, hκ]
  have hsm : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun w => e (κ' w) :=
    Manifold.contMDiff_of_isLocalDiffeomorph_comp hΨ hΨi hG.contMDiff_left hΨκ
  -- the orientation
  have hb : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) Ψ p) := fun p =>
    ((hΨ p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) 1 Ψ := hΨ.contMDiff.of_le (by simp)
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 2) R,
      (Skein.thickenedOrientation o).Preserves (BordismB.sphere 2).orientation Ψ := by
    let o₀ := (Manifold.Orientation.euclidean 2).restrictOpens R
    rcases Manifold.Orientation.eq_or_eq_neg ((BordismB.sphere 2).orientation.comap Ψ h1 hb)
        (Skein.thickenedOrientation o₀) with h | h
    · exact ⟨o₀, (Manifold.Orientation.preserves_iff_eq_comap h1 hb).2 h.symm⟩
    · exact ⟨-o₀, (Manifold.Orientation.preserves_iff_eq_comap h1 hb).2
        ((Manifold.Orientation.neg_prod _ _).trans h.symm)⟩
  refine ⟨o, S, ⟨W₁, 0⟩, ⟨W₂, β.maslovIndexB (W₁.pushLagrangian ExtendedSurface.empty.lagrangian)
    S.lagrangian (W₂.pullLagrangian ExtendedSurface.empty.lagrangian)⟩, j₁, j₂, fun w => e (κ' w),
    ⟨hG, β, hβ, by rw [zero_add]; exact (sub_self _).symm⟩, hsm, fun w w' h => ?_, fun w => ?_, ?_⟩
  · have h : e (κ' w) = e (κ' w') := h
    exact hG.injective_left (by rw [← hΨκ, ← hΨκ, h])
  · have hj := hG.preserves_left
    refine (ho _).of_comp_left ?_ (hΨ.contMDiff.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
    rw [show Ψ ∘ (fun w => e (κ' w)) = j₁ from funext hΨκ]
    exact hj w
  · ext p
    constructor
    · rintro ⟨w, rfl⟩
      have h : -(ρ (e (κ' w)).1 - (e (κ' w)).2 ^ 2) ≤ 0 := hκ' w
      show (e (κ' w)).2 ^ 2 ≤ ρ (e (κ' w)).1
      linarith
    · intro h
      have h : p.2 ^ 2 ≤ ρ p.1 := h
      obtain ⟨w, hw⟩ := h₁.superset ⟨e.symm p, by
        show -(ρ (e (e.symm p)).1 - (e (e.symm p)).2 ^ 2) ≤ 0
        rw [e.apply_symm_apply]
        linarith, rfl⟩
      exact ⟨w, hΨi ((hΨκ w).trans hw)⟩

end FurtherTheorems.GraphLikeBasis
