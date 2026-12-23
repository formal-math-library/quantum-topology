/-
Cuts of the sphere with marked points on a meridian along parallels.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Cuts
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Parallel

/-!
# Cuts along parallels

The sphere with marked points on a meridian can be cut along every parallel which misses them.

## Main results

* `LevelVacua.exists_isParallelCut`: the glueing data.
-/

open scoped Manifold ContDiff Topology
open Manifold BordismB BordismB.SphereTorus BordismB.MarkedSurface Set
open FarTopology.ConformalBlocks FarTopology.ConformalBlocks.StandardSpheres

noncomputable section

namespace LevelVacua

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- A map which stretches the colatitude keeps the direction of growing colatitude. -/
private theorem ray_map_meridianRay {a b : ℝ} (ha : 0 < a) {K : Sphere2 → Sphere2 ⊕ Sphere2}
    {z : E₂} (hz : z 0 ∈ Ioo 0 1) (hz' : a * z 0 + b ∈ Ioo 0 1)
    (hK : (∀ᶠ w in 𝓝 z, K (sphPt w) = Sum.inl (sphPt !₂[a * w 0 + b, w 1])) ∨
      ∀ᶠ w in 𝓝 z, K (sphPt w) = Sum.inr (sphPt !₂[a * w 0 + b, w 1]))
    (hKd : MDifferentiableAt (𝓡 2) (𝓡 2) K (sphPt z)) {D : E₂ ≃ₗ[ℝ] E₂}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) K (sphPt z) v) :
    Module.Ray.map D (meridianRay (sphPt z)) = meridianRay (sphPt !₂[a * z 0 + b, z 1]) := by
  let f : E₂ → E₂ := fun w => !₂[a * w 0 + b, w 1]
  obtain ⟨A, hA⟩ : ∃ A : E₂ ≃ₗ[ℝ] E₂, ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) sphPt z v :=
    (preservesAt_sphPt hz.1 hz.2).imp fun _ h => h.1
  obtain ⟨A', hA'⟩ : ∃ A : E₂ ≃ₗ[ℝ] E₂, ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) sphPt (f z) v :=
    (preservesAt_sphPt (z := f z) hz'.1 hz'.2).imp fun _ h => h.1
  have hL : a * 1 - 0 * 0 ≠ 0 := by simpa using ha.ne'
  let L : E₂ ≃ₗ[ℝ] E₂ := LinearEquiv.ofPlaneMatrix a 0 0 1 hL
  have hf : HasFDerivAt f (LinearMap.toContinuousLinearMap L.toLinearMap) z := by
    rw [show f = fun w => LinearMap.toContinuousLinearMap L.toLinearMap w + !₂[b, 0] by
      funext w
      ext i
      fin_cases i <;> simp [f, L, LinearEquiv.ofPlaneMatrix_apply]]
    exact (LinearMap.toContinuousLinearMap _).hasFDerivAt.add_const _
  have hf1 : mfderiv (𝓡 2) (𝓡 2) f z (polar 1 0) = a • polar 1 0 := by
    rw [mfderiv_eq_fderiv, hf.fderiv]
    change LinearEquiv.ofPlaneMatrix a 0 0 1 hL (polar 1 0) = _
    rw [LinearEquiv.ofPlaneMatrix_apply]
    ext i
    fin_cases i <;> simp [polar]
  have h1 : (mfderiv (𝓡 2) (𝓡 2) (sphPt ∘ f) z (polar 1 0) : E₂) = a • A' (polar 1 0) := by
    refine (mfderiv_comp_apply (I' := 𝓡 2) z (contMDiff_sphPt.mdifferentiableAt (by simp))
      hf.differentiableAt.mdifferentiableAt _).trans ((hA' _).symm.trans ?_)
    exact (congrArg A' hf1).trans (map_smul A' a _)
  have key : D (A (polar 1 0)) = a • A' (polar 1 0) := by
    refine (hD _).trans (Eq.trans ?_ h1)
    rw [hA]
    refine (mfderiv_comp_apply (I' := 𝓡 2) z hKd
      (contMDiff_sphPt.mdifferentiableAt (by simp)) _).symm.trans ?_
    rcases hK with hK | hK
    · have hK' : K ∘ sphPt =ᶠ[𝓝 z] Sum.inl ∘ sphPt ∘ f := hK
      exact (DFunLike.congr_fun hK'.mfderiv_eq _).trans
        (DFunLike.congr_fun (mfderiv_inl_comp (sphPt ∘ f) z) _)
    · have hK' : K ∘ sphPt =ᶠ[𝓝 z] Sum.inr ∘ sphPt ∘ f := hK
      exact (DFunLike.congr_fun hK'.mfderiv_eq _).trans
        (DFunLike.congr_fun (mfderiv_inr_comp (sphPt ∘ f) z) _)
  rw [meridianRay_sphPt hz hA, meridianRay_sphPt hz' hA', planeRay, Module.Ray.map_apply,
    Module.Ray.map_apply, Module.Ray.map_apply]
  refine (ray_eq_iff _ _).2 ?_
  rw [key]
  exact (SameRay.refl _).pos_smul_left ha

/-- **The sphere with marked points on a meridian is cut along a parallel.** -/
theorem exists_isParallelCut {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {M M₁ M₂ : Finset ℝ}
    (hM₁ : ∀ t ∈ M₁, 0 < t ∧ t < 1) (hM₂ : ∀ t ∈ M₂, 0 < t ∧ t < 1)
    (hM : ∀ t, t ∈ M ↔ (∃ s ∈ M₁, t = c + (1 - c) * s) ∨ ∃ s ∈ M₂, t = c * s) :
    ∃ (k : _) (G : ((meridianSphere M₁).union (meridianSphere M₂)).Glueing
        (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) k (meridianSphere M)),
      IsParallelCut c G := by
  obtain ⟨k, G, hs, hb, ha⟩ := exists_parallelGlueing h0 h1
  have hc1 : 0 < 1 - c := sub_pos.2 h1
  have hpole : ∀ {x : Sphere2}, x ∈ poleSphere.points ↔ x = north ∨ x = south := fun {x} =>
    (mem_points_markedPoleSphere 0 ∅ _).trans
      ((or_iff_left (Finset.notMem_empty x)).trans mem_poles)
  have hsub : ∀ {N : Finset ℝ} {x : Sphere2}, x ∈ poleSphere.points →
      x ∈ (meridianSphere N).points :=
    fun hx => mem_points_meridianSphere.2 (Or.inl (hpole.1 hx))
  have hrN : ∀ N : Finset ℝ, (meridianSphere N).ray (northPoint 0 _ _) =
      poleSphere.ray (northPoint 0 ∅ _) := fun N =>
    (ray_northPoint 0 _ _).trans (ray_northPoint 0 ∅ _).symm
  have hrS : ∀ N : Finset ℝ, (meridianSphere N).ray (southPoint 0 _ _) =
      poleSphere.ray (southPoint 0 ∅ _) := fun N =>
    (ray_southPoint 0 _ _).trans (ray_southPoint 0 ∅ _).symm
  have hray : ∀ (N : Finset ℝ) (x : Sphere2) (hx : x ∈ poleSphere.points),
      (meridianSphere N).ray ⟨x, hsub hx⟩ = poleSphere.ray ⟨x, hx⟩ := fun N x hx => by
    rcases hpole.1 hx with rfl | rfl
    exacts [hrN N, hrS N]
  have hsub' : ∀ x ∈ (poleSphere.union poleSphere).points,
      x ∈ ((meridianSphere M₁).union (meridianSphere M₂)).points := by
    rintro (x | x) hx
    · exact Finset.inl_mem_disjSum.2 (hsub (Finset.inl_mem_disjSum.1 hx))
    · exact Finset.inr_mem_disjSum.2 (hsub (Finset.inr_mem_disjSum.1 hx))
  have hray' : ∀ x (hx : x ∈ (poleSphere.union poleSphere).points),
      ((meridianSphere M₁).union (meridianSphere M₂)).ray ⟨x, hsub' x hx⟩ =
        (poleSphere.union poleSphere).ray ⟨x, hx⟩ := by
    rintro (x | x) hx
    · exact hray M₁ x (Finset.inl_mem_disjSum.1 hx)
    · exact hray M₂ x (Finset.inr_mem_disjSum.1 hx)
  -- the images of the points of the meridian
  have h₁ : ∀ s ∈ M₁, sphPt !₂[c + (1 - c) * s, 1 / 2] ∉ range G.seam ∧
      G.collapse (sphPt !₂[c + (1 - c) * s, 1 / 2]) = Sum.inl (sphPt !₂[s, 1 / 2]) := by
    intro s hs'
    obtain ⟨hs0, hs1⟩ := hM₁ s hs'
    have hlt : c < c + (1 - c) * s := lt_add_of_pos_right _ (mul_pos hc1 hs0)
    have hle : c + (1 - c) * s ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hs]
      rintro ⟨r, hr⟩
      have h := congrArg colatitude hr
      rw [colatitude_sphPt (z := !₂[c + (1 - c) * s, 1 / 2]) (h0.trans hlt).le hle,
        colatitude_sphPt (z := !₂[c, r]) h0.le h1.le] at h
      exact hlt.ne' h
    · rw [hb _ _ hlt hle, add_sub_cancel_left, mul_div_cancel_left₀ _ hc1.ne']
  have h₂ : ∀ s ∈ M₂, sphPt !₂[c * s, 1 / 2] ∉ range G.seam ∧
      G.collapse (sphPt !₂[c * s, 1 / 2]) = Sum.inr (sphPt !₂[s, 1 / 2]) := fun s hs' => by
    obtain ⟨hs0, hs1⟩ := hM₂ s hs'
    have hlt : c * s < c := mul_lt_of_lt_one_right h0 hs1
    have hle : 0 ≤ c * s := (mul_pos h0 hs0).le
    refine ⟨?_, ?_⟩
    · rw [hs]
      rintro ⟨r, hr⟩
      have h := congrArg colatitude hr
      rw [colatitude_sphPt (z := !₂[c * s, 1 / 2]) hle (hlt.trans h1).le,
        colatitude_sphPt (z := !₂[c, r]) h0.le h1.le] at h
      exact hlt.ne h
    · rw [ha _ _ hle hlt, mul_div_cancel_left₀ _ h0.ne']
  have heta : ∀ w : E₂, !₂[w 0, w 1] = w := fun w => by ext i; fin_cases i <;> rfl
  have hb' : ∀ w : E₂, c < w 0 → w 0 ≤ 1 →
      G.collapse (sphPt w) = Sum.inl (sphPt !₂[(1 - c)⁻¹ * w 0 + -c / (1 - c), w 1]) := by
    intro w h h'
    have h2 := hb (w 0) (w 1) h h'
    rw [heta, show (w 0 - c) / (1 - c) = (1 - c)⁻¹ * w 0 + -c / (1 - c) by field_simp; ring] at h2
    exact h2
  have ha' : ∀ w : E₂, 0 ≤ w 0 → w 0 < c →
      G.collapse (sphPt w) = Sum.inr (sphPt !₂[c⁻¹ * w 0 + 0, w 1]) := fun w h h' => by
    have h2 := ha (w 0) (w 1) h h'
    rw [heta, show w 0 / c = c⁻¹ * w 0 + 0 by field_simp; ring] at h2
    exact h2
  have hfst : Continuous fun w : E₂ => w 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  refine ⟨k, {
    isGlueingMap := ?_
    seam := G.seam
    collapse := G.collapse
    injective_seam := G.injective_seam
    collapse_seam := G.collapse_seam
    bijOn_collapse := G.bijOn_collapse
    contMDiffOn_collapse := G.contMDiffOn_collapse
    preservesAt_collapse := G.preservesAt_collapse
    exists_polar := G.exists_polar
    continuous_pinch := G.continuous_pinch
    mem_points_iff := fun y => ⟨fun hy => ?_, fun ⟨hy, hGy⟩ => ?_⟩
    ray_eq := ?_
    lagrangian_eq := G.lagrangian_eq }, hb, ha, hs⟩
  · obtain ⟨-, A, hA, hAo, hAr⟩ := G.isGlueingMap
    exact ⟨fun h => Sum.inl_ne_inr (congrArg Subtype.val h), A, hA, hAo,
      (congrArg k (hrN M₁)).trans (hAr.trans (hrS M₂).symm)⟩
  · rcases mem_points_meridianSphere.1 hy with hy | ⟨t, ht, rfl⟩
    · obtain ⟨h3, h4⟩ := (G.mem_points_iff y).1 (hpole.2 hy)
      exact ⟨h3, hsub' _ h4⟩
    · rcases (hM t).1 ht with ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩
      · obtain ⟨h3, h4⟩ := h₁ s hs'
        exact ⟨h3, h4 ▸ Finset.inl_mem_disjSum.2 (mem_points_meridianSphere.2
          (Or.inr ⟨s, hs', rfl⟩))⟩
      · obtain ⟨h3, h4⟩ := h₂ s hs'
        exact ⟨h3, h4 ▸ Finset.inr_mem_disjSum.2 (mem_points_meridianSphere.2
          (Or.inr ⟨s, hs', rfl⟩))⟩
  · rcases hv : G.collapse y with x | x <;> rw [hv] at hGy
    · rcases mem_points_meridianSphere.1 (Finset.inl_mem_disjSum.1 hGy) with hx | ⟨s, hs', rfl⟩
      · exact hsub ((G.mem_points_iff y).2 ⟨hy, hv ▸ Finset.inl_mem_disjSum.2 (hpole.2 hx)⟩)
      · obtain ⟨h3, h4⟩ := h₁ s hs'
        exact mem_points_meridianSphere.2 (Or.inr ⟨_, (hM _).2 (Or.inl ⟨s, hs', rfl⟩),
          G.bijOn_collapse.injOn h3 hy (h4.trans hv.symm)⟩)
    · rcases mem_points_meridianSphere.1 (Finset.inr_mem_disjSum.1 hGy) with hx | ⟨s, hs', rfl⟩
      · exact hsub ((G.mem_points_iff y).2 ⟨hy, hv ▸ Finset.inr_mem_disjSum.2 (hpole.2 hx)⟩)
      · obtain ⟨h3, h4⟩ := h₂ s hs'
        exact mem_points_meridianSphere.2 (Or.inr ⟨_, (hM _).2 (Or.inr ⟨s, hs', rfl⟩),
          G.bijOn_collapse.injOn h3 hy (h4.trans hv.symm)⟩)
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ hyx
    obtain rfl : G.collapse y = x := hyx
    rcases mem_points_meridianSphere.1 hy with hy' | ⟨t, ht, rfl⟩
    · obtain ⟨D, hD, hDr⟩ := G.ray_eq ⟨y, hpole.2 hy'⟩
        ⟨G.collapse y, ((G.mem_points_iff y).1 (hpole.2 hy')).2⟩ rfl
      exact ⟨D, hD, (congrArg (Module.Ray.map D) (hray M y (hpole.2 hy'))).trans
        (hDr.trans (hray' _ _).symm)⟩
    · have hr : ∀ (N : Finset ℝ) {z : E₂} (_ : z 0 ∈ Ioo 0 1)
          (h : sphPt z ∈ (meridianSphere N).points),
          (meridianSphere N).ray ⟨sphPt z, h⟩ = meridianRay (sphPt z) := fun N z hz h =>
        ray_markedPoleSphere_of_notMem_poles _ _ _ _ fun h => (mem_poles.1 h).elim
          (sphPt_ne_north hz.1 hz.2) (sphPt_ne_south hz.1 hz.2)
      rcases (hM t).1 ht with ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩
      · obtain ⟨h3, h4⟩ := h₁ s hs'
        obtain ⟨hs0, hs1⟩ := hM₁ s hs'
        obtain ⟨D, hD⟩ : ∃ D : E₂ ≃ₗ[ℝ] E₂, ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) G.collapse _ v :=
          (G.preservesAt_collapse _ h3).imp fun _ h => h.1
        have hlt : c < c + (1 - c) * s := lt_add_of_pos_right _ (mul_pos hc1 hs0)
        have hz : c + (1 - c) * s ∈ Ioo 0 1 := ⟨h0.trans hlt, by nlinarith⟩
        have hx' : ∀ x (hx : x ∈ ((meridianSphere M₁).union (meridianSphere M₂)).points),
            x = Sum.inl (sphPt !₂[s, 1 / 2]) → ((meridianSphere M₁).union (meridianSphere M₂)).ray
              ⟨x, hx⟩ = meridianRay (sphPt !₂[s, 1 / 2]) := by
          rintro _ hx rfl
          exact hr M₁ (z := !₂[s, 1 / 2]) (hM₁ s hs') (Finset.inl_mem_disjSum.1 hx)
        have e : (1 - c)⁻¹ * (c + (1 - c) * s) + -c / (1 - c) = s := by field_simp; ring
        refine ⟨D, hD, Eq.trans ?_ (hx' _ hx h4).symm⟩
        refine (congrArg (Module.Ray.map D) (hr M hz hy)).trans ((ray_map_meridianRay
          (z := !₂[c + (1 - c) * s, 1 / 2]) (inv_pos.2 hc1) hz (b := -c / (1 - c))
          (e.symm ▸ hM₁ s hs') (Or.inl ?_)
          ((G.contMDiffAt_collapse h3).mdifferentiableAt (by simp)) hD).trans ?_)
        · filter_upwards [hfst.continuousAt.eventually (Ioo_mem_nhds hlt hz.2)] with w hw
          exact hb' w hw.1 hw.2.le
        · exact congrArg (fun r => meridianRay (sphPt !₂[r, 1 / 2])) e
      · obtain ⟨h3, h4⟩ := h₂ s hs'
        obtain ⟨hs0, hs1⟩ := hM₂ s hs'
        obtain ⟨D, hD⟩ : ∃ D : E₂ ≃ₗ[ℝ] E₂, ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) G.collapse _ v :=
          (G.preservesAt_collapse _ h3).imp fun _ h => h.1
        have hlt : c * s < c := mul_lt_of_lt_one_right h0 hs1
        have hz : c * s ∈ Ioo 0 1 := ⟨mul_pos h0 hs0, hlt.trans h1⟩
        have hx' : ∀ x (hx : x ∈ ((meridianSphere M₁).union (meridianSphere M₂)).points),
            x = Sum.inr (sphPt !₂[s, 1 / 2]) → ((meridianSphere M₁).union (meridianSphere M₂)).ray
              ⟨x, hx⟩ = meridianRay (sphPt !₂[s, 1 / 2]) := by
          rintro _ hx rfl
          exact hr M₂ (z := !₂[s, 1 / 2]) (hM₂ s hs') (Finset.inr_mem_disjSum.1 hx)
        have e : c⁻¹ * (c * s) + 0 = s := by field_simp; ring
        refine ⟨D, hD, Eq.trans ?_ (hx' _ hx h4).symm⟩
        refine (congrArg (Module.Ray.map D) (hr M hz hy)).trans ((ray_map_meridianRay
          (z := !₂[c * s, 1 / 2]) (inv_pos.2 h0) hz (b := 0) (e.symm ▸ hM₂ s hs') (Or.inr ?_)
          ((G.contMDiffAt_collapse h3).mdifferentiableAt (by simp)) hD).trans ?_)
        · filter_upwards [hfst.continuousAt.eventually (Ioo_mem_nhds hz.1 hlt)] with w hw
          exact ha' w hw.1.le hw.2
        · exact congrArg (fun r => meridianRay (sphPt !₂[r, 1 / 2])) e

end LevelVacua

end
