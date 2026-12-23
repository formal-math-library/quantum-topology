/-
Crossings with the walls carried by diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Crossings
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Row
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Transversality to the walls

The height over the plane of the centres is regular along the left walls of the level over both
columns, and a curve crossing a set once still does so after a diffeomorphism, measured with any
regular function that is constant on the image of the set.

## Main results

* `HandleCalculus.Calculus.mfderiv_planeHeight_ne_zero`
* `HandleCalculus.Calculus.CrossesOnceAt.map`
-/

noncomputable section

open Set Metric Function
open Filter hiding join
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier}

/-- The fan of a left hole is valid over both columns. -/
theorem rowFan_isValid_pair (l : Fin k) :
    (rowFan l).IsValid k (pairCentre k) (rowAngles k) := by
  refine rowFan_isValid_of l isOpen_Ioo fun θ hθ s hs1 hs2 => ?_
  have hw := (mem_rowBand l hθ ⟨hs1, hs2⟩).1
  rw [Finset.sum_eq_single (Fin.castAdd k l) (fun i _ hi => HollowCut.bump_eq_zero
    (pow_le_pow_left₀ (holeRadius_mem k).1.le ?_ 2)) (by simp)]
  · rw [show pairCentre k (Fin.castAdd k l) = rowCentre k l from Fin.append_left ..,
      show (rowFan l).centre = rowCentre k l from rfl, add_sub_cancel_left, norm_smul,
      Fan.norm_ray _ (by simp [rowFan]), mul_one,
      Real.norm_of_nonneg (by linarith [(holeRadius_mem k).1])]
  · induction i using Fin.addCases with
    | left l' =>
      rw [show pairCentre k (Fin.castAdd k l') = rowCentre k l' from Fin.append_left ..]
      exact (lt_norm_sub_of_mem_rowBand l hw fun e => hi (e ▸ rfl)).le
    | right l' =>
      rw [show pairCentre k (Fin.natAdd k l') = (⟨1 / 8, rowHeight k l'⟩ : ℂ) from
        Fin.append_right ..]
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re]
      linarith [hw.1, neg_abs_le (((rowFan l).centre + s • (rowFan l).ray θ).re - 1 / 8),
        (holeRadius_mem k).2]

/-- The height is regular along the left walls. -/
theorem mfderiv_planeHeight_ne_zero
    (h₂ : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    {l : Fin k} {y : Y.carrier} (hy : y ∈ leftWall k j l) :
    mfderiv (𝓡 3) 𝓘(ℝ) (planeHeight j) y ≠ 0 := by
  obtain ⟨hjs, -, hjr, hji, -, -⟩ := h₂.isLevelCopy
  intro h0
  set p := j y
  have hjd : MDifferentiableAt (𝓡 3) (𝓡 4) j y := hjs.mdifferentiableAt (by simp)
  have hcut : ∀ x, columnCut k (pairCentre k) (j x) = 0 := fun x => hjr.subset (mem_range_self x)
  have hcd : Differentiable ℝ (columnCut k (pairCentre k)) :=
    HollowCut.contDiff_cutFun.differentiable (by simp)
  -- the tangents of the level are the horizontal ones
  let D : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  let L : E4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hDcut : (fderiv ℝ (columnCut k (pairCentre k)) p).comp D = 0 := by
    have h := mfderiv_comp y (hcd p).mdifferentiableAt hjd
    rw [show columnCut k (pairCentre k) ∘ j = fun _ => (0 : ℝ) from funext hcut, mfderiv_const,
      mfderiv_eq_fderiv] at h
    exact h.symm
  have hDL : L.comp D = 0 := by
    have h := mfderiv_comp y L.differentiableAt.mdifferentiableAt hjd
    rw [show (L : E4 → ℝ) ∘ j = planeHeight j from rfl, h0, mfderiv_eq_fderiv, L.fderiv] at h
    exact h.symm
  have hker : LinearMap.range (D : E3 →ₗ[ℝ] E4) = LinearMap.ker (L : E4 →ₗ[ℝ] ℝ) := by
    have hsur : Surjective (L : E4 →ₗ[ℝ] ℝ) := fun a =>
      ⟨EuclideanSpace.single 3 a, by simp [L]⟩
    refine Submodule.eq_of_le_of_finrank_le
      (fun v ⟨u, hu⟩ => hu ▸ DFunLike.congr_fun hDL u) ?_
    have h4 := LinearMap.finrank_range_add_finrank_ker (L : E4 →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.2 hsur, finrank_top] at h4
    rw [LinearMap.finrank_range_of_inj (show Injective (D : E3 →ₗ[ℝ] E4) from hji y),
      finrank_euclideanSpace_fin]
    simp only [Module.finrank_self, finrank_euclideanSpace_fin] at h4
    omega
  have hline : ∀ v : E4, v 3 = 0 →
      HasDerivAt (fun r : ℝ => columnCut k (pairCentre k) (p + r • v)) 0 0 := fun v hv => by
    obtain ⟨u, hu⟩ : v ∈ LinearMap.range (D : E3 →ₗ[ℝ] E4) := hker ▸ hv
    have h := (hcd p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp)
    have h0 : fderiv ℝ (columnCut k (pairCentre k)) p v = 0 := by
      rw [← hu]
      exact DFunLike.congr_fun hDcut u
    rw [one_smul, h0] at h
    exact h
  -- the point lies over the plane
  have hz : firstCoord p = 0 := by
    have h := hline (join (firstCoord p) 0) (by simp [join])
    simp only [columnCut_eq] at h
    have h' : HasDerivAt (fun r : ℝ => (1 + r) ^ 2 * ‖firstCoord p‖ ^ 2 -
        planarCut k (pairCentre k) (secondCoord p)) 0 0 := h.congr_of_eventuallyEq
      (.of_forall fun r => by
        have e : p + r • join (firstCoord p) 0 = join ((1 + r) • firstCoord p) (secondCoord p) := by
          ext i
          fin_cases i <;> simp [join, firstCoord, secondCoord] <;> ring
        simp only [e, Kirby.Straightening.firstCoord_join, Kirby.Straightening.secondCoord_join,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
    simpa using h'.unique ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
      (‖firstCoord p‖ ^ 2) |>.sub_const _)
  -- along the segment the planar function has simple zeros
  obtain ⟨him, hre⟩ := hy
  set F := rowFan l
  set s₀ := -(1 / 8) - (secondCoord p).re
  have hw : secondCoord p = F.centre + s₀ • F.ray 0 := by
    apply Complex.ext <;> simp [F, rowFan, Fan.ray, rowCentre, s₀, p, him]
  have hs := mem_Icc_of_level l h₂.cutData (i := Fin.castAdd k l) (Fin.append_left ..) (hcut y)
    (θ := 0) (s := s₀) (sub_nonneg.2 hre) hw
  have hg := (rowGap_mem k).1
  have h0' : (0 : ℝ) ∈ rowAngles k := ⟨by linarith, by linarith⟩
  have hF := rowFan_isValid_pair l
  obtain ⟨hfac, hpos, hP⟩ := hF.factor_spec 0 h0' s₀ hs
  have hp0 : (s₀ - F.near 0) * (F.far 0 - s₀) = 0 := by
    have h := hcut y
    rw [columnCut_eq, hw, hP, hz, norm_zero] at h
    exact mul_right_cancel₀ hpos.ne'
      (show (s₀ - F.near 0) * (F.far 0 - s₀) * F.factor (s₀, 0) = 0 * F.factor (s₀, 0) by linarith)
  have hd : HasDerivAt (fun s => planarCut k (pairCentre k) (F.centre + s • F.ray 0)) 0 s₀ := by
    have h := hline (join 0 (F.ray 0)) (by simp [join, F, rowFan, Fan.ray])
    have e : ∀ r : ℝ, p + r • join 0 (F.ray 0) = join 0 (F.centre + (s₀ + r) • F.ray 0) :=
      fun r => by
        rw [add_smul, ← add_assoc, ← hw]
        have h0 := congrArg Complex.re hz
        have h1 := congrArg Complex.im hz
        simp [firstCoord] at h0 h1
        ext i
        fin_cases i <;> simp [join, secondCoord, h0, h1]
    simp only [e, columnCut_eq, Kirby.Straightening.firstCoord_join,
      Kirby.Straightening.secondCoord_join, norm_zero] at h
    have hn := h.neg.congr_of_eventuallyEq (f₁ := fun r =>
      planarCut k (pairCentre k) (F.centre + (s₀ + r) • F.ray 0)) (.of_forall fun r => by simp)
    have hc := hn.comp_of_eq s₀ ((hasDerivAt_id s₀).sub_const s₀) (by simp)
    simpa [Function.comp_def] using hc
  have hd' : HasDerivWithinAt (fun s => planarCut k (pairCentre k) (F.centre + s • F.ray 0))
      ((F.far 0 - s₀ - (s₀ - F.near 0)) * F.factor (s₀, 0)) (Icc (F.near 0) (F.far 0)) s₀ := by
    have h1 : HasDerivAt (fun s => (s - F.near 0) * (F.far 0 - s))
        (F.far 0 - s₀ - (s₀ - F.near 0)) s₀ :=
      (((hasDerivAt_id s₀).sub_const _).mul ((hasDerivAt_id s₀).const_sub _)).congr_deriv
        (by simp; ring)
    have h2 := ((hfac.differentiableAt (by simp)).comp s₀
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))).hasDerivAt
    refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt.congr
      (fun s hs' => (hF.factor_spec 0 h0' s hs').2.2) hP
    rw [hp0, zero_mul, add_zero]
    rfl
  have hlt := hF.lt 0 h0'
  have := (uniqueDiffOn_Icc hlt s₀ hs).eq_deriv _ hd' hd.hasDerivWithinAt
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 hp0 with h' | h' <;> linarith
  · exact hpos.ne' h

/-- **Crossings are carried by diffeomorphisms.** A curve crossing a set once crosses the image
once, measured with a function that is constant and regular there. -/
theorem CrossesOnceAt.map {Y' : ClosedOrientedManifold 3} {f : Y.carrier → ℝ}
    {f' : Y'.carrier → ℝ} {X : Set Y.carrier} {γ : ℝ → Y.carrier} (hγ : CrossesOnceAt f X γ)
    (hγs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hf' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f') {a a' : ℝ}
    (hloc : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, f y = a → y ∈ X)
    (hfX : ∀ x ∈ X, f x = a) (hfX' : ∀ x ∈ X, f' (φ x) = a')
    (hreg : ∀ x ∈ X, mfderiv (𝓡 3) 𝓘(ℝ) f' (φ x) ≠ 0) :
    CrossesOnceAt f' (φ '' X) (φ ∘ γ) := by
  obtain ⟨s, hs, huniq, hd⟩ := hγ
  refine ⟨s, mem_image_of_mem φ hs, fun t ht => huniq t (φ.injective.mem_set_image.1 ht), ?_⟩
  set x := γ s
  set c := extChartAt (𝓡 3) x
  set g := f' ∘ φ
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g := hf'.comp φ.contMDiff
  have hread : ∀ h : Y.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h →
      ContDiffAt ℝ ∞ (h ∘ c.symm) (c x) := fun h hh =>
    contMDiffAt_iff_contDiffAt.1 (hh.contMDiffAt.comp (c x)
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)))
  have hF := (hread f hf).hasStrictFDerivAt (by simp)
  have hG := (hread g hgs).hasStrictFDerivAt (by simp)
  have hcx : c.symm (c x) = x := extChartAt_to_inv x
  have hnear : ∀ᶠ v in 𝓝 (c x), (f ∘ c.symm) v = a → c.symm v ∈ X :=
    (continuousAt_extChartAt_symm x).tendsto.eventually (hcx.symm ▸ hloc x hs)
  have hmin : IsLocalExtrOn (g ∘ c.symm) {v | (f ∘ c.symm) v = (f ∘ c.symm) (c x)} (c x) := by
    refine Or.inl (eventually_nhdsWithin_iff.2 (hnear.mono fun v hv he => le_of_eq ?_))
    have hva : (f ∘ c.symm) v = a := he.trans (by simp [hcx, hfX x hs])
    simp [g, hfX' _ (hv hva), hcx, hfX' x hs]
  obtain ⟨p, q, hne, hpq⟩ := hmin.exists_multipliers_of_hasStrictFDerivAt_1d hF hG
  -- the curve in the chart
  have hc : DifferentiableAt ℝ (c ∘ γ) s :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := x)).comp s
      hγs.contMDiffAt)).differentiableAt (by simp)
  have hback : ∀ᶠ t in 𝓝 s, c.symm (c (γ t)) = γ t :=
    (hγs.continuous.tendsto s).eventually <| eventually_of_mem
      (extChartAt_source_mem_nhds x) fun y hy => c.left_inv hy
  have hder : ∀ h : Y.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h →
      deriv (h ∘ γ) s = fderiv ℝ (h ∘ c.symm) (c x) (deriv (c ∘ γ) s) := fun h hh => by
    rw [show c x = (c ∘ γ) s from rfl,
      ← fderiv_comp_deriv s ((hread h hh).differentiableAt (by simp)) hc]
    exact (EventuallyEq.deriv_eq (f₁ := (h ∘ c.symm) ∘ c ∘ γ) (f := h ∘ γ)
      (hback.mono fun t ht => congrArg h ht)).symm
  have hdf : fderiv ℝ (f ∘ c.symm) (c x) (deriv (c ∘ γ) s) ≠ 0 := hder f hf ▸ hd
  have hdg : fderiv ℝ (g ∘ c.symm) (c x) ≠ 0 := fun h0 => by
    have h : mfderiv (𝓡 3) 𝓘(ℝ) g x = 0 := by
      rw [(hgs.mdifferentiableAt (by simp)).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        CompTriple.comp_eq, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      exact h0
    refine hreg x hs (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ :=
      ((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).surjective v
    have e := DFunLike.congr_fun (mfderiv_comp x (hf'.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))) u
    rw [h] at e
    exact e.symm
  have key := DFunLike.congr_fun hpq (deriv (c ∘ γ) s)
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at key
  intro h0
  rw [show f' ∘ (φ ∘ γ) = g ∘ γ from rfl, hder g hgs] at h0
  rw [h0, mul_zero, add_zero] at key
  have hp : p = 0 := (mul_eq_zero.1 key).resolve_right hdf
  subst hp
  simp only [zero_smul, zero_add] at hpq
  exact hdg ((smul_eq_zero.1 hpq).resolve_left fun e => hne (by simp [e]))

end HandleCalculus.Calculus

end
