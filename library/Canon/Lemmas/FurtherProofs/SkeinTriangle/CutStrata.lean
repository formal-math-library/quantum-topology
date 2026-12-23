/-
The strata of the quotient of the four-manifold of a triangle reach late times.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutCircuit

/-!
# Strata reach late times

Complex conjugation of the closed four-manifold of a triangle of surgeries, less one level, keeps
the levels.  Each point is joined to late levels by points which the involution moves if and only if
it moves the given one.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isPreconnected_cutCircuit`
-/

open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (chartFun chartInv chartFun_chartInv chartInv_chartFun)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (SmoothInvolution)
open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- Each point of the plane is joined to points off the three lines, which are real if it is. -/
theorem exists_path_off_lines (p : ProjectivePlane) : ∃ γ : ℝ → ProjectivePlane, Continuous γ ∧
    γ 0 = p ∧ (∀ s, conjugate (γ s) = γ s ↔ conjugate p = p) ∧
      ∀ s, s ≠ 0 → ∀ j, share j (γ s) ≠ 0 := by
  obtain ⟨k, hk⟩ := Kirby.ProjectivePlane.exists_mem_affine p
  obtain ⟨q, hq⟩ := toR4.surjective (chartFun k p)
  let d : ℂ × ℂ := (if q.1 = 0 then 1 else 0, if q.2 = 0 then 1 else 0)
  let γ (s : ℝ) := chartInv k (toR4 (q + s • d))
  have h0 : γ 0 = p := by
    simp only [γ, zero_smul, add_zero, hq, chartInv_chartFun hk]
  have h1 (s : ℝ) : conjugate (γ s) = γ s ↔ conj q.1 = q.1 ∧ conj q.2 = q.2 := by
    have h2 (c : Prop) [Decidable c] :
        conj (if c then (s : ℂ) else 0) = if c then (s : ℂ) else 0 := by
      split_ifs <;> simp
    have h3 (q : ℂ × ℂ) : imagTurn (-1) (toR4 q) = toR4 (conj q.1, conj q.2) := by
      ext i
      fin_cases i <;> simp [imagTurn, Kirby.toR4_apply]
    rw [conjugate_chartInv, (Function.LeftInverse.injective (chartFun_chartInv k)).eq_iff, h3,
      toR4.injective.eq_iff, Prod.ext_iff]
    simp [d, h2]
  refine ⟨γ, (Kirby.ProjectivePlane.continuous_chartInv k).comp (toR4.continuous.comp
    (by fun_prop)), h0, fun s => (h1 s).trans ?_, fun s hs j => ?_⟩
  · rw [← h1 0, h0]
  · rw [share_ne_zero_iff]
    refine Kirby.ProjectivePlane.mk_mem_affine.2 ?_
    show Kirby.ProjectivePlane.vec k (toR4.symm (toR4 (q + s • d))) j ≠ 0
    rw [toR4.symm_apply_apply]
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · rw [Kirby.ProjectivePlane.vec_self]
      exact one_ne_zero
    · rw [Kirby.ProjectivePlane.vec_succAbove]
      fin_cases i
      · by_cases h : q.1 = 0 <;> simp [d, h, hs]
      · by_cases h : q.2 = 0 <;> simp [d, h, hs]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {σ : Circle × ℂ → Y} (hσ : IsTube σ)
  {ι : SmoothInvolution (𝓡 3) Y} (hι : ∀ z w, ι.toFun (σ (z, w)) = σ (z⁻¹, conj w))

/-- The involution keeps the real points of the plane. -/
theorem cutInvolution_eq_iff_plane {x : CutCircuit hσ} {p : planePart} (hp : x.1 = plane hσ p) :
    (cutInvolution hσ hι).toFun x = x ↔ conjugate (p : ProjectivePlane) = p := by
  have h := (isConjugation_cutInvolution hσ hι
    (χ := (Diffeomorph.refl (𝓡 3) Y ∞).toPartialDiffeomorph) fun _ => rfl).apply_plane hp
      (q := ⟨conjugate p, (imbalance_conjugate _).trans_ne p.2⟩) rfl
  refine Subtype.ext_iff.trans ?_
  rw [h, hp, (injective_plane hσ).eq_iff, Subtype.ext_iff]

/-- The involution keeps the fixed points of that of the 3-manifold. -/
theorem cutInvolution_eq_iff_outer {x : CutCircuit hσ} {y : Circle × hσ.exterior}
    (hy : x.1 = outer hσ y) : (cutInvolution hσ hι).toFun x = x ↔ ι.toFun y.2 = y.2 := by
  obtain ⟨y', h1, h2⟩ := (isConjugation_cutInvolution hσ hι
    (χ := (Diffeomorph.refl (𝓡 3) Y ∞).toPartialDiffeomorph) fun _ => rfl).apply_exterior hy
  refine Subtype.ext_iff.trans ?_
  rw [h1, hy, (injective_outer hσ).eq_iff, Prod.ext_iff, and_iff_right rfl, Subtype.ext_iff]
  exact Eq.congr_left h2

variable {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}

/-- Points of the circle times the exterior are joined to late times inside their stratum. -/
private theorem exists_isPreconnected_outer (hc : c.source = univ) (hc' : c.target = {-1}ᶜ)
    {x : CutCircuit hσ} {y : Circle × hσ.exterior} (hy : x.1 = outer hσ y) (r : ℝ) :
    ∃ C : Set (CutCircuit hσ), IsPreconnected C ∧ x ∈ C ∧
      (∃ y ∈ C, ∃ t > r, height hσ y.1 = c t) ∧
      ∀ y ∈ C, (cutInvolution hσ hι).toFun y = y ↔ (cutInvolution hσ hι).toFun x = x := by
  have h1 (t : ℝ) : height hσ (outer hσ (c t, y.2)) ≠ -1 := by
    rw [height_outer]
    exact hc'.le (c.map_source (hc ▸ mem_univ t))
  let f (t : ℝ) : CutCircuit hσ := ⟨outer hσ (c t, y.2), h1 t⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((isLocalDiffeomorph_outer hσ).contMDiff.continuous.comp ((continuousOn_univ.1
      (hc ▸ c.contMDiffOn_toFun.continuousOn)).prodMk continuous_const)) h1
  have h2 : y.1 ∈ c.target := by
    rw [hc', ← height_outer hσ y, ← hy]
    exact x.2
  refine ⟨range f, isPreconnected_range hf, ⟨c.symm y.1, Subtype.ext ?_⟩,
    ⟨f (r + 1), mem_range_self _, r + 1, by simp, height_outer hσ _⟩, ?_⟩
  · rw [hy]
    exact congrArg (outer hσ) (Prod.ext (c.right_inv h2) rfl)
  · rintro _ ⟨t, rfl⟩
    rw [cutInvolution_eq_iff_outer hσ hι hy, cutInvolution_eq_iff_outer hσ hι (x := f t) rfl]

/-- **Each point is joined to late times inside its stratum.** -/
theorem exists_isPreconnected_cutCircuit (hc : c.source = univ) (hc' : c.target = {-1}ᶜ)
    (x : CutCircuit hσ) (r : ℝ) : ∃ C : Set (CutCircuit hσ), IsPreconnected C ∧ x ∈ C ∧
      (∃ y ∈ C, ∃ t > r, height hσ y.1 = c t) ∧
      ∀ y ∈ C, (cutInvolution hσ hι).toFun y = y ↔ (cutInvolution hσ hι).toFun x = x := by
  obtain ⟨p, hp⟩ | ⟨y, hy⟩ := exists_plane_or_outer hσ x.1
  · obtain ⟨γ, hγ, h0, hγ', hs⟩ := exists_path_off_lines p
    have h1 : γ 0 ∈ cutPlane := h0 ▸ ⟨p.2, fun h => x.2 (by rw [← hp, height_plane, h])⟩
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (isOpen_cutPlane.preimage hγ) 0 h1
    have h3 (s : Icc 0 (δ / 2)) : γ s ∈ cutPlane := h2 (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg s.2.1]
      linarith [s.2.2])
    let f (s : Icc 0 (δ / 2)) : CutCircuit hσ := ⟨plane hσ ⟨γ s, (h3 s).1⟩, (h3 s).2⟩
    have hf : Continuous f := Continuous.subtype_mk
      ((isLocalDiffeomorph_plane hσ).contMDiff.continuous.comp (Continuous.subtype_mk
        (hγ.comp continuous_subtype_val) fun s => (h3 s).1)) fun s => (h3 s).2
    have hδ' : (0 : ℝ) ≤ δ / 2 := by positivity
    let s₁ : Icc 0 (δ / 2) := ⟨δ / 2, hδ', le_rfl⟩
    have h4 (s) : (cutInvolution hσ hι).toFun (f s) = f s ↔ (cutInvolution hσ hι).toFun x = x := by
      rw [cutInvolution_eq_iff_plane hσ hι hp.symm, cutInvolution_eq_iff_plane hσ hι (x := f s) rfl]
      exact hγ' s
    have h5 : (tube 0 (γ s₁)).2 ≠ 0 := by
      have h6 := hs s₁ (by simp [s₁, hδ.ne'])
      have h7 (j) := (share_nonneg j (γ s₁)).lt_of_ne' (h6 j)
      rw [← norm_pos_iff, norm_tube]
      have := norm_pos_iff.2 (h3 s₁).1
      have := mul_pos (mul_pos (h7 0) (h7 1)) (h7 2)
      positivity
    have h6 : (f s₁).1 = outer hσ (angle (γ s₁), ⟨σ (tube 0 (γ s₁)),
        hσ.tube_mem_exterior_iff.2 h5⟩) := (plane_eq_outer_iff hσ).2 ⟨h5, rfl, rfl⟩
    obtain ⟨C, hC, hxC, hr, hCx⟩ := exists_isPreconnected_outer hσ hι hc hc' h6 r
    have : PreconnectedSpace (Icc 0 (δ / 2)) := Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨range f ∪ C, (isPreconnected_range hf).union (f s₁) (mem_range_self _) hxC hC,
      .inl ⟨⟨0, le_rfl, hδ'⟩, Subtype.ext ?_⟩, hr.imp fun y hy => ⟨.inr hy.1, hy.2⟩, ?_⟩
    · rw [← hp]
      exact congrArg (plane hσ) (Subtype.ext h0)
    · rintro _ (⟨s, rfl⟩ | hy)
      · exact h4 s
      · exact (hCx _ hy).trans (h4 s₁)
  · exact exists_isPreconnected_outer hσ hι hc hc' hy.symm r

end FurtherProofs.SkeinTriangle
