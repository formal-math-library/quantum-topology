/-
Simple arcs that start at an inner marked point along a ray.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Coordinates
import Canon.Lemmas.FurtherNotions.PointAction.PointGerm

/-!
# Straight starts at inner marked points

A motion of a marked surface near an inner marked point makes the start of a simple arc a segment of
a ray of an end chart.

## Main results

* `Published2.Links.ArcIsotopy.IsEndChart.exists_start_ray`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {q : ℂ → S.carrier} {U : Set S.carrier} {A : SimpleArc S}

/-- **Straight starts**: some motion near an inner marked point makes the start of a simple arc a
segment of a ray. -/
theorem IsEndChart.exists_start_ray (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) (h0 : A.curve 0 = q 0) :
    ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧ (∀ s, ∀ x ∉ U, Ξ s x = x) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Ξ 1 (A.curve t) = q t := by
  obtain ⟨δ, hδ, b, hb, hbA, hv⟩ := hq.exists_coordinates h0
  have hbA' : ∀ t ∈ Icc 0 δ, q (b t) = A.curve t := fun t ht => by
    obtain ⟨z, hz, hzA⟩ := hbA t ht
    rw [← hz, ← hzA]
    rfl
  have hb0 : b 0 = 0 := hq.injective (by rw [hbA' 0 (left_mem_Icc.2 hδ.1.le), h0])
  set v := deriv b 0
  have hv0 : v ≠ 0 := fun h => by
    refine A.isTransverse.2.2.1 0 0 (left_mem_Icc.2 zero_le_one) (hv.symm.trans ?_)
    exact (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) q 0 w : EuclideanSpace ℝ (Fin 2)))
      h).trans (map_zero _)
  -- the germ that bends the real axis to the arc
  let G : ℂ → ℂ := fun z => b z.re + z.im * (Complex.I * v)
  have hG : ContDiff ℝ ∞ G := (hb.comp Complex.reCLM.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  have hGd : HasFDerivAt G (ContinuousLinearMap.mul ℝ ℂ v) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => b z.re) _ 0 :=
      (hb.differentiable (by simp) (0 : ℂ).re).hasDerivAt.hasFDerivAt.comp (0 : ℂ)
        Complex.reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (z.im : ℂ) * (Complex.I * v)) _ 0 :=
      ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := (0 : ℂ))).mul_const (Complex.I * v)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    have e : (z.re : ℂ) * v + Complex.I * v * z.im = v * z := by
      conv_rhs => rw [← Complex.re_add_im z]
      ring
    simpa using e
  have hdet : 0 < (fderiv ℝ G 0).det := by
    rw [hGd.fderiv]
    have : (ContinuousLinearMap.mul ℝ ℂ v).det = Complex.normSq v := by
      rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
      rfl
    rw [this]
    exact Complex.normSq_pos.2 hv0
  obtain ⟨Θ, hΘ, hΘ0, hΘG⟩ := FurtherNotions.PointAction.exists_supportedFamily_pointGerm isOpen_univ
    (mem_univ 0) hG.contDiffOn (by simp [G, hb0]) hdet
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨h1, h2, -, C, hC, -, hfix⟩ := hΘ'
  have hsm : ∀ {F : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry F) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => F p.1 p.2 := fun hF => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiff
  obtain ⟨Ξ, hΞ, hΞq, hΞU⟩ := hq.exists_isMotion hC (hsm h1) (hsm hΘ.1) (fun s z => (hinv s z).1)
    (fun s z => (hinv s z).2) h2 hfix fun s => by
      conv_lhs => rw [← hΘ0 s]
      exact (hinv s 0).1
  refine ⟨Ξ, hΞ, hΞU, ?_⟩
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hreal.eventually hΘG, Ioc_mem_nhdsGT hδ.1] with t ht htδ
  have hGt : G t = b t := by simp [G]
  rw [← hbA' t ⟨htδ.1.le, htδ.2⟩, hΞq, ← hGt, ← ht, (hinv 1 _).1]

end Published2.Links.ArcIsotopy

end
