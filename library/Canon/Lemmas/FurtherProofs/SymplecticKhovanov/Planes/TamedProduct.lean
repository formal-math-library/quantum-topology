/-
Products of tamed structures with planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding

/-!
# Tamed structures and planes

The Kähler form of the product with planes is the sum of the forms.  So the product of a tamed
structure with the complex structure of the planes is tamed.

## Main results

* `SymplecticKhovanov.inducedForm_planesEmbedding`: the Kähler form of the product.
* `SymplecticKhovanov.isTamedStructure_withPlanes`
-/

open Set EmbeddedKahler HeegaardFloer SeidelSmith
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {s : ℝ}

/-- The Kähler form of the product with the planes. -/
theorem inducedForm_planesEmbedding (hs : s ≠ 0) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (p : M × (Fin N → ℂ)) (v w : (Fin d → ℂ) × (Fin N → ℂ)) :
    inducedForm (planesEmbedding s N ι) p (joinEquiv d N v) (joinEquiv d N w) =
      inducedForm ι p.1 v.1 w.1 + s ^ 2 * ∑ k, (starRingEnd ℂ (v.2 k) * w.2 k).im := by
  rw [inducedForm, differentialAt_planesEmbedding hs hι, differentialAt_planesEmbedding hs hι,
    symplecticForm, WithLp.prod_inner_apply, Complex.add_im, Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.im_ofReal_mul]
  show ((s • w.2 k) * starRingEnd ℂ (s • v.2 k)).im = _
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  push_cast
  ring_nf

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **Products of tamed structures with the planes are tamed.** -/
theorem isTamedStructure_withPlanes (hs : 0 < s) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedStructure ι C J) :
    IsTamedStructure (planesEmbedding s N ι) (C ×ˢ univ) (withPlanes N J) where
  isAlmostComplexPath := isAlmostComplexPath_prodPath hJ.isAlmostComplexPath
    ComplexStructurePath.isAlmostComplexPath_smul_I
  pos t ht p v hv := by
    obtain ⟨v, rfl⟩ := (joinEquiv d N).surjective v
    have h1 : withPlanes N J t p (joinEquiv d N v) =
        joinEquiv d N (J t p.1 v.1, Complex.I • v.2) :=
      congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) =>
        joinEquiv d N (J t p.1 w.1, Complex.I • w.2)) ((joinEquiv d N).symm_apply_apply v)
    have h2 : ∀ z : ℂ, (starRingEnd ℂ z * (Complex.I • z)).im = ‖z‖ ^ 2 := fun z => by
      rw [smul_eq_mul, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.I_mul_im, Complex.ofReal_re]
    rw [h1, inducedForm_planesEmbedding hs.ne' hι.1.contMDiff]
    simp only [Pi.smul_apply, h2]
    have h3 : 0 ≤ s ^ 2 * ∑ k, ‖v.2 k‖ ^ 2 := by positivity
    by_cases h4 : v.1 = 0
    · obtain ⟨k, hk⟩ : ∃ k, v.2 k ≠ 0 := by
        by_contra! h5
        exact hv ((congrArg (joinEquiv d N) (Prod.ext h4 (funext h5))).trans (map_zero _))
      have h6 : inducedForm ι p.1 v.1 (J t p.1 v.1) = 0 := by
        show (⟪differentialAt ι p.1 v.1, _⟫_ℂ).im = 0
        rw [h4, map_zero, inner_zero_left, Complex.zero_im]
      rw [h6, zero_add]
      exact mul_pos (pow_pos hs 2) (Finset.sum_pos' (fun _ _ => by positivity)
        ⟨k, Finset.mem_univ k, by positivity⟩)
    · exact add_pos_of_pos_of_nonneg (hJ.pos t ht p.1 v.1 h4) h3
  eq_complexStructure t ht p hp := by
    refine Eq.trans ?_ (congrFun (congrFun (complexStructurePath_prod (d := d) (n := N)) t) p).symm
    have h1 : J t p.1 = complexStructurePath (d := d) M t p.1 :=
      hJ.eq_complexStructure t ht _ fun h => hp ⟨h, mem_univ _⟩
    rw [withPlanes, prodPath, h1]
    rfl

end SymplecticKhovanov
