/-
Self-indexing Morse functions: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Analysis.MorsePalais
import Canon.Lemmas.Links2.Proofs.Morse.MorseFunction
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Published2.Morse.GradientLike

/-!
# Self-indexing Morse functions

The value of a self-indexing Morse function at each critical point is the index of that point.  The
proofs read the index in a Morse chart, the official notion counts the negative squares of the
Hessian.  By the Morse lemma every non-degenerate critical point of a smooth function has a Morse
chart, and so the two notions agree.

## Main results

* `Published2.Links.Morse.exists_isMorseChart`: the Morse lemma on a manifold.
* `Published2.Links.Morse.isSelfIndexing_iff`: self-indexing Morse functions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

/-- **The Morse lemma** on a manifold: a smooth function has a Morse chart, of an index that is at
most the dimension, at each non-degenerate critical point. -/
theorem exists_isMorseChart (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hp : Canon.IsNondegenerateCriticalPoint (𝓡 n) f p) :
    ∃ (i : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      i ≤ n ∧ Canon.IsMorseChart f p i φ := by
  -- a chart centred at the point
  set T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.addRight (-chartAt (EuclideanSpace ℝ (Fin n)) p p) with hT
  set e := (chartAt (EuclideanSpace ℝ (Fin n)) p).transHomeomorph T with hedef
  have hc : chartAt (EuclideanSpace ℝ (Fin n)) p ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hT1 : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
  have hT2 : ContDiff ℝ ∞ T.symm := contDiff_id.add contDiff_const
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact hT1.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hT2.contMDiff.contMDiffOn
        fun y hy => hy
  have hpe : p ∈ e.source := mem_chart_source _ p
  have he0 : e p = 0 := by simp [hedef, hT]
  have h0e : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := he0 ▸ e.map_source hpe
  have hes0 : e.symm 0 = p := he0 ▸ e.left_inv hpe
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  obtain ⟨hg1, hg2⟩ := (Canon.isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hpe
    BoundarylessManifold.isInteriorPoint ((hf p).of_le (by norm_cast))).1 hp
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
    id_eq, he0] at hg1 hg2
  have hinj : Injective (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0) :=
    (injective_iff_map_eq_zero _).2 fun u hu => hg2 u fun v => by simp [hu]
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 u v =
      fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v u := fun u v =>
    (hg.contDiffAt (e.open_target.mem_nhds h0e)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u v
  -- the normal form of the function and of its second differential
  obtain ⟨φ, h0φ, hφe, hφ0, hφ, hφ', hid⟩ := MorseLemma.exists_chart_of_injective
    ((e.open_target.eventually_mem h0e).mono fun y hy => hg.contDiffAt (e.open_target.mem_nhds hy))
    hg1 hinj (e.open_target.mem_nhds h0e)
  obtain ⟨i, A, hi, hA⟩ := Canon.exists_linearEquiv_morseForm _ hsymm hinj
  refine ⟨i, (e.trans φ).transHomeomorph A.toHomeomorph, hi,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_, fun x hx => ?_⟩
  · exact A.contDiff.contMDiff.comp_contMDiffOn (hφ.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun x hx => hx.1) fun x hx => hx.2)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp (hφ'.contMDiffOn.comp
      A.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy.1) fun y hy => hy.2
  · exact ⟨hpe, (congrArg (· ∈ φ.source) he0).mpr h0φ⟩
  · simp [he0, hφ0]
  · have h := hid (e x) hx.2
    rw [comp_apply, e.left_inv hx.1, comp_apply, hes0, ← hA] at h
    exact h

/-- **Self-indexing Morse functions.** A function on a smooth manifold modelled on `ℝⁿ` is a
self-indexing Morse function of the proofs exactly when it is one officially. -/
theorem isSelfIndexing_iff :
    Canon.IsSelfIndexing n f ↔ Published2.Morse.IsSelfIndexing (𝓡 n) f := by
  have key {i : ℕ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
      (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h : Canon.IsMorseChart f p i φ) (hi : i ≤ n) :
      Manifold.morseIndexB (𝓡 n) f p = i := by
    rw [← hessianIndex_eq_morseIndexB f BoundarylessManifold.isInteriorPoint,
      h.hessianIndex_eq hi ((hf p).of_le (by norm_cast))]
  constructor
  · rintro ⟨hf, hi⟩
    refine ⟨hf.1, fun p hp => (isNondegenerateCriticalPoint_iff
      ((hf.1 p).of_le (by norm_cast))).1 (hf.2 p hp), fun p hp => ?_⟩
    obtain ⟨i, ⟨hin, φ, hφ⟩, hfp⟩ := hi p hp
    rw [hfp, key hf.1 hφ hin]
  · intro h
    have hn (p : M) (hp : Canon.IsCriticalPoint (𝓡 n) f p) :
        Canon.IsNondegenerateCriticalPoint (𝓡 n) f p :=
      (isNondegenerateCriticalPoint_iff ((h.contMDiff p).of_le (by norm_cast))).2
        (h.nondegenerate p hp)
    refine ⟨⟨h.contMDiff, hn⟩, fun p hp => ?_⟩
    obtain ⟨i, φ, hi, hφ⟩ := exists_isMorseChart h.contMDiff (hn p hp)
    exact ⟨i, ⟨hi, φ, hφ⟩, by rw [h.apply_eq p hp, key h.contMDiff hφ hi]⟩

end Published2.Links.Morse
