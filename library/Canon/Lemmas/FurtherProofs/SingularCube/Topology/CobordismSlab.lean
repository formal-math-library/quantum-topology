/-
The surface of a link cobordism is a smooth surface in the slab.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.SaddleCobordism.SaddleModel

/-!
# Link cobordisms as surfaces in a slab

## Main result

* `FurtherProofs.SingularCube.isSlabSurface_surface`: the surface of a link cobordism is a smooth
  surface in the slab, transverse to the two ends.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n m : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Where the surface is a cylinder over a link, the height has a non-zero differential. -/
private theorem fderiv_snd_ne_zero {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : Knot.IsPositiveChart C c V φ) {q : ℝ × ℝ}
    (hq : q ∈ V) (h : ∀ᶠ r in 𝓝 (φ q).2, ∀ x, (x, r) ∈ C ↔ x ∈ L.carrier) :
    fderiv ℝ (fun q => (φ q).2) q ≠ 0 := by
  intro h0
  obtain ⟨k, s, hks⟩ := mem_iUnion.1 ((h.self_of_nhds (φ q).1).1 (hφ.mapsTo hq))
  obtain ⟨a, ha⟩ := hφ.exists_wedge_eq_mul (Φ := fun q : ℝ × ℝ => (L k q.1, q.2))
    (q := (s, (φ q).2)) ((L.contDiff_cylinderMap k).differentiable (by simp) _)
    (((continuous_snd.tendsto (s, (φ q).2)).eventually h).mono fun x hx =>
      (hx _).2 (mem_iUnion.2 ⟨k, mem_range_self _⟩)) hq (Prod.ext hks rfl)
  have h1 := ha (Knot.collarCoframe (deriv (L k) s))
  rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd] at h1
  refine (Knot.wedge_collarCoframe_pos (L.deriv_ne_zero k s)).ne' (h1.trans ?_)
  rw [fderiv.snd (hφ.differentiableAt hq)] at h0
  have h2 : ∀ w, (fderiv ℝ φ q w).2 = 0 := fun w => DFunLike.congr_fun h0 w
  simp [Knot.wedge, Knot.collarCoframe, h2]

/-- **The surface of a link cobordism is a smooth surface in the slab.** -/
theorem isSlabSurface_surface (S : Knot.LinkCobordism L M) :
    Knot.IsSlabSurface (𝓡 3) S.surface := by
  refine ⟨fun p hp => ⟨trivial, hp.2⟩, fun p hp => ?_⟩
  obtain ⟨V, φ, hφ, hpV⟩ := S.exists_chart' p hp.1
  refine ⟨V, φ, hφ.isOpen, hpV, hφ.injOn, ?_, fun q hq => ?_, fun q hq hends => ?_,
    fun V' hV' ho => ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 (contDiff_fst.comp_contDiffOn hφ.contDiffOn)).prodMk
      (contMDiffOn_iff_contDiffOn.2 (contDiff_snd.comp_contDiffOn hφ.contDiffOn))
  · have hd := hφ.differentiableAt hq
    refine Knot.injective_mfderiv_prod_of_fderiv (f := fun q => (φ q).1) (g := fun q => (φ q).2)
      hd.fst hd.snd fun v h1 h2 => ?_
    rw [fderiv.fst hd] at h1
    rw [fderiv.snd hd] at h2
    exact hφ.injective_fderiv hq ((Prod.ext h1 h2 : fderiv ℝ φ q v = 0).trans (map_zero _).symm)
  · obtain ⟨ε, hε, hL⟩ := S.bottom'
    obtain ⟨δ, hδ, hM⟩ := S.top'
    rcases hends with h | h
    · exact fderiv_snd_ne_zero hφ hq ((eventually_lt_nhds (h.trans_lt hε)).mono fun t ht =>
        (hL t ht).1)
    · exact fderiv_snd_ne_zero hφ hq ((eventually_gt_nhds (show 1 - δ < (φ q).2 by linarith)).mono
        fun t ht => (hM t ht).1)
  · obtain ⟨U, hU, e⟩ := hφ.exists_isOpen_image hV' ho
    refine ⟨U, hU, ?_⟩
    rw [e]
    ext x
    simp only [Knot.LinkCobordism.surface, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc,
      mem_ofPred_eq]
    tauto

end FurtherProofs.SingularCube
