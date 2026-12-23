/-
The core of the annulus, which is embedded in the plane and in the torus.
-/
import Canon.Lemmas.Links2.MarkedSurface.Embedding
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# The core of the annulus

The annulus `Circle × [0, 1]` is embedded in the plane, with the unit circle as image of its core,
and in the torus, with the loop `Circle × {1}` as image of its core.

## Main results

* `Published2.MarkedSurface.planarAt_of_image`: a planar picture at an inner point of the image of
  an embedding comes from one on the embedded surface.
* `Published2.MarkedSurface.isEmbedding_annulus_plane`,
  `Published2.MarkedSurface.isEmbedding_annulus_torus`: the two embeddings.
* `Published2.MarkedSurface.isCurveDiagram_annulus_core`: the core is a curve diagram.
* `Published2.MarkedSurface.mk_torus_axes_ne`: the loops `Circle × {1}` and `{1} × Circle` of the
  torus have different classes in the skein algebra.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

open _root_.MarkedSurface

/-- If the image of a subset of `S` under an embedding `h` is planar at the inner point `h p` of the
image of `h`, then the subset is planar at `p`. -/
theorem planarAt_of_image {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {h : S → T}
    (hh : IsEmbedding h) {K : Set S} {p : S} (hp : h p ∈ interior (range h)) {A : Set ℂ}
    (hK : PlanarAt (h '' K) (h p) A) : PlanarAt K p A := by
  obtain ⟨e, hpe, hp0, he⟩ := hK
  let e₀ := (OpenPartialHomeomorph.refl S).restrOpen (h ⁻¹' interior (range h))
    (isOpen_interior.preimage hh.continuous)
  have hs₀ : e₀.source = h ⁻¹' interior (range h) := univ_inter _
  obtain ⟨k, hs, ht, hk⟩ := exists_chart_image hh e₀ ⟨p, hs₀ ▸ hp⟩
    (isOpen_image_of_subset_interior hh e₀.open_source (by
      rw [hs₀]
      exact image_preimage_subset _ _))
  have hks {x : S} (hx : h x ∈ interior (range h)) : k.symm x = h x := by
    have hx₀ : x ∈ e₀.source := hs₀ ▸ hx
    exact (congrArg k.symm (hk x hx₀)).symm.trans (k.left_inv (hs ▸ mem_image_of_mem h hx₀))
  have hsrc {x : S} : x ∈ (k.symm.trans e).source ↔ h x ∈ interior (range h) ∧ h x ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ht]
    change x ∈ e₀.source ∧ k.symm x ∈ e.source ↔ _
    rw [hs₀]
    exact and_congr_right fun hx => by rw [hks hx]
  refine ⟨k.symm.trans e, hsrc.2 ⟨hp, hpe⟩, (congrArg e (hks hp)).trans hp0, ?_⟩
  rw [image_inter_source_eq_iff] at he ⊢
  intro x hx
  obtain ⟨hx, hxe⟩ := hsrc.1 hx
  refine hh.injective.mem_set_image.symm.trans ((he _ hxe).trans ?_)
  change _ ↔ e (k.symm x) ∈ A
  rw [hks hx]

/-- The annulus `Circle × [0, 1]` as the set of the complex numbers of norm between `1/2` and
`3/2`. -/
theorem isEmbedding_annulus_plane :
    IsEmbedding fun q : Circle × unitInterval => ((q.2 + 1 / 2 : ℝ) : ℂ) * q.1 := by
  refine (Continuous.isClosedEmbedding (by fun_prop) fun q q' hq => ?_).isEmbedding
  have hn (q : Circle × unitInterval) : ‖((q.2 + 1 / 2 : ℝ) : ℂ) * q.1‖ = q.2 + 1 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [q.2.2.1]
  have h2 : (q.2 : ℝ) = q'.2 := by
    have := congrArg norm hq
    simp only [hn] at this
    linarith
  refine Prod.ext (Circle.ext ?_) (Subtype.ext h2)
  simp only [h2] at hq
  refine mul_left_cancel₀ ?_ hq
  have := q'.2.2.1
  exact Complex.ofReal_ne_zero.2 (by linarith)

/-- The annulus `Circle × [0, 1]` as a neighbourhood of the loop `Circle × {1}` of the torus. -/
theorem isEmbedding_annulus_torus :
    IsEmbedding fun q : Circle × unitInterval => (q.1, Circle.exp (q.2 - 1 / 2)) := by
  refine (Continuous.isClosedEmbedding (by fun_prop) fun q q' hq => ?_).isEmbedding
  have ha (t : unitInterval) : Complex.arg (Circle.exp (t - 1 / 2)) = t - 1 / 2 :=
    Circle.arg_exp (by linarith [t.2.1, Real.pi_gt_three]) (by linarith [t.2.2, Real.pi_gt_three])
  obtain ⟨h1, h2⟩ := Prod.mk.inj hq
  have h3 := (ha q.2).symm.trans ((congrArg (fun x : Circle => Complex.arg x) h2).trans (ha q'.2))
  exact Prod.ext h1 (Subtype.ext (by linarith))

/-- The image of the core in the plane is the unit circle. -/
theorem image_annulus_plane_core :
    (fun q : Circle × unitInterval => ((q.2 + 1 / 2 : ℝ) : ℂ) * q.1) '' {q | (q.2 : ℝ) = 1 / 2} =
      Metric.sphere 0 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : (q.2 : ℝ) = 1 / 2 := hq
    norm_num [hq', Circle.norm_coe]
  · intro hz
    refine ⟨(⟨z, mem_sphere_zero_iff_norm.2 hz⟩, ⟨1 / 2, by norm_num⟩), rfl, ?_⟩
    norm_num

/-- The image of the core in the torus is the loop `Circle × {1}`. -/
theorem image_annulus_torus_core :
    (fun q : Circle × unitInterval => (q.1, Circle.exp (q.2 - 1 / 2))) '' {q | (q.2 : ℝ) = 1 / 2} =
      {q : Circle × Circle | q.2 = 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : (q.2 : ℝ) = 1 / 2 := hq
    simp [hq']
  · intro hp
    have hp' : p.2 = 1 := hp
    exact ⟨(p.1, ⟨1 / 2, by norm_num⟩), rfl, Prod.ext rfl (by simp [hp'])⟩

/-- The core of the annulus is a curve diagram. -/
theorem isCurveDiagram_annulus_core :
    IsCurveDiagram (∅ : Set (Circle × unitInterval)) {q | (q.2 : ℝ) = 1 / 2} := by
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).isCompact, fun p hp _ => .inl ?_,
    fun p _ hp => hp.elim, by simp⟩
  refine planarAt_of_image isEmbedding_annulus_torus ?_ (by
    rw [image_annulus_torus_core]
    exact planarAt_torus_loop (image_annulus_torus_core.subset (mem_image_of_mem _ hp)))
  refine mem_interior.2 ⟨univ ×ˢ (Circle.exp '' Ioo (-(1 / 2)) (1 / 2)), ?_,
    isOpen_univ.prod (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo), mem_univ _, p.2 - 1 / 2,
    ?_, rfl⟩
  · rintro ⟨z, _⟩ ⟨-, t, ht, rfl⟩
    exact ⟨(z, ⟨t + 1 / 2, by linarith [ht.1], by linarith [ht.2]⟩), by simp⟩
  · have hp' : (p.2 : ℝ) = 1 / 2 := hp
    norm_num [hp']

/-- The torus without marked points is a marked surface. -/
theorem isMarkedSurface_torus : IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅ :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin], finite_empty⟩

/-- The loops `Circle × {1}` and `{1} × Circle` of the torus have different classes in the skein
algebra. -/
theorem mk_torus_axes_ne :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q | q.1 = 1} ≠
      SkeinAlgebra.mk ∅ {q | q.2 = 1} := by
  intro h
  have hirr : IsIrreducible (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} := by
    have := isIrreducible_torus_loop.image (Homeomorph.prodComm Circle Circle)
    rwa [image_empty, image_prodComm_torus_loop] at this
  exact not_ambientIsotopic_torus_axes (((irreducible_basis isMarkedSurface_torus
    fun x _ => by simp).2.2 _ _ isIrreducible_torus_loop hirr).1 h.symm)

end Published2.MarkedSurface
