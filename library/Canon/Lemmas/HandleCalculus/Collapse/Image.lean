/-
Images of collapses under piecewise linear embeddings.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Images of collapses

* `HandleCalculus.exists_imageComplex`: the image of a complex under an injective map that is
  affine on its faces, and the collapses in it.
* `HandleCalculus.polyhedronCollapses_image`: collapses of polyhedra are kept by PL embeddings.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An injective map that is affine on the faces of a complex takes it to a complex, and collapses
inside it to collapses. -/
theorem exists_imageComplex [DecidableEq F] (S : SimplicialComplex ℝ E) (f : E → F)
    (hinj : InjOn f S.space)
    (haff : ∀ s ∈ S.faces, ∃ g : E →ᵃ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) :
    ∃ img : SimplicialComplex ℝ E → SimplicialComplex ℝ F,
      (∀ K : SimplicialComplex ℝ E, K.faces ⊆ S.faces →
        (img K).faces = (fun s => s.image f) '' K.faces ∧ (img K).space = f '' K.space) ∧
      ∀ K L : SimplicialComplex ℝ E, K.faces ⊆ S.faces →
        Relation.ReflTransGen IsElementaryCollapse K L →
        Relation.ReflTransGen IsElementaryCollapse (img K) (img L) := by
  classical
  let Λ : (E →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ f
  have hΛ : ∀ y ∈ (onFinsupp (𝕜 := ℝ) S.toPreAbstractSimplicialComplex).space,
      weightedSum E y ∈ S.space ∧ Λ y = f (weightedSum E y) := by
    intro y hy
    refine ⟨image_weightedSum_space S ▸ mem_image_of_mem _ hy, ?_⟩
    obtain ⟨h0, h1, hs⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
    have hz : ∀ i, i ∉ y.support → y i = 0 := fun i => Finsupp.notMem_support_iff.1
    have h1' : ∑ i ∈ y.support, y i = 1 := (coordSum_eq_sum hz).symm.trans h1
    obtain ⟨g, hg⟩ := haff _ hs
    rw [weightedSum_eq_sum hz, hg ((convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1'
      fun i hi => subset_convexHull ℝ _ hi), affineMap_sum_smul g _ _ h1']
    simp only [Λ, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hg (subset_convexHull ℝ _ hi)]
  have hinjΛ : InjOn Λ (onFinsupp (𝕜 := ℝ) S.toPreAbstractSimplicialComplex).space := by
    intro y hy y' hy' h
    rw [(hΛ y hy).2, (hΛ y' hy').2] at h
    exact injOn_weightedSum S hy hy' (hinj (hΛ y hy).1 (hΛ y' hy').1 h)
  have hmono : ∀ K : SimplicialComplex ℝ E, K.faces ⊆ S.faces →
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space ⊆
        (onFinsupp (𝕜 := ℝ) S.toPreAbstractSimplicialComplex).space := fun K hK y hy =>
    (mem_space_onFinsupp_iff_support _ y).2
      (((mem_space_onFinsupp_iff_support _ y).1 hy).imp_right fun h => ⟨h.1, hK h.2⟩)
  let img : SimplicialComplex ℝ E → SimplicialComplex ℝ F := fun K =>
    if h : K.faces ⊆ S.faces then
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).imageOfInjOn Λ
        (hinjΛ.mono (hmono K h))
    else ⊥
  have hface : ∀ K : SimplicialComplex ℝ E, K.faces ⊆ S.faces →
      (img K).faces = (fun s => s.image f) '' K.faces ∧ (img K).space = f '' K.space := by
    intro K hK
    simp only [img, dif_pos hK]
    constructor
    · ext v
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        beta_reduce
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ => by simp [Λ]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
        beta_reduce
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ => by simp [Λ]
    · rw [space_imageOfInjOn, ← image_weightedSum_space K, image_image]
      exact image_congr fun y hy => (hΛ y (hmono K hK hy)).2
  refine ⟨img, hface, fun K L hK h => ?_⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A B hKA hAB ih =>
    refine ih.tail ?_
    have hA : A.faces ⊆ S.faces := (faces_subset_of_reflTransGen hKA).trans hK
    obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hB⟩ := hAB
    have hB' : B.faces ⊆ S.faces := (hB ▸ sdiff_subset).trans hA
    have hio : ∀ s ∈ A.faces, ∀ t ∈ A.faces, s.image f ⊆ t.image f → s ⊆ t := by
      intro s hs t ht h x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
      rwa [← hinj (S.subset_space (hA ht) hy) (S.subset_space (hA hs) hx) hyx]
    have heq : ∀ s ∈ A.faces, ∀ t ∈ A.faces, s.image f = t.image f → s = t :=
      fun s hs t ht h => (hio s hs t ht h.le).antisymm (hio t ht s hs h.ge)
    have hcardf : ∀ s ∈ A.faces, (s.image f).card = s.card := fun s hs =>
      Finset.card_image_of_injOn fun x hx y hy =>
        hinj (S.subset_space (hA hs) hx) (S.subset_space (hA hs) hy)
    refine ⟨σ.image f, τ.image f, (hface A hA).1 ▸ mem_image_of_mem _ hσ,
      (hface A hA).1 ▸ mem_image_of_mem _ hτ, Finset.image_subset_image hτσ,
      by rw [hcardf σ hσ, hcardf τ hτ, hcard], fun v hv hτv => ?_, ?_⟩
    · rw [(hface A hA).1] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      exact (hfree s hs (hio τ hτ s hs hτv)).imp (congrArg _) (congrArg _)
    · rw [(hface A hA).1, (hface B hB').1, hB]
      ext v
      constructor
      · rintro ⟨s, ⟨hs, hne⟩, rfl⟩
        refine ⟨⟨s, hs, rfl⟩, ?_⟩
        rintro (e | e)
        · exact hne (Or.inl (heq s hs σ hσ e))
        · exact hne (Or.inr (heq s hs τ hτ e))
      · rintro ⟨⟨s, hs, rfl⟩, hne⟩
        exact ⟨s, ⟨hs, fun e => hne (e.imp (congrArg _) (congrArg _))⟩, rfl⟩

/-- A PL embedding of a compact polyhedron takes collapses inside it to collapses. -/
theorem polyhedronCollapses_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P Q X : Set E} {f : E → F}
    (hf : IsPLEmbeddingOn X f) (hPX : P ⊆ X) (h : PolyhedronCollapses P Q) :
    PolyhedronCollapses (f '' P) (f '' Q) := by
  classical
  obtain ⟨hinj, T, hTX, -, T₁, hT₁, hT₁T, haff⟩ := hf
  obtain ⟨S, L, hS, hSP, hLQ, hcol⟩ := h
  obtain ⟨S', L', hS', hsp, hsp', hcol', -, href⟩ :=
    exists_collapse_refinement hS hcol hT₁ (by rw [hT₁T, hTX, hSP]; exact hPX)
  obtain ⟨img, himg, hcolimg⟩ := exists_imageComplex S' f
    (hinj.mono (by rw [hsp, hSP]; exact hPX)) fun s hs => by
      obtain ⟨t, ht, hst⟩ := href s hs
      obtain ⟨g, hg⟩ := haff t ht
      exact ⟨g, fun x hx => hg ⟨x, hT₁T ▸ T₁.convexHull_subset_space ht (hst hx)⟩ (hst hx)⟩
  refine ⟨img S', img L', ?_, ?_, ?_, hcolimg S' L' subset_rfl hcol'⟩
  · rw [(himg S' subset_rfl).1]
    exact hS'.image _
  · rw [(himg S' subset_rfl).2, hsp, hSP]
  · rw [(himg L' (faces_subset_of_reflTransGen hcol')).2, hsp', hLQ]

end HandleCalculus
