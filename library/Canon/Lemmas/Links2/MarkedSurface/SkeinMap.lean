/-
The homomorphisms of skein algebras induced by embeddings and by isomorphisms, on diagrams.
-/
import Canon.Published2.MarkedSurface.Naturality

/-!
# The induced homomorphisms of skein algebras on diagrams

An embedding of a compact marked surface induces a homomorphism of skein algebras.  So does an
isomorphism of marked surfaces, compact or not.

* `Published2.MarkedSurface.skeinMap_mk`: for an embedding `h` the class of `K` goes to the class of
  `h '' K`.
* `Published2.MarkedSurface.isoHom`: the homomorphism that an isomorphism induces.
* `Published2.MarkedSurface.isoHom_mk`, `Published2.MarkedSurface.isoHom_eq_skeinMap`: it has the
  same values, and is the same for compact surfaces.
-/

open scoped Manifold ContDiff

namespace Published2.MarkedSurface

open MvPolynomial _root_.MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {M : Set S} {N : Set T}

/-- The homomorphism of a map `φ` of curve diagrams sends the class of `K` to the class of `φ K`. -/
theorem diagramHom_mk (φ : Diagram M → Diagram N)
    (hφ : ∀ f ∈ skeinRelators M, rename φ f ∈ Ideal.span (skeinRelators N)) (K : Diagram M) :
    diagramHom φ hφ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (φ K) := by
  rw [SkeinAlgebra.mk_of_isCurveDiagram K.2, SkeinAlgebra.mk_of_isCurveDiagram (φ K).2]
  unfold diagramHom
  erw [RingHom.toIntAlgHom_apply, Ideal.quotientMap_mk]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  rfl

/-- The homomorphism that an embedding induces sends the class of a curve diagram to the class of
its image. -/
theorem skeinMap_mk [T2Space S] [CompactSpace S] [T2Space T] [SecondCountableTopology T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H T] [IsManifold I ∞ T] (hT : IsMarkedSurface I T N)
    {h : S → T} (hh : Topology.IsEmbedding h) (hMN : h ⁻¹' N = M)
    (hin : h '' M ⊆ interior (Set.range h)) {K : Set S} (hK : IsCurveDiagram M K) :
    skeinMap hT hh hMN hin (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (h '' K) :=
  diagramHom_mk _ _ ⟨K, hK⟩

/-- An isomorphism of marked surfaces carries the relations of the skein algebra to relations. -/
theorem rename_mem_skeinRelators (h : S ≃ₜ T) (hMN : h '' M = N) {f : MvPolynomial (Diagram M) ℤ}
    (hf : f ∈ skeinRelators M) :
    rename (fun K : Diagram M => (⟨h '' K, hMN ▸ K.2.image h⟩ : Diagram N)) f ∈
      skeinRelators N := by
  subst hMN
  let φ (K : Diagram M) : Diagram (h '' M) := ⟨h '' K, K.2.image h⟩
  change rename φ f ∈ _
  rcases hf with (((((⟨K, K', hK, rfl⟩ | ⟨K, K₁, K₂, p, hK, rfl⟩) | ⟨K, K', hK, rfl⟩) |
    ⟨K, K', p, hK, rfl⟩) | ⟨K, hK, rfl⟩) | ⟨K, K₁, K₂, hK, hu, rfl⟩) | ⟨K, hK, rfl⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨φ K, φ K', hK.image h, by simp [φ]⟩)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨φ K, φ K₁, φ K₂, h p, hK.image h, by simp [φ]⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨φ K, φ K', Set.image_empty h ▸ hK.image h, by
      simp [φ, map_ofNat]⟩))))
  · exact .inl (.inl (.inl (.inr ⟨φ K, φ K', h p, Set.image_singleton ▸ hK.image h, by
      simp [φ, map_ofNat]⟩)))
  · exact .inl (.inl (.inr ⟨φ K, hK.image h, by simp [φ]⟩))
  · exact .inl (.inr ⟨φ K, φ K₁, φ K₂, hK.image h,
      (congrArg (h '' ·) hu).trans (Set.image_union _ _ _), by simp [φ]⟩)
  · exact .inr ⟨φ K, (congrArg (h '' ·) hK).trans (Set.image_empty h), by simp [φ]⟩

/-- The homomorphism of skein algebras that an isomorphism `h` of marked surfaces induces: it sends
the class of every curve diagram `K` to the class of the curve diagram `h '' K`. -/
noncomputable def isoHom (h : S ≃ₜ T) (hMN : h '' M = N) : SkeinAlgebra M →ₐ[ℤ] SkeinAlgebra N :=
  diagramHom (fun K => ⟨h '' K, hMN ▸ K.2.image h⟩) fun _ hf =>
    Ideal.subset_span (rename_mem_skeinRelators h hMN hf)

/-- The homomorphism that an isomorphism induces sends the class of a subset of the surface to the
class of its image. -/
theorem isoHom_mk (h : S ≃ₜ T) (hMN : h '' M = N) (K : Set S) :
    isoHom h hMN (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (h '' K) := by
  by_cases hK : IsCurveDiagram M K
  · exact diagramHom_mk _ _ ⟨K, hK⟩
  · subst hMN
    rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK, map_zero,
      SkeinAlgebra.mk_of_not_isCurveDiagram fun hc => hK ((isCurveDiagram_image_iff h).1 hc)]

/-- For compact marked surfaces the homomorphism that an isomorphism induces is the one that it
induces as an embedding. -/
theorem isoHom_eq_skeinMap [T2Space S] [CompactSpace S] [T2Space T] [SecondCountableTopology T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H T] [IsManifold I ∞ T] (hT : IsMarkedSurface I T N)
    (h : S ≃ₜ T) (hMN : h '' M = N) :
    isoHom h hMN =
      skeinMap hT h.isEmbedding (by rw [← hMN, Set.preimage_image_eq M h.injective]) (by simp) :=
  AlgHom.coe_ringHom_injective (SkeinAlgebra.ringHom_ext fun K hK => by
    rw [RingHom.coe_coe, RingHom.coe_coe, isoHom_mk, skeinMap_mk hT _ _ _ hK])

end Published2.MarkedSurface
