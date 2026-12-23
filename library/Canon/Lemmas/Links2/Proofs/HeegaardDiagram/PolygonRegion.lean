import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Polygons and nice diagrams

The proofs take a system of curves on an oriented smooth surface, given by the sets of their points,
and count the corners of a region with smooth positive charts at the crossings.  The official
notions speak of a surface in a space and of circles on it, and count corners with topological
charts at the crossings.  They agree for every embedding of the surface in a space, in particular
for the surface itself.  On a surface that is not compact the proofs ask in addition that a polygon
have compact closure.

## Main results

* `Published2.Links.HeegaardDiagram.isPolygonRegion_iff`: polygons agree.
* `Published2.Links.HeegaardDiagram.isNice_iff`: nice diagrams agree.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.HeegaardDiagram

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

/-- The sum over the points `p` of the numbers of the elements of `E` over `p` is the number of
elements of `E`; both are zero when `E` is infinite. -/
theorem finsum_sum_ite_eq_ncard {P Q : Type*} [Fintype Q] (E : Set (P × Q))
    [∀ x, Decidable (x ∈ E)] :
    ∑ᶠ p : P, ∑ q : Q, (if (p, q) ∈ E then 1 else 0 : ℤ) = E.ncard := by
  rcases E.finite_or_infinite with hE | hE
  · have h1 : (support fun x : P × Q => (if x ∈ E then 1 else 0 : ℤ)).Finite :=
      hE.subset fun x hx => by
        by_contra h
        simp [h] at hx
    have h2 : ∑ᶠ x : P × Q, (if x ∈ E then 1 else 0 : ℤ) = E.ncard := by
      rw [finsum_eq_sum_of_support_subset (s := hE.toFinset) _ fun x hx => by
          by_contra h
          rw [hE.coe_toFinset] at h
          simp [h] at hx, ncard_eq_toFinset_card E hE]
      rw [Finset.sum_congr rfl fun x hx => if_pos (hE.mem_toFinset.1 hx)]
      simp
    rw [← h2, finsum_curry _ h1]
    simp only [finsum_eq_sum_of_fintype]
  · rw [hE.ncard, finsum_of_infinite_support, Nat.cast_zero]
    intro hfin
    refine hE ((hfin.prod (finite_univ (α := Q))).subset fun x hx => ⟨?_, mem_univ _⟩)
    rw [mem_support]
    refine (Finset.sum_pos' (fun q _ => ?_) ⟨x.2, Finset.mem_univ _, ?_⟩).ne'
    · positivity
    · rw [if_pos hx]
      exact one_pos

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {M : Type*} [TopologicalSpace M] {ι : S → M}

/-- The image of a region is a connected component of the embedded surface without the curves. -/
theorem exists_image_regionSet_eq (hι : IsEmbedding ι) (R : H.Region) :
    ∃ y ∈ range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion), ι '' H.regionSet R =
      connectedComponentIn (range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion)) y := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
  refine ⟨ι y, ?_, image_regionSet hι hy⟩
  rw [← image_complement hι.injective]
  exact mem_image_of_mem ι hy

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S}

/-- The corner sums of a region over all crossings add up to the number of the quarters of crossing
charts that lie in it, whatever the crossing charts are. -/
theorem finsum_cornerSum_eq_ncard (hι : IsEmbedding ι) (ht : H.IsTransverse o) (R : H.Region)
    {c : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) → OpenPartialHomeomorph (range ι) ℂ}
    (hc : ∀ p : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion),
      Manifold3.IsCrossingChart (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) p (c p)) :
    ∑ᶠ p ∈ H.crossings, H.cornerSum o (H.regionChain R) p =
      {d : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) × ZMod 4 |
        HeegaardFloer.cornerSet (c d.1) d.2 ⊆ ι '' H.regionSet R}.ncard := by
  classical
  have hcr : ι '' H.crossings = ι '' H.alphaUnion ∩ ι '' H.betaUnion := image_inter hι.injective
  let e : H.crossings ≃ ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) :=
    (Equiv.Set.image ι _ hι.injective).trans (Equiv.setCongr hcr)
  choose d' hd' hcorner using fun p : H.crossings => (ht p p.2).some.exists_isCrossingChart hι
  obtain ⟨y, -, hy⟩ := exists_image_regionSet_eq hι R
  have hE := Manifold3.encard_corner_eq ⟨y, hy⟩ hc (c' := fun p => d' (e.symm p)) fun p => by
    have h := hd' (e.symm p)
    rwa [show ι (e.symm p) = p from congrArg Subtype.val (e.apply_symm_apply p)] at h
  obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
  rw [ncard, hE, ← ncard, ← finsum_set_coe_eq_finsum_mem]
  have h1 : ∀ p : H.crossings, H.cornerSum o (H.regionChain (ConnectedComponents.mk ⟨z, hz⟩)) p =
      ∑ q : ZMod 4, if (p, q) ∈ {x : H.crossings × ZMod 4 | HeegaardFloer.cornerSet (d' x.1) x.2 ⊆
        ι '' H.regionSet (ConnectedComponents.mk ⟨z, hz⟩)} then (1 : ℤ) else 0 := fun p => by
    rw [cornerSum_eq (ht p p.2).some]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [quadrantMult_regionChain hι _ q hz]
    exact if_congr (by rw [← hcorner p q]; rfl) rfl rfl
  simp only [h1]
  rw [finsum_sum_ite_eq_ncard]
  exact congrArg _ (ncard_congr' ((e.symm.prodCongr (Equiv.refl (ZMod 4))).subtypeEquiv
    fun _ => Iff.rfl)).symm

/-- The open unit discs of the two models of the plane are homeomorphic. -/
theorem nonempty_homeomorph_ball :
    Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Metric.ball (0 : ℂ) 1) :=
  ⟨(Homeomorph.unitBall.symm.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans
    Homeomorph.unitBall⟩

/-- **Polygons.** Let a transverse system of curves on an oriented smooth surface be embedded in a
space by `ι`, and let it have finitely many crossings or `n` be positive. A region of the system is
a `2n`-gon in the sense of the proofs exactly if its closure is compact and its image is a polygon
with `2 n` corners in the official sense. -/
theorem isPolygonRegion_iff (hι : IsEmbedding ι) (ht : H.IsTransverse o) {n : ℕ}
    (hn : H.crossings.Finite ∨ n ≠ 0) (R : H.Region) :
    H.IsPolygonRegion o n R ↔ IsCompact (closure (H.regionSet R)) ∧
      Manifold3.IsPolygonRegion (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) (2 * n)
        (ι '' H.regionSet R) := by
  have hcr : ι '' H.crossings = ι '' H.alphaUnion ∩ ι '' H.betaUnion := image_inter hι.injective
  obtain ⟨e⟩ := nonempty_homeomorph_ball
  have hdisc : Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔
      Nonempty (ι '' H.regionSet R ≃ₜ Metric.ball (0 : ℂ) 1) :=
    ⟨fun ⟨f⟩ => ⟨((hι.homeomorphImage _).symm.trans f).trans e⟩,
      fun ⟨f⟩ => ⟨((hι.homeomorphImage _).trans f).trans e.symm⟩⟩
  have hchart : ∀ p ∈ ι '' H.alphaUnion ∩ ι '' H.betaUnion,
      ∃ c, Manifold3.IsCrossingChart (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) p c := by
    rw [← hcr]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hc, -⟩ := (ht p hp).some.exists_isCrossingChart hι
    exact ⟨c, hc⟩
  have hcount : ∀ c : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) → OpenPartialHomeomorph (range ι) ℂ,
      (∀ p : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion), Manifold3.IsCrossingChart (range ι)
        (ι '' H.alphaUnion) (ι '' H.betaUnion) p (c p)) →
      (∑ᶠ p ∈ H.crossings, H.cornerSum o (H.regionChain R) p = 2 * n ↔
        {d : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) × ZMod 4 |
          HeegaardFloer.cornerSet (c d.1) d.2 ⊆ ι '' H.regionSet R}.encard = (2 * n : ℕ)) := by
    intro c hc
    rw [finsum_cornerSum_eq_ncard hι ht R hc]
    generalize hE : {d : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) × ZMod 4 |
      HeegaardFloer.cornerSet (c d.1) d.2 ⊆ ι '' H.regionSet R} = E
    rcases E.finite_or_infinite with hfin | hinf
    · rw [← hfin.cast_ncard_eq]
      norm_cast
    · have h0 : n ≠ 0 := hn.resolve_left fun h => hinf <| by
        have : Finite ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) := (hcr ▸ h.image ι).to_subtype
        exact E.toFinite
      rw [hinf.ncard, hinf.encard_eq]
      exact iff_of_false (by simpa [eq_comm] using h0) (ENat.top_ne_natCast _)
  rw [Manifold3.isPolygonRegion_iff_forall, IsPolygonRegion, hdisc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, exists_image_regionSet_eq hι R, h1, hchart, fun c hc => (hcount c hc).1 h3⟩
  · rintro ⟨h2, -, h1, -, h3⟩
    choose c hc using fun p : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) => hchart p p.2
    exact ⟨h1, h2, (hcount c hc).2 (h3 c hc)⟩

/-- On a compact surface a region of a transverse system with finitely many crossings is a `2n`-gon
in the sense of the proofs exactly if it is a polygon with `2 n` corners in the official sense, for
the surface itself. -/
theorem isPolygonRegion_iff_univ [CompactSpace S] (ht : H.IsTransverse o) {n : ℕ}
    (hn : H.crossings.Finite ∨ n ≠ 0) (R : H.Region) :
    H.IsPolygonRegion o n R ↔
      Manifold3.IsPolygonRegion univ H.alphaUnion H.betaUnion (2 * n) (H.regionSet R) := by
  simpa [isClosed_closure.isCompact] using isPolygonRegion_iff (M := S) IsEmbedding.id ht hn R

/-- **Nice systems.** Let a transverse system of curves on a compact oriented smooth surface be
embedded in a space by `ι`. It is nice in the sense of the proofs exactly if circles with the same
points form an official nice diagram on the image of the surface, with respect to the images of the
base points. -/
theorem isNice_curveSystem_iff [CompactSpace S] (hι : IsEmbedding ι) (ht : H.IsTransverse o) {n : ℕ}
    {α β : Fin n → Circle → M} (hα : Manifold3.circleSet α = ι '' H.alphaUnion)
    (hβ : Manifold3.circleSet β = ι '' H.betaUnion) :
    H.IsNice o ↔ Manifold3.IsNiceDiagram (range ι) α β (range (ι ∘ H.base)) := by
  have hd : ∀ R : H.Region, Disjoint (ι '' H.regionSet R) (range (ι ∘ H.base)) ↔
      ∀ i, H.base i ∉ H.regionSet R := fun R => by
    rw [disjoint_right, forall_mem_range]
    simp [hι.injective.mem_set_image]
  have hpoly : ∀ (R : H.Region) {n : ℕ}, n ≠ 0 → (H.IsPolygonRegion o n R ↔
      Manifold3.IsPolygonRegion (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) (2 * n)
        (ι '' H.regionSet R)) := fun R n hn => by
    rw [isPolygonRegion_iff hι ht (Or.inr hn) R]
    exact and_iff_right isClosed_closure.isCompact
  rw [Manifold3.IsNiceDiagram, hα, hβ, ← image_complement hι.injective, forall_mem_image]
  constructor
  · intro h y hy
    rw [image_complement hι.injective, ← image_regionSet hι hy, hd]
    exact fun hb => (h _ hb).imp (hpoly _ one_ne_zero).1 (hpoly _ two_ne_zero).1
  · intro h R
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    have h' := h hy
    rw [image_complement hι.injective, ← image_regionSet hι hy, hd] at h'
    exact fun hb => (h' hb).imp (hpoly _ one_ne_zero).2 (hpoly _ two_ne_zero).2

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- **Nice diagrams.** A pointed Heegaard diagram of the proofs is nice in their sense exactly if
circles with the same images form an official nice diagram on its surface with respect to its base
points; the same holds for the image of the diagram under every embedding `ι` of its surface, such
as that onto a Heegaard surface of a manifold. -/
theorem isNice_iff (D : PointedHeegaardDiagram) {ι : D.surface → M} (hι : IsEmbedding ι)
    {α β : Fin (D.genus + D.numBasepoints - 1) → Circle → M}
    (hα : ∀ i, range (α i) = ι '' D.curves.alpha i) (hβ : ∀ i, range (β i) = ι '' D.curves.beta i) :
    D.IsNice ↔ Manifold3.IsNiceDiagram (range ι) α β (range (ι ∘ D.curves.base)) :=
  isNice_curveSystem_iff hι D.isTransverse
    ((iUnion_congr hα).trans image_iUnion.symm) ((iUnion_congr hβ).trans image_iUnion.symm)

/-- A pointed Heegaard diagram of the proofs is nice in their sense exactly if its circles,
parametrised in any way, form an official nice diagram on its surface with its base points. -/
theorem isNice_iff_univ (D : PointedHeegaardDiagram)
    {α β : Fin (D.genus + D.numBasepoints - 1) → Circle → D.surface}
    (hα : ∀ i, range (α i) = D.curves.alpha i) (hβ : ∀ i, range (β i) = D.curves.beta i) :
    D.IsNice ↔ Manifold3.IsNiceDiagram univ α β (range D.curves.base) := by
  simpa using isNice_iff D IsEmbedding.id (by simpa using hα) (by simpa using hβ)

end Published2.Links.HeegaardDiagram
