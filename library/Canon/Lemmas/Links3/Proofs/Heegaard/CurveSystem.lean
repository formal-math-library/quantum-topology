import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Nice and admissible systems of curves

A system of closed curves on an oriented surface, with its regions, chains and crossings read in
oriented charts, is compared with a Heegaard diagram on the image of the surface under an embedding,
given by two families of circles and a set of base points. The two notions of a nice diagram agree,
and so do the two notions of an admissible diagram.

## Main results

* `Published3.Links.Heegaard.isPolygonRegion_iff`: the two notions of a polygonal region agree.
* `Published3.Links.Heegaard.isNice_iff`: the two notions of a nice diagram agree.
* `Published3.Links.Heegaard.isAdmissible_iff`: the two notions of an admissible diagram agree.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {o : Canon.ManifoldOrientation (𝓡 2) X} {m k : ℕ}
  {H : CurveSystem X m k} {M : Type*} [TopologicalSpace M] {ι : X → M}

/-- The corners of a region of a system, counted by the four quadrants at each crossing, are the
corners of the image of the region, counted in any crossing charts. -/
theorem exists_encard_corners_image (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hfin : H.crossings.Finite) {y : X} (hy : y ∈ H.complement)
    {c : (ι '' H.alphaUnion ∩ ι '' H.betaUnion : Set M) → OpenPartialHomeomorph (range ι) ℂ}
    (hc : ∀ p : (ι '' H.alphaUnion ∩ ι '' H.betaUnion : Set M),
      Manifold3.IsCrossingChart (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) p (c p)) :
    ∃ N : ℕ, {d : (ι '' H.alphaUnion ∩ ι '' H.betaUnion : Set M) × ZMod 4 |
        HeegaardFloer.cornerSet (c d.1) d.2 ⊆
          ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩)}.encard = N ∧
      ∑ᶠ p ∈ H.crossings, H.cornerSum o (H.regionChain (ConnectedComponents.mk ⟨y, hy⟩)) p = N := by
  classical
  have hP : ∀ p' : (ι '' H.alphaUnion ∩ ι '' H.betaUnion : Set M), ∃ p : H.crossings, ι p = p' := by
    rintro ⟨p', hp'⟩
    rw [← image_inter hι.injective] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨⟨p, hp⟩, rfl⟩
  choose P hP using hP
  choose c' hc' hcorner using fun p : H.crossings => (ht p p.2).some.exists_isCrossingChart hι
  have hbij : Bijective fun d : (ι '' H.alphaUnion ∩ ι '' H.betaUnion : Set M) × ZMod 4 =>
      ((P d.1, d.2) : H.crossings × Fin 4) := by
    refine Bijective.prodMap ⟨fun p q h => Subtype.ext (by rw [← hP p, ← hP q, h]), fun p => ?_⟩
      (bijective_id (α := Fin 4))
    exact ⟨⟨ι p, mem_image_of_mem ι p.2.1, mem_image_of_mem ι p.2.2⟩,
      Subtype.ext (hι.injective (hP _))⟩
  have := hfin.fintype
  let s : Finset (H.crossings × Fin 4) := Finset.univ.filter fun d =>
    HeegaardFloer.cornerSet (c' d.1) d.2 ⊆ ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩)
  refine ⟨s.card, ?_, ?_⟩
  · rw [Manifold3.encard_corner_eq ⟨ι y, image_regionSet hι hy⟩ hc
      (c' := fun p => c' (P p)) fun p => hP p ▸ hc' (P p), ← encard_coe_eq_coe_finsetCard,
      ← encard_preimage_of_bijective hbij]
    congr 1
    ext d
    simp only [s, Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.sum_subtype hfin.toFinset fun x => hfin.mem_toFinset, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cornerSum_eq (ht p p.2).some]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [quadrantMult_regionChain hι _ q hy]
    exact if_congr (by rw [hcorner]) rfl rfl

/-- **Polygons.** On a compact surface, a region of a transverse system is a `2 n`-gon exactly when
its image under an embedding is a polygon with `2 n` corners. -/
theorem isPolygonRegion_iff [CompactSpace X] (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hfin : H.crossings.Finite) {n : ℕ} {y : X} (hy : y ∈ H.complement) :
    H.IsPolygonRegion o n (ConnectedComponents.mk ⟨y, hy⟩) ↔
      Manifold3.IsPolygonRegion (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) (2 * n)
        (connectedComponentIn (range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion)) (ι y)) := by
  refine ⟨isPolygonRegion_image hι ht hfin hy, fun h => ?_⟩
  rw [← image_regionSet hι hy] at h
  obtain ⟨-, ⟨e⟩, c, hc, hn⟩ := h
  obtain ⟨N, hN, hsum⟩ := exists_encard_corners_image hι ht hfin hy hc
  refine ⟨⟨((hι.homeomorphImage _).trans e).trans ((Homeomorph.unitBall.symm.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph).trans Homeomorph.unitBall)⟩,
    isClosed_closure.isCompact, ?_⟩
  rw [hsum, show N = 2 * n by exact_mod_cast hN.symm.trans hn]
  push_cast
  rfl

variable {n : ℕ} {α β : Fin n → Circle → M}

/-- **Nice systems.** On a compact surface a transverse system of curves is nice exactly when its
image under an embedding is a nice diagram, for the images of the base points. -/
theorem isNice_iff [CompactSpace X] (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hfin : H.crossings.Finite) (hα : Manifold3.circleSet α = ι '' H.alphaUnion)
    (hβ : Manifold3.circleSet β = ι '' H.betaUnion) :
    H.IsNice o ↔ Manifold3.IsNiceDiagram (range ι) α β (ι '' range H.base) := by
  refine ⟨fun h => isNiceDiagram_of_isNice hι ht hfin h hα hβ Subset.rfl, fun h R hR => ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
  have hd : Disjoint (connectedComponentIn
      (range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion)) (ι y)) (ι '' range H.base) := by
    rw [← image_regionSet hι hy]
    refine disjoint_image_of_injective hι.injective (disjoint_left.2 ?_)
    rintro _ hz ⟨i, rfl⟩
    exact hR i hz
  have hy' : ι y ∈ range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion) := by
    rw [← image_complement hι.injective]
    exact mem_image_of_mem ι hy
  have h := h (ι y)
  rw [hα, hβ] at h
  exact (h hy' hd).imp (isPolygonRegion_iff hι ht hfin hy).2 (isPolygonRegion_iff hι ht hfin hy).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- The coefficients of a chain are constant on the regions. -/
theorem mult_eq_of_mem (Φ : H.Chain) {x y : X} (hx : x ∈ H.complement)
    (hy : y ∈ connectedComponentIn H.complement x) : H.mult Φ y = H.mult Φ x := by
  have hyc := connectedComponentIn_subset _ _ hy
  rw [← regionSet_mk hx] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [mult, mult, dif_pos hx, dif_pos hyc]
  exact congrArg Φ hz

/-- The boundary of the alpha part of the boundary of a chain is, up to sign, the alternating sum
of the coefficients around the crossing, in any crossing chart. -/
theorem alternatingSum_eq (ht : H.IsTransverse o) (Φ : H.Chain) {p : X} (hp : p ∈ H.crossings)
    {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaUnion H.betaUnion p c) :
    FloerAnalysis.CornerChart.alternatingSum (H.mult Φ) c = H.alphaVertexBoundary o Φ p ∨
      FloerAnalysis.CornerChart.alternatingSum (H.mult Φ) c = -H.alphaVertexBoundary o Φ p := by
  set c₀ := (ht p hp).some
  obtain ⟨c', hc', hcorner⟩ : ∃ c' : OpenPartialHomeomorph (univ : Set X) ℂ,
      Manifold3.IsCrossingChart univ H.alphaUnion H.betaUnion p c' ∧
      ∀ q : Fin 4, HeegaardFloer.cornerSet c' q = c₀.chart.symm '' openQuadrant q := by
    have h := c₀.exists_isCrossingChart (ι := id) IsEmbedding.id
    rw [range_id] at h
    simpa only [image_id', id_eq] using h
  have hmid : ∀ j : Fin 4, H.mult Φ (FloerAnalysis.quadrantPoint c' j) =
      H.quadrantMult o c₀ Φ j := fun j => by
    have hm : FloerAnalysis.quadrantPoint c' j ∈ HeegaardFloer.cornerSet c' j :=
      ⟨_, FloerAnalysis.CornerChart.middle_mem_sector j, rfl⟩
    rw [hcorner] at hm
    obtain ⟨v, hv, hvq⟩ := hm
    rw [← hvq, c₀.mult_symm_eq_quadrantMult Φ hv]
  have hsum : FloerAnalysis.CornerChart.alternatingSum (H.mult Φ) c' =
      -H.alphaVertexBoundary o Φ p := by
    rw [alphaVertexBoundary_eq c₀, FloerAnalysis.CornerChart.alternatingSum]
    have h0 := hmid 0
    have h1 := hmid 1
    have h2 := hmid 2
    have h3 := hmid 3
    linear_combination h0 - h1 + h2 - h3
  have hconst : ∀ x ∉ H.alphaUnion ∪ H.betaUnion,
      ∀ y ∈ connectedComponentIn (H.alphaUnion ∪ H.betaUnion)ᶜ x, H.mult Φ y = H.mult Φ x :=
    fun x hx y hy => mult_eq_of_mem Φ hx hy
  rcases FloerAnalysis.CornerChart.alternatingSum_eq_or_neg hconst hc hc' with h | h
  · exact Or.inr (h.trans hsum)
  · exact Or.inl (by rw [h, hsum, neg_neg])

/-- **Admissible systems.** A transverse system of curves on a surface is admissible exactly when it
is an admissible diagram on the surface, for its base points. -/
theorem isAdmissible_iff_univ (ht : H.IsTransverse o) {a b : Fin n → Circle → X}
    (ha : Manifold3.circleSet a = H.alphaUnion) (hb : Manifold3.circleSet b = H.betaUnion) :
    H.IsAdmissible o ↔ Manifold3.IsAdmissibleDiagram univ a b (range H.base) := by
  refine ⟨fun h => ?_, fun h Φ hΦ h0 => ?_⟩
  · have := isAdmissibleDiagram_of_isAdmissible (ι := id) (b := range H.base) IsEmbedding.id ht h
      (ha.trans (image_id _).symm) (hb.trans (image_id _).symm) (image_id _).subset
    rwa [range_id] at this
  · have hconst : ∀ x ∉ H.alphaUnion ∪ H.betaUnion,
        ∀ y ∈ connectedComponentIn (H.alphaUnion ∪ H.betaUnion)ᶜ x, H.mult Φ y = H.mult Φ x :=
      fun x hx y hy => mult_eq_of_mem Φ hx hy
    have hper : Manifold3.IsPeriodicDomain univ H.alphaUnion H.betaUnion (range H.base)
        (H.mult Φ) := by
      refine ⟨fun x hx y hy => hconst x hx.2 y (by rwa [compl_eq_univ_sdiff]), ?_,
        fun p hp c hc q hq => ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hΦ.2 i
      · have hmid : ∀ j, H.mult Φ (q j) = H.mult Φ (FloerAnalysis.quadrantPoint c j) := fun j => by
          obtain ⟨z, hz, hzq⟩ := hq j
          rw [← hzq, FloerAnalysis.CornerChart.apply_eq_quadrantPoint hconst hc hz]
        simp only [hmid]
        rw [Manifold3.sum_neg_one_pow_mul_quarter
          fun j => H.mult Φ (FloerAnalysis.quadrantPoint c j)]
        have h0 := hΦ.1 p hp
        rcases alternatingSum_eq ht Φ hp hc with h | h <;> rw [h0] at h
        · exact h
        · exact h.trans neg_zero
    have hmult : ∀ y (hy : y ∈ H.complement), H.mult Φ y = Φ (ConnectedComponents.mk ⟨y, hy⟩) :=
      fun y hy => dif_pos hy
    have hz := h (H.mult Φ) (by rwa [ha, hb]) (fun y hy => by
      rw [ha, hb, ← compl_eq_univ_sdiff] at hy
      rw [hmult y hy]
      exact h0 _)
    funext R
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    rw [← hmult y hy]
    refine hz y ?_
    rwa [ha, hb, ← compl_eq_univ_sdiff]

/-- **Admissible systems on an embedded surface.** A transverse system of curves is admissible
exactly when its image under an embedding is an admissible diagram, for the images of the base
points. -/
theorem isAdmissible_iff (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hα : Manifold3.circleSet α = ι '' H.alphaUnion)
    (hβ : Manifold3.circleSet β = ι '' H.betaUnion) :
    H.IsAdmissible o ↔ Manifold3.IsAdmissibleDiagram (range ι) α β (ι '' range H.base) := by
  have hlift : ∀ {γ : Fin n → Circle → M} {A : Set X}, Manifold3.circleSet γ = ι '' A →
      ∃ c : Fin n → Circle → X, (fun i => ι ∘ c i) = γ ∧ Manifold3.circleSet c = A := by
    intro γ A hγ
    choose c hc using fun i u =>
      image_subset_range ι A (hγ ▸ mem_iUnion_of_mem i (mem_range_self u) : γ i u ∈ ι '' A)
    have h : (fun i => ι ∘ c i) = γ := funext fun i => funext fun u => hc i u
    refine ⟨c, h, hι.injective.image_injective ?_⟩
    rw [← hγ, ← h, Manifold3.circleSet_comp]
  obtain ⟨a, rfl, ha⟩ := hlift hα
  obtain ⟨b, rfl, hb⟩ := hlift hβ
  rw [isAdmissible_iff_univ ht ha hb, ← image_univ (f := ι),
    Manifold3.isAdmissibleDiagram_image_iff hι]

end Published3.Links.Heegaard
