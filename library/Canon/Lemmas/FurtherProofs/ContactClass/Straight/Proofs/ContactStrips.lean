/-
Contact diagrams and the diagrams of strips near their arcs have the same classes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageType
import Canon.Lemmas.FurtherProofs.ContactClass.SharedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.DiscCut
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AnyMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.CarriedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.Chain

/-!
# The classes of a contact diagram and of strips near its arcs

The strips of a contact diagram are topological.  Near its arcs there are smooth strips, straight in
the tubes about the binding, and the classes of the distinguished generators of the diagrams with
these strips are carried to those of the contact diagram.

## Main results

* `FurtherProofs.ContactClass.isStripBook_of_disc`: open books with strips.
* `FurtherProofs.ContactClass.exists_isStripBook`: the strips and the classes.
-/

open Set FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {H : ℝ → M ≃ₜ M}

/-- **Open books with strips.**  Strips whose middles cut the page into a disc are enough. -/
theorem isStripBook_of_disc (hn : 0 < n) (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (z : ℂ), z ≠ 0 → π (T i (t, z)) = z / (‖z‖ : ℂ)) {δ : ℝ} {d : ℕ}
    {E : Fin d → ℝ × ℝ → M} (hE : IsStripSystem π T δ E)
    (hdisc : Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, arc (E i)) ≃ₜ
      Metric.ball (0 : ℂ) 1)) : IsStripBook o T π δ E := by
  obtain ⟨Q, a, hQ⟩ := exists_isPageCut_of_disc o hB.1 hπ hE hdisc
  exact ⟨hn, hB, hT, hπ, hE, ⟨Q, a, hQ⟩, exists_isOfType_of_isPageCut o hn hB.1 hπ hE hQ⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- A diagram without circles has one generator. -/
theorem eq_of_genus_eq_zero {D : AnalyticDiagram (-o)} (hD : D.genus = 0) (x y : D.Generator) :
    x = y := by
  have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  obtain ⟨p, -, hp⟩ := x.2.1
  obtain ⟨q, -, hq⟩ := y.2.1
  exact Subtype.ext (hp.symm.trans ((congrArg _ (Subsingleton.elim p q)).trans hq))

/-- Vertices with the same bodies whose circles follow one frame carry the classes of their
generators to each other. -/
theorem IsFramed.carriesClasses {κ : Type*} [Finite κ] {w : M}
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {x : v.diagram.Generator}
    {x' : v'.diagram.Generator} (hg : 0 < v.diagram.genus)
    (hb : v'.diagram.lowerBody = v.diagram.lowerBody) {Z : Set v.diagram.Surface}
    {Ψ : κ → OpenPartialHomeomorph v.diagram.Surface ℂ} (hΨ : IsFrame Z Ψ)
    (hZ : v.diagram.basepoint ∈ Z) (h : IsFramed v.diagram Z Ψ v.diagram x)
    (h' : IsFramed v.diagram Z Ψ v'.diagram x') :
    CarriesClasses v {x} v' {x'} ∧ CarriesClasses v' {x'} v {x} := by
  have hpre : ∀ c : Circle → v.diagram.Surface,
      v.diagram.inclusion ⁻¹' range (v.diagram.inclusion ∘ c) = range c := fun c => by
    rw [range_comp, preimage_image_eq _ v.diagram.isDiagram.complexStructure.isEmbedding.injective]
  obtain ⟨h₁, h₂⟩ := reflTransGen_leadsAlong hg hb hΨ hZ (by simpa only [hpre] using h.lower)
    (by simpa only [hpre] using h.upper) h'.lower h'.upper
  have h₃ := carriesClasses_of_reflTransGen h₁
  have h₄ := carriesClasses_of_reflTransGen h₂
  rw [h.meeting_eq, h'.meeting_eq] at h₃ h₄
  exact ⟨h₃, h₄⟩

/-- Almost everywhere is in every interval about zero. -/
theorem exists_abs_lt_of_ae {p : ℝ → Prop} (hp : ∀ᵐ c : ℝ, p c) {r : ℝ} (hr : 0 < r) :
    ∃ c, |c| < r ∧ p c := by
  obtain ⟨c, hc, hpc⟩ := (MeasureTheory.Measure.dense_of_ae hp).exists_mem_open
    (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)) ⟨0, Metric.mem_ball_self hr⟩
  exact ⟨c, by simpa using hpc, hc⟩

/-- **Vanishing classes.**  If the classes of an open book vanish, so do those it shares. -/
theorem HasClassesOf.eq_zero {w : M} {T : Knot.Tube L} {δ : ℝ} {d : ℕ} {E : Fin d → ℝ × ℝ → M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {v : FloerVertex (reversedBased o w) Flavour.hat s}
    {x : v.diagram.Generator} (h : HasClassesOf T π δ E v x) (hB : IsStripBook o T π δ E)
    (hw : w ∈ openPage L π \ ⋃ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (h0 : HasNullClass o T π δ E w)
    (y : v.floerGroup) (hy : IsVertexClassOn v {x} y) : y = 0 := by
  obtain ⟨η, hη, h⟩ := h
  obtain ⟨K, -, hadd, hK, hKT⟩ := exists_pageTurn hB.isOpenBook.1 hB.apply_tube
  obtain ⟨c, hc, h1, h2⟩ := exists_abs_lt_of_ae ((hB.ae_exists_vertex hadd hK hKT ⟨hw.1, fun h1 =>
    hw.2 (iUnion_mono (fun i => image_mono (prod_mono_right (Icc_subset_Icc (by norm_num)
      (by norm_num)))) h1)⟩).and h0) (lt_min hη (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨hcη, hc4⟩ := lt_min_iff.1 hc
  obtain ⟨v', x', hx'⟩ := h1 hc4 s
  exact (h c hcη v' _ x' hK hx').1.eq_zero (h2 hc4 s v' _ x' hK hx') hy

namespace IsContactBook

omit [ConnectedSpace M] in
/-- The binding of a contact diagram is not empty. -/
theorem pos {D : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (h : IsContactBook L π H D F) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  have hB : ⋃ i, range (L i) = ∅ := iUnion_of_empty _
  have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => by
    obtain ⟨-, -, -, ⟨j, -⟩, -⟩ := h.isArcBasis.1 i
    exact j.elim0⟩
  obtain ⟨e⟩ := h.isArcBasis.2.2
  have h1 := isClosed_closedPage (L := L) (fun x hx => (h.isOpenBook.1 x hx).1.continuousAt) (-1)
  rw [hB, empty_union] at h1
  rw [hB, sdiff_empty, iUnion_of_empty, sdiff_empty] at e
  have : CompactSpace ↥{q | π q = -1} := isCompact_iff_compactSpace.1 h1.isCompact
  have h2 : IsClosed (Metric.ball (0 : ℂ) 1) :=
    (isCompact_iff_compactSpace.2 e.compactSpace).isClosed
  have h3 := h2.closure_eq
  rw [closure_ball _ one_ne_zero] at h3
  have h4 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := h3 ▸ by simp
  simp at h4

omit [CompactSpace M] [ConnectedSpace M] in
/-- A contact diagram without circles is a diagram of the open book. -/
theorem isBookGenerator_of_genus_eq_zero {D : AnalyticDiagram (-o)}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (h : IsContactBook L π H D F) (hg : D.genus = 0)
    {T : Knot.Tube L} {δ c : ℝ} {E : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (hE : IsStripSystem π T δ E)
    (hdisc : Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, arc (E i)) ≃ₜ
      Metric.ball (0 : ℂ) 1)) (hc : |c| < 1 / 4) (x : D.Generator) :
    IsBookGenerator T π δ E H c D x := by
  have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  obtain ⟨p, -, hp⟩ := x.2.1
  have h0 : ∀ A : Fin (D.genus + 1 - 1) → Set M, ⋃ i, A i = ∅ := iUnion_of_empty
  rw [h0] at hdisc
  exact ⟨Equiv.refl _, p, ⟨hE, by rwa [h0], hc, h.lowerBody_eq, h.upperBody_eq, isEmptyElim,
    isEmptyElim, ⟨h.basepoint_mem.1, by rw [h0]; exact id⟩⟩, hp, isEmptyElim⟩

/-- **Strips near the arcs** of a contact diagram, and the classes of their diagrams. -/
theorem exists_isStripBook {w : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v : FloerVertex (reversedBased o w) Flavour.hat s}
    {F : Fin (v.diagram.genus + 1 - 1) → ℝ × ℝ → M} (h : IsContactBook L π H v.diagram F)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (z : ℂ), z ≠ 0 → π (T i (t, z)) = z / (‖z‖ : ℂ)) {x : v.diagram.Generator}
    (hx : SymmetricProductSpace.mk (fun i => stripMap v.diagram.inclusion (F i) (1 / 2)) = x.1)
    {U : Set M} (hU : IsOpen U) (hFU : ∀ i, arc (F i) ⊆ U) :
    ∃ (δ : ℝ) (E : Fin (v.diagram.genus + 1 - 1) → ℝ × ℝ → M), IsStripBook o T π δ E ∧
      (∀ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U \ {w}) ∧
      HasClassesOf T π δ E v x ∧
      (HasNullClass o T π δ E w → ∀ y, IsVertexClassOn v {x} y → y = 0) := by
  have hw := h.basepoint_mem
  rw [v.inclusion_basepoint] at hw
  have hFw : ∀ i, arc (F i) ⊆ U \ {w} := by
    rintro i _ ⟨t, ht, rfl⟩
    exact ⟨hFU i ⟨t, ht, rfl⟩, fun he => hw.2 (mem_iUnion.2 ⟨i, (t, 0), ⟨ht, by norm_num⟩, he⟩)⟩
  rcases Nat.eq_zero_or_pos v.diagram.genus with hg | hg
  · -- without circles the contact diagram is one of the strips
    obtain ⟨δ, E, hE, hEU, hdisc, -⟩ :=
      h.exists_nearStrips hT hπ (hU.sdiff isClosed_singleton) hFw
    refine ⟨δ, E, isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc, hEU,
      ⟨1, one_pos, fun c _ v' H' x' _ hx' => ?_⟩, fun h0 => ?_⟩
    · obtain ⟨e, -⟩ := hx'
      have hg' : v'.diagram.genus = 0 := by
        have := Fintype.card_congr e
        simp only [Fintype.card_fin] at this
        omega
      exact ⟨carriesClasses_of_forall_eq fun y _ => eq_of_genus_eq_zero hg' y x',
        carriesClasses_of_forall_eq fun y _ => eq_of_genus_eq_zero hg y x⟩
    obtain ⟨c, hc, h1⟩ := exists_abs_lt_of_ae h0 (show (0 : ℝ) < 1 / 4 by norm_num)
    exact h1 hc s v H x h.isPageTurn (h.isBookGenerator_of_genus_eq_zero hg hE hdisc hc x)
  · obtain ⟨δ, E, η, Z, Ψ, hE, hEU, hdisc, hη, hΨ, -, hZ, -, -, -, hxZ, hcl⟩ :=
      h.exists_isFramed hg hT hπ hx (hU.sdiff isClosed_singleton) hFw
    have hB := isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc
    have hcl' : HasClassesOf T π δ E v x := ⟨η, hη, fun c hc v' H' x' hH' hx' => by
      refine hxZ.carriesClasses hg ?_ hΨ hZ (hcl c hc H' v'.diagram x' hH' hx')
      obtain ⟨e, p, hD, -⟩ := hx'
      exact hD.lowerBody_eq.trans h.lowerBody_eq.symm⟩
    exact ⟨δ, E, hB, hEU, hcl', hcl'.eq_zero hB ⟨hw.1, fun h1 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact (hEU i hi).2 rfl⟩⟩

end IsContactBook

/-- **The strips of a contact diagram.**  Every contact diagram has an open book and a compact set
`A` of closed arcs in its page such that strips in any neighbourhood of `A` compute its class. -/
theorem exists_isStripBook {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {v : FloerVertex (reversedBased o w) Flavour.hat s}
    {x : v.diagram.Generator} (hx : IsContactDiagram o α v.diagram x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (T : Knot.Tube L) (A : Set M),
      Manifold3.IsSupportingOpenBook o α L π ∧ (∀ q ∈ L.carrier, π q = 0) ∧ IsCompact A ∧
      A ⊆ openPage L π ∪ L.carrier ∧ (A ∩ L.carrier).Finite ∧ IsPreconnected (openPage L π \ A) ∧
      w ∉ A ∧ w ∈ openPage L π ∧
      ∀ U, IsOpen U → A ⊆ U → ∃ (d : ℕ) (δ : ℝ) (E : Fin d → ℝ × ℝ → M), IsStripBook o T π δ E ∧
        (∀ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) ∧ (∀ i, w ∉ E i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
        HasClassesOf T π δ E v x ∧
        (HasNullClass o T π δ E w → ∀ y, IsVertexClassOn v {x} y → y = 0) := by
  obtain ⟨n, L, π, H, F, hB, hL, h, hxF⟩ := exists_isContactBook hx
  obtain ⟨-, -, T, hT, hπ⟩ := hB.2.1
  have hw := h.basepoint_mem
  rw [v.inclusion_basepoint] at hw
  refine ⟨n, L, π, T, ⋃ i, arc (F i), hB, hL, isCompact_iUnion fun i => ?_,
    iUnion_subset fun i => ?_, ?_, h.isPreconnected_sdiff_graph (g := fun _ => 0)
      (fun _ _ => by norm_num) fun _ _ => by norm_num, fun hwA => ?_, hw.1, fun U hU hAU => ?_⟩
  · exact isCompact_Icc.image_of_continuousOn ((h.isArcBasis.1 i).1.comp (by fun_prop)
      fun t ht => ⟨ht, by norm_num⟩)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hq : F i (t, 0) ∈ L.carrier
    · exact Or.inr hq
    · exact Or.inl ⟨(strip_mem h.isArcBasis i (w := ⟨t, 0⟩) ⟨ht, by norm_num⟩).resolve_right hq, hq⟩
  · refine ((finite_range fun i => F i (0, 0)).union (finite_range fun i => F i (1, 0))).subset ?_
    rintro _ ⟨hq, hqL⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨i, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr ⟨i, rfl⟩
    exact absurd hqL ((h.isArcBasis.1 i).2.2.1 (mem_image_of_mem (F i)
      (show (t, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨h0, h1⟩, by norm_num⟩))).2
  · obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hwA
    exact hw.2 (mem_iUnion.2 ⟨i, (t, 0), ⟨ht, by norm_num⟩, he⟩)
  · obtain ⟨δ, E, hE, hEU, hcl, h0⟩ :=
      h.exists_isStripBook hT hπ hxF hU fun i => (subset_iUnion _ i).trans hAU
    exact ⟨_, δ, E, hE, fun i => (hEU i).trans sdiff_subset, fun i hi => (hEU i hi).2 rfl, hcl, h0⟩

end FurtherProofs.ContactClass
