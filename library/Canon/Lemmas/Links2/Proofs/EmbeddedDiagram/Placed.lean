/-
Placed diagrams of the proofs are the embedded diagrams of a three-manifold or of a knot in it.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStraight
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Bends
import Canon.Lemmas.Links2.Proofs.ArcPlaced.HeegaardDiagram
import Canon.Lemmas.Links2.Proofs.AttachingCircles.Joined
import Canon.Lemmas.Links2.Proofs.EmbeddedDiagram.NullDiscs
import Canon.Lemmas.Links3.Heegaard.ReversedLink
import Canon.Published2.EmbeddedDiagram
import Canon.Published2.HeegaardDiagram.Embedded

/-!
# Placed diagrams are the embedded diagrams of a three-manifold

The proof that moves connect pointed diagrams works with diagrams placed at a side of a closed
oriented three-manifold, `FloerAnalysis.MOV.IsPlaced`: the surface is the frontier of an open set
and the circles bound maps of discs in the two closed sides. They are the official diagrams
`Published2.HeegaardDiagram.EmbeddedDiagram` of the manifold, and their circles bound disjoint
embedded discs.

For a knot the official notion `Published2.EmbeddedDiagram.IsEmbeddedDiagram` also asks that the two
arcs of the knot are unknotted, which `FloerAnalysis.MOV.IsKnotPlaced` leaves out; with this
condition added, and for the reversed knot, the notions agree.

## Main results

* `Published2.Links.EmbeddedDiagram.isPlaced_iff`
* `Published2.Links.EmbeddedDiagram.exists_embeddedDiagram_iff`
* `Published2.Links.EmbeddedDiagram.isEmbeddedDiagram_iff`
-/

open Canon FloerAnalysis FloerAnalysis.MOV Function Metric Module Set Topology
open Published2.EmbeddedDiagram Published2.Links.AttachingCircles
open scoped ContDiff Manifold Real

namespace Published2.Links.EmbeddedDiagram

variable {M : Canon.ClosedOrientedManifold 3} {D : PointedDiagram} {K U H₁ H₂ : Set M.carrier}
  {ι : D.Surface → M.carrier}

/-- Circles on the surface of a diagram that bound maps of discs on one side of it off a closed set
bound disjoint embedded discs there. -/
theorem boundDisjointDiscsIn_range {F : Canon.ClosedOrientedManifold 2}
    {C : F.carrier × ℝ → M.carrier} (hC : IsSideCollar C U)
    (d : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F.carrier) (hd : ∀ x, C (d x, 0) = ι x) (hK : IsClosed K)
    {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hnull : ∀ i, ∃ f : C(closedBall (0 : ℂ) 1, M.carrier), range f ⊆ closure U \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → f ζ = ι (c i u)) :
    BoundingDiscs.BoundDisjointDiscsIn (U \ K) fun i => range (ι ∘ c i) := by
  classical
  let γ : Fin n → SimpleClosedCurve (𝓡 2) F.carrier := fun i =>
    .ofCircle (d ∘ c i) (Surgery.isSmoothEmbedding_symm_comp d (hc i))
  have hγ : ∀ i, (γ i).range = d '' range (c i) := fun i =>
    (SimpleClosedCurve.range_ofCircle _).trans (range_comp _ _)
  have hr : (fun i => range (ι ∘ c i)) = fun i => (fun p => C (p, 0)) '' (γ i).range := by
    funext i
    rw [hγ, image_image, range_comp]
    simp only [hd]
  rw [hr]
  refine boundDisjointDiscsIn_of_null hC F.orientation (fun i j hij => ?_) hK fun i => ?_
  · change Disjoint (γ i).range (γ j).range
    rw [hγ, hγ]
    exact disjoint_image_of_injective d.injective (hcd hij)
  · obtain ⟨f, hf, hfc⟩ := hnull i
    obtain ⟨g, hg⟩ : ∃ g : ℂ → M.carrier, ∀ ζ : closedBall (0 : ℂ) 1, g ζ = f ζ :=
      ⟨extend Subtype.val f fun _ => f ⟨0, by simp⟩, Subtype.val_injective.extend_apply _ _⟩
    refine ⟨g, continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun ζ => (hg ζ).symm),
      fun z hz => hg ⟨z, hz⟩ ▸ hf (mem_range_self _), fun t => ?_⟩
    have h1 : Complex.exp (2 * π * Complex.I * t) = Circle.exp (2 * π * t) := by
      rw [Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [h1]
    exact (hg (Circle.toClosedBall (Circle.exp (2 * π * t)))).trans
      ((hfc _ _ rfl).trans (hd _).symm)

/-- **The circles of placed diagrams bound disjoint discs.** A pointed diagram is placed at a side
of a closed oriented three-manifold off a closed set exactly when it lies on the Heegaard surface of
the splitting into the two closed sides, off the closed set, and its circles bound disjoint embedded
discs there: circles that bound maps of discs also bound disjoint embedded discs. -/
theorem isPlaced_iff (hU : IsSide U) (hK : IsClosed K) : IsPlaced D K U ι ↔
    HeegaardFloer.IsSurfaceComplexStructure (Manifold.Orientation.ofOther M.orientation) D.genus
      (closure U) Uᶜ ι ∧
    BoundingDiscs.BoundDisjointDiscsIn (closure U \ (Uᶜ ∪ K)) (fun i => range (ι ∘ D.lower i)) ∧
    BoundingDiscs.BoundDisjointDiscsIn (Uᶜ \ (closure U ∪ K)) (fun i => range (ι ∘ D.upper i)) ∧
    ∀ x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i), ι x ∉ K := by
  obtain ⟨N, hN⟩ := hU
  have hUo : IsOpen U := BP.isOpen_of_isSide ⟨N, hN⟩
  have h₁ : closure U \ (Uᶜ ∪ K) = U \ K := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
    exact ⟨fun h => h.2, fun h => ⟨subset_closure h.1, h⟩⟩
  have h₂ : Uᶜ \ (closure U ∪ K) = (closure U)ᶜ \ K := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl_iff, not_or]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => h.1 (subset_closure h'), h⟩⟩
  have hcl : closure (closure U)ᶜ = Uᶜ := by
    obtain ⟨N', rfl⟩ := BP.exists_node_lowSide_eq ⟨N, hN⟩
    exact MOV.closure_compl_closure_lowSide N'
  constructor
  · intro h
    obtain ⟨d, C, hC, hinj, hlow, -, hlev⟩ := h.exists_sideCollar hN
    have hS : IsSideCollar C U := ⟨hC, hinj, hlow, hUo, by
      rw [← h.range_eq]
      ext y
      simp only [mem_range, mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.exists]
      refine ⟨fun ⟨x, hx⟩ => ⟨d x, 0, rfl, (hlev x).trans hx⟩, ?_⟩
      rintro ⟨p, _, rfl, hp⟩
      exact ⟨d.symm p, by rw [← hlev, d.apply_symm_apply, hp]⟩⟩
    refine ⟨(ArcPlaced.isComplexHeegaardDiagram_of_isPlaced h ⟨N, hN⟩ D.genus_add_k_sub_one
      D.w_injective D.w_notMem D.lower_component D.upper_component).complexStructure, ?_, ?_, ?_⟩
    · rw [h₁]
      exact boundDisjointDiscsIn_range hS d hlev hK D.lower_isSmoothEmbedding D.lower_disjoint
        h.lower_null
    · rw [h₂]
      refine boundDisjointDiscsIn_range hS.turn d (fun x => by simpa using hlev x) hK
        D.upper_isSmoothEmbedding D.upper_disjoint ?_
      rw [hcl]
      exact h.upper_null
    · have key {c : Circle → D.Surface} {A : Set M.carrier} (hc : ∃ f : C(closedBall (0 : ℂ) 1,
          M.carrier), range f ⊆ A \ K ∧
          ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → f ζ = ι (c u)) (u : Circle) :
          ι (c u) ∉ K := by
        obtain ⟨f, hf, hfc⟩ := hc
        rw [← hfc (Circle.toClosedBall u) u rfl]
        exact (hf (mem_range_self _)).2
      rintro x (hx | hx) <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
      exacts [key (h.lower_null i) u, key (h.upper_null i) u]
  · rintro ⟨hs, hlow, hupp, hoff⟩
    have hint : interior (closure U) = U := by
      rw [MOV.interior_fst_eq hs.isHeegaardSplitting, compl_compl]
    have hr : range ι = frontier U := by
      rw [hs.range_eq, hUo.frontier_eq, Set.sdiff_eq]
    have hmem {c : Circle → D.Surface} (hc : ∀ u, ι (c u) ∉ K) {A : Set M.carrier}
        (hA : frontier U ⊆ A) : range (ι ∘ c) ⊆ A \ K := by
      rintro _ ⟨u, rfl⟩
      exact ⟨hA (hr ▸ mem_range_self _), hc u⟩
    refine ⟨hs.isEmbedding, hs.contMDiff, hs.injective_mfderiv, hr, fun x v hv =>
      MOV.isPositiveFrame_of_isSurfaceComplexStructure hs x v (by rwa [hint]), fun i => ?_,
      fun i => ?_⟩
    · obtain ⟨Δ, hΔ, -⟩ := hlow
      rw [h₁] at hΔ
      exact exists_disc_iff.2 (exists_nullhomotopic_of_boundsDiscIn
        (sdiff_subset_sdiff_left subset_closure)
        (hs.isEmbedding.continuous.comp (D.lower_isSmoothEmbedding i).isEmbedding.continuous)
        (hmem (fun u => hoff _ (.inl (mem_iUnion.2 ⟨i, mem_range_self u⟩)))
          frontier_subset_closure) ⟨Δ i, hΔ i⟩)
    · obtain ⟨Δ, hΔ, -⟩ := hupp
      rw [h₂] at hΔ
      exact exists_disc_iff.2 (exists_nullhomotopic_of_boundsDiscIn
        (sdiff_subset_sdiff_left (compl_subset_compl.2 subset_closure))
        (hs.isEmbedding.continuous.comp (D.upper_isSmoothEmbedding i).isEmbedding.continuous)
        (hmem (fun u => hoff _ (.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩)))
          (hUo.frontier_eq ▸ fun _ h => h.2)) ⟨Δ i, hΔ i⟩)

/-- The splitting of an embedded diagram consists of the two closed sides of a side. -/
theorem isSide_interior (h : HeegaardFloer.IsSurfaceComplexStructure
    (Manifold.Orientation.ofOther M.orientation) D.genus H₁ H₂ ι) :
    IsSide (interior H₁) ∧ closure (interior H₁) = H₁ ∧ (interior H₁)ᶜ = H₂ := by
  have hH := h.isHeegaardSplitting
  have : ConnectedSpace M.carrier := hH.connectedSpace
  obtain ⟨N, -, hN⟩ := HandleCalculus.PieceSplitting.exists_node_lowSide_eq_interior
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hH h.contMDiff h.isEmbedding h.injective_mfderiv
      h.range_eq)
  exact ⟨hN ▸ isSide_lowSide N, (MOV.closure_interior_fst hH).1, by
    rw [MOV.interior_fst_eq hH, compl_compl]⟩

/-- **Embedded diagrams are placed diagrams.** The Heegaard diagrams embedded in a closed oriented
three-manifold are the diagrams of the proofs that are placed at a side, whose two closed sides are
the handlebodies. -/
theorem exists_embeddedDiagram_iff :
    (∃ E : HeegaardDiagram.EmbeddedDiagram (Manifold.Orientation.ofOther M.orientation),
      E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
      (⟨E.toPointedDiagram, E.inclusion⟩ : Σ D : PointedDiagram, D.Surface → M.carrier) = ⟨D, ι⟩) ↔
      ∃ U, IsSide U ∧ closure U = H₁ ∧ Uᶜ = H₂ ∧ IsPlaced D ∅ U ι := by
  constructor
  · rintro ⟨⟨E, H₁, H₂, e, h⟩, rfl, rfl, hE⟩
    cases hE
    have hs := h.complexStructure
    obtain ⟨hU, h₁, h₂⟩ := isSide_interior hs
    refine ⟨interior H₁, hU, h₁, h₂, hs.isEmbedding, hs.contMDiff, hs.injective_mfderiv, ?_,
      fun x v hv => MOV.isPositiveFrame_of_isSurfaceComplexStructure hs x v hv, fun i => ?_,
      fun i => ?_⟩
    · rw [hs.range_eq, isOpen_interior.frontier_eq, h₁, Set.sdiff_eq, h₂]
    · obtain ⟨F, hF, hF', -, hc⟩ := h.isPointed.lower_bounds (Fin.cast E.genus_add_k_sub_one.symm i)
      exact ⟨⟨F, hF.continuous⟩, by simpa [h₁] using hF', hc⟩
    · obtain ⟨F, hF, hF', -, hc⟩ := h.isPointed.upper_bounds (Fin.cast E.genus_add_k_sub_one.symm i)
      exact ⟨⟨F, hF.continuous⟩, by simpa [h₂] using hF', hc⟩
  · rintro ⟨U, hU, rfl, rfl, h⟩
    exact ⟨⟨D, closure U, Uᶜ, ι, ArcPlaced.isComplexHeegaardDiagram_of_isPlaced h hU
      D.genus_add_k_sub_one D.w_injective D.w_notMem D.lower_component D.upper_component⟩, rfl, rfl,
      rfl⟩

variable {z : Fin D.k → D.Surface} {L : Knot.Link (𝓡 3) M.carrier 1}

/-- A family of one half disc is a half disc. -/
private theorem exists_halfDisc_iff {κ X : Type*} [Unique κ] [TopologicalSpace X]
    {A B C R : Set X} :
    (∃ Δ : κ → closedBall (0 : ℂ) 1 → X, (∀ i, IsEmbedding (Δ i) ∧ range (Δ i) ⊆ A \ C) ∧
      (Pairwise fun i j => Disjoint (range (Δ i)) (range (Δ j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), Δ i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), Δ i x ∈ R ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      R ∩ A ⊆ ⋃ i, range (Δ i)) ↔
    ∃ f : closedBall (0 : ℂ) 1 → X, (IsEmbedding f ∧ range f ⊆ A \ C) ∧
      (∀ x : closedBall (0 : ℂ) 1, f x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x : closedBall (0 : ℂ) 1, f x ∈ R ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      R ∩ A ⊆ range f := by
  rw [(Equiv.funUnique κ (closedBall (0 : ℂ) 1 → X)).exists_congr_left]
  simp only [Unique.forall_iff, ← iSup_eq_iUnion, iSup_unique, Subsingleton.pairwise, true_and]
  rfl

/-- A point off a family of circles whose complement is in one piece lies in each piece. -/
private theorem existsUnique_mem_component {κ S : Type*} [Unique κ] [TopologicalSpace S] {A : Set S}
    {w z : κ → S} (hz : ∀ i, z i ∉ A) (h : ∀ p ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ p) (p : S)
    (hp : p ∉ A) : ∃! m, z m ∈ connectedComponentIn Aᶜ p := by
  obtain ⟨m, hm, -⟩ := h p hp
  obtain ⟨n, hn, -⟩ := h _ (hz default)
  refine ⟨default, ?_, fun _ _ => Subsingleton.elim _ _⟩
  dsimp only at hm hn ⊢
  rw [connectedComponentIn_eq hm, Subsingleton.elim m n, ← connectedComponentIn_eq hn]
  exact mem_connectedComponentIn (hz default)

/-- **Diagrams of knots.** Let `D` be a pointed diagram with one basepoint and `z` a further point.
They are an embedded diagram of the reversed knot `L` on the splitting into the two closed sides of
a side `U` exactly when `D` is placed there for the knot `L`, which leaves `U` at the basepoint and
comes back at `z`, and the two arcs of the knot are unknotted off the circles: each lies on an
embedded disc in its closed side off the circles of that side, which has the arc as one half of its
rim and meets the surface in the other half. The diagrams of the proofs do without the last
condition, and their knots run the other way. -/
theorem isEmbeddedDiagram_iff (hk : D.k = 1) (hU : IsSide U) :
    IsEmbeddedDiagram (Manifold.Orientation.ofOther M.orientation) D z (closure U) Uᶜ L.reverse ι ↔
      IsKnotPlaced D (range z) (L.toCircle 0) U ι ∧
      (∃ f : closedBall (0 : ℂ) 1 → M.carrier, (IsEmbedding f ∧
        range f ⊆ closure U \ ⋃ i, range (ι ∘ D.lower i)) ∧
        (∀ x : closedBall (0 : ℂ) 1, f x ∈ Uᶜ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ x : closedBall (0 : ℂ) 1, f x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L.carrier ∩ closure U ⊆ range f) ∧
      ∃ f : closedBall (0 : ℂ) 1 → M.carrier, (IsEmbedding f ∧
        range f ⊆ Uᶜ \ ⋃ i, range (ι ∘ D.upper i)) ∧
        (∀ x : closedBall (0 : ℂ) 1, f x ∈ closure U ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ x : closedBall (0 : ℂ) 1, f x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L.carrier ∩ Uᶜ ⊆ range f := by
  have hcar : L.carrier = range (L.toCircle 0) := by
    rw [L.range_toCircle]
    exact iSup_unique (f := fun i : Fin 1 => range (L i))
  have hUo : IsOpen U := BP.isOpen_of_isSide hU
  have hfr : closure U ∩ Uᶜ = frontier U := by rw [hUo.frontier_eq, Set.sdiff_eq]
  have hset (c : Fin D.d → Circle → D.Surface) :
      Manifold3.circleSet (fun i : Fin (D.genus + D.k - 1) =>
        ι ∘ c (Fin.cast D.genus_add_k_sub_one i)) = ⋃ i, range (ι ∘ c i) :=
    (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (ι ∘ c i)
  have : Unique (Fin D.k) := (finCongr hk).unique
  constructor
  · rintro ⟨hs, hL, hl, hu⟩
    rw [Manifold3.isLinkDiagram_reverse_iff] at hL
    rw [L.carrier_reverse] at hl hu
    have hoff : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i), ι x ∉ L.carrier := by
      intro x hx h
      have hx' : ι x ∈ ι '' ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :=
        mem_image_of_mem ι hx
      rw [image_union, image_iUnion, image_iUnion] at hx'
      simp only [← range_comp, ← hset] at hx'
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ :=
        hL.carrier_inter.subset ⟨h, hs.range_eq.subset (mem_range_self x)⟩
      exacts [(hL.isPointed.1.basepoint_mem i).2 (hi ▸ hx'),
        (hL.isPointed.2.basepoint_mem i).2 (hi ▸ hx')]
    refine ⟨⟨(isPlaced_iff hU (hcar ▸ L.isClosed_carrier)).2 (hcar ▸ ⟨hs, hl, hu, hoff⟩), hk,
      subsingleton_range z, fun i => ?_, ?_, ?_⟩,
      exists_halfDisc_iff.1 (hset D.lower ▸ hL.lower_arcs),
      exists_halfDisc_iff.1 (hset D.upper ▸ hL.upper_arcs)⟩
    · obtain ⟨c, d, s, t, ε, hε, hs, -, hu⟩ := hL.crosses i
      rw [Subsingleton.elim c 0] at hs hu
      refine ⟨s, (L.toCircle_exp 0 s).trans hs, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
      rw [L.toCircle_exp, L.toCircle_exp]
      exact ⟨(hu u hu').2.1, not_not.1 (hu u hu').1⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨c, d, s, t, ε, hε, -, ht, hu⟩ := hL.crosses i
      rw [Subsingleton.elim d 0] at ht hu
      refine ⟨t, (L.toCircle_exp 0 t).trans ht, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
      rw [L.toCircle_exp, L.toCircle_exp]
      exact ⟨not_not.1 (hu u hu').2.2.2, (hu u hu').2.2.1⟩
    · rw [← hfr, image_union, ← range_comp, ← range_comp, ← hcar]
      exact hL.carrier_inter
  · rintro ⟨h, hl, hu⟩
    have hzl : ∀ i, z i ∉ ⋃ j, range (D.lower j) := fun i hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hi
      exact disjoint_left.1 (h.disjoint j).1 hj (mem_range_self i)
    have hzu : ∀ i, z i ∉ ⋃ j, range (D.upper j) := fun i hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hi
      exact disjoint_left.1 (h.disjoint j).2 hj (mem_range_self i)
    obtain ⟨hs, hlow, hupp, -⟩ := (isPlaced_iff hU (hcar ▸ L.isClosed_carrier)).1 h.toIsPlaced
    rw [← hcar, ← L.carrier_reverse] at hlow hupp
    refine ⟨hs, Manifold3.isLinkDiagram_reverse_iff.2 ⟨⟨?_, ?_⟩, fun i => ?_, ?_, ?_,
      hset D.lower ▸ exists_halfDisc_iff.2 hl, hset D.upper ▸ exists_halfDisc_iff.2 hu⟩, hlow, hupp⟩
    · exact (ArcPlaced.isComplexHeegaardDiagram_of_isPlaced h.toIsPlaced hU D.genus_add_k_sub_one
        D.w_injective D.w_notMem D.lower_component D.upper_component).isPointed
    · exact (ArcPlaced.isComplexHeegaardDiagram_of_isPlaced h.toIsPlaced hU D.genus_add_k_sub_one
        (injective_of_subsingleton z) (fun i hi => hi.elim (hzl i) (hzu i))
        (existsUnique_mem_component hzl D.lower_component)
        (existsUnique_mem_component hzu D.upper_component)).isPointed
    · obtain ⟨s, hs, hs'⟩ := h.crossesOut i
      obtain ⟨t, ht, ht'⟩ := h.crossesIn _ (mem_range_self i)
      obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs'.and ht')
      refine ⟨0, 0, s, t, ε, hε, (L.toCircle_exp 0 s).symm.trans hs,
        (L.toCircle_exp 0 t).symm.trans ht, fun u hu => ?_⟩
      have := hsub hu
      simp only [Knot.Link.toCircle_exp, mem_ofPred_eq] at this
      exact ⟨fun h' => h' this.1.2, this.1.1, this.2.2, fun h' => h' this.2.1⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj : ι (z j) = ι (D.w i)⟩
      exact (h.crossesOut i).not_crossesIn (L.injective_toCircle 0)
        (hj ▸ h.crossesIn _ (mem_range_self j))
    · rw [hfr, hcar, h.inter_eq, image_union, ← range_comp, ← range_comp]

end Published2.Links.EmbeddedDiagram
