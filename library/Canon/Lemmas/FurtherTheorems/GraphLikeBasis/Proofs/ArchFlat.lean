/-
Flat vectors round a new hole from lollipops at a coloured point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchClasses
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchHandlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarClasses
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RawMoved
import Canon.Lemmas.Skein.StripGraph.Inadmissible

/-!
# Flat vectors round a new hole

A planar handlebody with one coloured point is continued round a new hole beyond this point.  There
a lollipop closes the strands at the point: it consists of curves round the hole and of rings round
the hole, all at level zero.  The linear map of the lollipop carries a flat tangle to a flat vector
of the graph with a loop round the hole, the rings being circles of this loop.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatTangle.exists_isCollaredState`: every flat tangle has the class
  of one whose bands run along the collar.
* `FurtherTheorems.GraphLikeBasis.isFlatVector_holeGraph`: flat bands over curves with the classes of a
  state.
* `FurtherTheorems.GraphLikeBasis.isFlatVector_throughMap`: the linear map of a lollipop.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Set Function Skein TemperleyLiebB TopologicalSpace
  FurtherNotions.PointAction

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section

variable {g : ℕ} {n : Fin (g + 1) → ℕ}

/-- The circles of the old loops and those of the new one. -/
def addCircles {α : Type*} (Z : (Σ i : Fin g, Fin (n i.castSucc)) → α)
    (N : Fin (n (Fin.last g)) → α) (q : Σ i, Fin (n i)) : α :=
  Fin.lastCases (motive := fun i => Fin (n i) → α) N (fun i k => Z ⟨i, k⟩) q.1 q.2

@[simp]
theorem addCircles_last {α : Type*} (Z : (Σ i : Fin g, Fin (n i.castSucc)) → α)
    (N : Fin (n (Fin.last g)) → α) (k : Fin (n (Fin.last g))) :
    addCircles Z N ⟨Fin.last g, k⟩ = N k := by
  simp [addCircles]

@[simp]
theorem addCircles_castSucc {α : Type*} (Z : (Σ i : Fin g, Fin (n i.castSucc)) → α)
    (N : Fin (n (Fin.last g)) → α) (i : Fin g) (k : Fin (n i.castSucc)) :
    addCircles Z N ⟨i.castSucc, k⟩ = Z ⟨i, k⟩ := by
  simp [addCircles]

/-- A union over the old circles and the new ones. -/
theorem iUnion_sigma_snoc {α : Type*} (s : Finset (Σ i, Fin (n i))) (f : (Σ i, Fin (n i)) → Set α) :
    ⋃ q ∈ s, f q = (⋃ q ∈ ({q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} :
      Finset (Σ i : Fin g, Fin (n i.castSucc))), f ⟨q.1.castSucc, q.2⟩) ∪
        ⋃ k ∈ ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset (Fin (n (Fin.last g)))),
          f ⟨Fin.last g, k⟩ := by
  ext x
  simp only [mem_iUnion, mem_union, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨⟨i, k⟩, hq, hx⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨k, hq, hx⟩
    | cast i => exact Or.inl ⟨⟨i, k⟩, hq, hx⟩
  · rintro (⟨q, hq, hx⟩ | ⟨k, hq, hx⟩)
    exacts [⟨_, hq, hx⟩, ⟨_, hq, hx⟩]

end

/-- On at most one strand there is one diagram. -/
theorem diagram_eq_of_le_one {m : ℕ} (hm : m ≤ 1) (D D' : Diagram m m) : D = D' := by
  interval_cases m
  · exact Subtype.ext (funext fun a => (isEmptyElim a : _))
  · revert D D'
    decide

/-- The new loops are loops. -/
theorem IsLoopAdded.ends_addLoop {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    {nV nE g : ℕ} {G : StripGraph F nV nE} {G' : StripGraph F' nV (nE + 1)} {h : Fin nE × Bool}
    {loop : Fin g → Fin nE} (hl : IsLoopAdded G h G')
    (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (i : Fin (g + 1)) :
    G'.ends (addLoop loop i) false = G'.ends (addLoop loop i) true := by
  induction i using Fin.lastCases with
  | last => rw [addLoop_last, hl.ends_last, hl.ends_last]
  | cast i => rw [addLoop_castSucc, hl.ends_castSucc, hl.ends_castSucc, he]

/-- A picture of curves round a hole is compact. -/
theorem IsArchPicture.isCompact {n c : ℕ} {δ₀ : Fin n ⊕ Bool × Fin c → Fin n ⊕ Bool × Fin c}
    {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {M : Set (ℝ × ℝ)}
    (hM : IsArchPicture δ₀ δ₁ r M) : IsCompact M := by
  refine (isCompact_Icc (a := ((3 / 2, -2) : ℝ × ℝ)) (b := (9 / 2, 4))).of_isClosed_subset
    hM.isClosed fun p hp => ?_
  have h0 := archStep_mem p.1
  rcases hM.subset hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> have h4 := abs_le.1 h1 <;>
    exact ⟨⟨by linarith [h4.1], by linarith [h0.1]⟩, ⟨by linarith [h4.2], by linarith [h0.2]⟩⟩

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F} {o : Manifold.Orientation (𝓡 2) F}
  {S T E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

section

variable {p : ℕ} {A : ℂˣ} {point : Fin nV → ℕ} {colour : Fin nE → ℕ}
  {Δ : ∀ e, Diagram (colour e) (colour e)} {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))}

/-- **A flat tangle along the collar.**  Every flat tangle over a state has the class of one whose
bands run along the collar. -/
theorem IsFlatTangle.exists_isCollaredState (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hG : IsGraphLikeTree G loop) (hκ : IsFlatPresentation G o point P H κ)
    (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2)) {C : Set F}
    (hC : G.IsTangleState colour Δ C) {K : Set H.toBordismB.carrier}
    (hK : P.IsTangle H.toBordismB.outCollar K)
    (hKC : IsFlatTangle G P H κ (fun q : Σ i, Fin (n i) => loop q.1) s C K) :
    ∃ (L : Set H.toBordismB.carrier) (hL : P.IsTangle H.toBordismB.outCollar L),
      IsCollaredState G P H κ (fun q : Σ i, Fin (n i) => loop q.1) s colour Δ L ∧
      rawMk p A (P := P) ⟨⟨E, inferInstance⟩, H, K, hK⟩ =
        rawMk p A ⟨⟨E, inferInstance⟩, H, L, hL⟩ := by
  have hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true := fun i =>
    (hG.loops.2 i true).symm
  obtain ⟨C₁, Z, l, L, Q, hLQ, hC₁, hZ, hl, hQ, hL⟩ := hκ.exists_collaredTangle hloop hpoint
    (fun v hv => by
      obtain ⟨f, hff, hf⟩ := StripGraph.exists_pairing_of_isTangleState hC hv
      exact StripGraph.even_sum_of_pairing hff hf)
    (fun v hv h hh => by
      obtain ⟨f, hff, hf⟩ := StripGraph.exists_pairing_of_isTangleState hC hv
      exact StripGraph.two_mul_le_sum_of_pairing hff hf hh) Δ s
  have hLt := hLQ.isTangle
  have hfl : IsFlatTangle G P H κ (fun q : Σ i, Fin (n i) => loop q.1) s C₁ L :=
    ⟨Z, l, Q, hZ, hl, hLQ.isRelFramingOf, hQ, hL⟩
  obtain ⟨e⟩ : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) := by
    rcases hG with h | ⟨rfl, h, -⟩
    exacts [h.1, h]
  exact ⟨L, hLt, ⟨C₁, Z, l, Q, hC₁, hZ, hl, hLQ, hQ, hL⟩, rawMk_eq_of_isMoved hp hA hK hLt
    (hκ.isMoved_of_isPaired e hpoint (fun q _ => hloop q.1) hK hLt hC.1 hC₁.1
      (FurtherTheory.ColouredRelUnique.isPaired_of_isTangleState hC hC₁
        (hKC.isCompact hκ.contMDiff.continuous) (hfl.isCompact hκ.contMDiff.continuous)) hKC hfl)⟩

end

section

variable {Y : ExtendedBordismB E T} (hs : IsArchSite G h ρ X)
  {o' : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))} {point' : Fin nV → ℕ}
  {κ' : Y.toBordismB.carrier → punctured (X (3, 0)) × ℝ} {σ : Fin (nE + 1) → ℕ}
  {n : Fin (g + 1) → ℕ} {s : Finset (Σ i, Fin (n i))}

/-- Flat vectors of the graph with the new loop exist if the old graph has states. -/
theorem exists_isFlatVector_holeGraph (hG : IsGraphLikeTree G loop)
    (hσ : σ h.1.castSucc = σ (Fin.last nE) + σ (Fin.last nE))
    (hκ' : IsFlatPresentation (holeGraph hs) o' point' (BandedPoints.empty T) Y κ') {C : Set F}
    {Δ₀ : ∀ e : Fin nE, Diagram (σ e.castSucc) (σ e.castSucc)}
    (hC : G.IsTangleState (fun e => σ e.castSucc) Δ₀ C) (Δ : ∀ e, Diagram (σ e) (σ e)) (p : ℕ)
    (A : ℂˣ) : ∃ w : PointStateSpace p A (BandedPoints.empty T),
      IsFlatVector (holeGraph hs) (addLoop loop) Y κ' σ Δ s w := by
  have hl := isLoopAdded_holeGraph hs
  have hu : ∀ x ∈ (holeGraph hs).halfEdges (G.ends h.1 h.2),
      σ x.1 = σ (oldHalfEdge h).1 ∨ σ x.1 = σ (Fin.last nE) := fun x hx => by
    rw [hl.halfEdges_self] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl]
  have hsum : ∑ x ∈ (holeGraph hs).halfEdges (G.ends h.1 h.2), σ x.1 =
      4 * σ (Fin.last nE) := by
    have h1 : ∀ b, oldHalfEdge h ≠ (Fin.last nE, b) := fun b h' =>
      Fin.castSucc_ne_last h.1 (congrArg Prod.fst h')
    rw [hl.halfEdges_self, Finset.sum_insert (by simp [h1]), Finset.sum_pair (by simp)]
    change σ h.1.castSucc + (σ (Fin.last nE) + σ (Fin.last nE)) = _
    omega
  have hold : ∀ v, v ≠ G.ends h.1 h.2 → (G.halfEdges v).card ≠ 1 := fun v hv h1 =>
    hv ((hs.card_eq_one_iff v).1 h1)
  refine exists_isFlatVector hκ' (hl.ends_addLoop fun i => (hG.loops.2 i true).symm)
    (fun x hx => ?_) (fun v _ => ?_) (fun v _ x hx => ?_) Δ s p A
  · simp [hl.pointEnds_eq_empty] at hx
  · by_cases hv : v = G.ends h.1 h.2
    · rw [hv, hsum]
      exact ⟨2 * σ (Fin.last nE), by ring⟩
    · obtain ⟨f, hff, hf⟩ := StripGraph.exists_pairing_of_isTangleState hC (hold v hv)
      rw [hl.halfEdges_of_ne hv, Finset.sum_map]
      exact StripGraph.even_sum_of_pairing (colour := fun e => σ e.castSucc) hff hf
  · by_cases hv : v = G.ends h.1 h.2
    · subst hv
      rw [hsum]
      rcases hu x hx with h1 | h1
      · rw [h1]
        change 2 * σ h.1.castSucc ≤ _
        omega
      · omega
    · rw [hl.halfEdges_of_ne hv, Finset.mem_map] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨f, hff, hf⟩ := StripGraph.exists_pairing_of_isTangleState hC (hold v hv)
      rw [hl.halfEdges_of_ne hv, Finset.sum_map]
      exact StripGraph.two_mul_le_sum_of_pairing (colour := fun e => σ e.castSucc) hff hf hx

/-- The circles of the old loops have the classes of those of the new graph. -/
theorem mk_eq_of_isTangleState_single (hl : IsLoopAdded G h (holeGraph hs)) {e : Fin nE}
    (he : e ≠ h.1) {D : ∀ e', Diagram ((Pi.single e 1 : Fin nE → ℕ) e') _} {Z : Set F}
    (hZ : G.IsTangleState (Pi.single e 1) D Z) {D' : ∀ e',
      Diagram ((Pi.single e.castSucc 1 : Fin (nE + 1) → ℕ) e') _} {Z₀ : Set (punctured (X (3, 0)))}
    (hZ₀ : (holeGraph hs).IsTangleState (Pi.single e.castSucc 1) D' Z₀) (A : ℂˣ)
    {V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ)}
    (hV₀ : (V₀ : Set (punctured (X (3, 0)) × ℝ)) = Z₀ ×ˢ Icc (-1) 1)
    (hV : (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' Z) ×ˢ Icc (-1) 1) :
    SkeinModule.mk (thickenedOrientation o') ℂ A V₀ =
      SkeinModule.mk (thickenedOrientation o') ℂ A V := by
  have hv : ∀ v, ((holeGraph hs).halfEdges v).card ≠ 1 := fun v hv => by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hv ▸ one_pos)
    obtain rfl : (holeGraph hs).ends x.1 x.2 = v := (Finset.mem_filter.1 hx).2
    have h1 : x ∈ (holeGraph hs).pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    simp [hl.pointEnds_eq_empty] at h1
  obtain ⟨D'', hZ'⟩ := hs.comp_archRaise.exists_isTangleState_single he hZ
  obtain rfl : D'' = D' := funext fun e' => diagram_eq_of_le_one (by
    rcases eq_or_ne e' e.castSucc with rfl | h1
    · simp
    · simp [h1]) _ _
  have h1 : (holeGraph hs).IsTangleState (Pi.single e.castSucc 1) D'' (Subtype.val ⁻¹' Z) := by
    rw [holeGraph, StripGraph.isTangleState_restrictOpens_iff, image_preimage_eq_of_subset]
    · exact hZ'
    · rw [Subtype.range_coe]
      refine fun x hx => support_raised_subset hs ((hZ'.1 hx).imp (fun h => ?_) id)
      obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨v, hv⟩
  exact StripGraph.mk_eq_of_isState o' ℂ A
    ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).1 hZ₀)
    ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).1 h1) hV₀ hV

/-- **Flat bands over curves with the classes of a state.**  The bands lie at level zero over curves
which have the class of a state of the graph with the new loop, and over rings round the hole; above
them are circles round the old holes.  They have a flat vector, in which the rings count as circles
of the new loop. -/
theorem isFlatVector_holeGraph {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (hG : IsGraphLikeTree G loop) (hσ : σ h.1.castSucc = σ (Fin.last nE) + σ (Fin.last nE))
    (hκ' : IsFlatPresentation (holeGraph hs) o' point' (BandedPoints.empty T) Y κ') {g' : ℕ}
    (hY : Nonempty (Y.toBordismB.carrier ≃ₜ Manifold3.handlebody g')) {M : Set (ℝ × ℝ)}
    (hM : IsCompact M) {N : Fin (n (Fin.last g)) → Set (ℝ × ℝ)} (hN : ∀ k, IsCompact (N k))
    (hMN : ∀ k, (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s → Disjoint M (N k))
    (hNN : {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s}.PairwiseDisjoint N)
    (hN4 : ∀ k, ∀ p ∈ N k, p.2 < 4) {Δ₀ : ∀ e : Fin nE, Diagram (σ e.castSucc) (σ e.castSucc)}
    {C : Set F} (hC : G.IsTangleState (fun e => σ e.castSucc) Δ₀ C) (hCc : IsClosed C)
    {Z : (Σ i : Fin g, Fin (n i.castSucc)) → Set F} {l : (Σ i : Fin g, Fin (n i.castSucc)) → ℝ}
    (hZ : ∀ q, (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s →
      0 < l q ∧ ∃ D, G.IsTangleState (Pi.single (loop q.1) 1) D (Z q))
    (hl : InjOn l {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s})
    {L Q : Set Y.toBordismB.carrier} (hL : (BandedPoints.empty T).IsTangle Y.toBordismB.outCollar L)
    (hLQ : IsFlatFraming (BandedPoints.empty T) Y κ'
      {q : Σ i : Fin g, Fin (n i.castSucc) | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s}
      (fun q => Subtype.val ⁻¹' Z q) l (Subtype.val ⁻¹' (C ∪ X '' (M ∪
        ⋃ k ∈ ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset (Fin (n (Fin.last g)))),
          N k))) L Q)
    {Δ : ∀ e, Diagram (σ e) (σ e)} (hclass : ∀ C₀, (holeGraph hs).IsTangleState σ Δ C₀ →
      ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ),
        (V₀ : Set (punctured (X (3, 0)) × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
        (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ Icc (-1) 1 →
          SkeinModule.mk (thickenedOrientation o') ℂ A V₀ =
            SkeinModule.mk (thickenedOrientation o') ℂ A V)
    (hring : ∀ k, (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s →
      ∀ D' C₀, (holeGraph hs).IsTangleState (Pi.single (Fin.last nE) 1) D' C₀ →
        ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ),
          (V₀ : Set (punctured (X (3, 0)) × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
          (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (X '' N k)) ×ˢ Icc (-1) 1 →
            SkeinModule.mk (thickenedOrientation o') ℂ A V₀ =
              SkeinModule.mk (thickenedOrientation o') ℂ A V) :
    IsFlatVector (holeGraph hs) (addLoop loop) Y κ' σ Δ s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, Y, L, hL⟩) := by
  classical
  have hlo := isLoopAdded_holeGraph hs
  have hXi := hs.isRimChart.injective
  have hXc := hs.isRimChart.isOpenEmbedding.continuous
  obtain ⟨w, hw⟩ := exists_isFlatVector_holeGraph hs (s := s) hG hσ hκ' hC Δ p A
  have he : ∀ i, G.ends (loop i) false = G.ends (loop i) true := fun i => (hG.loops.2 i true).symm
  have hne : ∀ i, loop i ≠ h.1 := fun i hi =>
    hlo.ends_loop_ne he i (by rw [← hi, hG.loops.2 i h.2])
  have hl' : ∀ q, addCircles l (fun _ => 0) q ≠ 0 →
      ∃ q' : Σ i : Fin g, Fin (n i.castSucc), q = ⟨q'.1.castSucc, q'.2⟩ := by
    rintro ⟨i, k⟩ h0
    induction i using Fin.lastCases with
    | last => simp at h0
    | cast i => exact ⟨⟨i, k⟩, rfl⟩
  have h0' : ∀ q ∈ s, addCircles l (fun _ => 0) q = 0 → ∃ k, q = ⟨Fin.last g, k⟩ := by
    rintro ⟨i, k⟩ hq h0
    induction i using Fin.lastCases with
    | last => exact ⟨k, rfl⟩
    | cast i =>
      rw [addCircles_castSucc] at h0
      exact absurd h0 (hZ ⟨i, k⟩ hq).1.ne'
  refine hκ'.isFlatVector_of_classes (g' := g') (l := addCircles l fun _ => 0)
    (Z := fun q => Subtype.val ⁻¹' addCircles Z (fun k => X '' N k) q)
    (C := Subtype.val ⁻¹' (C ∪ X '' M)) hp hA hY (addLoop_injective hG.loops.1)
    (hlo.ends_addLoop he) hw (fun q hq => ?_) (fun q hq q' hq' he => ?_) hL rfl
    hLQ.framing.isRelFramingOf ?_ ?_ ?_ (fun q hq h0 => ?_) (fun q hq h0 => ?_) ?_ hclass ?_
  · obtain ⟨i, k⟩ := q
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [addCircles_castSucc]
      exact (hZ ⟨i, k⟩ hq).1.le
  · obtain ⟨⟨i, k⟩, rfl⟩ := hl' q hq.2
    obtain ⟨⟨i', k'⟩, rfl⟩ := hl' q' hq'.2
    rw [addCircles_castSucc, addCircles_castSucc] at he
    cases hl hq.1 hq'.1 he
    rfl
  · have h1 : ∀ R : Finset (Fin (n (Fin.last g))),
        (Subtype.val ⁻¹' (C ∪ X '' (M ∪ ⋃ k ∈ R, N k)) : Set (punctured (X (3, 0)))) ×ˢ
          ({0} : Set ℝ) = (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ {0} ∪
            ⋃ k ∈ R, (Subtype.val ⁻¹' (X '' N k)) ×ˢ {0} := fun R => by
      rw [image_union, ← union_assoc, preimage_union, union_prod, image_iUnion₂, preimage_iUnion₂,
        iUnion₂_prod_const]
    rw [hLQ.curves, h1, iUnion_sigma_snoc, union_assoc, union_comm (⋃ k ∈ _, _)]
    simp
  · refine hLQ.levels.trans (prod_mono_right (insert_subset_insert ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨q.1.castSucc, q.2⟩, by simpa using hq, addCircles_castSucc ..⟩
  · exact (hCc.union (hM.image hXc).isClosed).preimage continuous_subtype_val
  · obtain ⟨k, rfl⟩ := h0' q hq h0
    rw [addCircles_last]
    exact ((hN _).image hXc).isClosed.preimage continuous_subtype_val
  · obtain ⟨k, rfl⟩ := h0' q hq h0
    rw [addCircles_last]
    refine Disjoint.preimage _ (disjoint_union_right.2 ⟨disjoint_left.2 ?_,
      (disjoint_image_iff hXi).2 (hMN _ hq).symm⟩)
    rintro _ ⟨p, hp, rfl⟩ hp'
    exact (hN4 _ p hp).not_ge (hs.isRimChart.nonneg_iff.1 (hs.nonneg _ (hC.1 hp')))
  · rintro q ⟨hq, h0⟩ q' ⟨hq', h0''⟩ hne
    obtain ⟨k, rfl⟩ := h0' q hq h0
    obtain ⟨k', rfl⟩ := h0' q' hq' h0''
    simp only [onFun, addCircles_last]
    exact Disjoint.preimage _ ((disjoint_image_iff hXi).2 (hNN hq hq' fun h => hne (h ▸ rfl)))
  · rintro ⟨i, k⟩ hq D' Z₀ hZ₀ V₀ V hV₀ hV
    induction i using Fin.lastCases with
    | last =>
      rw [addCircles_last] at hV
      have h1 := hring k hq
      rw [← addLoop_last loop] at h1
      exact h1 D' Z₀ hZ₀ V₀ V hV₀ hV
    | cast i =>
      rw [addCircles_castSucc] at hV
      obtain ⟨-, D, hD⟩ := hZ ⟨i, k⟩ hq
      have h1 := fun D' Z₀ hZ₀ => mk_eq_of_isTangleState_single (o' := o') hs hlo (hne i) hD
        (D' := D') (Z₀ := Z₀) hZ₀ A (V₀ := V₀) (V := V)
      rw [← addLoop_castSucc] at h1
      exact h1 D' Z₀ hZ₀ hV₀ hV

end

section

variable {D : ExtendedBordismB S T} {Y : ExtendedBordismB E T}
  {j₁ : H.toBordismB.carrier → Y.toBordismB.carrier}
  {j₂ : D.toBordismB.carrier → Y.toBordismB.carrier}

/-- The circles round the new hole, numbered by the elements of a finite set. -/
theorem exists_renumbering {m j : ℕ} {R : Finset (Fin m)} (hj : R.card = j)
    (N : Fin j → Set (ℝ × ℝ)) : ∃ N' : Fin m → Set (ℝ × ℝ), ⋃ k ∈ R, N' k = ⋃ i, N i ∧
      (∀ k ∈ R, ∃ i, N' k = N i) ∧ (∀ k ∉ R, N' k = ∅) ∧
      (Pairwise (Disjoint on N) → (R : Set (Fin m)).PairwiseDisjoint N') := by
  classical
  let e : R ≃ Fin j := R.equivFin.trans (finCongr hj)
  let N' : Fin m → Set (ℝ × ℝ) := fun k => if hk : k ∈ R then N (e ⟨k, hk⟩) else ∅
  have hN' : ∀ k (hk : k ∈ R), N' k = N (e ⟨k, hk⟩) := fun k hk => dif_pos hk
  refine ⟨N', Subset.antisymm (iUnion₂_subset fun k hk => ?_) (iUnion_subset fun i => ?_),
    fun k hk => ⟨_, hN' k hk⟩, fun k hk => dif_neg hk, fun h k hk k' hk' hne => ?_⟩
  · rw [hN' k hk]
    exact subset_iUnion N _
  · have h1 : N' (e.symm i) = N i := by
      rw [hN' _ (e.symm i).2, Subtype.coe_eta, e.apply_symm_apply]
    exact h1 ▸ subset_biUnion_of_mem (u := N') (e.symm i).2
  · simp only [onFun, hN' k hk, hN' k' hk']
    exact h fun h' => hne (Subtype.ext_iff.1 (e.injective h'))

/-- **The linear map of a lollipop carries flat tangles to flat vectors.**  The lollipop `W` closes
the strands at the coloured point; in the plane it consists of the curves `M` and the rings `N i`.
Together with the curves of a flat tangle `M` has the class of a state of the graph with the new
loop. -/
theorem isFlatVector_throughMap {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hG : IsGraphLikeTree G loop) {c : ℕ}
    (hκ : IsFlatPresentation G o (fun _ => 2 * c) P H κ) (hs : IsArchSite G h ρ X)
    {o' : Manifold.Orientation (𝓡 2) (punctured (X (3, 0)))} {point' : Fin nV → ℕ}
    {κ' : Y.toBordismB.carrier → punctured (X (3, 0)) × ℝ}
    (hκ' : IsFlatPresentation (holeGraph hs) o' point' (BandedPoints.empty T) Y κ') {g' : ℕ}
    (hYg : Nonempty (Y.toBordismB.carrier ≃ₜ Manifold3.handlebody g'))
    (hY : H.IsGluing D Y j₁ j₂) (h₁ : ∀ w, (((κ' (j₁ w)).1 : F), (κ' (j₁ w)).2) = κ w)
    {W B : Set D.toBordismB.carrier} (hU : IsThrough P (BandedPoints.empty T) D.toBordismB W)
    (hB : IsCollaredFraming P D.toBordismB.inCollar W B) {M : Set (ℝ × ℝ)} {j : ℕ}
    {N : Fin j → Set (ℝ × ℝ)}
    (h₂ : (fun w => (((κ' (j₂ w)).1 : F), (κ' (j₂ w)).2)) '' B = (X '' (M ∪ ⋃ i, N i)) ×ˢ {0})
    (h₃ : ∀ w ∈ W, (κ' (j₂ w)).2 = 0) (hM : IsCompact M) {r : Fin j → Bool → Fin 1 → ℝ}
    (hN : ∀ i, IsArchPicture (n := 0) (Sum.map id (Prod.map not id)) Sum.swap (r i) (N i))
    (hMN : ∀ i, Disjoint M (N i)) (hNN : Pairwise (Disjoint on N))
    {σ : Fin (nE + 1) → ℕ} (h1 : σ h.1.castSucc = c + c) (h2 : σ (Fin.last nE) = c)
    {Δ : ∀ e, Diagram (σ e) (σ e)} {n : Fin (g + 1) → ℕ} {s : Finset (Σ i, Fin (n i))}
    (hj : Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} = j)
    {C : Set F} {K : Set H.toBordismB.carrier} (hK : P.IsTangle H.toBordismB.outCollar K)
    (hC : G.IsTangleState (fun e => σ e.castSucc)
      (update (fun e => Δ e.castSucc) h.1 (Diagram.id _)) C)
    (hKC : IsFlatTangle G P H κ (fun q : Σ i : Fin g, Fin (n i.castSucc) => loop q.1)
      {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} C K)
    (hclass : ∀ {C}, G.IsTangleState (fun e => σ e.castSucc)
      (update (fun e => Δ e.castSucc) h.1 (Diagram.id _)) C →
      ∀ C₀, (holeGraph hs).IsTangleState σ Δ C₀ →
        ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (X (3, 0)) × ℝ),
          (V₀ : Set (punctured (X (3, 0)) × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
          (V : Set (punctured (X (3, 0)) × ℝ)) = (Subtype.val ⁻¹' (C ∪ X '' M)) ×ˢ Icc (-1) 1 →
            SkeinModule.mk (thickenedOrientation o') ℂ A V₀ =
              SkeinModule.mk (thickenedOrientation o') ℂ A V) :
    IsFlatVector (holeGraph hs) (addLoop loop) Y κ' σ Δ s (toState p A (BandedPoints.empty T)
      (throughMap hp hA hU (rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩))) := by
  classical
  have hpoint : ∀ h' ∈ G.pointEnds, σ h'.1.castSucc = 2 * c := fun h' hh => by
    have h3 : h' = h := hs.eq_of_ends_eq ((hs.card_eq_one_iff _).1 (Finset.mem_filter.1 hh).2)
    rw [h3, h1, two_mul]
  obtain ⟨L, hL, ⟨C₁, Z, l, Q, hC₁, hZ, hl, hLQ⟩, he⟩ :=
    hKC.exists_isCollaredState hp hA hG hκ hpoint hC hK
  have hC₁c : IsCompact C₁ := IsFlatTangle.isCompact hκ.contMDiff.continuous
    ⟨Z, l, Q, hZ, hl, hLQ.framing.isRelFramingOf, hLQ.curves, hLQ.levels⟩
  rw [he]
  have hLW := hU.isTangle (F := ⟨⟨E, inferInstance⟩, H, L, hL⟩) hY
  rw [throughMap_rawMk (F := ⟨⟨E, inferInstance⟩, H, L, hL⟩) hp hA hU hLW hY rfl]
  change IsFlatVector _ _ _ _ _ _ _ (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, Y, _, hLW⟩)
  have hκj : (Prod.map Subtype.val id ∘ κ') ∘ j₁ = κ := funext h₁
  have hflat := IsFlatFraming.of_injective (Subtype.val_injective (p := (· ∈ punctured (X (3, 0)))))
    (IsFlatFraming.union (Q := BandedPoints.empty T) (κ := Prod.map Subtype.val id ∘ κ')
      (hκj.symm ▸ hLQ) hY.1 hB h₂ (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨mem_univ _, h₃ w hw⟩) rfl)
  obtain ⟨N', hN', hNi, hN0, hNd⟩ := exists_renumbering hj N
  rw [← hN'] at hflat
  have hR : ∀ {k}, (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s ↔
      k ∈ ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset (Fin (n (Fin.last g)))) := by
    simp
  have hN4 : ∀ i, ∀ p ∈ N i, p.2 < 4 := fun i p hp => by
    have h3 : p.2 ≤ 4 := by
      have h0 := archStep_mem p.1
      rcases (hN i).subset hp with ⟨-, h4⟩ | ⟨-, h4⟩
      · exact h4.2
      · linarith [h4.2, h0.2]
    refine lt_of_le_of_ne h3 fun h4 => ?_
    obtain ⟨k, -⟩ := (hN i).rim.subset ⟨hp, h4⟩
    exact k.elim0
  refine isFlatVector_holeGraph hs (N := N') hp (orderOf_units.symm.trans hA.eq_orderOf.symm) hG
    (by rw [h1, h2]) hκ' hYg hM (fun k => ?_) (fun k hk => ?_) (fun k hk k' hk' h => ?_)
    (fun k p hp => ?_) hC₁ ?_ (fun q hq => hZ q (by simpa using hq)) ?_ hLW hflat ?_ fun k hk => ?_
  · by_cases hk : k ∈ ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset (Fin (n (Fin.last g))))
    · obtain ⟨i, hi⟩ := hNi k hk
      exact hi ▸ (hN i).isCompact
    · exact hN0 k hk ▸ isCompact_empty
  · obtain ⟨i, hi⟩ := hNi k (hR.1 hk)
    exact hi ▸ hMN i
  · exact hNd hNN (hR.1 hk) (hR.1 hk') h
  · by_cases hk : k ∈ ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset (Fin (n (Fin.last g))))
    · obtain ⟨i, hi⟩ := hNi k hk
      exact hN4 i p (hi ▸ hp)
    · rw [hN0 k hk] at hp
      exact hp.elim
  · exact hC₁c.isClosed
  · simpa using hl
  · exact hclass hC₁
  · obtain ⟨i, hi⟩ := hNi k (hR.1 hk)
    intro D' C₀ hC₀ V₀ V hV₀ hV
    exact hs.mk_eq_ring (hN i) hC₀ o' A V₀ V hV₀ (hi ▸ hV)

end

end FurtherTheorems.GraphLikeBasis
