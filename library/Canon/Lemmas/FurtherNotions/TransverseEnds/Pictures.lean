/-
Skein triples and other pictures made transverse to the boundary.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.Skein.Relative.EndNormal.JunctionFamily
import Canon.Lemmas.Skein.Wall.RelatorsOff

/-!
# Skein relations between links made transverse to the boundary

The links of a skein triple agree outside a ball.  If the region can be pushed inwards near the
framed points, then they are pushed away from the boundary together, by a map of the manifold which
does not move the points of the ball, and they stay a skein triple.  The same holds for the union of
a link with a trivial framed knot.

## Main definitions

* `FurtherNotions.TransverseEnds.MakesTransverse I N ξ δ B Q b a`: the map `Q` makes the link of the
  bands `b`, `a` transverse to the boundary and keeps its part in `B`.

## Main results

* `FurtherNotions.TransverseEnds.IsPushable.exists_makesTransverse`: links that agree outside a closed
  set are made transverse together.
* `FurtherNotions.TransverseEnds.IsPushable.exists_isRelSkeinTriple`: skein triples.
* `FurtherNotions.TransverseEnds.IsPushable.exists_isRelTrivialUnion`: unions with a trivial framed
  knot.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K B : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {δ : Fin k → ℝ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {Q : W → W}

/-- The map `Q` of the manifold *makes transverse* the link of the bands `b`, `a`, which respect the
directions `δ` of the framed points `ξ`: it moves the rectangles only, and the result is a relative
framed link, transverse to the boundary and isotopic to the given one.  It keeps the part of the
link in the set `B`. -/
structure MakesTransverse (I : ModelWithCorners ℝ E H) [IsManifold I ∞ W] (N : Set W)
    (ξ : Fin k → ℝ → W) (δ : Fin k → ℝ) (B : Set W) (Q : W → W) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) : Prop where
  /-- The points of `B` do not move. -/
  eq_of_mem : ∀ p ∈ B, Q p = p
  /-- The new bands respect the directions. -/
  isRelLinkParam : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b fun j p => Q (a j p)
  /-- The new bands are transverse to the boundary. -/
  isTransverseToBoundary : IsTransverseToBoundary I N fun j p => Q (a j p)
  /-- The annuli do not move. -/
  image_eq : Q '' (bandSet b ∪ arcSet a) = bandSet b ∪ arcSet fun j p => Q (a j p)
  /-- No point of the link moves into `B`. -/
  notMem : ∀ p ∈ (bandSet b ∪ arcSet a) \ B, Q p ∉ B
  /-- The new link is isotopic to the given one. -/
  relBandIsotopic : Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) (bandSet b ∪ arcSet a)
    (Q '' (bandSet b ∪ arcSet a))

namespace MakesTransverse

/-- The new bands are the bands of a relative framed link. -/
theorem isRelBandSystem (hδ : ∀ i, |δ i| = 1) (h : MakesTransverse I N ξ δ B Q b a) :
    IsRelBandSystem I N ξ b fun j p => Q (a j p) :=
  ⟨⟨δ, hδ, h.isRelLinkParam⟩, h.isTransverseToBoundary⟩

/-- The new link is a relative framed link. -/
theorem isRelLink (hδ : ∀ i, |δ i| = 1) (h : MakesTransverse I N ξ δ B Q b a) :
    IsRelLink I N ξ (Q '' (bandSet b ∪ arcSet a)) :=
  ⟨n, m, b, _, h.isRelBandSystem hδ, h.image_eq⟩

/-- The part of the link in `B` is kept. -/
theorem image_inter (h : MakesTransverse I N ξ δ B Q b a) :
    Q '' (bandSet b ∪ arcSet a) ∩ B = (bandSet b ∪ arcSet a) ∩ B := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    have hpB : p ∈ B := by_contra fun hpB => h.notMem p ⟨hp, hpB⟩ hx
    rw [h.eq_of_mem p hpB]
    exact ⟨hp, hpB⟩
  · rintro ⟨hx, hxB⟩
    exact ⟨⟨x, hx, h.eq_of_mem x hxB⟩, hxB⟩

/-- The part of the link outside `B` moves by itself. -/
theorem image_sdiff (h : MakesTransverse I N ξ δ B Q b a) :
    Q '' (bandSet b ∪ arcSet a) \ B = Q '' ((bandSet b ∪ arcSet a) \ B) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, ⟨hp, fun hpB => hx ((h.eq_of_mem p hpB).symm ▸ hpB)⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.1, rfl⟩, h.notMem p hp⟩

/-- The pieces of the bands in `B` are kept. -/
theorem isArcCrossStrip (h : MakesTransverse I N ξ δ B Q b a) {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, φ (σ p) ∈ B)
    (hs : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) :
    IsCrossStrip b φ σ ∨ IsArcCrossStrip (fun j p => Q (a j p)) φ σ :=
  hs.imp_right fun hs => hs.of_eq_of_mem hσ fun _ _ _ hp => h.eq_of_mem _ hp

end MakesTransverse

variable [FiniteDimensional ℝ E]

/-- **Links that agree outside a closed set are made transverse together.**  The links are given by
their bands, for `x` in a finite type the annuli `(X x).2.2.1` and the rectangles `(X x).2.2.2`; the
set `S` is what they have in common outside `B`. -/
theorem IsPushable.exists_makesTransverse (hN : IsPushable I N K) (hξ : IsFramedPoints I N ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1) {ι : Type*} [Finite ι]
    (X : ι → Σ n m : ℕ, (Fin n → ℝ × ℝ → W) × (Fin m → ℝ × ℝ → W))
    (h : ∀ x, IsRelLinkParam I N (fun i t => ξ i (δ i * t)) (X x).2.2.1 (X x).2.2.2)
    (hB : IsClosed B) (hBξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ B) {S : Set W}
    (hL : ∀ x, (bandSet (X x).2.2.1 ∪ arcSet (X x).2.2.2) \ B = S) :
    ∃ Q : W → W, ∀ x, MakesTransverse I N ξ δ B Q (X x).2.2.1 (X x).2.2.2 := by
  have hmem : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, δ i * t ∈ Icc (-1 : ℝ) 1 := fun i t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  obtain ⟨P, hP⟩ := hN.exists_isInwardPush
  obtain ⟨Q, hQB, hQ⟩ := hP.exists_common_push (isFramedPoints_turn hξ hδ)
    (fun i t ht => hK i _ (hmem i t ht)) h hB (fun i t ht => hBξ i _ (hmem i t ht))
    fun x y => (hL x).trans (hL y).symm
  refine ⟨Q, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4, n, m, b, a, hba, -, h5, h6⟩ := hQ x
  exact ⟨hQB, h1, hN.isTransverseToBoundary (fun i t ht => hK i _ (hmem i t ht)) h1 h2, h3, h4,
    n, m, b, a, hba.1, hba.2.1, hba.2.2, h5, h6⟩

/-- **Skein triples are made transverse.**  The links of a skein triple of directed bands are
isotopic to the links of a skein triple of relative framed links, which are their images under one
map. -/
theorem IsPushable.exists_isRelSkeinTriple (hN : IsPushable I N K) (hξ : IsFramedPoints I N ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1) {o : Manifold.Orientation I W}
    {Lp L0 Li : Set W} (h : Directed.IsRelSkeinTriple o N (fun i t => ξ i (δ i * t)) Lp L0 Li) :
    ∃ Q : W → W, IsRelSkeinTriple o N ξ (Q '' Lp) (Q '' L0) (Q '' Li) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) Lp (Q '' Lp) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L0 (Q '' L0) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) Li (Q '' Li) := by
  obtain ⟨⟨n₀, m₀, b₀, a₀, h₀, rfl⟩, ⟨n₁, m₁, b₁, a₁, h₁, rfl⟩, φ, hφ, hφN,
    ⟨n, m, b, a, hp, rfl, ho, hu⟩,
    hpB, h0B, hiB, hp0, hpi⟩ := h
  obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := φ '' standardBall) hξ hK hδ
    (ι := Fin 3) ![⟨n, m, b, a⟩, ⟨n₀, m₀, b₀, a₀⟩, ⟨n₁, m₁, b₁, a₁⟩]
    (Fin.forall_fin_succ.2
      ⟨hp, Fin.forall_fin_succ.2 ⟨h₀, Fin.forall_fin_succ.2 ⟨h₁, finZeroElim⟩⟩⟩)
    (isCompact_standardBall.image hφ.1.continuous).isClosed
    (fun i t ht => hξ.notMem_image_standardBall hφ hφN i ht)
    (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨hp0.symm, Fin.forall_fin_succ.2
      ⟨hpi.symm, finZeroElim⟩⟩⟩)
  have hQp : MakesTransverse I N ξ δ (φ '' standardBall) Q b a := hQ 0
  have hQ0 : MakesTransverse I N ξ δ (φ '' standardBall) Q b₀ a₀ := hQ 1
  have hQi : MakesTransverse I N ξ δ (φ '' standardBall) Q b₁ a₁ := hQ 2
  refine ⟨Q, ⟨hQ0.isRelLink hδ, hQi.isRelLink hδ, φ, hφ, hφN, ⟨n, m, b, _, hQp.isRelBandSystem hδ,
    hQp.image_eq,
    hQp.isArcCrossStrip (fun p hp => mem_image_of_mem φ (overStrip_mem_standardBall hp)) ho,
    hQp.isArcCrossStrip (fun p hp => mem_image_of_mem φ (underStrip_mem_standardBall hp)) hu⟩,
    hQp.image_inter.trans hpB, hQ0.image_inter.trans h0B, hQi.image_inter.trans hiB, ?_, ?_⟩,
    hQp.relBandIsotopic, hQ0.relBandIsotopic, hQi.relBandIsotopic⟩
  · rw [hQp.image_sdiff, hQ0.image_sdiff, hp0]
  · rw [hQp.image_sdiff, hQi.image_sdiff, hpi]

/-- **Unions with a trivial framed knot are made transverse.** -/
theorem IsPushable.exists_isRelTrivialUnion (hN : IsPushable I N K) (hξ : IsFramedPoints I N ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1) {o : Manifold.Orientation I W}
    {L L' : Set W} (h : Directed.IsRelTrivialUnion o N (fun i t => ξ i (δ i * t)) L L') :
    ∃ Q : W → W, IsRelTrivialUnion o N ξ (Q '' L) (Q '' L') ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L (Q '' L) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L' (Q '' L') := by
  obtain ⟨⟨n, m, b, a, h, rfl⟩, ⟨n', m', b', a', h', hL'⟩, φ, hφ, hφN, hd, rfl⟩ := h
  have hann : φ '' standardAnnulus ⊆ φ '' standardBall :=
    image_mono standardAnnulus_subset_standardBall
  obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := φ '' standardBall) hξ hK hδ
    (ι := Fin 2) ![⟨n, m, b, a⟩, ⟨n', m', b', a'⟩]
    (Fin.forall_fin_succ.2 ⟨h, Fin.forall_fin_succ.2 ⟨h', finZeroElim⟩⟩)
    (isCompact_standardBall.image hφ.1.continuous).isClosed
    (fun i t ht => hξ.notMem_image_standardBall hφ hφN i ht)
    (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨by
      show (bandSet b' ∪ arcSet a') \ _ = (bandSet b ∪ arcSet a) \ _
      rw [← hL', union_sdiff_distrib, sdiff_eq_empty.2 hann, union_empty], finZeroElim⟩⟩)
  have hQ₀ : MakesTransverse I N ξ δ (φ '' standardBall) Q b a := hQ 0
  have hQ₁ : MakesTransverse I N ξ δ (φ '' standardBall) Q b' a' := hQ 1
  refine ⟨Q, ⟨hQ₀.isRelLink hδ, by rw [hL']; exact hQ₁.isRelLink hδ, φ, hφ, hφN, ?_, ?_⟩,
    hQ₀.relBandIsotopic, by rw [hL']; exact hQ₁.relBandIsotopic⟩
  · rw [disjoint_comm, disjoint_iff_inter_eq_empty, hQ₀.image_inter, ← disjoint_iff_inter_eq_empty,
      disjoint_comm]
    exact hd
  · have hfix : EqOn Q id (φ '' standardAnnulus) := fun p hp => hQ₀.eq_of_mem p (hann hp)
    rw [image_union, hfix.image_eq, image_id]

end FurtherNotions.TransverseEnds
