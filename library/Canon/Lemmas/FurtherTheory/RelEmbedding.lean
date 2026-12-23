/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Skein.Relative.Transport

/-!
# Relative skein modules and embeddings

An orientation-preserving smooth embedding `j` of a 3-manifold in another one, which carries the
region `N` into the region `N'` and the framed points of `N` to framed points of `N'`, carries the
relative framed links of `N` to relative framed links of `N'`, together with their isotopies, skein
triples and unions with a trivial framed knot.  So it induces a linear map of relative Kauffman
bracket skein modules.

## Main results

* `FurtherTheory.RelEmbedding.isRelSkeinTriple_image`: skein triples go to skein triples.
* `FurtherTheory.RelEmbedding.exists_linearMap`: the induced linear map.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.RelEmbedding

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] [T2Space W'] [IsManifold I' ∞ W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'} {j : W → W'}
  {N : Set W} {N' : Set W'} {k : ℕ} {ξ : Fin k → ℝ → W}

omit [T2Space W] [T2Space W'] in
/-- The points of the region `N` off its boundary go to points of `N'` off its boundary. -/
theorem mem_sdiff_regionBoundary (hj : ContMDiff I I' ∞ j) (ho : o.Preserves o' j)
    (hN : MapsTo j N N') {x : W} (hx : x ∈ N \ regionBoundary I N) :
    j x ∈ N' \ regionBoundary I' N' := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  rw [mem_diff_regionBoundary_iff] at hx ⊢
  refine ⟨?_, isInteriorPoint_of_preserves hj ho hx.2⟩
  rw [mem_interior_iff_mem_nhds, ← Manifold.map_nhds_eq_of_surjective_mfderiv
    (hj.contMDiffAt.of_le (by simp)) (surjective_mfderiv_of_preserves ho x) hx.2]
  exact Filter.mem_map.2 (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hx.1) fun _ => @hN _)

/-- The embedding carries the bands of a relative framed link to the bands of a relative framed
link. -/
theorem isRelLinkParam_comp (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t)) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I' N' (fun i t => j (ξ i t)) (fun i p => j (b i p)) fun i p => j (a i p) := by
  refine h.comp_left hj hinj.injOn (fun x _ => injective_mfderiv_of_preserves ho x)
    (fun x hx hxb => mem_sdiff_regionBoundary hj ho hN ⟨h.subset hx, hxb⟩)
    (fun x hx hxb => ⟨hN (h.subset hx), ?_⟩) fun _ _ _ _ _ => rfl
  obtain ⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, hs0, hs1, ht, rfl⟩ := hx
  · exact absurd hxb (mem_diff_regionBoundary_iff.2 ⟨h.2.1 i s t ht, h.1.2.2.2.2 i s t ht⟩).2
  · obtain ⟨l, l', hl⟩ := h.2.2.2.2.2.2.2.1 i
    have ht' := abs_le.1 ht
    rcases (h.2.2.2.2.2.2.1 i (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2.1 hxb with h0 | h1
    · rw [show s = 0 from h0, (hl t ht').1]
      exact hξ.2.2.2 l (-t) (abs_le.1 (by rwa [abs_neg]))
    · rw [show s = 1 from h1, (hl t ht').2]
      exact hξ.2.2.2 l' t ht'

/-- The embedding carries relative framed links to relative framed links. -/
theorem isRelLink_image (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t)) {L : Set W}
    (h : Directed.IsRelLink I N ξ L) :
    Directed.IsRelLink I' N' (fun i t => j (ξ i t)) (j '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, _, _, isRelLinkParam_comp hj hinj ho hN hξ hp,
    by rw [image_union, bandSet_comp, arcSet_map]⟩

/-- The embedding carries isotopies of relative framed links to isotopies. -/
theorem relBandIsotopic_image (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t))
    {L L' : Set W} (h : Directed.RelBandIsotopic I N ξ L L') :
    Directed.RelBandIsotopic I' N' (fun i t => j (ξ i t)) (j '' L) (j '' L') := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  exact ⟨n, m, fun u i p => j (b u i p), fun u i p => j (a u i p), fun i => hj.comp (hb i),
    fun i => hj.comp_contMDiffOn (ha i), fun u hu => isRelLinkParam_comp hj hinj ho hN hξ (hp u hu),
    by rw [image_union, bandSet_comp, arcSet_map], by rw [image_union, bandSet_comp, arcSet_map]⟩

omit [T2Space W] [T2Space W'] in
/-- The embedding carries coordinate balls inside `N` to subsets of the interior of `N'`. -/
theorem image_ball_subset (hj : ContMDiff I I' ∞ j) (ho : o.Preserves o' j) (hN : MapsTo j N N')
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N) : (j ∘ φ) '' standardBall ⊆ interior N' := by
  rintro _ ⟨p, hp, rfl⟩
  refine (mem_diff_regionBoundary_iff.1 (mem_sdiff_regionBoundary hj ho hN
    (mem_diff_regionBoundary_iff.2 ⟨hφN (mem_image_of_mem φ hp), ?_⟩))).1
  exact isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint

/-- **Skein triples and embeddings.**  An orientation-preserving smooth embedding carries skein
triples of relative framed links to skein triples. -/
theorem isRelSkeinTriple_image (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t))
    {Lp L0 Li : Set W} (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    Directed.IsRelSkeinTriple o' N' (fun i t => j (ξ i t)) (j '' Lp) (j '' L0) (j '' Li) := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  refine ⟨isRelLink_image hj hinj ho hN hξ h0, isRelLink_image hj hinj ho hN hξ hi, j ∘ φ,
    hφ.comp hj hinj ho, image_ball_subset hj ho hN hφ hφN,
    ⟨n, m, _, _, isRelLinkParam_comp hj hinj ho hN hξ hp,
      by rw [hLp, image_union, bandSet_comp, arcSet_map],
      hover.imp (IsCrossStrip.map j) (IsArcCrossStrip.map j),
      hunder.imp (IsCrossStrip.map j) (IsArcCrossStrip.map j)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter hinj, e1]
  · rw [image_comp, image_comp, ← image_inter hinj, e2]
  · rw [image_comp, image_comp, ← image_inter hinj, e3]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e4]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e5]

/-- The embedding carries unions with a trivial framed knot to such unions. -/
theorem isRelTrivialUnion_image (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t))
    {L L' : Set W} (h : Directed.IsRelTrivialUnion o N ξ L L') :
    Directed.IsRelTrivialUnion o' N' (fun i t => j (ξ i t)) (j '' L) (j '' L') := by
  obtain ⟨hL, hL', φ, hφ, hφN, hd, e⟩ := h
  refine ⟨isRelLink_image hj hinj ho hN hξ hL, isRelLink_image hj hinj ho hN hξ hL', j ∘ φ,
    hφ.comp hj hinj ho, image_ball_subset hj ho hN hφ hφN, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff hinj).2 hd
  · rw [e, image_union, image_comp]

/-- **Functoriality for embeddings.**  An orientation-preserving smooth embedding `j` which carries
the region `N` into `N'` and the framed points `ξ` to framed points on the boundary of `N'` induces
a linear map of relative Kauffman bracket skein modules; it sends the class of a relative framed
link `L` to the class of its image. -/
theorem exists_linearMap (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hN : MapsTo j N N') (hξ : IsFramedPoints I' N' fun i t => j (ξ i t)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ f : Directed.RelSkeinModule o N ξ R A →ₗ[R]
      Directed.RelSkeinModule o' N' (fun i t => j (ξ i t)) R A,
      ∀ L, Directed.IsRelLink I N ξ L → f (Directed.RelSkeinModule.mk o N ξ R A L) =
        Directed.RelSkeinModule.mk o' N' (fun i t => j (ξ i t)) R A (j '' L) :=
  ⟨Directed.RelSkeinModule.lift
    (fun L => Directed.RelSkeinModule.mk o' N' (fun i t => j (ξ i t)) R A (j '' L))
      (fun _ _ h => Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o' N' _ R A
        (relBandIsotopic_image hj hinj ho hN hξ h))
      (fun _ _ _ h => Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o' N' _ R A
        (isRelSkeinTriple_image hj hinj ho hN hξ h))
      (fun _ _ h => Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o' N' _ R A
        (isRelTrivialUnion_image hj hinj ho hN hξ h)),
    fun _ hL => Directed.RelSkeinModule.lift_mk _ _ _ _ hL⟩

end FurtherTheory.RelEmbedding
