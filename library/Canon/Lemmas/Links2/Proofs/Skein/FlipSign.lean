/-
Multiplicative signs of framed links in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Skein.SignFunction
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap
import Canon.Lemmas.Links2.SkeinSign.Converse
import Canon.Lemmas.Links2.SkeinSign.TrivialKnot
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign

/-!
# Multiplicative signs of framed links

A multiplicative sign of the proofs is `1` or `-1`, does not change under isotopies, changes when a
crossing is smoothed, and is multiplicative for disjoint unions. The official functions with these
properties are the sign functions; in a connected manifold they are the Barrett signs, which are the
signs given by spin structures. The isotopy classes of the framed links of the proofs and of the
official framed links correspond by `Published2.Links.LinkClass.linkClassEquiv`, and so do the
multiplicative signs.

## Main statements

* `Published2.Links.Skein.isFlipSign_iff_of_sameValues`: the two notions agree for functions with
  the same values.
* `Published2.Links.Skein.isFlipSign_iff_exists`,
  `Published2.Links.Skein.isSignFunction_iff_exists_isFlipSign`: every sign of one kind has the
  values of a sign of the other kind.
* `Published2.Links.Skein.isFlipSign_iff_exists_isBarrettSign`: connected manifolds.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Skein

open Skein.OtherBridge LinkClass SkeinModule Links.SkeinUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {hE : Module.finrank ℝ E = 3}

/-- Two disjoint framed links of the proofs and their union have the isotopy classes of two disjoint
official framed links and their union. -/
theorem exists_official_union (L L' : Canon.FramedLink I M) (h : Disjoint L.image L'.image) :
    ∃ K K' K'' : Skein.FramedLink I M, Disjoint (K : Set M) K' ∧ (K'' : Set M) = ↑K ∪ ↑K' ∧
      linkClassEquiv o hE (Canon.LinkClass.mk L) =
        Quotient.mk (Skein.FramedLink.isotopySetoid I M) K ∧
      linkClassEquiv o hE (Canon.LinkClass.mk L') =
        Quotient.mk (Skein.FramedLink.isotopySetoid I M) K' ∧
      linkClassEquiv o hE (Canon.LinkClass.mk (L.union L' h)) =
        Quotient.mk (Skein.FramedLink.isotopySetoid I M) K'' := by
  obtain ⟨g, hg, hint⟩ := Canon.exists_inward_family (I := I)
    (L.isCompact_image.union L'.isCompact_image)
  have hgd := hg.contMDiff_apply 1
  have h₁ : Disjoint (L.map hgd (hg.injective 1) (hg.immersed 1)).image
      (L'.map hgd (hg.injective 1) (hg.immersed 1)).image := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
    exact (Set.disjoint_image_iff (hg.injective 1)).2 h
  have hiL : IsInterior (L.map hgd (hg.injective 1) (hg.immersed 1)) := fun x hx => by
    rw [Canon.FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hint 1 one_ne_zero y (.inl hy)
  have hiL' : IsInterior (L'.map hgd (hg.injective 1) (hg.immersed 1)) := fun x hx => by
    rw [Canon.FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hint 1 one_ne_zero y (.inr hy)
  obtain ⟨U, U', hU, hU', hLU, hLU', hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (Canon.FramedLink.isCompact_image _) (Canon.FramedLink.isCompact_image _) h₁
  obtain ⟨K, hK, hKU⟩ := exists_isThickening hiL hU hLU
  obtain ⟨K', hK', hKU'⟩ := exists_isThickening hiL' hU' hLU'
  have hKK' := hd.mono hKU hKU'
  obtain ⟨hi, hu⟩ := isInterior_union_and_linkClass_eq hK hK' hKK' h₁
    (Skein.FramedLink.coe_union hKK')
  refine ⟨K, K', K.union K', hKK', Skein.FramedLink.coe_union hKK', ?_, ?_, ?_⟩
  · rw [← hK.linkClass_eq, ← linkClassEquiv_mk o hE hiL]
    exact congrArg _ (Quotient.sound (hg.isIsotopic_map L))
  · rw [← hK'.linkClass_eq, ← linkClassEquiv_mk o hE hiL']
    exact congrArg _ (Quotient.sound (hg.isIsotopic_map L'))
  · rw [← hu, ← linkClassEquiv_mk o hE hi]
    refine congrArg _ (Quotient.sound ((hg.isIsotopic_map (L.union L' h)).trans _ _ _
      (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)))
    show Fin.append (fun i t => tangentMap I I (g 1) (L.band i t))
        (fun i t => tangentMap I I (g 1) (L'.band i t)) i t =
      tangentMap I I (g 1) (Fin.append L.band L'.band i t)
    induction i using Fin.addCases <;> simp

variable [SecondCountableTopology M] {ε : Canon.FramedLink I M → ℤˣ}
  {s : Skein.FramedLink I M → ℤˣ}

/-- **The two notions of a multiplicative sign agree** for functions with the same values. -/
theorem isFlipSign_iff_of_sameValues (h : SameValues o hE ε s) :
    Canon.Skein.IsFlipSign o.toOther ε ↔ SkeinSign.IsSignFunction o s := by
  constructor
  · intro hε
    have hi : ∀ K K', K.IsotopicB K' → s K = s K' := fun K K' hK => by
      obtain ⟨L, hL⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K
      rw [← h L K hL, ← h L K' (hL.trans (Quotient.sound hK))]
    have ht : ∀ K K₀ K₁, Skein.IsSkeinTriple o K K₀ K₁ → s K₀ = -s K ∧ s K₁ = -s K :=
      fun K K₀ K₁ hK => by
        obtain ⟨L, hL⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K
        obtain ⟨LA, hA⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K₀
        obtain ⟨LB, hB⟩ := exists_linkClassEquiv_mk (o := o) (hE := hE) K₁
        obtain ⟨L', LA', LB', e₁, e₂, e₃, ht⟩ :=
          (isKauffmanTriple_iff o hE _ _ _).2 ⟨K, K₀, K₁, hL.symm, hA.symm, hB.symm, hK⟩
        rw [← h L' K (e₁ ▸ hL), ← h LA' K₀ (e₂ ▸ hA), ← h LB' K₁ (e₃ ▸ hB)]
        exact hε.flip ht
    have hu : ∀ K K' K'' : Skein.FramedLink I M, Disjoint (K : Set M) (K' : Set M) →
        (K'' : Set M) = (K : Set M) ∪ (K' : Set M) → s K'' = s K * s K' := fun K K' K'' hd hK => by
      obtain ⟨L, hL⟩ := exists_isThickening_left K
      obtain ⟨L', hL'⟩ := exists_isThickening_left K'
      have hd' := hd.mono hL.image_subset hL'.image_subset
      obtain ⟨hi, hu⟩ := isInterior_union_and_linkClass_eq hL hL' hd hd' hK
      rw [← h L K ((linkClassEquiv_mk o hE hL.isInterior).trans hL.linkClass_eq),
        ← h L' K' ((linkClassEquiv_mk o hE hL'.isInterior).trans hL'.linkClass_eq),
        ← h _ K'' ((linkClassEquiv_mk o hE hi).trans hu), hε.union]
    exact ⟨hi, ht, fun K K' hK => SkeinSign.eq_of_isTrivialUnion hi ht hu hK, hu⟩
  · intro hs
    refine ⟨fun {L L'} hL => ?_, fun {L LA LB} hL => ?_, fun L L' hd => ?_⟩
    · obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
      rw [h L K hK.symm, h L' K ((congrArg _ (Quotient.sound hL).symm).trans hK.symm)]
    · obtain ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩ :=
        (isKauffmanTriple_iff o hE _ _ _).1 ⟨L, LA, LB, rfl, rfl, rfl, hL⟩
      rw [h L K hK.symm, h LA K₀ hK₀.symm, h LB K₁ hK₁.symm]
      exact hs.eq_neg_of_smoothing K K₀ K₁ ht
    · obtain ⟨K, K', K'', hKd, hu, hK, hK', hK''⟩ :=
        exists_official_union (o := o) (hE := hE) L L' hd
      rw [h L K hK, h L' K' hK', h _ K'' hK'', hs.eq_mul_of_union K K' K'' hKd hu]

variable (o hE)

/-- **The multiplicative signs of the proofs** are the functions with the values of an official sign
function. -/
theorem isFlipSign_iff_exists (ε : Canon.FramedLink I M → ℤˣ) :
    Canon.Skein.IsFlipSign o.toOther ε ↔
      ∃ s, SkeinSign.IsSignFunction o s ∧ SameValues o hE ε s := by
  refine ⟨fun hε => ?_, fun ⟨s, hs, h⟩ => (isFlipSign_iff_of_sameValues h).2 hs⟩
  obtain ⟨s, h⟩ := exists_sameValues (o := o) (hE := hE) fun L L' => hε.isotopic (L := L) (L' := L')
  exact ⟨s, (isFlipSign_iff_of_sameValues h).1 hε, h⟩

/-- **The official sign functions** are the functions with the values of a multiplicative sign of
the proofs. -/
theorem isSignFunction_iff_exists_isFlipSign (s : Skein.FramedLink I M → ℤˣ) :
    SkeinSign.IsSignFunction o s ↔
      ∃ ε, Canon.Skein.IsFlipSign o.toOther ε ∧ SameValues o hE ε s := by
  refine ⟨fun hs => ?_, fun ⟨ε, hε, h⟩ => (isFlipSign_iff_of_sameValues h).1 hε⟩
  obtain ⟨ε, h⟩ := exists_sameValues_official (o := o) (hE := hE) hs.eq_of_isotopic
  exact ⟨ε, (isFlipSign_iff_of_sameValues h).2 hs, h⟩

/-- In a connected manifold the multiplicative signs of the proofs are the functions with the values
of the sign given by a spin structure. -/
theorem isFlipSign_iff_exists_isBarrettSign [ConnectedSpace M] (ε : Canon.FramedLink I M → ℤˣ) :
    Canon.Skein.IsFlipSign o.toOther ε ↔
      ∃ s, SkeinSign.IsBarrettSign o s ∧ SameValues o hE ε s := by
  simp only [isFlipSign_iff_exists o hE, SkeinSign.isBarrettSign_iff hE.symm]

end Published2.Links.Skein
