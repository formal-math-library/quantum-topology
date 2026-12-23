/-
The contact class vanishes when a null knot lies in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.InnerPage
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.MovedRing
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.NullTubes
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PartedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PartedModel
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.Ring
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.BookFreePage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OneSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TwistPage

/-!
# Null knots in a page

Let a knot in a page of an open book cross one strip of the page once, and bound a disc off itself
when it is pushed off the page.  A neighbourhood of the knot in the page is the same as in a model,
another open book of the manifold, which has diagrams without a generator on this part of the page.
So the classes of the distinguished generators vanish.

## Main definitions

* `FurtherProofs.ContactClass.HasNullKnot o T ρ δ F w`: the open book has such a knot.

## Main results

* `FurtherProofs.ContactClass.HasNullKnot.ae_exists_related`: the diagrams of the model.
* `FurtherProofs.ContactClass.HasNullKnot.hasNullClass`: the classes vanish.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ c : ℝ} {F : Fin d → ℝ × ℝ → M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The open book with the strips `F` has a *null knot in the page* of `w`: the knot crosses one
strip once, and it bounds a disc off itself when it is pushed off the page. -/
structure HasNullKnot (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) : Prop where
  /-- The open book has strips. -/
  isStripBook : IsStripBook o T ρ δ F
  /-- The point lies in the page of the strips. -/
  mem_openPage : w ∈ openPage L ρ
  /-- The point does not lie in the strips. -/
  notMem_strip : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The knot and the field along which it is pushed. -/
  exists_knot : ∃ (K : Knot.Link (𝓡 3) M 1) (i : Fin d) (N : (x : M) → TangentSpace (𝓡 3) x),
    range (K 0) ⊆ openPage L ρ ∧
    (∀ j ≠ i, Disjoint (range (K 0)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ range (K 0) ↔ p.1 = 1 / 2) ∧
    (∀ x ∈ range (K 0),
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (N x))).im) ∧ IsNullField K N

/-- **Diagrams with a common inner page.**  If two open books have a common inner page about one
strip, then the distinguished generator of the first one has a point at the middle of the strip, and
the diagrams are related by every relation that follows the page. -/
theorem IsBookGenerator.related_of_isCommonPiece {w : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H : ℝ → M ≃ₜ M}
    {x : v.diagram.Generator} (hx : IsBookGenerator T ρ δ F H c v.diagram x)
    (h : IsStripBook o T ρ δ F) {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ' : M → ℂ}
    {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M} (h' : IsStripBook o T' ρ' δ' F') {i : Fin d} {Q A : Set M}
    {σ : ℝ → ℝ} (hQ : IsInnerPage L ρ (fun j => contactStrip c (F j)) (fun _ : Unit => i)
      (fun _ => σ) Q)
    (hA : IsCommonPiece L ρ L' ρ' A) (hQA : closure Q ⊆ A) (hw : w ∈ Q)
    (hv' : v'.diagram.upperBody = {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im})
    (hfree : HasFreePage v'.diagram Q fun _ : Unit => innerStrip (contactStrip c (F i)) σ)
    (hH : IsContactDiagram.IsPageTurn L ρ H) :
    x ∈ middles v.diagram (fun _ : Unit => innerStrip (contactStrip c (F i)) σ) ∧
      ∀ R : FloerVertex (reversedBased o w) Flavour.hat s →
          FloerVertex (reversedBased o w) Flavour.hat s → Prop,
        FollowsPage Q (fun _ : Unit => innerStrip (contactStrip c (F i)) σ) R → R v v' := by
  obtain ⟨e, p, hD, hp, hpe⟩ := hx
  have h1 := hD.hasFreePage h.isOpenBook hH (hQ.comp_equiv e) (v.inclusion_basepoint ▸ hw)
  have h2 : HasFreePage v.diagram Q fun _ : Unit => innerStrip (contactStrip c (F i)) σ := by
    simpa using h1
  refine ⟨fun _ => ⟨p (e.symm i), ?_, (hpe _).trans ?_⟩, fun R hR => hR.of_isCommonPiece h2 hfree
    h.isOpenBook.1 h.apply_tube h'.isOpenBook.1 h'.apply_tube hD.upperBody_eq hv' hA hQA⟩
  · rw [← hp, SymmetricProductSpace.mem_points_mk]
    exact ⟨_, rfl⟩
  · rw [e.apply_symm_apply]
    exact (innerStrip_half hD.abs_lt _ (hQ.isStripChange ()).apply_half).symm

/-- **Null knots in a page.**  At almost every height the diagrams of the open book are related to
diagrams without a generator through the middle of the strip that the knot crosses, by every
relation that follows a page about this strip. -/
theorem HasNullKnot.ae_exists_related {w : M} (hN : HasNullKnot o T ρ δ F w) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ (s : Manifold.VectorFieldClass (𝓡 3) M)
      (v : FloerVertex (reversedBased o w) Flavour.hat s) (H : ℝ → M ≃ₜ M)
      (x : v.diagram.Generator),
      IsContactDiagram.IsPageTurn L ρ H → IsBookGenerator T ρ δ F H c v.diagram x →
        ∃ (v' : FloerVertex (reversedBased o w) Flavour.hat s) (Q : Set M) (G : Unit → ℂ → M),
          x ∈ middles v.diagram G ∧ middles v'.diagram G = ∅ ∧
          ∀ R : FloerVertex (reversedBased o w) Flavour.hat s →
            FloerVertex (reversedBased o w) Flavour.hat s → Prop, FollowsPage Q G R → R v v' := by
  obtain ⟨h, hw, hwF, K, i, N, hK, hi, hKF, hN, hNK⟩ := hN
  obtain ⟨n', d', L', T', ρ', δ', F', H', i₀, i₁, w', K', N', hB', hH', hP, hw', hwF', hK', hi',
    hKF', hN', hNK'⟩ := h.exists_isParted
  filter_upwards [hB'.ae_exists_parted hH' hP hw' hwF'] with c hc hc4 s v H x hH hx
  -- the neighbourhoods of the two knots in the pages correspond
  have hs : crossTime c ∈ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo (by norm_num) (by norm_num) (crossTime_mem hc4)
  obtain ⟨Λ, hΛ, rfl⟩ := h.exists_isPageRing hw hwF hK hi hKF hN hNK hs
  obtain ⟨Λ', hΛ', rfl⟩ := hB'.exists_isPageRing hw' hwF' hK' hi' hKF' hN' hNK' hs
  obtain ⟨Ψ, hΨ, hΨΛ⟩ := exists_diffeomorph_of_isNullTube hΛ.toIsNullTube hΛ'.toIsNullTube
  have hΨw := hΨΛ.self_of_nhds π
  obtain ⟨Q, A, σ, hQ, hQ', hA, hQA, hwQ, hG⟩ :=
    hΛ.exists_isInnerPage h (hB'.mapDiffeo Ψ hΨ) hc4 (hΛ'.of_diffeomorph hΛ.toIsNullTube hΨΛ)
  -- the diagram of the model is moved
  obtain ⟨D, hDw, hDb, hDa, hDQ, hDm⟩ :=
    hc hc4 (Ψ ⁻¹' Q) σ (IsInnerPage.preimage hQ') (by rwa [mem_preimage, hΨw])
  let e : BasedDiffeomorphism (reversedBased o (Λ' (π, 0))) (reversedBased o (Λ (π, 0))) :=
    ⟨Ψ, fun x => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hΨ x), hΨw⟩
  let D' : AnalyticDiagram (-o) := carriedDiagram e D
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (D := D')
  have hDa' : D'.IsAdmissible := by
    have h1 := Manifold3.IsAdmissibleDiagram.image Ψ.toHomeomorph.isEmbedding hDa
    have h2 : D'.lowerBody ∩ D'.upperBody = Ψ '' (D.lowerBody ∩ D.upperBody) :=
      (image_inter Ψ.injective).symm
    rw [AnalyticDiagram.IsAdmissible, h2]
    rw [image_singleton] at h1
    exact h1
  let v' : FloerVertex (reversedBased o (Λ (π, 0))) Flavour.hat s :=
    ⟨D', J, (congrArg Ψ hDw).trans hΨw, ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
      AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hDa' s⟩, hJ⟩
  have hfree : HasFreePage v'.diagram Q fun _ : Unit => innerStrip (contactStrip c (F i)) σ := by
    have h1 := (HasFreePage.carried (d := e) hDQ).congr fun _ : Unit => hG
    rwa [show e.toDiffeomorph '' (Ψ ⁻¹' Q) = Q from image_preimage_eq Q Ψ.surjective] at h1
  obtain ⟨hxG, hR⟩ := hx.related_of_isCommonPiece h (hB'.mapDiffeo Ψ hΨ) (v' := v') hQ hA hQA hwQ
    ((congrArg (Ψ '' ·) hDb).trans ((Ψ.toEquiv.image_eq_preimage_symm _).trans
      (Set.ext fun q => or_congr (mem_iUnion_range_mapDiffeo Ψ q).symm Iff.rfl))) hfree hH
  refine ⟨v', Q, _, hxG, Eq.trans (Set.ext fun x => forall_congr' fun k => ?_)
    ((middles_carried (d := e) D).trans hDm), hR⟩
  exact exists_congr fun p => and_congr Iff.rfl (iff_of_eq (congrArg (D'.inclusion p = ·)
    (hG (show (1 / 2 : ℂ) ∈ closedStrip by norm_num [closedStrip]))))

/-- **Null knots and classes.**  A null knot in the page makes the classes of the distinguished
generators vanish. -/
theorem HasNullKnot.hasNullClass {w : M} (h : HasNullKnot o T ρ δ F w) :
    HasNullClass o T ρ δ F w := by
  filter_upwards [h.ae_exists_related] with c hc hc4 s v H x hH hx y hy
  obtain ⟨v', Q, G, hxG, hm, hR⟩ := hc hc4 s v H x hH hx
  refine (hR _ followsPage).1.eq_zero (fun y hy => hy.eq_zero ?_)
    (hy.mono (singleton_subset_iff.2 hxG))
  rw [hm]
  exact empty_disjoint _

end FurtherProofs.ContactClass
