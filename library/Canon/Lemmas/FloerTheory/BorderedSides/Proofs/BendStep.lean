/-
Placed diagrams at bends of their sides.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendCarried
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendClear
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendExtension
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendPlaced
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendSurface

/-!
# Placed diagrams at bends

A diagram placed at a side gives, at every bend of the side, a placed diagram which stabilises
the diagram with half the chart: the bend is moved into an open piece in the region of the
basepoint, the surface of the moved bend carries the stabilised diagram, and the move carries it
back.  Exact placements give exact ones, above the side in the chart of the bend and below it in
that chart turned over.  Along chains of bends this gives chains of stabilisations.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_baseStabilisation_of_isBend`: one bend.
* `FloerTheory.BorderedSides.IsPlaced.exists_baseStabilisations_of_bends`: chains of bends.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable BorderedFloer
  Sutured.EndFlow FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → Y} {U V : Set P} {e : H.Surface → P}
  {ψ : OpenPartialHomeomorph P Space} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] {f : OpenPartialHomeomorph H.Surface S} {q : H.Surface}
  {a b : Circle → S} {e' : S → P}

omit [IsManifold (𝓡∂ 3) ∞ Y] in
/-- **The stabilised diagram is exact at the bend** when the diagram is at the side. -/
theorem IsExact.stabilised (hι : IsInteriorModel (n := 3) ι) (hx : IsExact H ι U e)
    (he : Topology.IsEmbedding e) (hr : range e = frontier U)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P) (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U))
    (hcurve : ∀ x ∈ H.alphaSet ∪ H.betaSet, e x ∉ ψ.source)
    (hf : IsCrossMap H f q a b) (he' : Topology.IsEmbedding e') (hr' : range e' = frontier V)
    (ha : ∀ u, e' (a u) = ψ.symm (BendLevel.ovalLoop 1 1 u))
    (hb : ∀ u, e' (b u) = ψ.symm (BendLevel.ovalLoop (-1) 2 u))
    (hfix : ∀ x, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → e' (f x) = e x) :
    IsExact hf.stabilised ι V e' := by
  have hlev : ∀ x ∈ ψ.source, (x ∈ range e ↔ flat 1 (-1) (ψ x) = 0) ∧
      (x ∈ range e' ↔ height 1 (-1) 0 (ψ x) = 0) := fun x hxs => by
    rw [hr, hr']
    exact mem_frontier_levels hψ hin hxs
  have hrr : ∀ x ∉ ψ.source, x ∈ range e' ↔ x ∈ range e := fun x hxs => by
    rw [hr, hr']
    exact mem_frontier_iff_out hball hin hout fun h => absurd h hxs
  refine ⟨?_, ?_⟩
  · refine extendsKilled_bend (A := Uᶜ) (B := Vᶜ) (f := f) (b := b)
      (C := fun j => range (H.beta j)) hball
      (fun x hxs => by rw [mem_compl_iff, (hin x hxs).1, not_lt])
      (fun x hxs => by rw [mem_compl_iff, (hin x hxs).2, not_lt])
      (fun x hxs => not_congr (hout x hxs)) he he' (fun x hxs => (hlev x hxs).1)
      (fun x hxs => (hlev x hxs).2) hrr hfix
      (fun j t ht => hcurve t (Or.inr (mem_iUnion.2 ⟨j, ht⟩))) (fun j => ⟨j.succ, ?_⟩) hb
      ⟨0, ?_⟩ hx.beta_extends
    · simp only [Fin.cons_succ, range_comp, subset_refl]
    · simp only [Fin.cons_zero, subset_refl]
  -- below, the chart turned over
  have hι' := hι.isOpenEmbedding
  have : Nonempty P := ⟨e H.puncture⟩
  set σ := hι'.toOpenPartialHomeomorph ι
  set χ : OpenPartialHomeomorph Y Space :=
    (σ.symm.trans ψ).trans sideFlip.toOpenPartialHomeomorph
  have hσ : ∀ x, σ.symm (ι x) = x := fun x => σ.left_inv (by simp [σ])
  have hsrc : ∀ x, ι x ∈ χ.source ↔ x ∈ ψ.source := fun x => by simp [χ, σ, hσ]
  have hsrc' : ∀ y ∈ χ.source, ∃ x ∈ ψ.source, ι x = y := fun y hy => by
    obtain ⟨x, rfl⟩ : y ∈ range ι := by
      simpa [σ] using hy.1.1
    exact ⟨x, (hsrc x).1 hy, rfl⟩
  have hval : ∀ x, χ (ι x) = sideFlip (ψ x) := fun x => by simp [χ, hσ]
  have hinv : ∀ p, χ.symm p = ι (ψ.symm (sideFlip p)) := fun p => rfl
  have hlow : ∀ (A : Set P) (x : P), ι x ∈ lowerBody ι A ↔ x ∈ closure A := fun A x => by
    rw [lowerBody, mem_compl_iff, hι'.injective.mem_set_image, mem_compl_iff, not_not]
  have hlow' : ∀ (A : Set P), ∀ y ∉ range ι, y ∈ lowerBody ι A := fun A y hy ⟨x, _, hxy⟩ =>
    hy ⟨x, hxy⟩
  refine extendsKilled_bend (A := lowerBody ι U) (B := lowerBody ι V) (χ := χ) (f := f) (b := a)
    (C := fun i => range (H.alpha i)) ?_ ?_ ?_ ?_ (hι'.isEmbedding.comp he)
    (hι'.isEmbedding.comp he') ?_ ?_ ?_ ?_ ?_ (fun i => ⟨i.succ, ?_⟩) ?_ ⟨0, ?_⟩ hx.alpha_extends
  · intro p hp
    have hp' : sideFlip p ∈ ψ.target := hball (mem_closedBall_zero_iff.2
      ((sideFlip_spec p).1.trans_le (mem_closedBall_zero_iff.1 hp)))
    have h : ι (ψ.symm (sideFlip p)) ∈ χ.source := (hsrc _).2 (ψ.map_target hp')
    have := χ.map_source h
    rwa [hval, ψ.right_inv hp', show sideFlip (sideFlip p) = p from
      sideFlip.left_inv p] at this
  · intro y hy
    obtain ⟨x, hx', rfl⟩ := hsrc' y hy
    rw [hlow, hval, (sideFlip_spec _).2.1, neg_nonneg,
      mem_closure_iff_nonpos hψ (contDiff_flat 1 (-1)) (fun p _ => fderiv_flat_ne_zero p)
        (fun z hz => (hin z hz).1) hx']
  · intro y hy
    obtain ⟨x, hx', rfl⟩ := hsrc' y hy
    rw [hlow, hval, (sideFlip_spec _).2.2, neg_nonneg,
      mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0) (fun p hp => fderiv_height_ne_zero hp)
        (fun z hz => (hin z hz).2) hx']
  · intro y hy
    by_cases hyι : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyι
      rw [hlow, hlow]
      exact mem_closure_iff_out hball hin hout fun h => hy ((hsrc x).2 h)
    · exact iff_of_true (hlow' _ y hyι) (hlow' _ y hyι)
  · intro y hy
    obtain ⟨x, hx', rfl⟩ := hsrc' y hy
    rw [range_comp, hι'.injective.mem_set_image, (hlev x hx').1, hval, (sideFlip_spec _).2.1,
      neg_eq_zero]
  · intro y hy
    obtain ⟨x, hx', rfl⟩ := hsrc' y hy
    rw [range_comp, hι'.injective.mem_set_image, (hlev x hx').2, hval, (sideFlip_spec _).2.2,
      neg_eq_zero]
  · intro y hy
    by_cases hyι : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyι
      rw [range_comp, range_comp, hι'.injective.mem_set_image, hι'.injective.mem_set_image]
      exact hrr x fun h => hy ((hsrc x).2 h)
    · exact iff_of_false (fun ⟨s, hs⟩ => hyι ⟨_, hs⟩) fun ⟨s, hs⟩ => hyι ⟨_, hs⟩
  · intro x hx'
    refine congrArg ι (hfix x fun hs => ?_)
    have := hx' ((hsrc _).2 hs)
    rwa [comp_apply, hval, (sideFlip_spec _).1] at this
  · exact fun i t ht hs => hcurve t (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ht⟩))))
      ((hsrc _).1 hs)
  · simp only [Fin.cons_succ, range_comp, subset_refl]
  · intro u
    rw [hinv, comp_apply, ha, sideFlip_ovalLoop]
  · simp only [Fin.cons_zero, subset_refl]

variable [CompactSpace Y]

/-- **A placed diagram at a bend of its side**: a stabilisation of the diagram with half the chart
is placed there, exactly if the diagram is placed exactly. -/
theorem IsPlaced.exists_baseStabilisation_of_isBend (hι : IsInteriorModel (n := 3) ι)
    (hφ : range φ ⊆ (𝓡∂ 3).boundary Y) (h : IsPlaced H o φ ι U e) (hU : IsLocallyFlat U)
    (hUV : IsBend U V) :
    ∃ (H' : AnalyticBorderedDiagram Z) (e' : H'.Surface → P),
      Nonempty (BaseStabilisation (BorderedSides.shrunk H) H') ∧ IsPlaced H' o φ ι V e' ∧
      (IsExact H ι U e → IsExact H' ι V e') := by
  obtain ⟨W, hWo, hWn, hWb, hWc, hWd⟩ := exists_openPiece H
  obtain ⟨V', ψ, hψ, hball, hin, hout, hW, hmov⟩ :=
    exists_clearBend h.isEmbedding h.range_eq hU hUV hWo hWn
  obtain ⟨S, _, _, _, _, e', f, q, a, b, hf, he', hsm, himm, hr', hco, -, ha, hb, hfix⟩ :=
    h.exists_bendSurface hι hU hψ hball hin hout fun x hx =>
      ⟨hWb (hW x hx), disjoint_left.1 hWd (hW x hx)⟩
  have hchart : ∀ x, e x ∈ ψ.source → x ∉ (BorderedSides.shrunk H).endChart.source :=
    fun x hx hs => disjoint_left.1 hWd (hW x hx) (image_mono
      ((ball_subset_closedBall).trans (closedBall_subset_closedBall (by norm_num)))
      ((H.shrunkChart_source half_mem_Ioc).subset hs))
  have hpl : IsPlaced hf.stabilised o φ ι V' e' := h.shrunk.stabilised hι hφ hψ hball hin hout
    (fun x hx => ⟨hWb (hW x hx), hchart x hx⟩) hf he' hsm himm hr' hco ha hb
    fun x hx => (hfix x fun hs => absurd hs hx).2
  obtain ⟨e'', hpl', hex⟩ := hpl.exists_of_isCompactlyMovable hι hφ hmov
  exact ⟨_, e'', ⟨hf.baseStabilisation⟩, hpl', fun hx => hex (IsExact.stabilised
    (H := BorderedSides.shrunk H) hι ⟨hx.beta_extends, hx.alpha_extends⟩ h.isEmbedding h.range_eq
    hψ hball hin hout (fun x hx hs => disjoint_left.1 hWc (hW x hs) hx) hf he' hr' ha hb
    fun x hx => (hfix x hx).2)⟩

/-- **Placed diagrams along chains of bends**: chains of stabilisations of diagrams with half the
chart, which keep exactness, the angles and provincial admissibility. -/
theorem IsPlaced.exists_baseStabilisations_of_bends (hι : IsInteriorModel (n := 3) ι)
    (hφ : range φ ⊆ (𝓡∂ 3).boundary Y) (h : IsPlaced H o φ ι U e) (hU : IsLocallyFlat U)
    (hUV : Relation.ReflTransGen IsBend U V) :
    ∃ (H' : AnalyticBorderedDiagram Z) (e' : H'.Surface → P),
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (BorderedSides.shrunk A) B))
        H H' ∧
      IsPlaced H' o φ ι V e' ∧ (IsExact H ι U e → IsExact H' ι V e') ∧ H'.angle = H.angle ∧
      (H.IsProvinciallyAdmissible → H'.IsProvinciallyAdmissible) := by
  suffices IsLocallyFlat V ∧ ∃ (H' : AnalyticBorderedDiagram Z) (e' : H'.Surface → P),
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (BorderedSides.shrunk A) B))
        H H' ∧
      IsPlaced H' o φ ι V e' ∧ (IsExact H ι U e → IsExact H' ι V e') ∧ H'.angle = H.angle ∧
      (H.IsProvinciallyAdmissible → H'.IsProvinciallyAdmissible) from this.2
  induction hUV with
  | refl => exact ⟨hU, H, e, .refl, h, id, rfl, id⟩
  | tail _ hbend ih =>
    obtain ⟨hM, H₁, e₁, hchain, hpl, hex, hang, hadm⟩ := ih
    refine ⟨hM.of_isBend hbend, ?_⟩
    obtain ⟨H₂, e₂, hst, hpl₂, hex₂⟩ := hpl.exists_baseStabilisation_of_isBend hι hφ hM hbend
    obtain ⟨s⟩ := hst
    exact ⟨H₂, e₂, hchain.tail ⟨s⟩, hpl₂, hex₂ ∘ hex, s.angle_eq.trans hang,
      fun hH => isProvinciallyAdmissible_of_baseStabilisation s
        (isProvinciallyAdmissible_shrunk H₁ (hadm hH))⟩

end FloerTheory.BorderedSides

end
