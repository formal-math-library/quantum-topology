/-
The handles of index at most one and at least three follow a map of the levels.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Cap.Glue
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Cap.Rank
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Extending
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Half
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LevelIsotopy
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.AxisTubes
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.CutSublevel

/-!
# Caps of rigidity

Below a cut with exactly the zeros of index at most one below it, as above one with exactly those
of index at most two below it, lies a model one-handlebody whose number of handles is read off
its boundary.  So, if maps of the boundaries of the models extend, every map of levels extends as
a product map over the lower sides, and a product map of the large sides extends to the whole
manifolds.

## Main results

* `HandleCalculus.exists_isProductMap_low`: the product map below the field nodes;
* `HandleCalculus.exists_diffeomorph_of_isProductMap`: the diffeomorphism.
-/

noncomputable section

open Set Filter Function Canon Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M'] [T2Space M']
  [CompactSpace M'] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {b : M → ℝ}
  {f' : M' → ℝ} {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {b' : M' → ℝ}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {j : Y → M} {j' : Y → M'}

omit [CompactSpace M] in
/-- A parametrised level over the image of a model is a copy of its boundary. -/
theorem IsCutParam.nonempty_homeomorph_frontier (H : IsCutParam X φ b j) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin 4) → M}
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) (hgim : g '' Trisection.model k = {x | b x ≤ 0}) :
    Nonempty (frontier (Trisection.model k) ≃ₜ Y) := by
  obtain ⟨P, hP, hPg⟩ := exists_partialDiffeomorph_of_model hg hgi
  obtain ⟨hlev, -⟩ := exists_modelCollar H hg hgi hgim P hP hPg
  have hfr : ∀ q, q ∈ frontier (Trisection.model k) ↔
      q ∈ Trisection.model k ∧ b (g q) = 0 := fun q => by
    rw [Model.frontier_model]
    exact ⟨fun h => ⟨Model.mem_model_iff.2 h.le, (hlev q (Model.mem_model_iff.2 h.le)).2.2 h⟩,
      fun h => (hlev q h.1).2.1 h.2⟩
  have : CompactSpace (frontier (Trisection.model k)) := isCompact_iff_compactSpace.1
    ((Model.isCompact_model k).of_isClosed_subset isClosed_frontier
      fun q hq => ((hfr q).1 hq).1)
  let F : frontier (Trisection.model k) → range j := fun q =>
    ⟨g q, by rw [H.range_eq]; exact ((hfr q).1 q.2).2⟩
  have hF : Bijective F := by
    refine ⟨fun p q e => Subtype.ext (hgi ((hfr p).1 p.2).1 ((hfr q).1 q.2).1
      (congrArg Subtype.val e)), ?_⟩
    rintro ⟨x, hx⟩
    rw [H.range_eq] at hx
    obtain ⟨q, hq, rfl⟩ := hgim.symm.subset (show b x ≤ 0 from (show b x = 0 from hx).le)
    exact ⟨⟨q, (hfr q).2 ⟨hq, hx⟩⟩, rfl⟩
  have hFc : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact ContinuousOn.comp_continuous
      (fun q hq => (hg ⟨q, hq⟩).contMDiffAt.continuousAt.continuousWithinAt)
      continuous_subtype_val fun q => ((hfr q).1 q.2).1
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) hFc).trans
    (H.contMDiff.continuous.isClosedEmbedding H.injective).isEmbedding.toHomeomorph.symm⟩

/-- **Maps of levels extend below field nodes.** -/
theorem exists_isProductMap_low [ConnectedSpace M] [ConnectedSpace M']
    (hLP : BoundaryMapsExtend) (o : Manifold.Orientation (𝓡 4) M)
    (o' : Manifold.Orientation (𝓡 4) M') {N : Node M} {N' : Node M'}
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N)
    (hf' : IsMorseFunction (𝓡 4) f') (hX' : IsPseudoGradient f' X')
    (hN' : IsFieldNode X' φ' N') (hj : IsCutParam X φ N.cut j)
    (hj' : IsCutParam X' φ' N'.cut j') :
    ∃ F, IsProductMap φ N.cut φ' N'.cut F ∧ ∀ y, F (j y) = j' y := by
  obtain ⟨k, g, hg, hgi, hgim⟩ := Trisect.exists_model_image_of_isFlowCut o.toOther hf hX
    hN.isLinearZero hN.isFlowCut hN.neg_iff
  obtain ⟨l, g', hg', hgi', hgim'⟩ := Trisect.exists_model_image_of_isFlowCut o'.toOther hf' hX'
    hN'.isLinearZero hN'.isFlowCut hN'.neg_iff
  obtain ⟨e⟩ := hj.nonempty_homeomorph_frontier hg hgi hgim
  obtain ⟨e'⟩ := hj'.nonempty_homeomorph_frontier hg' hgi' hgim'
  obtain rfl := Model.eq_of_homeomorph_frontier (e.trans e'.symm)
  exact exists_isProductMap_of_models hj hj' hg hgi hgim hg' hgi' hgim' (hLP k Y)

omit [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] in
/-- A parametrised level followed by a product map is one of the level of the target. -/
theorem IsCutParam.map {F : M → M'} (H : IsCutParam X φ b j)
    (hF : IsProductMap φ b φ' b' F) (hφ' : IsFlowOf φ' X') (hb' : IsFlowCut X' b') :
    IsCutParam X' φ' b' (F ∘ j) := by
  refine ⟨hφ', hb', fun y => ?_, fun y z e => H.injective ?_, fun y => ?_, ?_⟩
  · exact (hF.isLocalDiffeomorphAt _ (H.apply_eq y).le).contMDiffAt.comp y (H.contMDiff y)
  · exact hF.injOn (H.apply_eq y).le (H.apply_eq z).le e
  · have hy := hF.isLocalDiffeomorphAt _ (H.apply_eq y).le
    rw [mfderiv_comp y (hy.contMDiffAt.mdifferentiableAt (by simp))
      ((H.contMDiff y).mdifferentiableAt (by simp))]
    exact (hy.mfderivToContinuousLinearEquiv (by simp)).injective.comp (H.injective_mfderiv y)
  · rw [range_comp, H.range_eq, hF.image_level]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- A parametrised level is one for the reversed flow and the negated cut. -/
theorem IsCutParam.reverse (H : IsCutParam X φ b j) :
    IsCutParam (fun x => -X x) (fun t => φ (-t)) (fun x => -b x) j :=
  ⟨H.isFlow.reverse, isFlowCut_neg H.isFlowCut, H.contMDiff, H.injective, H.injective_mfderiv,
    by rw [H.range_eq]; ext x; simp⟩

/-- **A product map of the sides of index at most two extends to a diffeomorphism.** -/
theorem exists_diffeomorph_of_isProductMap [ConnectedSpace M] [ConnectedSpace M']
    (hLP : BoundaryMapsExtend) (o : Manifold.Orientation (𝓡 4) M)
    (o' : Manifold.Orientation (𝓡 4) M') (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hb : IsFlowCut X b)
    (hneg : ∀ p i, IsLinearZero X p i → (b p < 0 ↔ i ≤ 2))
    (hf' : IsMorseFunction (𝓡 4) f') (hX' : IsPseudoGradient f' X') (hφ' : IsFlowOf φ' X')
    (hlin' : ∀ p, X' p = 0 → ∃ i, IsLinearZero X' p i) (hb' : IsFlowCut X' b')
    (hneg' : ∀ p i, IsLinearZero X' p i → (b' p < 0 ↔ i ≤ 2)) {F : M → M'}
    (hF : IsProductMap φ b φ' b' F) :
    ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', ∀ x, b x ≤ 0 → G x = F x := by
  obtain ⟨k, g, hg, hgi, hgim⟩ :=
    Trisect.exists_model_image_superlevel o.toOther hf hX hlin hb hneg
  obtain ⟨l, g', hg', hgi', hgim'⟩ :=
    Trisect.exists_model_image_superlevel o'.toOther hf' hX' hlin' hb' hneg'
  have hup : g '' Trisection.model k = {x | -b x ≤ 0} :=
    hgim.trans (Set.ext fun _ => (neg_nonpos (α := ℝ)).symm)
  have hup' : g' '' Trisection.model l = {x | -b' x ≤ 0} :=
    hgim'.trans (Set.ext fun _ => (neg_nonpos (α := ℝ)).symm)
  -- the level as a three-manifold
  have hZ : IsRegularZeroSet (𝓡 4) 3 (levelFun b 0) :=
    isRegularZeroSet_levelFun hb.contMDiff fun x hx h0 =>
      (hb.pos x hx).ne' (DFunLike.congr_fun h0 (X x))
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (zeroSet (levelFun b 0)) :=
    isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  have H : IsCutParam X φ b (Subtype.val : zeroSet (levelFun b 0) → M) :=
    ⟨hφ, hb, hZ.contMDiff_val, Subtype.val_injective, injective_mfderiv_val hZ,
      by ext x; simp [mem_zeroSet_levelFun]⟩
  have H' := H.map hF hφ' hb'
  obtain ⟨e⟩ := H.reverse.nonempty_homeomorph_frontier hg hgi hup
  obtain ⟨e'⟩ := H'.reverse.nonempty_homeomorph_frontier hg' hgi' hup'
  obtain rfl := Model.eq_of_homeomorph_frontier (e.trans e'.symm)
  obtain ⟨G, hG, hGj⟩ := exists_isProductMap_of_models H.reverse H'.reverse hg hgi hup hg' hgi'
    hup' (hLP k _)
  refine exists_diffeomorph_of_products hφ hb hF hG fun x hx => ?_
  exact hGj ⟨x, mem_zeroSet_levelFun.2 hx⟩

end HandleCalculus

end
