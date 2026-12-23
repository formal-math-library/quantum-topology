/-
The pieces of a cut clasper have their leaves where they should lie.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionAtlas
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionCharts

/-!
# The atlas of the pieces of a cut clasper

The parallel of a leaf that a piece takes over slides to its old place.  A new leaf bounds a disc in
the cut edge, and its core and that of the other new leaf there are the loops of the cut.

## Main results

* `FurtherTheorems.LMOFunctor.isCutAtlas_pieceChart`
-/

open Set Metric Clasper Canon.Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends (fun _ => false) χ) {K : Bool → Space → Space}
  (hK : IsEdgeCut K) (ha : (boxClasper h).IsAllowable)

/-- The parallel of an old leaf of a piece slides to its old place off the core. -/
theorem exists_slide {u : Fin nn} {i : Fin 3} {l : Fin nl}
    (hl : (ends (.inr (.inr (u, i)))).1 = (ends (.inl l)).1) :
    ∃ H : ℝ → Circle → M,
      ContinuousOn (fun p : ℝ × Circle => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ z : Circle, H 0 z = pieceChart hK ha (boxNode h u) (.inl i)
        (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      (∀ z : Circle, H 1 z = χ (.inl l) (0, ((101 / 100 : ℝ) : ℂ) * z)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ∃ q ∈ leafDomain, ¬(q.1 = 0 ∧ ‖q.2‖ = 1) ∧
        H t z = χ (.inl l) q := by
  have hn : ∀ z : Circle, ‖((101 / 100 : ℝ) : ℂ) * z‖ = 101 / 100 := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  have hb : ∀ z : Circle, ((0 : ℝ), ((101 / 100 : ℝ) : ℂ) * z) ∈ ModelBridge.backBody .leaf :=
    fun z => mem_backBody (by rw [hn]; norm_num) (hn z).le
  refine ⟨fun t z => χ (.inl l) (AffineMap.lineMap (ModelBridge.endMap (ModelBridge.leafBack
    (ModelBridge.planeChart.symm (0, ((101 / 100 : ℝ) : ℂ) * z))))
      ((0 : ℝ), ((101 / 100 : ℝ) : ℂ) * z) t), ?_, fun z => ?_, fun z => ?_, fun t ht z =>
        ⟨_, (lineMap_mem_leafDomain (hn z) ht).1, (lineMap_mem_leafDomain (hn z) ht).2, rfl⟩⟩
  · refine (h.1 (.inl l)).continuousOn.comp (Continuous.continuousOn ?_)
      fun p hp => (lineMap_mem_leafDomain (hn p.2) hp.1).1
    have hc : Continuous fun z : Circle => ((0 : ℝ), ((101 / 100 : ℝ) : ℂ) * z) := by fun_prop
    have hm : Continuous fun z : Circle => ModelBridge.endMap (ModelBridge.leafBack
        (ModelBridge.planeChart.symm (0, ((101 / 100 : ℝ) : ℂ) * z))) :=
      ModelBridge.contDiff_endMap.continuous.comp
        ((ModelBridge.backModel.contDiffOn_bodyMap .leaf).continuousOn.comp_continuous hc hb)
    exact (hm.comp continuous_snd).lineMap (hc.comp continuous_snd) continuous_fst
  · exact (congrArg (χ (.inl l)) (AffineMap.lineMap_apply_zero _ _)).trans
      (pieceChart_old h hK ha hl (by rw [hn]; norm_num) (hn z).le).symm
  · exact congrArg (χ (.inl l)) (AffineMap.lineMap_apply_one _ _)

/-- A new leaf of a piece bounds a disc in its edge off the cores of all leaves of the pieces but
those two on the edge. -/
theorem exists_disc {a b : Fin nn × Fin 3} (hab : a ≠ b)
    (he : (ends (.inr (.inr a))).1 = (ends (.inr (.inr b))).1) :
    ∃ d : C(closedBall (0 : ℂ) 1, M),
      (∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ =
        pieceChart hK ha (boxNode h a.1) (.inl a.2) (0, (z : ℂ))) ∧
      (∀ w, d w ∈ ⋃ c, χ c '' chartDomain c) ∧
      ∀ s : Fin nn × Fin 3, s ≠ a → s ≠ b → ∀ w (z : Circle),
        d w ≠ pieceChart hK ha (boxNode h s.1) (.inl s.2) (0, (z : ℂ)) := by
  have hne : (.inr (.inr a) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ≠ .inr (.inr b) := by
    simpa using hab
  have hc : (boxClasper h).IsCutEnd (ends (.inr (.inr a))) := (isCutEnd_iff h hne he).2 rfl
  -- the plane of a leaf in its box
  let f : Bool → ℂ → Space := fun t w =>
    !₂[w.re, (if t then -w.im else w.im) / ModelBridge.breadth, 0]
  have hf : ∀ t, Continuous (f t) := fun t => by
    cases t <;> exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  have hb : ModelBridge.breadth = 249 / 200 := rfl
  have hs : ∀ t (w : ℂ), ‖w‖ ≤ 1 → f t w ∈ slab := fun t w hw => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> cases t <;> simp [f, hb] <;> linarith
  have hr : ∀ t (z : Circle), f t z ∈ Constituent.leaf.region := fun t z =>
    ⟨hs t z (Circle.norm_coe z).le, by
      have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        rw [← one_pow 2, ← Circle.norm_coe z, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have h2 : f t z 0 = (z : ℂ).re := by simp [f]
      have h3 : f t z 1 ^ 2 = 40000 / 62001 * (z : ℂ).im ^ 2 := by
        cases t <;> simp [f, hb, div_pow] <;> ring
      show 1 / 4 ≤ f t z 0 ^ 2 + f t z 1 ^ 2
      rw [h2, h3]
      nlinarith [sq_nonneg (z : ℂ).re, sq_nonneg (z : ℂ).im]⟩
  have hd : ∀ w : closedBall (0 : ℂ) 1, (boxClasper h).pieceLeaf K (ends (.inr (.inr a)))
      (f (pieceTurn hK ha (boxNode h a.1) (.inl a.2)) w) ∈
        (boxClasper h).endSet K (ends (.inr (.inr a))) .diskLeaf := fun w =>
    .inr (mem_image_of_mem _ (hs _ _ (mem_closedBall_zero_iff.1 w.2)))
  refine ⟨⟨fun w => (boxClasper h).pieceLeaf K (ends (.inr (.inr a)))
      (f (pieceTurn hK ha (boxNode h a.1) (.inl a.2)) w), ?_⟩, fun z => ?_, fun w => ?_,
    fun s hsa hsb w z e => ?_⟩
  · have hp := fun b => contMDiffOn_univ.1 (hK.isPositiveEmbeddingOn b).2.1
    have he := contMDiffOn_univ.1
      ((boxClasper h).edgeChart_isPositiveEmbeddingOn (ends (.inr (.inr a))).1).2.1
    have hl := contDiff_leafPlace (ends (.inr (.inr a))).2
    have e : (boxClasper h).pieceLeaf K (ends (.inr (.inr a))) = _ := if_pos hc
    rw [e]
    exact (he.continuous.comp ((hp _).continuous.comp hl.continuous)).comp
      ((hf _).comp continuous_subtype_val)
  · have := pieceChart_core hK ha (boxNode h a.1) a.2 (Circle.norm_coe z)
    rw [nodeEnd_boxNode] at this
    exact this.symm
  · exact h.region_toOtherClasper_subset _
      (.inr (mem_iUnion.2 ⟨_, endSet_subset hK hc Constituent.noConfusion (hd w)⟩))
  · have hk := (isPieceKind_of_isAllowable ha (boxNode h s.1).2 s.2).1
    have hm : pieceChart hK ha (boxNode h s.1) (.inl s.2) (0, (z : ℂ)) ∈
        (boxClasper h).endSet K ((boxClasper h).nodeEnd (boxNode h s.1).2 s.2) .leaf := by
      rw [pieceChart_core hK ha _ _ (Circle.norm_coe z)]
      exact .inr (mem_image_of_mem _ (hr _ z))
    rw [nodeEnd_boxNode] at hk hm
    refine disjoint_left.1 (disjoint_endSet hK (fun e' => ?_) hc Constituent.noConfusion hk) (hd w)
      (Set.mem_of_eq_of_mem e hm)
    exact absurd (ends.injective ((ends_eq_not (by simpa using Ne.symm hsa) e').trans
      (ends_eq_not hne he).symm)) (by simpa using hsb)

/-- Where the leaves of the pieces of a cut clasper lie. -/
theorem isCutAtlas_pieceChart {W : Manifold.OrientedManifold.{0} (𝓡 3)} {γ : Set W.carrier}
    {leaf : Fin nl → Set W.carrier} {diskLeaf : Fin nd → Set W.carrier}
    {node : Fin nn → Set W.carrier} {edge : Fin ne → Set W.carrier}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W.carrier}
    (h : IsAtlas W.orientation γ leaf diskLeaf node edge ends (fun _ => false) χ)
    (ha : (boxClasper h).IsAllowable) :
    IsCutAtlas (cutLoop K) ends χ (fun u => Cutting.pieceClasper hK ha (boxNode h u))
      (fun u => pieceEnds hK ha (boxNode h u)) (fun u => pieceChart hK ha (boxNode h u))
      fun _ i => i where
  isAtlas u := isAtlas_pieceChart hK ha (boxNode h u)
  bijective_leafAt _ := Function.bijective_id
  ends_leafAt u i w := (pieceEnds_fst hK ha _ i w).1.trans (pieceEnds_fst hK ha _ i w).2.symm
  core_leaf u i l hl z := pieceChart_old_core h hK ha hl (Circle.norm_coe z)
  parallel_leaf u i l hl := exists_slide h hK ha hl
  core_edge a b hab he := by
    have hp := (boxClasper h).edgeChart_isPositiveEmbeddingOn (ends (.inr (.inr a))).1
    have ho : (Manifold.Orientation.euclidean 3).Preserves W.orientation
        ((boxClasper h).edgeChart (ends (.inr (.inr a))).1) := fun y =>
      StarModel.preservesAt_of_isPositiveEmbeddingOn hp (mem_univ y)
    refine ⟨(boxClasper h).edgeChart (ends (.inr (.inr a))).1, (ends (.inr (.inr a))).2,
      Manifold.Orientation.Preserves.isLocalDiffeomorph ho (contMDiffOn_univ.1 hp.2.1),
      (isOpenEmbedding_of_isPositiveEmbeddingOn hp).injective, ho, fun z =>
      ⟨pieceChart_new_core h hK ha hab he z,
        (pieceChart_new_core h hK ha hab.symm he.symm z).trans ?_⟩⟩
    rw [ends_eq_not (by simpa using hab) he]
  disc_edge a b hab he := exists_disc h hK ha hab he

end FurtherTheorems.LMOFunctor

end
