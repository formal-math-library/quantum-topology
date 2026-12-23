import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Surface.Marked.DiscBoundary
import Canon.Other.Proofs.FactorizationHomology.PushOffDisc
import Canon.Published2.EmbeddingSpace.Adjoin

/-!
# Joining a marked disc to embedded discs

In the proofs a disc of an oriented surface is marked, with a push of the surface off it.  Embedded
discs are pushed aside, and the marked disc is joined to them.  When the two orientations of the
surface agree, this is the official stabilisation map `Published2.EmbeddingSpace.adjoin` for the
push and the marked disc; the joined disc comes first.

## Main results

* `Published2.Links.DiscSpace.isInteriorPoint_of_hasLocalSign`: a map of the plane that preserves
  orientation at a point sends it to the interior of the surface.
* `Published2.Links.DiscSpace.push`: the push is an embedding in the official sense.
* `Published2.Links.DiscSpace.homeomorph_join`: the discs are joined in the same way.
-/

open Filter Metric Module Set Topology
open scoped Manifold
open Manifold (Orientation)

noncomputable section

namespace Published2.Links.DiscSpace

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Canon.SurfaceOrientation S} {oS : Orientation I S}

/-- A map of the plane to a surface, possibly with boundary, that preserves or reverses orientation
at a point sends this point to the interior. -/
theorem isInteriorPoint_of_hasLocalSign {f : EuclideanSpace ℝ (Fin 2) → S}
    {y : EuclideanSpace ℝ (Fin 2)} {s : ℤ} (h : oS.HasLocalSign f y s) :
    I.IsInteriorPoint (f y) := by
  obtain ⟨A, -, hg⟩ := h
  set p := extChartAt I (f y) (f y) with hp
  by_contra hx
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point I.convex_range.interior isOpen_interior
    (show p ∉ interior (range I) from hx)
  obtain ⟨a, ha⟩ := I.nonempty_interior
  have hle : ∀ b ∈ range I, l b ≤ l p := fun b hb =>
    closure_minimal (fun c hc => (hl c hc).le) (isClosed_le l.continuous continuous_const)
      (I.range_subset_closure_interior hb)
  let u := A.symm (a - p)
  have hu : l (A u) < 0 := by
    rw [A.apply_symm_apply, map_sub]
    exact sub_neg.2 (hl a ha)
  have hconst : IsOrientationPreservingAt (fun z => ‖z - y‖ • u) y := by
    refine IsOrientationPreservingAt.of_segment_ne_zero hg (.of_forall fun z => by fun_prop) ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hg.eventually_ne] with z hz hzy t ht h0
    have h1 : (1 - t) * (l (extChartAt I (f y) (f z)) - l p) + t * (‖z - y‖ * l (A u)) = 0 := by
      simpa [hp] using congrArg (fun w => l (A w)) h0
    have h2 := hle _ (mem_range_self (chartAt H (f y) (f z)))
    have h3 : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    rcases ht.1.eq_or_lt with rfl | h4
    · exact hz hzy (sub_eq_zero.1 (by simpa using h0))
    · have h5 := mul_neg_of_pos_of_neg h4 (mul_neg_of_pos_of_neg h3 hu)
      have h6 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) (sub_nonpos.2 h2)
      exact absurd h1 (add_neg_of_nonpos_of_neg h6 h5).ne
  let v : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]
  have hv : v ≠ 0 := fun hv => by
    have hu0 : u = 0 := PiLp.ext (Fin.forall_fin_two.2
      ⟨congrFun (congrArg WithLp.ofLp hv) 1, neg_eq_zero.1 (congrFun (congrArg WithLp.ofLp hv) 0)⟩)
    simp [hu0] at hu
  have huv : u ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
    simp [v, PiLp.inner_apply, Fin.sum_univ_two]
    ring)
  have hR := FurtherTheory.det_pos_of_preserves_comp
    (ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv hconst (hconst.congr (.of_forall fun z => ?_))
  · exact absurd ((SphereDegree.det_reflection_orthogonal_singleton hv).symm.trans_gt hR)
      (by norm_num)
  · simp [Submodule.reflection_mem_subspace_eq_self huv]

/-- If a composite and its second map, which is injective and continuous on an open set, preserve
orientation, then so does the first map. -/
theorem isOrientationPreservingAt_of_hasLocalSign_comp
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {k : EuclideanSpace ℝ (Fin 2) → S}
    {V : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} (hV : IsOpen V)
    (hg : ContinuousAt g y) (hgy : g y ∈ V) (hk : ContinuousOn k V) (hki : InjOn k V)
    (h : oS.HasLocalSign k (g y) 1) (h' : oS.HasLocalSign (k ∘ g) y 1) :
    IsOrientationPreservingAt g y := by
  obtain ⟨B, hB, hP⟩ := h
  obtain ⟨A, hA, hQ⟩ := h'
  have hB := (hB.resolve_right fun h => absurd h.1 (by norm_num)).2
  have hA := (hA.resolve_right fun h => absurd h.1 (by norm_num)).2
  have hdet : 0 < LinearMap.det (A.trans B.symm).toLinearMap := by
    let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Orientation.euclidean 2).toFun y
    refine (_root_.Orientation.map_eq_iff_det_pos w _ (Fintype.card_fin _)).1 ?_
    rw [Manifold.Orientation.map_trans_apply, ← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact hA.trans hB.symm
  have hPQ := (isOrientationPreservingAt_linear_comp_iff
    (A.trans B.symm).toContinuousLinearEquiv hdet).2 hQ
  refine IsOrientationPreservingAt.of_comp_left (hPQ.congr (.of_forall fun z => ?_)) hP
    (hk.isOpen_inter_preimage hV (isOpen_extChartAt_source (I := I) (k (g y)))) ?_ ?_ ⟨hgy, ?_⟩ hg
  · simp
  · exact B.symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      ((continuousOn_extChartAt _).comp (hk.mono inter_subset_left) fun z hz => hz.2)
  · exact fun a ha b hb hab => hki ha.1 hb.1
      ((extChartAt I (k (g y))).injOn ha.2 hb.2 (B.symm.injective hab))
  · exact mem_extChartAt_source _

/-- An open embedding of a surface in itself that keeps positive maps positive preserves
orientation in the official sense. -/
theorem hasLocalSign_comp_of_isPositiveAt (h : Agree o oS) {k : S → S} (hk : IsOpenEmbedding k)
    (hp : ∀ {f : ℂ → S} {p : ℂ}, o.IsPositiveAt f p → o.IsPositiveAt (fun z => k (f z)) p)
    {f : EuclideanSpace ℝ (Fin 2) → S} {y : EuclideanSpace ℝ (Fin 2)} (hf : ContinuousAt f y)
    (hs : oS.HasLocalSign f y 1) : oS.HasLocalSign (fun z => k (f z)) y 1 := by
  have hi : f y ∈ Canon.manifoldInterior 2 S :=
    ⟨_, MarkedModel.mem_interiorChart_source I (isInteriorPoint_of_hasLocalSign hs)⟩
  obtain ⟨e, he, hye⟩ := o.exists_chart _ hi
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := coords ∘ e ∘ f
  have hg : ContinuousAt g y :=
    coords.continuous.continuousAt.comp ((e.continuousAt hye).comp hf)
  have hfg : f =ᶠ[𝓝 y] (e.symm ∘ coords.symm) ∘ g := by
    filter_upwards [hf.preimage_mem_nhds (e.open_source.mem_nhds hye)] with z hz
    simp [g, e.left_inv hz]
  have h1 := h e he (e (f y)) (e.map_source hye)
  have h2 : IsOrientationPreservingAt g y := isOrientationPreservingAt_of_hasLocalSign_comp
    (e.open_target.preimage coords.symm.continuous) hg (by simpa [g] using e.map_source hye)
    (e.symm.continuousOn.comp coords.symm.continuous.continuousOn fun z hz => hz)
    (fun a ha b hb hab => coords.symm.injective (e.symm.injOn ha hb hab)) h1 (hs.congr hfg)
  have h3 : o.IsPositiveAt e.symm (e (f y)) := (isPositiveAt_iff h e.open_target
    e.symm.continuousOn e.symm.injOn (e.map_source hye) (by rwa [e.left_inv hye])).2 h1
  have h4 := (isPositiveAt_iff h e.open_target (hk.continuous.comp_continuousOn
    e.symm.continuousOn) (hk.injective.injOn.comp e.symm.injOn (mapsTo_univ _ _))
    (e.map_source hye) (hp h3).1).1 (hp h3)
  exact (h4.comp_isOrientationPreservingAt h2).congr (hfg.symm.fun_comp k)

variable (h : Agree o oS) (P : Canon.PushOffDisc o) {r : ℕ}

/-- The push of a surface off a marked disc, as an embedding of the surface in itself. -/
def push : EmbeddingSpace Unit oS oS :=
  ⟨P.push.comp ⟨Prod.snd, continuous_snd⟩, (P.isOpenEmbedding_pushBy 1).comp
    (Homeomorph.punitProd S).isOpenEmbedding, fun _ _ _ hf hs => hasLocalSign_comp_of_isPositiveAt h
      (P.isOpenEmbedding_pushBy 1) (P.isPositiveAt_pushBy_comp 1) hf hs⟩

/-- The pushed surface does not meet the marked disc. -/
theorem disjoint_push : Disjoint (range (push h P).1) (range (homeomorph h 1 P.disc).1) := by
  rw [disjoint_range_iff]
  rintro ⟨⟨⟩, x⟩ ⟨i, z⟩
  rw [Subsingleton.elim i 0]
  exact P.pushBy_one_ne x (discHomeomorph z)

/-- The numbers of the marked disc, which comes first, and of the other discs. -/
def markedFirst (r : ℕ) : Fin (r + 1) ≃ Fin r ⊕ Fin 1 :=
  (finSuccEquiv r).trans ((Equiv.optionEquivSumPUnit (Fin r)).trans
    ((Equiv.refl (Fin r)).sumCongr (Equiv.ofUnique Unit (Fin 1))))

/-- To join a marked disc to embedded discs, as the proofs do, is to push these discs aside and to
add the marked disc in the official sense. -/
theorem homeomorph_join (e : Canon.DiscEmbeddings o r) : homeomorph h (r + 1) (P.join r e) =
    EmbeddingSpace.select (markedFirst r).toEmbedding
      (EmbeddingSpace.adjoin (push h P) (homeomorph h 1 P.disc) (disjoint_push h P)
        (homeomorph h r e)) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨i, x⟩ => ?_)
  induction i using Fin.cases <;> rfl

end Published2.Links.DiscSpace

end
