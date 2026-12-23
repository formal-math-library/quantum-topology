/-
Functions which are constant along the collars extend to the join.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold

/-!
# Functions on the join

A function on `Y` which does not depend on the distance near the middles of the collars, and is
there the same function for both copies of the surface, gives a smooth function on the join of the
cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCrossing.mem_source`: the tubes without the slits lie in the
  first part of the join.
* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_map`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Topology Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- The tubes without the slits lie in the first part of the join. -/
theorem IsCrossing.mem_source (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t)
    {p : S ⊕ S} {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≠ 1) : collarTube u (p, fold w) ∈ i.source := by
  rw [h.source_left]
  rintro ⟨⟨q, z⟩, hz, hq⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
  have h3 := (Prod.ext_iff.1 (hΨ.isReglued.isOpenEmbedding_source.injective h2)).2
  refine hw' ((fold_mem_slit_iff hw).1 ?_)
  exact (Complex.ext h3 h1 : z = fold w) ▸ hz

/-- Functions which are constant along the collars extend to the join. -/
theorem IsCylinderJoin.exists_map (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Y → V} {p : S → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    (hp : ∀ s x, |x| ≤ far → g (u (.inl s, x)) = p s ∧ g (u (.inr s, x)) = p s) :
    ∃ G : Z → V, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ G ∧
      (∀ q ∈ i.source, G (i q) = g q.2) ∧
        ∀ s w, w ≠ 0 → |(fold w).re| ≤ far → G (r (s, w)) = p s := by
  classical
  have h0 : 0 < far := Real.exp_pos _
  let G : Z → V := fun z => if z ∈ i.target then g (i.symm z).2 else p (r.symm z).1
  have h1 : ∀ q ∈ i.source, G (i q) = g q.2 := fun q hq => by
    simp only [G, if_pos (i.map_source hq), i.left_inv hq]
  have h2 : ∀ s w, w ≠ 0 → |(fold w).re| ≤ far → G (r (s, w)) = p s := fun s w hw hw' => by
    rcases lt_trichotomy ‖w‖ 1 with h3 | h3 | h3
    · rw [h.apply_eq_inr s w hw h3, h1 _ (hΨ.mem_source h hw h3.ne)]
      exact (hp s _ hw').2
    · have h4 : r (s, w) ∉ i.target := h.compl_target.superset ⟨(s, w), h3, rfl⟩
      have h5 : (s, w) ∈ r.source := h.source_right.superset hw
      simp only [G, if_neg h4, r.left_inv h5]
    · rw [h.apply_eq_inl s w h3, h1 _ (hΨ.mem_source h hw h3.ne')]
      exact (hp s _ hw').1
  refine ⟨G, fun z => ?_, h1, h2⟩
  by_cases hz : z ∈ i.target
  · refine (hg.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
      h.contMDiffOn_symm_left)).contMDiffAt (i.open_target.mem_nhds hz) |>.congr_of_eventuallyEq ?_
    filter_upwards [i.open_target.mem_nhds hz] with x hx
    exact if_pos hx
  · have hps : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ p := by
      have h3 : p = fun s => g (u (.inl s, 0)) := funext fun s =>
        (hp s 0 (by rw [abs_zero]; exact h0.le)).1.symm
      rw [h3]
      exact hg.comp (hΨ.source_inl.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    obtain ⟨⟨s, w⟩, hw : ‖w‖ = 1, rfl⟩ := h.compl_target.subset hz
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
    have hs : (s, w) ∈ r.source := h.source_right.superset hw0
    refine (hps.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
      h.contMDiffOn_symm_right)).contMDiffAt
        (r.open_target.mem_nhds (r.map_source hs)) |>.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ x in 𝓝 (r (s, w)), |(fold (r.symm x).2).re| < far := by
      have h4 : ContinuousAt (fun x => |(fold (r.symm x).2).re|) (r (s, w)) := by
        have h5 := r.continuousAt_symm (r.map_source hs)
        refine (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := fold)
          (f := fun x => (r.symm x).2) ?_ h5.snd)).abs
        rw [r.left_inv hs]
        exact (analyticAt_fold hw0).continuousAt
      refine h4.eventually_lt_const ?_
      simpa only [r.left_inv hs, ((fold_mem_slit_iff hw0).2 hw).1, abs_zero] using h0
    filter_upwards [h3, r.open_target.mem_nhds (r.map_source hs)] with x hx hx'
    have h4 := h2 (r.symm x).1 (r.symm x).2 (h.source_right.subset (r.map_target hx')) hx.le
    rwa [Prod.mk.eta, r.right_inv hx'] at h4

end FurtherProofs.InstantonKnot.Join
