/-
The slices near time zero of the join of a cylinder.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CylinderJoin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# The join of a cylinder near time zero

The join of the cylinder over `Y` contains, near time zero, a cylinder over the new manifold.

## Main results

* `InstantonKnot.Join.IsCylinderJoin.isJoin`: the join of a cylinder is a join.
* `InstantonKnot.Join.IsCylinderJoin.time_right`: the time on the product of the surface and the
  punctured plane.
* `InstantonKnot.Join.IsCylinderJoin.exists_neck`: the slices near time zero.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function Manifold
open Manifold3 (realLine)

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

omit [IsManifold (𝓡 2) ∞ S] in
/-- The join of a cylinder is a join. -/
theorem IsCylinderJoin.isJoin (h : IsCylinderJoin o oZ u i r t) :
    IsJoin (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 2) (collarTube u) i r where
  isLocalDiffeomorphAt_left x hx := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn i
    h.contMDiffOn_left h.contMDiffOn_symm_left (h.source_left.superset hx)
  injOn_left := i.injOn.mono h.source_left.superset
  isLocalDiffeomorphAt_right p hp := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn r
    h.contMDiffOn_right h.contMDiffOn_symm_right (h.source_right.superset hp)
  injOn_right := r.injOn.mono h.source_right.superset
  apply_eq_inl := h.apply_eq_inl
  apply_eq_inr := h.apply_eq_inr
  notMem s w hw := by
    rw [← h.source_left, i.image_source_eq_target]
    exact h.compl_target.superset ⟨(s, w), hw, rfl⟩
  cover z := by
    rw [← h.source_left, i.image_source_eq_target, or_iff_not_imp_left]
    intro hz
    obtain ⟨⟨s, w⟩, hw, e⟩ := h.compl_target.subset hz
    exact ⟨s, w, hw, e⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- The time on the product of the surface and the punctured plane. -/
theorem IsCylinderJoin.time_right (h : IsCylinderJoin o oZ u i r t) (hu : Injective u) (s : S)
    {w : ℂ} (hw : w ≠ 0) : t (r (s, w)) = (fold w).im := by
  have h1 (p : S ⊕ S) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≠ 1) :
      collarTube u (p, fold w) ∈ i.source := by
    rw [h.source_left]
    rintro ⟨⟨p', z⟩, hz, e⟩
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 e
    refine hw1 ((fold_mem_slit_iff hw).1 ?_)
    have h4 : z = fold w := Complex.ext (congrArg Prod.snd (hu h3)) h2
    exact h4 ▸ hz
  have h2 {w : ℂ} (hw : 1 < ‖w‖) : t (r (s, w)) = (fold w).im := by
    rw [h.apply_eq_inl s w hw, h.time_left _ (h1 _ (norm_pos_iff.1 (one_pos.trans hw)) hw.ne')]
    rfl
  rcases lt_trichotomy ‖w‖ 1 with hw1 | hw1 | hw1
  · rw [h.apply_eq_inr s w hw hw1, h.time_left _ (h1 _ hw hw1.ne)]
    rfl
  · have h3 {c : ℝ} (hc : c ∈ Ici (1 : ℝ)) : (c * w : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (one_pos.trans_le hc).ne') hw
    have h4 : EqOn (fun c : ℝ => t (r (s, c * w))) (fun c : ℝ => (fold (c * w)).im) (Ioi 1) :=
      fun c hc => h2 (by
        rw [norm_mul, hw1, mul_one, Complex.norm_of_nonneg (one_pos.trans hc).le]
        exact hc)
    have h5 := h4.of_subset_closure (t := Ici 1)
      (h.continuous_time.comp_continuousOn (r.continuousOn.comp (by fun_prop) fun c hc =>
        h.source_right.superset (h3 hc)))
      (Complex.continuous_im.comp_continuousOn fun c hc =>
        ((analyticAt_fold (h3 hc)).continuousAt.comp (f := fun c : ℝ => (c * w : ℂ))
          (by fun_prop)).continuousWithinAt)
      Ioi_subset_Ici_self (closure_Ioi (1 : ℝ)).superset
    simpa using h5 self_mem_Ici
  · exact h2 hw1

/-- **The slices near time zero** are the new manifold. -/
theorem IsCylinderJoin.exists_neck [CompactSpace S] [T2Space Y] [T2Space Y'] [T2Space Z]
    (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t) :
    ∃ c : OpenPartialHomeomorph (ℝ × Y') Z, c.source = Ioo (-1) 1 ×ˢ univ ∧
      c.target = {z | |t z| < 1} ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target ∧
      (∀ q ∈ c.source, (realLine.prod o').PreservesAt oZ c q ∧ t (c q) = q.1) ∧
      ∀ a y, |a| < 1 → y ∉ range (fun p => u (p, 0)) → c (a, Ψ y) = i (a, y) := by
  obtain ⟨k, hk, hki, hkΨ, hkt⟩ := exists_slice hΨ.isReglued hΨ.target_inl hΨ.target_inr
    hΨ.isLocalDiffeomorphAt h.isJoin
  have hu := hΨ.isReglued.isOpenEmbedding_source.injective
  rcases isEmpty_or_nonempty Y' with hY' | hY'
  · have hS : IsEmpty S := ⟨fun s => hY'.false (v (.inl s, 0))⟩
    have hZ : IsEmpty Z := ⟨fun z => (h.isJoin.cover z).elim (fun ⟨x, _⟩ => hY'.false (Ψ x.2))
      fun ⟨s, _⟩ => hS.false s⟩
    exact ⟨(Homeomorph.empty : ℝ × Y' ≃ₜ Z).toOpenPartialHomeomorph, Set.ext isEmptyElim,
      Set.ext isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, fun _ y => hY'.elim (Ψ y)⟩
  obtain ⟨c, hcs, hct, rfl, hc1, hc2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_lt (by fun_prop) continuous_const) hki hk
  have hcs' {q : ℝ × Y'} : q ∈ c.source ↔ |q.1| < 1 := by rw [hcs]; rfl
  -- off the middle
  have hi {a : ℝ} {y : Y} (hy : y ∉ range fun p => u (p, 0)) : (a, y) ∈ i.source := by
    rw [h.source_left, mem_compl_iff, mem_slits_collarTube_iff]
    exact fun h1 => hy h1.2
  let D : Set (ℝ × Y') := {q | |q.1| < 1 ∧ q.2 ∉ range fun p => v (p, 0)}
  have hD : c.source ⊆ closure D := by
    rintro ⟨a, y'⟩ hq
    have ha : |a| < 1 := hcs'.1 hq
    by_cases hy : y' ∈ range fun p => v (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      have hv := hΨ.isReglued.isOpenEmbedding_target
      refine mem_closure_of_tendsto (f := fun x => (a, v (p, x))) (b := 𝓝[>] 0)
        (((continuous_const.prodMk (hv.continuous.comp (by fun_prop))).tendsto' 0 _
          rfl).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine ⟨ha, ?_⟩
      rintro ⟨p', e⟩
      exact (ne_of_gt hx) (congrArg Prod.snd (hv.injective e)).symm
    · exact subset_closure ⟨ha, hy⟩
  have hDs : D ⊆ c.source := fun q hq => hcs'.2 hq.1
  have hDt : EqOn (fun q => t (c q)) Prod.fst D := by
    rintro ⟨a, y'⟩ ⟨ha, hy⟩
    obtain ⟨y, rfl⟩ := Ψ.surjective y'
    have hy' := (hΨ.isReglued.apply_mem_iff y).not.1 hy
    beta_reduce
    rw [hkΨ a y ha hy', h.time_left _ (hi hy')]
  have htime : EqOn (fun q => t (c q)) Prod.fst c.source := hDt.of_subset_closure
    (h.continuous_time.comp_continuousOn c.continuousOn) continuousOn_fst hDs hD
  have hor : D ⊆ {q | (realLine.prod o').PreservesAt oZ c q} := by
    rintro ⟨a, y'⟩ ⟨ha, hy⟩
    obtain ⟨y, rfl⟩ := Ψ.surjective y'
    have hy' := (hΨ.isReglued.apply_mem_iff y).not.1 hy
    have hΨy := (hΨ.isLocalDiffeomorphAt y hy').mdifferentiableAt (by simp)
    have h1 : c ∘ Prod.map id Ψ =ᶠ[𝓝 (a, y)] i := by
      have h2 : IsClosed (range fun p : S ⊕ S => u (p, 0)) :=
        (isCompact_range (hΨ.isReglued.isOpenEmbedding_source.continuous.comp
          (by fun_prop))).isClosed
      filter_upwards [((isOpen_lt continuous_abs continuous_const).prod h2.isOpen_compl).mem_nhds
        (show (a, y) ∈ {a : ℝ | |a| < 1} ×ˢ _ from ⟨ha, hy'⟩)] with q hq using hkΨ _ _ hq.1 hq.2
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id Ψ) (w := (a, y))
      ((Manifold.Orientation.preservesAt_id _ _).prodMap (hΨ.preservesAt y hy')
        mdifferentiableAt_id hΨy) ((h.preservesAt_left _ (hi hy')).congr_of_eventuallyEq h1.symm)
      ((hk (a, Ψ y) ha).mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMap hΨy)
  refine ⟨c, ?_, ?_, hc1, hc2, fun q hq => ⟨?_, htime hq⟩, hkΨ⟩
  · ext q
    rw [hcs', abs_lt]
    simp
  · ext z
    rw [mem_ofPred_eq]
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h1 : t (c (c.symm z)) = (c.symm z).1 := htime (c.map_target hz)
      rw [← c.right_inv hz, h1]
      exact hcs'.1 (c.map_target hz)
    rw [hct]
    by_cases hz' : z ∈ i.target
    · obtain ⟨⟨a, y⟩, hq, rfl⟩ := i.image_source_eq_target.superset hz'
      rw [h.time_left _ hq] at hz
      rw [h.source_left, mem_compl_iff, mem_slits_collarTube_iff] at hq
      exact ⟨(a, Ψ y), hz, hkΨ a y hz fun h1 => hq ⟨hz.le, h1⟩⟩
    · obtain ⟨⟨s, w⟩, hw : ‖w‖ = 1, rfl⟩ := h.compl_target.subset hz'
      refine hkt.superset (Or.inr ⟨(s, w), ⟨hw, fun h0 => ?_⟩, rfl⟩)
      rw [h.time_right hu s (norm_pos_iff.1 (hw ▸ one_pos)), abs_im_fold
        (norm_pos_iff.1 (hw ▸ one_pos)) h0, hw] at hz
      norm_num at hz
  · exact Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (hk q (hcs'.1 hq)) (closure_mono hor (hD hq))

end FurtherProofs.InstantonKnot.Join
