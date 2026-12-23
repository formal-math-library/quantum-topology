/-
Joins of cylinders exist, and each of their components has an end.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# Joins of cylinders

The cylinder over an oriented closed three-manifold is joined along the tubes that two collars give.
The time is the one of the cylinder off the slits, and the imaginary part of the covering on the
product of the surface and the punctured plane.  It is proper.  A half line leads from each point of
the cylinder off the slits to an end.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCrossing.exists_isCylinderJoin`: the join exists.
* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_mem_connectedComponent`: each component
  has an end.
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

/-- The points over a disc lie in a ring. -/
theorem mem_ring_of_norm_fold_lt {w : ℂ} (hw : w ≠ 0) (h : ‖fold w‖ < 2) :
    w ∈ Metric.closedBall (0 : ℂ) 5 \ Metric.ball 0 5⁻¹ := by
  have h1 := norm_pos_iff.2 hw
  rw [fold, norm_div, Complex.norm_ofNat, div_lt_iff₀ two_pos] at h
  have h2 := abs_lt.1 ((abs_norm_sub_norm_le w w⁻¹).trans_lt h)
  rw [norm_inv] at h2
  have h3 := mul_inv_cancel₀ h1.ne'
  rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  constructor <;> nlinarith [inv_pos.2 h1]

/-- **Joins of cylinders exist.** -/
theorem IsCrossing.exists_isCylinderJoin [CompactSpace Y] [T2Space Y] [CompactSpace S] [Nonempty S]
    (h : IsCrossing oS o o' u v Ψ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z)
      (_ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z) (_ : T2Space Z) (_ : SecondCountableTopology Z)
      (oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z) (i : OpenPartialHomeomorph (ℝ × Y) Z)
      (r : OpenPartialHomeomorph (S × ℂ) Z) (t : Z → ℝ), IsCylinderJoin o oZ u i r t := by
  have hΦ := isTubePair_collarTube h.isReglued.isOpenEmbedding_source h.source_inl h.source_inr
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨Z, _, _, _, _, _, i₀, r₀, hJ⟩ := exists_isJoin hΦ
  let P := planeProd (𝓡 2) S
  obtain ⟨oT, hoT, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (realLine.prod (oS.prod realLine)) P.symm
  have hT {w : S × ℝ → Y} (hw : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ w)
      (ho : (oS.prod realLine).Preserves o w) :
      oT.Preserves (realLine.prod o) fun p : S × ℂ => (p.2.im, w (p.1, p.2.re)) := fun p => by
    have h1 : (realLine.prod (oS.prod realLine)).PreservesAt (realLine.prod o)
        ((fun p : S × ℂ => (p.2.im, w (p.1, p.2.re))) ∘ P.symm) (P p) :=
      (Manifold.Orientation.preservesAt_id _ _).prodMap (ho _) mdifferentiableAt_id
        ((hw _).mdifferentiableAt (by simp))
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (hoT (P p)) h1
      ((isLocalDiffeomorph_collar hw _).mdifferentiableAt (by simp))
      (P.symm.mdifferentiable (by simp) _)
    rwa [P.symm_apply_apply] at h2
  obtain ⟨oZ, hoi, -⟩ := hJ.exists_orientation hΦ (realLine.prod o) oT
    (hT h.source_inl h.preserves_inl) (hT h.source_inr h.preserves_inr)
  have : Nonempty Y := ⟨u (.inl (Classical.arbitrary S), 0)⟩
  obtain ⟨i, hi, hi', rfl, hi1, hi2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    hΦ.isCompact_slits.isClosed.isOpen_compl hJ.injOn_left hJ.isLocalDiffeomorphAt_left
  obtain ⟨r, hr, hr', rfl, hr1, hr2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_ne_fun continuous_snd continuous_const) hJ.injOn_right hJ.isLocalDiffeomorphAt_right
  classical
  let t : Z → ℝ := fun z => if z ∈ r.target then (fold (r.symm z).2).im else (i.symm z).1
  have hr0 : ∀ {z}, z ∈ r.target → (r.symm z).2 ≠ 0 := fun hz => (hr.subset (r.map_target hz) :)
  have htr : ∀ p : S × ℂ, p.2 ≠ 0 → t (r p) = (fold p.2).im := fun p hp => by
    have h1 : p ∈ r.source := hr ▸ hp
    simp only [t, if_pos (r.map_source h1), r.left_inv h1]
  have hti : ∀ q ∈ i.source, t (i q) = q.1 := fun q hq => by
    by_cases h1 : i q ∈ r.target
    · have h2 := hr0 h1
      have h3 : ‖(r.symm (i q)).2‖ ≠ 1 := fun h3 =>
        hJ.notMem _ _ h3 ⟨q, hi ▸ hq, (r.right_inv h1).symm⟩
      have h4 : q = cross (collarTube u) (r.symm (i q)) := i.injOn hq
        (hi ▸ cross_notMem hΦ h2 h3) ((r.right_inv h1).symm.trans (hJ.apply_eq h2 h3))
      have h5 := congrArg Prod.fst h4
      rw [← r.right_inv h1, htr _ h2, h5, cross]
      split_ifs <;> rfl
    · simp only [t, if_neg h1, i.left_inv hq]
  have hcover : ∀ z, z ∈ i.target ∨ z ∈ r.target := fun z => by
    rw [hi', hr']
    exact (hJ.cover z).imp id fun ⟨s, w, hw, h⟩ => ⟨(s, w), norm_pos_iff.1 (hw ▸ one_pos), h⟩
  have ht : Continuous t := continuous_iff_continuousAt.2 fun z => by
    rcases hcover z with hz | hz
    · refine ((i.continuousAt_symm hz).fst).congr ?_
      filter_upwards [i.open_target.mem_nhds hz] with x hx
      rw [← hti _ (i.map_target hx), i.right_inv hx]
    · have h0 := hr0 hz
      refine (Complex.continuous_im.continuousAt.comp ((analyticAt_fold h0).continuousAt.comp
        (f := fun x => (r.symm x).2) (r.continuousAt_symm hz).snd)).congr ?_
      filter_upwards [r.open_target.mem_nhds hz] with x hx
      exact (if_pos hx).symm
  refine ⟨Z, _, _, ‹_›, ‹_›, ‹_›, oZ, i, r, t, hi, hr, hi1, hi2, hr1, hr2,
    fun q hq => hoi q (hi.subset hq), hJ.apply_eq_inl, hJ.apply_eq_inr, ?_, ht, hti, fun a b => ?_⟩
  · ext z
    rw [hi', mem_compl_iff]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨s, w, hw, h1⟩ := (hJ.cover z).resolve_left hz
      exact ⟨(s, w), hw, h1⟩
    · rintro ⟨p, hp, rfl⟩
      exact hJ.notMem p.1 p.2 hp
  · have hN : IsOpen (collarTube u '' {p | ‖p.2‖ < 2}) :=
      hΦ.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    have h1 : IsCompact (i '' (Icc a b ×ˢ univ \ collarTube u '' {p | ‖p.2‖ < 2})) := by
      refine ((isCompact_Icc.prod isCompact_univ).diff hN).image_of_continuousOn
        (i.continuousOn.mono fun q hq => hi.superset ?_)
      rintro ⟨p, hp, rfl⟩
      refine hq.2 ⟨p, ?_, rfl⟩
      rw [mem_ofPred_eq, ← Complex.abs_im_eq_norm.2 hp.1]
      exact hp.2.trans_lt one_lt_two
    have h2 : IsCompact (r '' (univ ×ˢ (Metric.closedBall 0 5 \ Metric.ball 0 5⁻¹))) := by
      refine (isCompact_univ.prod ((isCompact_closedBall 0 5).diff
        Metric.isOpen_ball)).image_of_continuousOn
          (r.continuousOn.mono fun p hp => hr.superset fun h0 => hp.2.2 ?_)
      rw [h0]
      exact Metric.mem_ball_self (by norm_num)
    refine (h1.union h2).of_isClosed_subset (isClosed_Icc.preimage ht) fun z hz => ?_
    rcases hJ.cover z with ⟨x, hx, rfl⟩ | ⟨s, w, hw, rfl⟩
    · by_cases hxN : x ∈ collarTube u '' {p | ‖p.2‖ < 2}
      · obtain ⟨q, hq, rfl⟩ := hxN
        obtain ⟨p, hp, hp1, h3⟩ := exists_cross_eq q hx
        refine Or.inr ⟨p, ⟨trivial, mem_ring_of_norm_fold_lt hp ?_⟩,
          (hJ.apply_eq hp hp1).trans (congrArg i h3)⟩
        rw [cross] at h3
        split_ifs at h3 <;>
          exact (congrArg (fun p => ‖p.2‖) (hΦ.isOpenEmbedding.injective h3)).trans_lt hq
      · exact Or.inl ⟨x, ⟨⟨hti x (hi.superset hx) ▸ hz, trivial⟩, hxN⟩, rfl⟩
    · refine Or.inr ⟨(s, w), ⟨trivial, ?_⟩, rfl⟩
      rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, hw]
      norm_num

omit [TopologicalSpace S] [TopologicalSpace Y] in
/-- The slits in a cylinder. -/
theorem mem_slits_collarTube_iff {c : ℝ} {y : Y} :
    (c, y) ∈ slits (collarTube u) ↔ |c| ≤ 1 ∧ ∃ p, u (p, 0) = y := by
  constructor
  · rintro ⟨⟨p, z⟩, ⟨h0, h1⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨h1, p, congrArg (fun x => u (p, x)) h0.symm⟩
  · rintro ⟨hc, p, rfl⟩
    exact ⟨(p, ⟨0, c⟩), ⟨rfl, hc⟩, rfl⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- Each component of the join has an end. -/
theorem IsCylinderJoin.exists_mem_connectedComponent (h : IsCylinderJoin o oZ u i r t)
    (z : Z) (a : ℝ) : ∃ z' ∈ connectedComponent z, a < |t z'| := by
  have hi : ∀ z ∈ i.target, ∃ z' ∈ connectedComponent z, a < |t z'| := fun z hz => by
    obtain ⟨⟨b, y⟩, hq, rfl⟩ := i.image_source_eq_target.superset hz
    -- the half line through the point, away from the slits
    obtain ⟨T, hT, hb, hs, c, hc, hca⟩ : ∃ T : Set ℝ, IsPreconnected T ∧ b ∈ T ∧
        (∀ c ∈ T, |b| ≤ |c|) ∧ ∃ c ∈ T, a < |c| := by
      rcases le_total 0 b with hb | hb
      · refine ⟨Ici b, isPreconnected_Ici, self_mem_Ici, fun c hc => abs_le_abs_of_nonneg hb hc,
          b + |a| + 1, ?_, ?_⟩
        · rw [mem_Ici]
          linarith [abs_nonneg a]
        · exact (le_abs_self a).trans_lt (lt_of_lt_of_le (by linarith) (le_abs_self _))
      · refine ⟨Iic b, isPreconnected_Iic, self_mem_Iic, fun c hc => abs_le_abs_of_nonpos hb hc,
          b - |a| - 1, ?_, ?_⟩
        · rw [mem_Iic]
          linarith [abs_nonneg a]
        · exact (le_abs_self a).trans_lt (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    have hs' : ∀ c ∈ T, (c, y) ∈ i.source := fun c hc => by
      rw [h.source_left, mem_compl_iff, mem_slits_collarTube_iff] at hq ⊢
      exact fun h' => hq ⟨(hs c hc).trans h'.1, h'.2⟩
    have h1 : IsPreconnected ((fun c => i (c, y)) '' T) := hT.image _ <|
      i.continuousOn.comp (by fun_prop) hs'
    exact ⟨i (c, y), h1.subset_connectedComponent ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩,
      (h.time_left _ (hs' c hc)).symm ▸ hca⟩
  by_cases hz : z ∈ i.target
  · exact hi z hz
  obtain ⟨⟨s, w⟩, hw : ‖w‖ = 1, rfl⟩ := h.compl_target.subset hz
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
  have h1 : IsPreconnected ((fun c : ℝ => r (s, c * w)) '' Ici 1) := by
    refine isPreconnected_Ici.image _ (r.continuousOn.comp (by fun_prop) fun c hc => ?_)
    rw [h.source_right]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (one_pos.trans_le hc).ne') hw0
  have h2 : r (s, 2 * w) ∈ i.target := by
    by_contra h3
    obtain ⟨⟨s', w'⟩, hw' : ‖w'‖ = 1, h3⟩ := h.compl_target.subset h3
    have h4 := congrArg (fun p => ‖p.2‖) (r.injOn (h.source_right.superset
      (norm_pos_iff.1 (hw' ▸ one_pos) : w' ≠ 0)) (h.source_right.superset
        (mul_ne_zero two_ne_zero hw0)) h3)
    norm_num [hw, hw'] at h4
  have h3 : r (s, 2 * w) ∈ connectedComponent (r (s, w)) :=
    h1.subset_connectedComponent ⟨1, self_mem_Ici, by simp⟩ ⟨2, mem_Ici.2 one_le_two, by simp⟩
  exact connectedComponent_eq h3 ▸ hi _ h2

end FurtherProofs.InstantonKnot.Join
