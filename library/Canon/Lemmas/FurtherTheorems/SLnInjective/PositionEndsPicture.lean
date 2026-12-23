/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsFrames

/-!
# The picture of a web at the port of a boundary edge

A web whose ends on a boundary edge are straight and at the places of the strands through the port
has the picture of these strands near the edge.

## Main results

* `FurtherTheorems.SLnInjective.exists_isEndMove_isLineEnds`: all ends on the walls are made straight.
* `FurtherTheorems.SLnInjective.IsFaceCharts.exists_pos_picture`: the picture at a port.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

/-- The strands at the port of a side of the half-plane, with listed directions. -/
theorem mem_halfPortPicture_ofFn {k : Fin 3} {N : ℕ} {g : Fin N → Bool}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    x ∈ halfPortPicture k (List.ofFn g) ↔ ∃ j, x ∈ oriented (g j) (framedPoints
      (halfCurve (fun t => t) (fun _ => strandPlace k N j) fun _ => 0) (Ici 0)) := by
  have key : ∀ (w : List Bool) (h : w.length = N), (∀ j, w.get (Fin.cast h.symm j) = g j) →
      (x ∈ halfPortPicture k w ↔ ∃ j, x ∈ oriented (g j) (framedPoints
        (halfCurve (fun t => t) (fun _ => strandPlace k N j) fun _ => 0) (Ici 0))) := by
    rintro w rfl hw
    simp only [halfPortPicture, mem_iUnion, ← hw]
    rfl
  exact key _ (List.length_ofFn) fun j => by simp

/-- The oriented framed points of a curve with a direction are those at the times. -/
theorem mem_oriented_framedPoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {b : Bool} {F : ℝ → TangentBundle J M} {s : Set ℝ} {x : TangentPair J M} :
    x ∈ oriented b (framedPoints F s) ↔ ∃ t ∈ s, x ∈ oriented b (framedPointsAt F s t) := by
  rw [framedPoints_eq_iUnion]
  cases b <;> simp [oriented, reverseDirection]

/-- The oriented framed points at a time lie over the position. -/
theorem fst_of_mem_oriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {b : Bool} {F : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ}
    {x : TangentPair J M} (h : x ∈ oriented b (framedPointsAt F s t)) : x.1 = (F t).proj := by
  cases b <;> obtain ⟨_, _, _, -, -, h⟩ := h
  exacts [congrArg Sigma.fst h, congrArg Sigma.fst h]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {s : Fin nE → Bool → Fin n} {W : FramedWeb (𝓡∂ 2) S n} {O : Set (S × ℝ)}

/-- **Making all ends straight.**  The ends in a set of ends on the walls are made straight in given
charts. -/
theorem exists_isEndMove_isLineEnds (hO : IsOpen O) (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O)
    (hW : IsDrawing W c e s) {Y : Set (Fin nE × Bool)}
    (hY : ∀ x ∈ Y, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S)
    {ch : Fin nE × Bool → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hch : ∀ x ∈ Y, ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (ch x) (ch x).source ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (ch x).symm (ch x).target ∧
        (endFrame e x).proj.1 ∈ (ch x).source) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O Y W e W' e' ∧ ∀ x ∈ Y, ∃ ρ ξ, IsLineEnd (ch x) (e' x.1) x.2
        ((ch x (endFrame e x).proj.1).1 1) (endFrame e x).proj.2 ρ ξ := by
  classical
  have key : ∀ F : Finset (Fin nE × Bool), ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O Y W e W' e' ∧ (∀ x ∈ Y, (endFrame e' x).proj = (endFrame e x).proj) ∧
        ∀ x ∈ Y, x ∈ F → ∃ ρ ξ, IsLineEnd (ch x) (e' x.1) x.2
          ((ch x (endFrame e x).proj.1).1 1) (endFrame e x).proj.2 ρ ξ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨W, e, .refl hW, fun x _ => rfl, fun x _ h => absurd h (Finset.notMem_empty x)⟩
    | insert x F _ ih =>
      obtain ⟨W', e', h, hproj, hline⟩ := ih
      by_cases hx : x ∈ Y
      · obtain ⟨hc, hc', hs⟩ := hch x hx
        have hp := hproj x hx
        obtain ⟨ρ, ξ, W'', e'', h', hl⟩ := exists_isEndMove_straight (j₀ := x.1) (b := x.2) hc hc'
          h.isDrawing (by rw [hp]; exact hY x hx) (by rw [hp]; exact hs) hO
          (by rw [hp]; exact hbO (hY x hx))
        rw [hp] at hl
        have hp' : (endFrame e'' x).proj = (endFrame e x).proj := hl.endFrame_proj (hY x hx) hs
        refine ⟨W'', e'', h.trans (h'.mono (singleton_subset_iff.2 hx)), fun y hy => ?_,
          fun y hy hyF => ?_⟩
        · rcases eq_or_ne y x with rfl | hyx
          · exact hp'
          · rw [h'.endFrame_eq hyx, hproj y hy]
        · rcases eq_or_ne y x with rfl | hyx
          · exact ⟨ρ, ξ, hl⟩
          · obtain ⟨ρ', ξ', hl'⟩ := hline y hy (Finset.mem_of_mem_insert_of_ne hyF hyx)
            exact ⟨ρ', ξ', hl'.of_isEndMove h' hyx⟩
      · exact ⟨W', e', h, hproj, fun y hy hyF => hline y hy
          (Finset.mem_of_mem_insert_of_ne hyF fun hyx => hx (hyx ▸ hy))⟩
  obtain ⟨W', e', h, -, hline⟩ := key Finset.univ
  exact ⟨W', e', h, fun x hx => hline x hx (Finset.mem_univ x)⟩

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A straight end passes through all points between the wall and any of its points. -/
theorem IsLineEnd.exists_eq {ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {b : Bool} {y h ρ : ℝ} {ξ : ℝ → ℝ}
    (hl : IsLineEnd ch F b y h ρ ξ) {t₁ r : ℝ} (ht₁ : t₁ ∈ endTimes b ρ) (hr : r ∈ Icc 0 (ξ t₁)) :
    ∃ t ∈ endTimes b ρ, ξ t = r := by
  have hb : endTime b ∈ endTimes b ρ := ⟨endTime_mem_Icc b, by
    show depth b (endTime b) < ρ
    rw [depth_endTime]
    exact hl.pos⟩
  have hconv : Convex ℝ (endTimes b ρ) := by
    rw [endTimes_eq (hl.lt_half.le.trans (by norm_num))]
    cases b
    exacts [convex_Ico 0 ρ, convex_Ioc _ 1]
  have hsub : uIcc (endTime b) t₁ ⊆ endTimes b ρ := hconv.ordConnected.uIcc_subset hb ht₁
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hl.contDiffOn.continuousOn.mono hsub)
    (Icc_subset_uIcc (hl.zero.symm ▸ hr))
  exact ⟨t, hsub ht, rfl⟩

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {f : F} {k : Fin 3}

/-- **The picture at a boundary port.**  A web whose ends on a boundary edge are straight and at the
places of the strands through the port consists of these strands near the window. -/
theorem IsFaceCharts.exists_pos_picture (hk : IsFaceCharts o lam κ)
    (hb : lam.IsBoundaryEdge (lam.side f k)) (hW : IsDrawing W c e s) {ε : Fin 3 → ℝ} {N : ℕ}
    {σ : Fin N → Fin nE × Bool}
    (hσ : ∀ x, (endFrame e x).proj.1 ∈ lam.edgeSet (lam.side f k) → x ∈ range σ)
    {ch : Fin nE × Bool → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hch : ∀ j, ∀ q ∈ (ch (σ j)).target, (ch (σ j)).symm q = κ f q.1) {ρ : Fin nE × Bool → ℝ}
    {ξ : Fin nE × Bool → ℝ → ℝ}
    (hl : ∀ j, IsLineEnd (ch (σ j)) (e (σ j).1) (σ j).2 (strandPlace k N j)
      (ε k * (strandPos N j / 4)) (ρ (σ j)) (ξ (σ j))) :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀,
      W.frames ∩ pairsOver (halfThickChart (κ f) ε '' {p | p.1.1 ∈ portWindow k δ}) =
        tangentPairMap (halfThickChart (κ f) ε) ''
          (halfPortPicture k (List.ofFn fun j => !(σ j).2) ∩
            pairsOver {p | p.1.1 ∈ portWindow k δ}) := by
  obtain ⟨Q, hQ, hQc, hQe, hQb⟩ := exists_isCompact_rest hW.1 (range σ) (ρ := fun x => ρ x / 2) (by
    rintro _ ⟨j, rfl⟩
    exact half_pos (hl j).pos)
  obtain ⟨δ₀, hδ₀, hout⟩ := hk.exists_pos_forall_notMem hb (hQ.image continuous_fst).isClosed (by
    rintro q h0 h1 ⟨p, hpQ, hp⟩
    have h2 : κ f q ∈ lam.edgeSet (lam.side f k) :=
      hk.apply_mem_edgeSet_of_eq_zero f h0 (h1.trans_lt (by norm_num))
    rw [← hp] at h2
    obtain ⟨y, hy, hyp⟩ := hQb p hpQ (Surface.IdealTriangulation.edgeSet_subset_boundary hb h2)
    exact hy (hσ y (by rwa [hyp])))
  set H := fun j => halfCurve (fun t => t) (fun _ => strandPlace k N j) fun _ => 0 with hH
  have hwin : ∀ {y : ℝ}, |y - portPlace k| < 3 / 8 → |y - portPlace k| < 1 / 2 := fun h =>
    h.trans (by norm_num)
  have hplace : ∀ j : Fin N, |strandPlace k N j - portPlace k| < 3 / 8 := fun j => by
    rw [strandPlace, add_sub_cancel_left]
    exact abs_lt.2 (strandPos_mem_Ioo j)
  -- the framed points at an end
  have hend : ∀ j, ∀ t ∈ endTimes (σ j).2 (ρ (σ j)), framedPointsAt (e (σ j).1) (Icc 0 1) t =
      tangentPairMap (halfThickChart (κ f) ε) ''
        oriented (!(σ j).2) (framedPointsAt (H j) (Ici 0) (ξ (σ j) t)) := fun j t ht => by
    rw [image_oriented]
    refine (hl j).framedPointsAt_eq (hch j) (heightTilt_port ε k j) (fun p hp => ?_) ht
    exact hk.mdifferentiableAt_halfThickChart hb ε (hp ▸ hwin (hplace j))
  refine ⟨δ₀, hδ₀, fun δ hδ => subset_antisymm ?_ ?_⟩
  · rintro x ⟨hxW, p, ⟨hp0, hp1⟩, hpx⟩
    have hpQ : ∀ q ∈ Q, q ≠ x.1 := by
      rintro q hq rfl
      exact hout p.1.1 p.1.2 ((le_abs_self _).trans_lt (hp0.trans_le hδ)) hp1.le
        ⟨x.1, hq, (congrArg Prod.fst hpx).symm⟩
    rw [hW.2.1] at hxW
    rcases hxW with h1 | h1
    · obtain ⟨i, t, -, _, _, _, -, -, rfl⟩ := mem_iUnion.1 h1
      exact absurd rfl (hpQ _ (hQc i t))
    · obtain ⟨j, h1⟩ := mem_iUnion.1 h1
      rw [framedPoints_eq_iUnion] at h1
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h1
      have hxj : (e j t).proj = x.1 := by
        obtain ⟨_, _, _, -, -, rfl⟩ := hxt
        rfl
      obtain ⟨i, rfl, hi⟩ : ∃ i, (σ i).1 = j ∧ depth (σ i).2 t < ρ (σ i) / 2 := by
        by_contra! h2
        refine hpQ _ (hQe j t ht ?_) hxj
        rintro b ⟨i, hi⟩
        have h3 := h2 i (by rw [hi])
        rwa [hi] at h3
      have hti : t ∈ endTimes (σ i).2 (ρ (σ i)) := ⟨ht, hi.trans (half_lt_self (hl i).pos)⟩
      rw [hend i t hti] at hxt
      obtain ⟨y, hy, rfl⟩ := hxt
      refine ⟨y, ⟨mem_halfPortPicture_ofFn.2 ⟨i, mem_oriented_framedPoints.2
        ⟨_, ((hl i).mem t hti).1, hy⟩⟩, ?_⟩, rfl⟩
      have h2 : y.1.1.1 = p.1.1 := by
        refine hk.injOn_port f k ⟨y.1.1.2, ?_⟩ ⟨p.1.2, hwin hp1⟩ (congrArg Prod.fst hpx).symm
        rw [fst_of_mem_oriented hy]
        exact hwin (hplace i)
      show y.1.1.1 ∈ portWindow k δ
      rw [h2]
      exact ⟨hp0, hp1⟩
  · rintro _ ⟨y, ⟨hy, hyw⟩, rfl⟩
    obtain ⟨j, hy⟩ := mem_halfPortPicture_ofFn.1 hy
    obtain ⟨r, hr, hyr⟩ := mem_oriented_framedPoints.1 hy
    have hρ := (hl j).pos
    have hρ' := (hl j).lt_half
    set t₁ := depth (σ j).2 (ρ (σ j) / 2) with ht₁'
    have hd : depth (σ j).2 t₁ = ρ (σ j) / 2 := depth_depth _ _
    have ht₁ : t₁ ∈ endTimes (σ j).2 (ρ (σ j)) :=
      ⟨depth_mem ⟨by linarith, by linarith⟩, hd.trans_lt (half_lt_self hρ)⟩
    -- the point at this time keeps away from the window
    have h1 : δ₀ ≤ ξ (σ j) t₁ := by
      by_contra! h1
      refine hout !₂[ξ (σ j) t₁, strandPlace k N j] ((hl j).mem t₁ ht₁).1 h1 (hplace j).le
        ⟨_, hQe (σ j).1 t₁ ht₁.1 ?_, ?_⟩
      · rintro b ⟨i, hi⟩
        rcases eq_or_ne b (σ j).2 with rfl | hbj
        · exact hd.ge
        · have h2 := (hl i).lt_half
          rw [hi] at h2
          rw [depth_of_ne hbj, hd]
          linarith
      · rw [(hl j).eq_upAt t₁ ht₁]
        refine (hch j _ ((hl j).mem t₁ ht₁).2).trans (congrArg (κ f) ((𝓡∂ 2).right_inv ?_))
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact ((hl j).mem t₁ ht₁).1
    have h2 : r < δ := by
      have h3 : |y.1.1.1 0| < δ := hyw.1
      have h4 : y.1.1.1 0 = r := by
        rw [fst_of_mem_oriented hyr]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (val_halfPoint hr _)
      rw [h4] at h3
      exact (le_abs_self r).trans_lt h3
    obtain ⟨t, ht, rfl⟩ := (hl j).exists_eq ht₁ ⟨hr, (h2.trans_le (hδ.trans h1)).le⟩
    refine ⟨?_, y.1, hyw, rfl⟩
    rw [hW.2.1]
    refine .inr (mem_iUnion.2 ⟨(σ j).1, ?_⟩)
    rw [framedPoints_eq_iUnion]
    exact mem_iUnion₂.2 ⟨t, ht.1, (hend j t ht).superset (mem_image_of_mem _ hyr)⟩

end FurtherTheorems.SLnInjective
