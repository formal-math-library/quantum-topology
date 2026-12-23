/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.WallEnd
import Canon.Lemmas.Skein.SLnCut.VertexPatch

/-!
# Moving an edge of a web near an end on a wall

A family of short framed curves that can take the place of an edge of a web near an end on a wall,
inside a set that the rest of the web avoids, gives an isotopy which changes nothing outside this
set.

## Main definitions

* `FurtherTheorems.SLnInjective.IsWallFamily`: the families of short framed curves.

## Main results

* `FurtherTheorems.SLnInjective.IsWallFamily.exists_isotopic`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle FurtherTheory.CornerGeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {j₀ : Fin nE} {b : Bool} {ρ R : ℝ} {N : Set (S × ℝ)}
  {G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The framed curves `G u`, given at the times within `ρ` of the end `b`, can take the place of the
edge `j₀` there, beginning with this edge for `u = 0`: they agree with the edge from the distance
`R` on and are before in the set `N`, which the rest of the web avoids. -/
structure IsWallFamily (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (j₀ : Fin nE) (b : Bool)
    (ρ R : ℝ) (N : Set (S × ℝ))
    (G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The pieces are short. -/
  lt_one : ρ < 1
  /-- Something is changed. -/
  pos : 0 < R
  /-- The changed times are inside. -/
  lt : R < ρ
  /-- The circles avoid the set. -/
  circle : ∀ i t, (c i t).proj ∉ N
  /-- The edges meet it only near the end. -/
  only : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N → j = j₀ ∧ depth b t < ρ
  /-- The family is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
    (fun z : ℝ × ℝ => (G z.1 z.2).proj) (univ ×ˢ endTimes b ρ)
  /-- The framings are continuous. -/
  continuousOn : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (univ ×ˢ endTimes b ρ)
  /-- The framings are independent of the velocities. -/
  linearIndependent : ∀ u, ∀ t ∈ endTimes b ρ,
    LinearIndependent ℝ ![curveVelocity (G u) (endTimes b ρ) t, (G u t).2]
  /-- The family begins with the edge. -/
  zero : ∀ t ∈ endTimes b ρ, G 0 t = e j₀ t
  /-- Outside the pieces are the edge. -/
  eq_of_le : ∀ u, ∀ t ∈ endTimes b ρ, R ≤ depth b t → G u t = e j₀ t
  /-- Inside they stay in the set. -/
  mem : ∀ u, ∀ t ∈ endTimes b ρ, depth b t ≤ R → (G u t).proj ∈ N
  /-- They are embedded. -/
  injOn : ∀ u, InjOn (fun t => (G u t).proj) (endTimes b ρ)
  /-- They leave the wall at once. -/
  interior : ∀ u, ∀ t ∈ endTimes b ρ, 0 < depth b t → (G u t).proj.1 ∈ (𝓡∂ 2).interior S
  /-- They end on the wall. -/
  boundary : ∀ u, (G u (endTime b)).proj.1 ∈ (𝓡∂ 2).boundary S
  /-- Their framing is upward there. -/
  up : ∀ u, ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (G u (endTime b)).2 (0, r)
  /-- They do not pass the other ends on the wall in height. -/
  height : ∀ u y, y ≠ (j₀, b) → (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
    connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (G u (endTime b)).proj.1 →
    (endFrame e y).proj.2 ≠ (G u (endTime b)).proj.2

/-- An end on a wall is no other end. -/
theorem eq_of_proj_eq (hp : IsWebParam n c e) {x y : Fin nE × Bool}
    (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (h : (endFrame e y).proj = (endFrame e x).proj) : y = x :=
  hp.2.2.2.2.2.2.1 y x (by rw [h]; exact hx) hx (by rw [h]) (by rw [h])

namespace IsWallFamily

/-- The pieces are a patch of the edges at the end. -/
theorem isVertexPatch (hG : IsWallFamily c e j₀ b ρ R N G) (hp : IsWebParam n c e)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) (u : ℝ) :
    IsVertexPatch e (endFrame e (j₀, b)).proj b ρ R N fun _ => G u := by
  have hj : ∀ {j}, (endFrame e (j, b)).proj = (endFrame e (j₀, b)).proj → j = j₀ := fun h =>
    congrArg Prod.fst (eq_of_proj_eq hp hx h)
  refine ⟨hG.lt, hG.pos, fun j _ => ⟨?_, ?_, hG.linearIndependent u⟩, fun j h t ht h1 => ?_,
    fun j _ t ht h1 => hG.mem u t ht h1.le, fun j j' h h' t ht t' ht' heq => .inl ⟨?_, ?_⟩,
    fun _ _ _ _ => rfl, fun j j' h h' hne => ?_⟩
  · exact hG.contMDiffOn.comp (t := univ ×ˢ endTimes b ρ) (f := fun t => (u, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => ⟨trivial, ht⟩
  · exact hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨trivial, ht⟩
  · rw [hj h]
    exact hG.eq_of_le u t ht h1
  · rw [hj h, hj h']
  · exact hG.injOn u ht ht' heq
  · exact absurd ((hj h).trans (hj h').symm) hne

/-- **Moving an edge near an end on a wall.** -/
theorem exists_isotopic (hG : IsWallFamily c e j₀ b ρ R N G) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) :
    ∃ (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n),
      IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧ EqOn g (G 1) (endTimes b ρ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, R ≤ depth b t → g t = e j₀ t) ∧ W'.vertices = W.vertices ∧
        W'.frames \ pairsOver N = W.frames \ pairsOver N := by
  have hp := hW.1
  have hP := hG.isVertexPatch hp hx
  set g : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u =>
    spliceEnds e (endFrame e (j₀, b)).proj b R (fun _ => G u) j₀ with hg
  have hin : ∀ u, ∀ t ∈ endTimes b ρ, g u t = G u t := fun u t ht =>
    (hP u).spliceEnds_of_mem rfl ht
  have hout : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, R ≤ depth b t → g u t = e j₀ t := fun u t ht h1 =>
    if_neg fun h => h.2.2.not_ge h1
  have hnear : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → |t - endTime b| < R → t ∈ endTimes b ρ ∧
      depth b t < R := fun ht h1 => by
    rw [← depth_eq_abs ht] at h1
    exact ⟨⟨ht, h1.trans hG.lt⟩, h1⟩
  have hb : endTime b ∈ endTimes b ρ := (hP 0).endTime_mem_endTimes
  have hpar : ∀ u, IsWebParam n c (update e j₀ (g u)) := fun u => by
    refine isWebParam_update_wall hp j₀ b (η := R) (hG.lt.trans hG.lt_one) hx
      ((hP u).isFramedCurve_spliceEnds hp j₀)
      (fun t ht h1 => hout u t ht (h1.trans_eq (depth_eq_abs ht).symm)) ?_ ?_
      (fun t ht h1 => ?_) (fun i t t' ht' h1 heq => ?_) (fun t ht h1 j hj t' ht' heq => ?_)
      (fun t ht h1 t' ht' heq => ?_) fun y hy hyb hc => ?_
    · rw [hin u _ hb]
      exact hG.boundary u
    · rw [hin u _ hb]
      exact hG.up u
    · obtain ⟨h2, -⟩ := hnear (Ioo_subset_Icc_self ht) h1
      rw [hin u t h2]
      refine hG.interior u t h2 (lt_of_le_of_ne (depth_mem h2.1).1 fun h3 => ?_)
      have h4 : t = endTime b := by
        have h5 := depth_depth b t
        rw [← h3] at h5
        rw [← h5]
        cases b <;> simp [depth, endTime]
      rw [h4] at ht
      cases b <;> simp [endTime] at ht
    · obtain ⟨h2, h3⟩ := hnear ht' h1
      refine hG.circle i t (heq ▸ ?_)
      rw [hin u t' h2]
      exact hG.mem u t' h2 h3.le
    · obtain ⟨h2, h3⟩ := hnear ht h1
      refine hj (hG.only j t' ht' (heq ▸ ?_)).1
      rw [hin u t h2]
      exact hG.mem u t h2 h3.le
    · obtain ⟨h2, h3⟩ := hnear ht h1
      by_cases h4 : t' ∈ endTimes b ρ
      · rw [hin u t h2, hin u t' h4] at heq
        exact hG.injOn u h2 h4 heq
      · have h5 : ρ ≤ depth b t' := not_lt.1 fun h5 => h4 ⟨ht', h5⟩
        rw [hin u t h2, hout u t' ht' (hG.lt.le.trans h5)] at heq
        exact absurd (hG.only j₀ t' ht' (heq ▸ hG.mem u t h2 h3.le)).2 h5.not_gt
    · rw [hin u _ hb] at hc ⊢
      exact hG.height u y hy hyb hc
  have hg0 : EqOn (g 0) (e j₀) (Icc 0 1) := fun t ht => by
    by_cases h1 : t ∈ endTimes b ρ
    · rw [hin 0 t h1, hG.zero t h1]
    · exact hout 0 t ht (hG.lt.le.trans (not_lt.1 fun h2 => h1 ⟨ht, h2⟩))
  obtain ⟨k1, k2⟩ := contMDiffOn_spliceEnds hp (G := fun u _ => G u) hP j₀ fun _ =>
    ⟨hG.contMDiffOn, hG.continuousOn⟩
  obtain ⟨W', hW', hiso⟩ := exists_isotopic_update hW j₀ (G := g) k1 k2 hg0 fun u _ => hpar u
  refine ⟨g 1, W', hW', hiso, hin 1, hout 1, ?_, ?_⟩
  · rw [hW'.2.2.1, hW.2.2.1]
    have h1 : ∀ y, y ≠ (j₀, b) → endFrame (update e j₀ (g 1)) y = endFrame e y := fun y hy =>
      endFrame_update_of_ne (hG.lt.trans hG.lt_one)
        (fun t ht h1 => hout 1 t ht (h1.trans_eq (depth_eq_abs ht).symm)) hy
    have h2 : (endFrame (update e j₀ (g 1)) (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S := by
      simp only [endFrame, update_self]
      rw [hin 1 _ hb]
      exact hG.boundary 1
    have hdis := Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
    ext p
    refine and_congr_right fun hp' => exists_congr fun y => ?_
    rcases eq_or_ne y (j₀, b) with rfl | hy
    · exact ⟨fun h => absurd (h ▸ h2) (hdis hp'), fun h => absurd (h ▸ hx) (hdis hp')⟩
    · rw [h1 y hy]
  · have hkey : ∀ F F' : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
        (∀ t ∈ Icc (0 : ℝ) 1, (F t).proj ∉ N → ∀ᶠ z in 𝓝[Icc 0 1] t, F z = F' z) →
        ∀ x ∉ pairsOver N, x ∈ framedPoints F (Icc 0 1) → x ∈ framedPoints F' (Icc 0 1) := by
      rintro F F' hF _ hxN ⟨t, ht, α, β, γ, hα, hβ, rfl⟩
      have h1 := hF t ht hxN
      have h2 := h1.self_of_nhdsWithin ht
      refine ⟨t, ht, α, β, γ, hα, hβ, ?_⟩
      rw [← curveVelocity_congr_eventually ht h1, h2]
    have hR : ∀ t ∈ Icc (0 : ℝ) 1, R < depth b t → ∀ᶠ z in 𝓝[Icc 0 1] t, g 1 z = e j₀ z := by
      intro t ht h1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioi.preimage (IsBase.continuous_depth b)).mem_nhds h1)] with z hz hz'
      exact hout 1 z hz (le_of_lt hz')
    have hR1 : ∀ t ∈ Icc (0 : ℝ) 1, (g 1 t).proj ∉ N → R < depth b t := fun t ht h1 => by
      by_contra h2
      have h3 : t ∈ endTimes b ρ := ⟨ht, (not_lt.1 h2).trans_lt hG.lt⟩
      exact h1 (hin 1 t h3 ▸ hG.mem 1 t h3 (not_lt.1 h2))
    have hR2 : ∀ t ∈ Icc (0 : ℝ) 1, (e j₀ t).proj ∉ N → R < depth b t := fun t ht h1 => by
      by_contra h2
      have h3 : t ∈ endTimes b ρ := ⟨ht, (not_lt.1 h2).trans_lt hG.lt⟩
      exact h1 (hG.zero t h3 ▸ hG.mem 0 t h3 (not_lt.1 h2))
    rw [hW'.2.1, hW.2.1]
    ext x
    refine and_congr_left fun hxN => or_congr Iff.rfl ?_
    simp only [mem_iUnion]
    refine exists_congr fun j => ?_
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [update_self]
      exact ⟨hkey _ _ (fun t ht h1 => hR t ht (hR1 t ht h1)) x hxN,
        hkey _ _ (fun t ht h1 => (hR t ht (hR2 t ht h1)).mono fun z hz => hz.symm) x hxN⟩
    · rw [update_of_ne hj]

end IsWallFamily

end FurtherTheorems.SLnInjective
