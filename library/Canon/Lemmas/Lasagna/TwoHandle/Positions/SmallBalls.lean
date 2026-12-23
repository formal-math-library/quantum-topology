/-
The balls of a filling shrunk so that their projections to the discs of the handles are small.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Shrink
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.Moves

/-!
# Balls with small projections

Along an isotopy the points of a small ball stay near the moving centre.  So an isotopy which
shrinks the balls of a filling makes their projections to the first coordinates of the closed
unit discs of the handles small at all times at once.

## Main definitions

* `Lasagna.HandleChart.HasSmallBalls`: sets whose projections have small diameter.

## Main results

* `Lasagna.isCompact_stages`: the stages of an isotopy sweep out a compact set of interior
  points.
* `Lasagna.HandleChart.exists_isIsotopyTo_small`: the shrunk filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

omit [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The stages between two times of an isotopy sweep out, from a compact set of interior points,
such a set. -/
theorem isCompact_stages {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2) (a b : ℝ)
    {X : Set W} (hX : IsCompact X) (hXi : ∀ x ∈ X, (𝓡∂ 4).IsInteriorPoint x) :
    IsCompact ((fun q : ℝ × W => ψ q.1 q.2) '' (Icc a b ×ˢ X)) ∧
      ∀ y ∈ (fun q : ℝ × W => ψ q.1 q.2) '' (Icc a b ×ˢ X), (𝓡∂ 4).IsInteriorPoint y := by
  refine ⟨(isCompact_Icc.prod hX).image hψ.continuous, ?_⟩
  rintro _ ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩
  exact (((ψ u).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1 (hXi x hx)

namespace HandleChart

variable {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- Over the closed unit disc of every handle the projection of each of the sets `B` to the first
coordinate has diameter less than `δ`. -/
def HasSmallBalls (H : HandleChart o g η T) {κ : Type} (δ : ℝ) (B : κ → Set W) : Prop :=
  ∀ j i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
    ∀ q' ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, H i q ∈ B j → H i q' ∈ B j → dist q.1 q'.1 < δ

variable {H : HandleChart o g η T}

/-- **Near a point all stages have small projections**: two points near a given one stay, at
all times, at points with near projections. -/
theorem eventually_dist_fst_lt (hm : IsHandleMaps o T g η) {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    {X : Set W} (hX : IsCompact X) (hXi : ∀ x ∈ X, (𝓡∂ 4).IsInteriorPoint x) (c : W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 c ×ˢ 𝓝 c, ∀ u ∈ Icc (0 : ℝ) 1, y.1 ∈ X → y.2 ∈ X →
      ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        ψ u y.1 = H i q → ψ u y.2 = H i q' → dist q.1 q'.1 < δ := by
  obtain ⟨hS, hSi⟩ := isCompact_stages hψ 0 1 hX hXi
  obtain ⟨r, hr, -, -, hrad⟩ := H.exists_radius hm hS hSi (r₀ := 0) one_pos
  let Q : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r
  have hQd : Q ⊆ handleDomain :=
    prod_mono (closedBall_subset_ball one_lt_two) (closedBall_subset_ball hr.2)
  let M : Set (W × W) := ⋃ i, (fun p : (ℂ × ℂ) × ℂ × ℂ => (H i p.1, H i p.2)) ''
    ((Q ×ˢ Q) ∩ {p | δ ≤ dist p.1.1 p.2.1})
  have hM : IsClosed M := by
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    refine (((((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right ?_))
        |>.image_of_continuousOn ?_
    · exact isClosed_le continuous_const
        ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd))
    · exact (((H.contMDiffOn_apply i).continuousOn.mono hQd).prodMap
        ((H.contMDiffOn_apply i).continuousOn.mono hQd)).mono inter_subset_left
  have hdiag : ∀ x : W, (x, x) ∉ M := by
    intro x hx
    obtain ⟨i, ⟨q, q'⟩, ⟨⟨hq, hq'⟩, hd⟩, e⟩ := mem_iUnion.1 hx
    have e' : H i q = H i q' := (congrArg Prod.fst e).trans (congrArg Prod.snd e).symm
    have hqq : q = q' := H.injOn_apply i (hQd hq) (hQd hq') e'
    exact absurd (show δ ≤ dist q.1 q'.1 from hd) (by rw [hqq, dist_self]; exact not_le.2 hδ)
  rw [← nhds_prod_eq]
  refine Eventually.mono (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : W × W) (u : ℝ) => u ∈ Icc (0 : ℝ) 1 → y.1 ∈ X → y.2 ∈ X →
      ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        ψ u y.1 = H i q → ψ u y.2 = H i q' → dist q.1 q'.1 < δ) fun u _ => ?_)
    fun y hy u hu => hy u hu hu
  have hcont : Continuous fun p : (W × W) × ℝ => (ψ p.2 p.1.1, ψ p.2 p.1.2) :=
    (hψ.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (hψ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  filter_upwards [(hcont.continuousAt (x := ((c, c), u))).preimage_mem_nhds
    (hM.isOpen_compl.mem_nhds (hdiag (ψ u c)))] with p hp
  intro hu hy hy' i q hq q' hq' e e'
  by_contra hd
  have key : ∀ {z : W} {x : ℂ × ℂ}, z ∈ X → x ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 →
      ψ p.2 z = H i x → x ∈ Q := fun {z x} hz hx hzx => by
    refine ⟨hx.1, mem_closedBall_zero_iff.2 ?_⟩
    rcases hrad i x ⟨closedBall_subset_ball one_lt_two hx.1, hx.2⟩
      ⟨(p.2, z), ⟨hu, hz⟩, hzx⟩ with h | h
    · exact h.le
    · linarith [mem_closedBall_zero_iff.1 hx.1, hr.2]
  exact hp (mem_iUnion.2 ⟨i, (q, q'), ⟨⟨key hy hq e, key hy' hq' e'⟩, not_lt.1 hd⟩,
    Prod.ext e.symm e'.symm⟩)

/-- **Balls with small projections at all times.**  An isotopy which moves only points of a
prescribed neighbourhood of the balls shrinks them so much that along a given isotopy all their
stages have small projections. -/
theorem exists_isIsotopyTo_small (hm : IsHandleMaps o T g η)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    {δ : ℝ} (hδ : 0 < δ) {O : Set W} (hO : IsOpen O) (hFO : ∀ j, (F.ball j).image ⊆ O) :
    ∃ (θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      F.IsIsotopyTo θ F' ∧ (∀ t, ∀ y ∉ O, θ t y = y) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, H.HasSmallBalls δ fun j => ψ u '' (F'.ball j).image := by
  classical
  obtain ⟨X, hX, hXi, -, hBX⟩ := F.exists_compact_interior
  have hcts : ∀ j, ContinuousOn (F.ball j).toFun (closedBall 0 1) := fun j => by
    obtain ⟨U, -, hU, hsm, -⟩ := (F.ball j).exists_open'
    exact hsm.continuousOn.mono hU
  have hopen : ∀ j, IsOpen ((F.ball j).toFun '' ball 0 1) := fun j => by
    obtain ⟨U, -, hU, -, hloc, -⟩ := (F.ball j).exists_isLocalDiffeomorphAt
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun z hz =>
      hloc z (hU (ball_subset_closedBall hz))
  have hV : ∀ j, ∃ V : Set W, IsOpen V ∧ (F.ball j).centre ∈ V ∧ V ⊆ (F.ball j).image ∧
      ∀ y ∈ V, ∀ y' ∈ V, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
        ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        ∀ q' ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
          ψ u y = H i q → ψ u y' = H i q' → dist q.1 q'.1 < δ := fun j => by
    obtain ⟨t, ht, ht'⟩ := mem_prod_self_iff.1
      (eventually_dist_fst_lt (H := H) hm hψ hX hXi (F.ball j).centre hδ)
    obtain ⟨V, hVt, hV, hc⟩ := _root_.mem_nhds_iff.1 (inter_mem ht
      ((hopen j).mem_nhds ⟨0, mem_ball_self one_pos, rfl⟩))
    exact ⟨V, hV, hc, fun y hy => image_mono ball_subset_closedBall (hVt hy).2,
      fun y hy y' hy' u hu => ht' (show (y, y') ∈ t ×ˢ t from ⟨(hVt hy).1, (hVt hy').1⟩) u hu
        (hBX j (image_mono ball_subset_closedBall (hVt hy).2))
        (hBX j (image_mono ball_subset_closedBall (hVt hy').2))⟩
  choose V hVo hVc hVs hVd using hV
  obtain ⟨θ, hθ, hθO, hdis⟩ := exists_isFixingIsotopy_balls_disjoint F.ball F.disjoint'
    (C := (⋃ j, V j)ᶜ) (isOpen_iUnion hVo).isClosed_compl
    (fun j h => h (mem_iUnion.2 ⟨j, hVc j⟩)) hO hFO
  obtain ⟨F', hF', -, -⟩ := F.exists_isIsotopyTo hθ.contMDiff hθ.apply_zero hθ.apply_boundary
  refine ⟨θ, F', hF', hθO, fun u hu j i q hq q' hq' e e' => ?_⟩
  obtain ⟨y, hy, hyq⟩ := e
  obtain ⟨y', hy', hyq'⟩ := e'
  rw [← image_image_ball hF' j] at hy hy'
  -- a connected set in disjoint open sets lies in one of them
  have hconn : IsPreconnected (θ 1 '' (F.ball j).image) :=
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).isPreconnected.image _
      (hcts j)).image _ (θ 1).continuous.continuousOn
  have hsub : θ 1 '' (F.ball j).image ⊆ ⋃ k, V k := fun x hx =>
    not_not.1 fun h => disjoint_left.1 (hdis j) hx h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hy)
  have hall : θ 1 '' (F.ball j).image ⊆ V k := by
    refine hconn.subset_left_of_subset_union (hVo k)
      (isOpen_biUnion fun l (_ : l ∈ ({k}ᶜ : Set ι)) => hVo l) ?_ (fun x hx => ?_) ⟨y, hy, hk⟩
    · refine disjoint_iUnion₂_right.2 fun l hl => ?_
      exact (F.disjoint' (Ne.symm hl)).mono (hVs k) (hVs l)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hx)
      by_cases e : l = k
      · exact Or.inl (e ▸ hl)
      · exact Or.inr (mem_biUnion (mem_compl_singleton_iff.2 e) hl)
  exact hVd k y hk y' (hall hy') u hu i q hq q' hq' hyq hyq'

end HandleChart

end Lasagna

end
