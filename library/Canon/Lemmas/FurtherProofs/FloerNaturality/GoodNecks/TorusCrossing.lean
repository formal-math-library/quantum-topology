/-
Discs in a torus that are constant or open near their edges are constant.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TorusLines

/-!
# Discs at the crossing of a meridian and a longitude

A Whitney disc in the torus of two angles between a meridian and a longitude, which near every inner
point over a neighbourhood of the two circles is constant or an open map, up to finitely many
points, is constant: it is the crossing of the two circles.

## Main results

* `FurtherProofs.FloerNaturality.eq_mk_of_isWhitneyDisk`: the theorem.
-/

open Set Metric Filter Topology HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A disc that is locally constant off finitely many inner points near one of its points is
constant there. -/
theorem eqOn_ball_of_eventually_eq {T : Type*} [TopologicalSpace T] [T2Space T]
    {u : closedBall (0 : ℂ) 1 → T} (hu : Continuous u) {E : Set ℂ} (hE : E.Finite)
    {z : closedBall (0 : ℂ) 1} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ w ∈ ball z δ, ‖(w : ℂ)‖ < 1 → (w : ℂ) ∉ E → ∀ᶠ w' in 𝓝 w, u w' = u w) :
    ∀ w ∈ ball z δ, u w = u z := by
  set W : Set ℂ := (ball (z : ℂ) δ ∩ ball 0 1) \ E with hW
  have hWo : IsOpen (ball (z : ℂ) δ ∩ ball 0 1) := isOpen_ball.inter isOpen_ball
  have hWsub : W ⊆ closedBall 0 1 := fun w hw => ball_subset_closedBall hw.1.2
  have hcl : ∀ w ∈ ball z δ, w ∈ closure (Subtype.val ⁻¹' W : Set (closedBall (0 : ℂ) 1)) := by
    intro w hw
    have h1 : (w : ℂ) ∈ closure (ball (z : ℂ) δ ∩ ball 0 1) := isOpen_ball.inter_closure
      ⟨hw, by rw [closure_ball _ one_ne_zero]; exact w.2⟩
    have h2 := closure_minimal ((hE.countable.dense_compl ℝ).open_subset_closure_inter hWo)
      isClosed_closure h1
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hWsub]
    exact h2
  have hpre : IsPreconnected (Subtype.val ⁻¹' W : Set (closedBall (0 : ℂ) 1)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hWsub]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hWo
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hE
  obtain ⟨w₀, hw₀⟩ := closure_nonempty_iff.1 ⟨z, hcl z (mem_ball_self hδ)⟩
  have hT : IsClosed {w | u w = u w₀} := isClosed_singleton.preimage hu
  have hin : ∀ w ∈ (Subtype.val ⁻¹' W : Set (closedBall (0 : ℂ) 1)), u w = u w₀ →
      w ∈ interior {w | u w = u w₀} := fun w hw he => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [h w hw.1.1 (mem_ball_zero_iff.1 hw.1.2) hw.2] with w' hw'
    exact hw'.trans he
  have hconst := (hpre.subset_of_closure_inter_subset isOpen_interior ⟨w₀, hw₀, hin w₀ hw₀ rfl⟩
    fun w ⟨hw, hw'⟩ => hin w hw' (hT.closure_subset (closure_mono interior_subset hw))).trans
      interior_subset
  have hball : ∀ w ∈ ball z δ, u w = u w₀ := fun w hw =>
    hT.closure_subset (closure_mono hconst (hcl w hw))
  exact fun w hw => (hball w hw).trans (hball z (mem_ball_self hδ)).symm

/-- **A disc that is constant or open near the circles is constant.**  Let a closed set `Q` of the
torus miss a meridian and a longitude, and let a Whitney disc between them be locally constant or
open at its inner points over the complement of `Q`, off a finite set.  Then it is the crossing of
the two circles. -/
theorem eq_mk_of_isWhitneyDisk {x₀ y₀ : ℝ} {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) {E : Set ℂ} (hE : E.Finite)
    {Q : Set AngleTorus} (hQ : IsClosed Q)
    (hQxy : ∀ p ∈ Q, p.1 ≠ Circle.exp x₀ ∧ p.2 ≠ Circle.exp y₀)
    (hloc : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → (w : ℂ) ∉ E → u w ∉ Q →
      (∀ᶠ w' in 𝓝 w, u w' = u w) ∨ 𝓝 (u w) ≤ map u (𝓝 w)) (w : closedBall (0 : ℂ) 1) :
    u w = AngleTorus.mk (Circle.exp x₀) (Circle.exp y₀) := by
  have hA : IsOpen ((fun p : AngleTorus => p.1) '' Q)ᶜ :=
    (hQ.isCompact.image AngleTorus.continuous_fst).isClosed.isOpen_compl
  have hB : IsOpen ((fun p : AngleTorus => p.2) '' Q)ᶜ :=
    (hQ.isCompact.image AngleTorus.continuous_snd).isClosed.isOpen_compl
  -- the values at the exceptional points and the values taken on open sets
  have hC : ((u '' (Subtype.val ⁻¹' E)) ∪ {p | (interior (u ⁻¹' {p})).Nonempty}).Countable := by
    refine ((hE.preimage Subtype.val_injective.injOn).image u).countable.union
      (PairwiseDisjoint.countable_of_isOpen (s := fun p => interior (u ⁻¹' {p}))
        (fun p _ q _ hpq => ?_) (fun _ _ => isOpen_interior) fun p hp => hp)
    exact Disjoint.mono interior_subset interior_subset
      (Disjoint.preimage u (disjoint_singleton.2 hpq))
  have hconst : ∀ w' : closedBall (0 : ℂ) 1, ‖(w' : ℂ)‖ < 1 → (w' : ℂ) ∉ E →
      (u w').1 ∈ ((fun p : AngleTorus => p.1) '' Q)ᶜ → ∀ᶠ w'' in 𝓝 w', u w'' = u w' := by
    intro w' hw' hE' hA'
    refine (hloc w' hw' hE' fun h => hA' ⟨_, h, rfl⟩).resolve_right
      (not_nhds_le_map_of_isWhitneyDisk hu hC (fun v hv hvQ hvC => ?_) hA hB
        (fun p hp h => h ⟨p, hp, rfl⟩) (fun p hp h => h ⟨p, hp, rfl⟩) (Or.inl hA'))
    exact (hloc v hv (fun h => hvC (Or.inl ⟨v, h, rfl⟩)) hvQ).resolve_left fun h =>
      hvC (Or.inr ⟨v, mem_interior_iff_mem_nhds.2 h⟩)
  -- so the points over the crossing form an open and closed set
  have hclopen : IsClopen (u ⁻¹' {AngleTorus.mk (Circle.exp x₀) (Circle.exp y₀)}) := by
    refine ⟨isClosed_singleton.preimage u.continuous, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    have hzA : (u z).1 ∈ ((fun p : AngleTorus => p.1) '' Q)ᶜ := by
      rintro ⟨p, hp, he⟩
      exact (hQxy p hp).1 (he.trans (congrArg Prod.fst hz))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hA.preimage (AngleTorus.continuous_fst.comp u.continuous)).mem_nhds hzA)
    filter_upwards [ball_mem_nhds z hδ] with w' hw'
    exact (eqOn_ball_of_eventually_eq u.continuous hE hδ
      (fun v hv hv1 hvE => hconst v hv1 hvE (hball hv)) w' hw').trans hz
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hI : (⟨Complex.I, by simp⟩ : closedBall (0 : ℂ) 1) ∈
      u ⁻¹' {AngleTorus.mk (Circle.exp x₀) (Circle.exp y₀)} :=
    Prod.ext (hu.2.2.2 _ (by simp) (by simp)) (hu.2.2.1 _ (by simp) (by simp))
  exact (hclopen.eq_univ ⟨_, hI⟩).ge (mem_univ w)

end FurtherProofs.FloerNaturality
