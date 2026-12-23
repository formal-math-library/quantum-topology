import Canon.Lemmas.Manifold.DiscNonseparating
import Mathlib.Analysis.Complex.Circle

/-!
# The boundary circle of a disc added to a family of circles

A family of curves on a surface has exactly one basepoint in every component of its complement. This
stays true if the boundary circle of a closed disc off the curves and the basepoints is added, with
a new basepoint in the disc.

## Main statements

* `Published2.Links.existsUnique_mem_component_vecCons`.
-/

namespace Published2.Links

open Set Metric Topology Matrix

/-- Add to the curves `γ i` the boundary circle `c` of a closed disc off the curves and the
basepoints, and to the basepoints a point inside the disc. If every component of the complement held
exactly one basepoint before, it does so afterwards. -/
theorem existsUnique_mem_component_vecCons {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {n k : ℕ} {γ : Fin n → Circle → X} {w : Fin k → X}
    (hγ : IsClosed (⋃ i, range (γ i)))
    (h : ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p)
    {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (closedBall 0 1))
    (ho : IsOpen (φ '' ball 0 1)) (hφγ : Disjoint (φ '' closedBall 0 1) (⋃ i, range (γ i)))
    (hφw : ∀ m, w m ∉ φ '' closedBall 0 1) {c : Circle → X} (hc : range c = φ '' sphere 0 1) {q : X}
    (hq : q ∈ φ '' ball 0 1) :
    ∀ p ∉ ⋃ i, range (vecCons c γ i),
      ∃! m, vecCons q w m ∈ connectedComponentIn (⋃ i, range (vecCons c γ i))ᶜ p := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  set G := ⋃ i, range (γ i)
  have hG : ⋃ i, range (vecCons c γ i) = range c ∪ G := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, cons_val_zero, cons_val_succ, mem_union, G]
  set K := φ '' closedBall 0 1
  set O := φ '' ball 0 1
  have hOK : O ⊆ K := image_mono ball_subset_closedBall
  have hK : IsClosed K := ((isCompact_closedBall 0 1).image_of_continuousOn hφ).isClosed
  have hKc : K = O ∪ range c := by rw [hc, ← image_union, ball_union_sphere]
  have hOc : Disjoint O (range c) := by
    rw [hc, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [hi (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hyx] at hy
    exact (mem_ball.1 hx).ne (mem_sphere.1 hy)
  have hOp : IsPreconnected O :=
    (convex_ball 0 1).isPreconnected.image φ (hφ.mono ball_subset_closedBall)
  have hKp : IsPreconnected K := (convex_closedBall 0 1).isPreconnected.image φ hφ
  have hcov : (range c ∪ G)ᶜ ⊆ O ∪ Kᶜ := fun x hx => by
    by_cases hxK : x ∈ K
    · rw [hKc] at hxK
      exact Or.inl (hxK.resolve_right fun hxc => hx (Or.inl hxc))
    · exact Or.inr hxK
  have hdis : Disjoint O Kᶜ := disjoint_compl_right_iff_subset.2 hOK
  rw [hG]
  intro p hp
  by_cases hpK : p ∈ K
  · have hpO : p ∈ O := (hcov hp).resolve_right (not_not.2 hpK)
    have hcomp : connectedComponentIn (range c ∪ G)ᶜ p = O := by
      refine Subset.antisymm ?_ (hOp.subset_connectedComponentIn hpO fun x hx => ?_)
      · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hK.isOpen_compl hdis
          ((connectedComponentIn_subset _ _).trans hcov) ⟨p, mem_connectedComponentIn hp, hpO⟩
      · exact fun hx' => hx'.elim (disjoint_left.1 hOc hx) (disjoint_left.1 hφγ (hOK hx))
    rw [hcomp]
    refine ⟨0, hq, fun m hm => ?_⟩
    cases m using Fin.cases with
    | zero => rfl
    | succ m => exact absurd (hOK hm) (hφw m)
  · have hpG : p ∉ G := fun hp' => hp (Or.inr hp')
    set C := connectedComponentIn Gᶜ p
    have hCK : IsPreconnected (C \ K) := by
      by_cases hne : (K ∩ C).Nonempty
      · obtain ⟨x, hxK, hxC⟩ := hne
        have hsub : K ⊆ C := by
          have h1 := hKp.subset_connectedComponentIn hxK (subset_compl_iff_disjoint_right.2 hφγ)
          rwa [← connectedComponentIn_eq hxC] at h1
        exact Manifold.isPreconnected_sdiff_image_closedBall hγ.isOpen_compl.connectedComponentIn
          isPreconnected_connectedComponentIn hφ hi hsub
      · rw [not_nonempty_iff_eq_empty, inter_comm, ← disjoint_iff_inter_eq_empty] at hne
        rw [hne.sdiff_eq_left]
        exact isPreconnected_connectedComponentIn
    have hcomp : connectedComponentIn (range c ∪ G)ᶜ p = C \ K := by
      refine Subset.antisymm (subset_inter ?_ ?_)
        (hCK.subset_connectedComponentIn ⟨mem_connectedComponentIn hpG, hpK⟩ fun x hx => ?_)
      · exact connectedComponentIn_mono p (compl_subset_compl.2 subset_union_right)
      · exact isPreconnected_connectedComponentIn.subset_right_of_subset_union ho hK.isOpen_compl
          hdis ((connectedComponentIn_subset _ _).trans hcov) ⟨p, mem_connectedComponentIn hp, hpK⟩
      · exact fun hx' => hx'.elim (fun hxc => hx.2 (hKc ▸ Or.inr hxc))
          (connectedComponentIn_subset _ _ hx.1)
    rw [hcomp]
    obtain ⟨m, hm, hmu⟩ := h p hpG
    refine ⟨m.succ, ⟨hm, hφw m⟩, fun l hl => ?_⟩
    cases l using Fin.cases with
    | zero => exact absurd (hOK hq) hl.2
    | succ l => exact congrArg Fin.succ (hmu l hl.1)

end Published2.Links
