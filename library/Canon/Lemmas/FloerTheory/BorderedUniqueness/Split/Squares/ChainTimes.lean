/-
The times at which a chain of arcs meets shrinking sets.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerBreaking
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finite.Sum
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The times of meeting along a chain

Let paths of arcs form a chain whose limits meet a closed set `Q` at finitely many points only and
pass from point to point off `Q`, and let sets `U n` shrink to `Q`.  Then after some time the
points of the `n`th path in `U n` are near boundedly many points: the translates of the finitely
many points at which the limits meet `Q`.

## Main result

* `FloerTheory.BorderedUniqueness.exists_times_of_chain`: the points.
-/

open Set Metric Filter FloerAnalysis.CornerBreaking
open scoped Topology

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [MetricSpace X]
  {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)}

/-- A compact set off a closed set stays, with everything near it, off the shrinking sets. -/
theorem eventually_forall_notMem_of_dist_le {Q : Set X} (hQ : IsClosed Q) {U : ℕ → Set X}
    (hU : ∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, U n ⊆ V) {K : Set X}
    (hK : IsCompact K) (hKQ : Disjoint K Q) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ y, (∃ k ∈ K, dist y k ≤ η) → y ∉ U n := by
  obtain ⟨c, hc, hdis⟩ := hKQ.exists_thickenings hK hQ
  refine ⟨c / 2, half_pos hc, (hU _ isOpen_thickening (self_subset_thickening hc Q)).mono
    fun n hn y ⟨k, hk, hyk⟩ hyU => ?_⟩
  exact disjoint_left.1 hdis (mem_thickening_iff.2 ⟨k, hk, hyk.trans_lt (half_lt_self hc)⟩)
    (hn hyU)

/-- **The times of meeting along a chain.**  After some time the points of the paths in the
shrinking sets are near boundedly many points. -/
theorem exists_times_of_chain {a : ℕ → ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line γ a g g') {Q : Set X} (hQ : IsClosed Q) (hg : ∀ s, g s ∉ Q)
    (hline : ∀ v, Line v → Continuous v ∧ {q : Icc (0 : ℝ) 1 × ℝ | v q.2 q.1 ∈ Q}.Finite ∧
      ∀ g₁, Tendsto v atTop (𝓝 g₁) → ∀ s, g₁ s ∉ Q)
    {U : ℕ → Set X} (hU : ∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, U n ⊆ V) :
    ∃ (m : ℕ) (Z : ℕ → Fin m → ℝ × ℝ), ∀ ε > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t →
      ∀ s : Icc (0 : ℝ) 1, γ n t s ∈ U n → ∃ i, dist ((s : ℝ), t) (Z n i) ≤ ε := by
  have hnear : ∀ g₀ : C(Icc (0 : ℝ) 1, X), (∀ s, g₀ s ∉ Q) → ∃ η > 0, ∀ᶠ n in atTop,
      ∀ g₂, dist g₂ g₀ ≤ η → ∀ s, g₂ s ∉ U n := fun g₀ h₀ => by
    obtain ⟨η, hη, hev⟩ := eventually_forall_notMem_of_dist_le hQ hU
      (isCompact_range g₀.continuous) (disjoint_left.2 fun _ ⟨s, hs⟩ hq => h₀ s (hs ▸ hq))
    exact ⟨η, hη, hev.mono fun n hn g₂ hg₂ s =>
      hn _ ⟨_, mem_range_self s, (ContinuousMap.dist_apply_le_dist s).trans hg₂⟩⟩
  induction h with
  | @nil a g h =>
    obtain ⟨η, hη, hev⟩ := hnear g hg
    obtain ⟨L, hL⟩ := h η hη
    exact ⟨0, fun _ => Fin.elim0, fun ε _ => ⟨L, (hL.and hev).mono fun n hn t ht s hs =>
      absurd hs (hn.2 _ (hn.1 t ht) s)⟩⟩
  | @cons a τ g g₁ g' v hτ hv _ hbot htop hlim h hrest ih =>
    obtain ⟨hvc, hfin, hend⟩ := hline v hv
    obtain ⟨m, Z, hZ⟩ := ih (hend g₁ htop)
    obtain ⟨η, hη, hev⟩ := hnear g hg
    obtain ⟨L₁, hL₁⟩ := h η hη
    set P := {q : Icc (0 : ℝ) 1 × ℝ | v q.2 q.1 ∈ Q}
    have := hfin.to_subtype
    obtain ⟨M, ⟨f⟩⟩ := Finite.exists_equiv_fin (P ⊕ Fin m)
    refine ⟨M, fun n i => Sum.elim (fun q : P => ((q.1.1 : ℝ), q.1.2 + τ n)) (Z n) (f.symm i),
      fun ε hε => ?_⟩
    obtain ⟨L₂, hL₂⟩ := hZ ε hε
    refine ⟨L₁, ?_⟩
    set R := max |L₁| |L₂|
    set K : Set (Icc (0 : ℝ) 1 × ℝ) := (univ ×ˢ Icc (-R) R) \ ⋃ q ∈ P, ball q ε
    have hKc : IsCompact K := (isCompact_univ.prod isCompact_Icc).diff
      (isOpen_biUnion fun _ _ => isOpen_ball)
    have hev' : Continuous fun q : Icc (0 : ℝ) 1 × ℝ => v q.2 q.1 :=
      ContinuousEval.continuous_eval.comp ((hvc.comp continuous_snd).prodMk continuous_fst)
    obtain ⟨η', hη', hoff⟩ := eventually_forall_notMem_of_dist_le hQ hU (hKc.image hev')
      (disjoint_left.2 fun _ ⟨q, hq, hqy⟩ hy => hq.2
        (mem_biUnion (show q ∈ P from show v q.2 q.1 ∈ Q by rwa [← hqy] at hy) (mem_ball_self hε)))
    filter_upwards [hL₁, hev, hL₂, hoff, hlim R η' hη'] with n hn₁ hnear' hn₂ hoff' hn
    intro t ht s hs
    by_cases h₁ : t ≤ τ n - L₁
    · exact absurd hs (hnear' _ (hn₁ t ht h₁) s)
    by_cases h₂ : τ n + L₂ ≤ t
    · obtain ⟨i, hi⟩ := hn₂ t h₂ s hs
      exact ⟨f (Sum.inr i), by simpa using hi⟩
    by_contra! hfar
    have hR : t - τ n ∈ Icc (-R) R := ⟨by linarith [le_abs_self L₁, le_max_left |L₁| |L₂|],
      by linarith [le_abs_self L₂, le_max_right |L₁| |L₂|]⟩
    have hqK : (s, t - τ n) ∈ K := by
      refine ⟨⟨mem_univ _, hR⟩, fun hq => ?_⟩
      obtain ⟨q, hqP, hqd⟩ := mem_iUnion₂.1 hq
      have := hfar (f (Sum.inl ⟨q, hqP⟩))
      rw [Equiv.symm_apply_apply, Sum.elim_inl, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        show t - (q.2 + τ n) = t - τ n - q.2 by ring] at this
      rw [mem_ball, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hqd
      linarith
    refine hoff' _ ⟨_, mem_image_of_mem _ hqK, ?_⟩ hs
    have := hn _ hR
    rw [add_sub_cancel] at this
    exact (ContinuousMap.dist_apply_le_dist s).trans this

end FloerTheory.BorderedUniqueness
