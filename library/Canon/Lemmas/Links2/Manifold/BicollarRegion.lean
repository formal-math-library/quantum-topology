/-
Regions bounded by a smooth bicollar.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Manifold.BicollarSide
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The region that a bicollar bounds

For a smooth bicollar `C` that bounds the open region `V`:

* `Published2.BicollarRegion.apply_mem_closure_iff`: `C (p, t)` lies in the closure of `V` exactly
  when `t ≤ 0`.
* `Published2.BicollarRegion.reverse`: the reversed bicollar bounds the other side.
* `Published2.BicollarRegion.eq_of_isBicollarBounding`: in a connected manifold the bicollar
  determines the region.
-/

open Filter Function Manifold Set Topology
open scoped Manifold ContDiff

namespace Published2.BicollarRegion

variable {EE HE EM HM : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EE HE} {I : ModelWithCorners ℝ EM HM}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HE F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {C : F × ℝ → M} {V V' : Set M}

/-- A point of the bicollar lies in the closure of the region exactly when its level is at
most `0`. -/
theorem apply_mem_closure_iff (h : IsBicollarBounding J I C V) (p : F) (t : ℝ) :
    C (p, t) ∈ closure V ↔ t ≤ 0 := by
  rw [closure_eq_self_union_frontier, h.2.2.2.1, mem_union, h.2.2.2.2, h.2.1.mem_set_image,
    le_iff_lt_or_eq]
  simp

/-- The reversed bicollar bounds the other side. -/
theorem reverse (h : IsBicollarBounding J I C V) :
    IsBicollarBounding J I (fun q => C (q.1, -q.2)) (closure V)ᶜ := by
  have hn : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => -t :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine ⟨fun q => (((Diffeomorph.refl J F ∞).isLocalDiffeomorph.prodMap hn) q).comp _ _ (h.1 _),
    fun p q hpq => ?_, isClosed_closure.isOpen_compl, ?_, fun p t => ?_⟩
  · have h1 := Prod.ext_iff.1 (h.2.1 hpq)
    exact Prod.ext h1.1 (neg_injective h1.2)
  · have h0 : (fun q : F × ℝ => C (q.1, -q.2)) '' (univ ×ˢ {0}) = C '' (univ ×ˢ {0}) := by
      ext x
      simp
    rw [frontier_compl, h0]
    refine Subset.antisymm (frontier_closure_subset.trans h.2.2.2.1.subset) ?_
    rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    refine ⟨subset_closure ((apply_mem_closure_iff h p 0).2 le_rfl), fun hi => ?_⟩
    have hc : Tendsto (fun t => C (p, t)) (𝓝[>] 0) (𝓝 (C (p, 0))) :=
      ((h.1.contMDiff.continuous.comp (Continuous.prodMk_right p)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ :=
      ((hc.eventually (mem_interior_iff_mem_nhds.1 hi)).and self_mem_nhdsWithin).exists
    exact (lt_irrefl _ (ht0.trans_le ((apply_mem_closure_iff h p t).1 ht)))
  · rw [mem_compl_iff, apply_mem_closure_iff h, not_le, Left.neg_pos_iff]

/-- In a connected manifold a bicollar determines the region that it bounds. -/
theorem eq_of_isBicollarBounding [PreconnectedSpace M] [Nonempty F]
    (h : IsBicollarBounding J I C V) (h' : IsBicollarBounding J I C V') : V = V' := by
  have key : ∀ {V V' : Set M}, IsBicollarBounding J I C V → IsBicollarBounding J I C V' →
      V ⊆ V' := by
    intro V V' h h'
    have ho : V \ V' = V \ closure V' := by
      rw [closure_eq_self_union_frontier, h'.2.2.2.1, ← h.2.2.2.1, h.2.2.1.frontier_eq]
      ext x
      simp +contextual
    have hc : IsClosed (V \ V') := by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hx' : x ∉ V' := fun hm => by
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx V' h'.2.2.1 hm
        exact hy'.2 hy
      refine ⟨by_contra fun hV => ?_, hx'⟩
      have hf : x ∈ frontier V := ⟨closure_mono sdiff_subset hx, fun hi => hV (interior_subset hi)⟩
      rw [h.2.2.2.1] at hf
      obtain ⟨q, -, rfl⟩ := hf
      obtain ⟨_, ⟨⟨p, t⟩, rfl⟩, hy⟩ := mem_closure_iff.1 hx _
        h.1.isLocalHomeomorph.isOpenMap.isOpen_range (mem_range_self q)
      exact hy.2 ((h'.2.2.2.2 p t).2 ((h.2.2.2.2 p t).1 hy.1))
    rcases isClopen_iff.1 ⟨hc, ho ▸ h.2.2.1.sdiff isClosed_closure⟩ with he | he
    · exact sdiff_eq_empty.1 he
    · obtain ⟨p⟩ := ‹Nonempty F›
      have := (h.2.2.2.2 p 1).1 (he.symm.subset (mem_univ _)).1
      linarith
  exact (key h h').antisymm (key h' h)

end Published2.BicollarRegion
