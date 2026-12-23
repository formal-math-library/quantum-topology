import Canon.Lemmas.Links2.Proofs.FareySet.Taut
import Canon.Published2.ArcGraph.UnicornPath

/-!
# Unicorn points

A common point of two arcs of a punctured surface determines a unicorn arc if the parts of the arcs
before it have no other common point. The proofs read this off from the cusps that lifts of the arcs
join, which decide in which order the common points follow each other on the arcs.

* `Published2.Links.FareySet.IsTaut.isUnicornPoint_iff`: the two conditions agree.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet Published2.ArcGraph

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {α β : ℝ → E} {s t : C × C}

/-- **Unicorn points.** Let two arcs be in minimal position. A common point determines a unicorn arc
exactly when the translate of the second chord that belongs to it is a unicorn lift. -/
theorem IsTaut.isUnicornPoint_iff (T : IdealTriangulation G p cusp ι)
    (hT : IsTaut G p cusp α β s t) (P : Placement G C) (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2)
    (hm : AreArcsInMinimalPosition (fun r => p (α r)) fun r => p (β r)) {g : G} {x y : ℝ}
    (h : α x = g • β y) :
    IsUnicornPoint (fun r => p (α r)) (fun r => p (β r)) x y ↔ P.Unicorn s t g := by
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  have := T.isFareyAction
  have hpt : ∀ {g : G} {x y : ℝ}, α x = g • β y → p (α x) = p (β y) := fun h =>
    (congrArg p h).trans (hp.map_smul _)
  have hswap : ∀ {g : G} {x y : ℝ}, α x = g • β y → β y = g⁻¹ • α x := fun h => by
    rw [h, inv_smul_smul]
  -- the order along the two arcs
  have hl : ∀ {k : G} {x' y' : ℝ}, α x' = k • β y' →
      (x' < x ↔ P.pos s (k • t) < P.pos s (g • t)) := fun h' => hT.lt_iff T P ht h h'
  have hr : ∀ {k : G} {x' y' : ℝ}, α x' = k • β y' →
      (y' < y ↔ P.pos (g • t) ((g * k⁻¹) • s) < P.pos (g • t) s) := fun {k x' y'} h' => by
    rw [(hT.symm T).lt_iff T P hs (hswap h) (hswap h'), ← P.pos_lt_pos_smul_iff g, smul_smul,
      smul_smul, mul_inv_cancel, one_smul]
  constructor
  · rintro ⟨-, -, hI⟩
    refine ⟨hT.cr _ _ _ h, fun k hk h1 h2 => ?_⟩
    obtain ⟨x', y', h'⟩ := hT.left.exists_eq_of_cr T (hT.right.smul T k) hk
    have hx := (hl h').2 h1
    have hy := (hr h').2 h2
    have : p (α x') ∈ ({p (α x)} : Set S) :=
      hI.le ⟨⟨x', hx.le, rfl⟩, ⟨y', hy.le, (hpt h').symm⟩⟩
    exact hx.ne (hT.injective_left this)
  · rintro ⟨-, hU⟩
    refine ⟨hm, hpt h, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨x', hx, rfl⟩, ⟨y', hy, e⟩⟩
      obtain ⟨k, h'⟩ := hp.apply_eq_iff_mem_orbit.1 e.symm
      have h' : α x' = k • β y' := h'.symm
      rcases (mem_Iic.1 hx).eq_or_lt with rfl | hx
      · rfl
      have hy : y' < y := lt_of_le_of_ne hy fun e' => hx.ne (hT.injective_left
        ((hpt h').trans ((congrArg (fun r => p (β r)) e').trans (hpt h).symm)))
      exact absurd ((hr h').1 hy) (hU k (hT.cr _ _ _ h') ((hl h').1 hx))
    · rintro _ rfl
      exact ⟨⟨x, mem_Iic.2 le_rfl, rfl⟩, ⟨y, mem_Iic.2 le_rfl, (hpt h).symm⟩⟩

end Published2.Links.FareySet
