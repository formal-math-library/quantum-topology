/-
Chains in one sheet of a branched double cover.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.GordonLitherland.Branched.Frame

/-!
# Chains in a sheet

An open sheet of a branched double cover is carried by the projection onto the cut ball, so
cycles in a part of it bound there as soon as their images do, and every cycle of positive degree
in an open sheet bounds in it.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_boundary_eq_sheet_inter`.
* `Knot.GordonLitherland.BranchFrame.exists_boundary_eq_sheet`.
-/

open Set AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland.BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- The part of a sheet over a part of the cut ball has the cycles of that part. -/
theorem exists_boundary_eq_sheet_inter (i : Fin 2) {S : Set E4} (hS : S ⊆ cutBall F f) {k : ℕ}
    (hbd : ∀ z ∈ singularChainsIn E4 S (k + 1), singularChainBoundary E4 (k + 1) z = 0 →
      ∃ w ∈ singularChainsIn E4 S (k + 2), singularChainBoundary E4 (k + 2) w = z)
    {z : singularChain M (k + 1)}
    (hz : z ∈ singularChainsIn M (D.sheetSet i ∩ π ⁻¹' S) (k + 1))
    (hz0 : singularChainBoundary M (k + 1) z = 0) :
    ∃ w ∈ singularChainsIn M (D.sheetSet i ∩ π ⁻¹' S) (k + 2),
      singularChainBoundary M (k + 2) w = z := by
  set T := D.sheetSet i ∩ π ⁻¹' S
  let down : C(T, S) := ⟨fun q => ⟨π q, q.2.2⟩,
    (D.cover.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hup : ∀ y : S, D.s i y ∈ T := fun y => by
    have h := D.sheets.proj i y (Or.inl (hS y.2))
    refine ⟨⟨by rw [h]; exact hS y.2, by rw [h]⟩, ?_⟩
    rw [mem_preimage, h]
    exact y.2
  let up : C(S, T) := ⟨fun y => ⟨D.s i y, hup y⟩,
    ((D.sheets.continuousOn i).comp_continuous continuous_subtype_val
      fun y => Or.inl (hS y.2)).subtype_mk hup⟩
  have hud : up.comp down = ContinuousMap.id T :=
    ContinuousMap.ext fun q => Subtype.ext q.2.1.2.symm
  rw [singularChainsIn_eq_range_singularChainPush] at hz
  obtain ⟨z₀, rfl⟩ := hz
  have hz₀ : singularChainBoundary T (k + 1) z₀ = 0 := by
    refine singularChainPush_injective k (f := (ContinuousMap.id M).restrict T)
      Subtype.val_injective ?_
    rw [map_zero, ← hz0]
    exact (singularChainBoundary_singularChainPush _ _ _).symm
  obtain ⟨w, hw, hwz⟩ := hbd
    (singularChainPush (k + 1) ((ContinuousMap.id E4).restrict S) (singularChainPush _ down z₀))
    (singularChainsIn_eq_range_singularChainPush S (k + 1) ▸ ⟨_, rfl⟩)
    (by rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush, hz₀,
      map_zero, map_zero])
  rw [singularChainsIn_eq_range_singularChainPush] at hw
  obtain ⟨w₀, rfl⟩ := hw
  have hw₀ : singularChainBoundary S (k + 2) w₀ = singularChainPush (k + 1) down z₀ := by
    refine singularChainPush_injective (k + 1) (f := (ContinuousMap.id E4).restrict S)
      Subtype.val_injective ?_
    rw [← hwz]
    exact (singularChainBoundary_singularChainPush _ _ _).symm
  refine ⟨singularChainPush (k + 2) ((ContinuousMap.id M).restrict T)
    (singularChainPush (k + 2) up w₀),
    singularChainsIn_eq_range_singularChainPush T (k + 2) ▸ ⟨_, rfl⟩, ?_⟩
  rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush, hw₀]
  show singularChainPush (k + 1) _
    (singularChainPush (k + 1) up (singularChainPush (k + 1) down z₀)) = _
  rw [← singularChainPush_comp (k + 1) up down, hud]
  refine congrArg _ ?_
  rw [singularChainPush, Finsupp.lmapDomain_apply,
    show singularSimplexMap (k + 1) (ContinuousMap.id T) = id from
      funext fun _ => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]

/-- **Cycles in an open sheet bound in it.** -/
theorem exists_boundary_eq_sheet (i : Fin 2) {k : ℕ} {z : singularChain M (k + 1)}
    (hz : z ∈ singularChainsIn M (D.sheetSet i) (k + 1))
    (hz0 : singularChainBoundary M (k + 1) z = 0) :
    ∃ w ∈ singularChainsIn M (D.sheetSet i) (k + 2), singularChainBoundary M (k + 2) w = z := by
  have : ContractibleSpace (cutBall F f) :=
    D.depth.starConvex_cutBall.contractibleSpace ⟨0, D.depth.zero_mem_cutBall⟩
  have e : D.sheetSet i ∩ π ⁻¹' cutBall F f = D.sheetSet i :=
    inter_eq_left.2 fun q hq => hq.1
  rw [← e] at hz ⊢
  exact D.exists_boundary_eq_sheet_inter i subset_rfl
    (fun _ => exists_boundary_eq_of_contractibleSpace) hz hz0

end Knot.GordonLitherland.BranchFrame
