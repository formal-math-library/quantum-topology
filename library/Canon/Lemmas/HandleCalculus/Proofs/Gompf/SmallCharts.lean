/-
Small charts of four-manifolds, adapted to a cell.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OneBall

/-!
# Small charts

Every point of a closed four-manifold has a small chart.  A chart that contains the tube of a cell
is changed so that a convex part of it lies between the cell and the tube.

## Main results

* `HandleCalculus.Gompf.exists_isCellTube_of_mem`: small charts.
* `HandleCalculus.Gompf.IsCellTube.exists_convex_part`: charts adapted to a cell.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l m n : ℕ}

/-- **Small charts.** -/
theorem exists_isCellTube_of_mem {Q : Set N.carrier} (hQ : IsOpen Q) {q : N.carrier} (hq : q ∈ Q) :
    ∃ φ : CellModel 0 4 → N.carrier, IsCellTube N φ ∧ range φ ⊆ Q ∧ φ 0 = q := by
  obtain ⟨_, φ, hφ, hφQ, hφq⟩ := exists_isCellTube (k := 0) (l := 4) (c := fun _ => q) rfl
    contMDiff_const (injective_of_subsingleton _)
    (fun x u v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u v) one_pos hQ fun _ _ => hq
  exact ⟨φ, hφ, hφQ, hφq 0⟩

/-- **Charts adapted to a cell.**  Let the chart `ψ` contain the tube `φ` of a cell.  There is a
chart with the same range and a convex open part of it which lies in the tube and contains the
closed cell. -/
theorem IsCellTube.exists_convex_part {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {ψ : CellModel m n → N.carrier} (hψ : IsCellTube N ψ) (h : range φ ⊆ range ψ) :
    ∃ (ψ' : CellModel m n → N.carrier) (T : Set (CellModel m n)), IsCellTube N ψ' ∧
      range ψ' = range ψ ∧ IsOpen T ∧ Convex ℝ T ∧
      φ '' (Metric.closedBall 0 1 ×ˢ {0}) ⊆ ψ' '' T ∧ ψ' '' T ⊆ range φ := by
  obtain ⟨z, hz⟩ := h (mem_range_self 0)
  obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1
    (hφ.isOpen_range.preimage hψ.isLocalDiffeomorph.contMDiff.continuous) z
    (show ψ z ∈ range φ from hz ▸ mem_range_self 0)
  obtain ⟨S, hSo, hS, hSφ⟩ := hφ.exists_shrink
    (hψ.isLocalDiffeomorph.isOpenMap _ (Metric.isOpen_ball (x := z) (ε := r)))
    ⟨z, Metric.mem_ball_self hr, hz⟩
  -- the diffeomorphism preserves the tube
  have hS' : ∀ x, S x ∈ range φ ↔ x ∈ range φ := fun x => by
    refine ⟨fun hx => by_contra fun hc => hc (hS x hc ▸ hx), fun hx => by_contra fun hc => hc ?_⟩
    rwa [← S.injective (hS _ hc)] at hx
  refine ⟨S.symm ∘ ψ, Metric.ball z r, ⟨fun p => (hψ.isLocalDiffeomorph p).comp _ _
    (S.symm.isLocalDiffeomorph _), S.symm.injective.comp hψ.injective, fun p => ?_⟩, ?_,
    Metric.isOpen_ball, convex_ball z r, ?_, ?_⟩
  · exact (Manifold.Orientation.Preserves.diffeomorph_symm (f := S) hSo _).comp (hψ.preserves p)
      (S.symm.mdifferentiable (by simp) _) ((hψ.isLocalDiffeomorph p).mdifferentiableAt (by simp))
  · ext x
    have h1 : x ∈ range (S.symm ∘ ψ) ↔ S x ∈ range ψ :=
      exists_congr fun p => S.symm_apply_eq
    rw [h1]
    by_cases hx : x ∈ range φ
    · exact iff_of_true (h ((hS' x).2 hx)) (h hx)
    · rw [hS x hx]
  · rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    obtain ⟨⟨w, hw, he⟩, -⟩ := hSφ p (max_le (mem_closedBall_zero_iff.1 hp)
      (by rw [mem_singleton_iff.1 hp0, norm_zero]; exact zero_le_one))
    exact ⟨w, hw, S.symm_apply_eq.2 he⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hS', comp_apply, S.apply_symm_apply]
    exact hrφ hw

end HandleCalculus.Gompf
