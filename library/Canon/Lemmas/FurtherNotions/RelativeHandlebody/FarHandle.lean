/-
A 1-handle far away from given ones.
-/
import Canon.Manifold.CompactIsotopy
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves

/-!
# Far 1-handles

The feet of the 1-handles of a relative 2-handlebody are bounded, so there is room for one more
1-handle beyond them, even beyond a compact set that supports an isotopy of the front boundary.

## Main definition

* `FurtherNotions.RelativeHandlebody.OneHandlebody.addFar`: one more 1-handle.

## Main result

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_sends_of_isCompactlySupportedIsotopy`: an
  isotopy with compact support does not move the far points.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ}

/-- The feet of a family of 1-handles lie in a half-space. -/
theorem IsFeet.exists_forall_lt {F : Set AttachingMap} (hF : IsFeet F) :
    ∃ B : ℕ, ∀ φ ∈ F, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v 0 < B := by
  have hK : IsCompact (⋃ φ ∈ F, ⋃ b, φ b '' closedBall (0 : Space) 2) :=
    hF.finite.isCompact_biUnion fun φ hφ => isCompact_iUnion fun b =>
      (isCompact_closedBall 0 2).image (hF.contDiff φ hφ b).continuous
  obtain ⟨B, hB⟩ := (hK.image (EuclideanSpace.proj (0 : Fin 3) :
    Space →L[ℝ] ℝ).continuous).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact ⟨n, fun φ hφ b v hv => (hB (mem_image_of_mem _ (mem_biUnion hφ
    (mem_iUnion.2 ⟨b, v, hv, rfl⟩)))).trans_lt hn⟩

/-- The feet of the standard handle `n` lie beyond the plane `x = n`. -/
theorem lt_standardFoot_apply (n : ℕ) (z : ℝ) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : (n : ℝ) < standardFoot n z b v 0 := by
  have h := abs_le.1 (abs_apply_le hv 0)
  have hn := n.cast_nonneg (α := ℝ)
  rw [standardFoot_apply_zero]
  cases b <;> simp <;> linarith

namespace OneHandlebody

variable (V : OneHandlebody s t)

/-- One more 1-handle, beyond the given ones. -/
def addFar (n : ℕ) (hn : ∀ φ ∈ V.region.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v 0 < n) :
    OneHandlebody s t where
  height := V.height
  one_le_height := V.one_le_height
  handles := insert (standardFoot n (1 / 2)) V.handles
  isFeet := by
    have h1 : IsFeet {standardFoot n (1 / 2)} :=
      (isFeet_standardFeet (n + 1) (1 / 2)).mono (singleton_subset_iff.2 ⟨n, n.lt_succ_self, rfl⟩)
    have e : standardFeet s 0 ∪ insert (standardFoot n (1 / 2)) V.handles ∪
        standardFeet t V.height = V.region.feet ∪ {standardFoot n (1 / 2)} := by
      rw [region_feet, insert_eq, union_comm {_}, ← union_assoc, union_right_comm]
    rw [e]
    refine V.isFeet.union h1 ?_
    rintro φ hφ _ rfl b c v hv w hw e
    exact absurd (congrArg (fun p : Space => p 0) e)
      ((hn φ hφ b v hv).trans (lt_standardFoot_apply n _ c hw)).ne
  mem_slab := by
    rintro φ (rfl | hφ) b v hv
    · have h := abs_le.1 (abs_apply_le hv 2)
      have h1 := V.one_le_height
      refine ⟨?_, ?_⟩
      · show 0 < standardFoot n (1 / 2) b v 2
        rw [standardFoot_apply_two]
        linarith
      · show standardFoot n (1 / 2) b v 2 < V.height
        rw [standardFoot_apply_two]
        linarith
    · exact V.mem_slab φ hφ b v hv

variable {V}

/-- An isotopy with compact support does not move the points far away. -/
theorem exists_sends_of_isCompactlySupportedIsotopy
    {ψ : ℝ → V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V.region.Front}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) :
    ∃ B : ℕ, ∀ p ∈ slab V.height, B ≤ p 0 → ∀ u, Region.Sends (ψ u) p p := by
  obtain ⟨-, -, C, hC, hψC⟩ := hψ
  obtain ⟨B, hB⟩ := V.isFeet.exists_forall_lt
  have ho : ∀ n : ℕ, IsOpen (V.region.toFront '' {p | (p : Space) 0 < n}) := fun n =>
    Region.isOpenQuotientMap_toFront.isOpenMap _
      (isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val) continuous_const)
  obtain ⟨n, hn⟩ := hC.elim_directed_cover _ ho (fun x _ => by
    obtain ⟨p, rfl⟩ := V.region.surjective_toFront x
    obtain ⟨n, hn⟩ := exists_nat_gt ((p : Space) 0)
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩) (directed_of_isDirected_le fun m n hmn =>
      image_mono fun p (hp : (p : Space) 0 < m) => hp.trans_le (Nat.cast_le.2 hmn))
  refine ⟨max n B, fun p hp hpB u => ?_⟩
  rw [Nat.cast_max, max_le_iff] at hpB
  have hpo : p ∈ V.region.outside := by
    refine ⟨hp, fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨φ, hφ, b, v, hv, rfl⟩ := h
    exact (hB φ hφ b v (closedBall_subset_closedBall (by norm_num) hv)).not_ge hpB.2
  refine ⟨hpo, hpo, hψC u _ fun h => ?_⟩
  obtain ⟨q, hq, e⟩ := hn h
  obtain e | ⟨φ, hφ, b, v, hv, -, e⟩ := Region.toFront_eq_toFront_iff.1 e
  · exact (show (q : Space) 0 < n from hq).not_ge (by rw [e]; exact hpB.1)
  · refine (hB φ hφ (!b) _ (mem_closedBall_of_mem_shell (invert_mem_shell hv))).not_ge ?_
    rw [← e]
    exact hpB.2

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
