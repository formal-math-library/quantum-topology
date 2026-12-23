/-
Collapsing a connected sum to one of its summands.
-/
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The collapse of a connected sum

If two spaces less a point are matched on punctured balls by the inversion, as in a connected
sum, then the sum maps continuously onto the second summand, the rest of the first one going to
the centre of the ball.

* `HandleCalculus.exists_collapse`: the map, and where it sends a set made of the two sides.
-/

open Set Function Filter Metric Topology

namespace HandleCalculus

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T1Space N]
  {φ : E → M} {ψ : E → N} {j : M → M} {j₀ : N → M}

/-- A connected sum collapses to its second summand. -/
theorem exists_collapse (hφ : Continuous φ) (hψ : IsOpenEmbedding ψ)
    (hj : ∀ x, x ≠ φ 0 → map j (𝓝 x) = 𝓝 (j x)) (hi : InjOn j {φ 0}ᶜ)
    (hj₀ : ∀ y, y ≠ ψ 0 → map j₀ (𝓝 y) = 𝓝 (j₀ y)) (hi₀ : InjOn j₀ {ψ 0}ᶜ)
    (hφi : Injective φ)
    (hcov : j '' {φ 0}ᶜ ∪ j₀ '' {ψ 0}ᶜ = univ)
    (hinter : j '' {φ 0}ᶜ ∩ j₀ '' {ψ 0}ᶜ = j '' (φ '' {0}ᶜ))
    (hmatch : ∀ x, x ≠ 0 → j (φ x) = j₀ (ψ (EuclideanGeometry.inversion 0 1 x))) :
    ∃ r : M → N, Continuous r ∧ (∀ y, y ≠ ψ 0 → r (j₀ y) = y) ∧
      ∀ (A : Set M) (B : Set N), ψ 0 ∈ B →
        (∀ x, x ≠ 0 → φ x ∈ A → ψ (EuclideanGeometry.inversion 0 1 x) ∈ B) →
        MapsTo r (j '' (A \ {φ 0}) ∪ j₀ '' (B \ {ψ 0})) B := by
  classical
  have : Nonempty N := ⟨ψ 0⟩
  let r : M → N := fun y => if y ∈ j₀ '' {ψ 0}ᶜ then invFunOn j₀ {ψ 0}ᶜ y else ψ 0
  have hr : ∀ y, y ≠ ψ 0 → r (j₀ y) = y := fun y hy => by
    simp only [r, if_pos (mem_image_of_mem j₀ (show y ∈ ({ψ 0}ᶜ : Set N) from hy))]
    exact hi₀.leftInvOn_invFunOn hy
  have hinv : ∀ x : E, x ≠ 0 → ψ (EuclideanGeometry.inversion 0 1 x) ≠ ψ 0 := fun x hx h =>
    hx (by simpa [EuclideanGeometry.inversion_eq_center'] using hψ.injective h)
  have hrφ : ∀ x : E, x ≠ 0 → r (j (φ x)) = ψ (EuclideanGeometry.inversion 0 1 x) := fun x hx => by
    rw [hmatch x hx, hr _ (hinv x hx)]
  -- the points of the first side that are not in the second
  have hout : ∀ x, x ≠ φ 0 → j x ∈ j₀ '' {ψ 0}ᶜ → ∃ w, w ≠ 0 ∧ φ w = x := fun x hx hm => by
    obtain ⟨-, ⟨w, hw, rfl⟩, he⟩ := hinter.subset ⟨mem_image_of_mem j hx, hm⟩
    exact ⟨w, hw, hi (fun h => hw (hφi h)) hx he⟩
  refine ⟨r, continuous_iff_continuousAt.2 fun y => ?_, hr, fun A B h0 hAB => ?_⟩
  · by_cases hy : y ∈ j₀ '' {ψ 0}ᶜ
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [ContinuousAt, hr z hz, ← hj₀ z hz, tendsto_map'_iff]
      exact tendsto_id.congr' (Filter.eventuallyEq_of_mem
        (isOpen_compl_singleton.mem_nhds hz) fun a ha => (hr a ha).symm)
    · obtain ⟨x, hx, rfl⟩ : y ∈ j '' {φ 0}ᶜ := (hcov.ge (mem_univ y)).resolve_right hy
      have hxφ : x ∉ range φ := by
        rintro ⟨w, rfl⟩
        have hw : w ≠ 0 := fun h => hx (by rw [h]; rfl)
        exact hy ⟨_, hinv w hw, (hmatch w hw).symm⟩
      have hrx : r (j x) = ψ 0 := if_neg hy
      rw [ContinuousAt, hrx, tendsto_def]
      intro V hV
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hψ.continuous.continuousAt hV)
      have hK : IsClosed (φ '' closedBall 0 (2 / ε)) :=
        ((isCompact_closedBall _ _).image hφ).isClosed
      have hW : (φ '' closedBall 0 (2 / ε))ᶜ \ {φ 0} ∈ 𝓝 x :=
        inter_mem (hK.isOpen_compl.mem_nhds fun h => hxφ (image_subset_range φ _ h))
          (isOpen_compl_singleton.mem_nhds hx)
      refine mem_of_superset (hj x hx ▸ image_mem_map hW) ?_
      rintro _ ⟨x', ⟨hx'K, hx'0⟩, rfl⟩
      by_cases hm : j x' ∈ j₀ '' {ψ 0}ᶜ
      · obtain ⟨w, hw, rfl⟩ := hout x' hx'0 hm
        rw [mem_preimage, hrφ w hw]
        refine hεV ?_
        have hw' : 2 / ε < ‖w‖ := not_le.1 fun h => hx'K ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
        rw [mem_ball, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow,
          div_lt_iff₀ (norm_pos_iff.2 hw)]
        rw [div_lt_iff₀ hε] at hw'
        linarith
      · have : r (j x') = ψ 0 := if_neg hm
        rw [mem_preimage, this]
        exact mem_of_mem_nhds hV
  · rintro _ (⟨x, ⟨hxA, hx0⟩, rfl⟩ | ⟨y, ⟨hyB, hy0⟩, rfl⟩)
    · by_cases hm : j x ∈ j₀ '' {ψ 0}ᶜ
      · obtain ⟨w, hw, rfl⟩ := hout x hx0 hm
        rw [hrφ w hw]
        exact hAB w hw hxA
      · have : r (j x) = ψ 0 := if_neg hm
        rwa [this]
    · rwa [hr y hy0]

end HandleCalculus
