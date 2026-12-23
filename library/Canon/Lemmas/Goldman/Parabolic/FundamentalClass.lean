/-
The fundamental class of a closed manifold in the bar complex of its fundamental group.
-/
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle

/-!
# The fundamental class in the bar complex

Bar chains with the same boundary, on which every two-cocycle takes the same value, differ by a
boundary. Hence the representatives of the fundamental class of a closed oriented manifold make up
one class of the bar complex of the fundamental group.

## Main results

* `Goldman.IsFundamentalGroupCycle.sub_mem_boundaries₂`: uniqueness.
* `Goldman.IsFundamentalGroupCycle.iff_sub_mem_boundaries₂`: all representatives.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- Bar chains with the same boundary on which every two-cocycle takes the same value differ by a
boundary. -/
theorem sub_mem_boundaries₂_of_forall {π : Type} [Group π] {z z' : π × π →₀ ℤ}
    (hz : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z =
      (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z')
    (h : ∀ {M : Type} [AddCommGroup M] {f : π → π → M},
      (∀ x y w, f y w + f x (y * w) = f (x * y) w + f x y) → f 1 1 = 0 →
      Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z =
        Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z') :
    z - z' ∈ groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ) := by
  let B := groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ)
  let q : (π × π →₀ ℤ) →ₗ[ℤ] (π × π →₀ ℤ) ⧸ B := B.mkQ
  let u : π × π →₀ ℤ := Finsupp.single (1, 1) 1
  let f : π → π → (π × π →₀ ℤ) ⧸ B := fun γ δ => q (Finsupp.single (γ, δ) 1) - q u
  have hf : ∀ γ δ η, f δ η + f γ (δ * η) = f (γ * δ) η + f γ δ := fun γ δ η => by
    have h0 : q (Finsupp.single (δ, η) 1 - Finsupp.single (γ * δ, η) 1 +
        Finsupp.single (γ, δ * η) 1 - Finsupp.single (γ, δ) 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero B).2 (mem_boundaries₂_triple γ δ η)
    simp only [map_sub, map_add] at h0
    rw [← sub_eq_zero]
    simp only [f]
    refine Eq.trans ?_ h0
    abel
  have hval : ∀ w : π × π →₀ ℤ, Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) w =
      q w - Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
        ((groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom w) • q u := fun w => by
    rw [d₂₁_trivial_apply]
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' =>
      simp only [map_add, hw, hw', add_smul]
      abel
    | single t n =>
      rw [← Finsupp.smul_single_one t n]
      simp [f, smul_sub]
      rw [← map_zsmul, Finsupp.smul_single_one]
  have key := h hf (sub_self _)
  rw [hval, hval, hz, sub_left_inj] at key
  exact (Submodule.Quotient.eq B).1 key

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold J 1 S] {o : Manifold.Orientation J S} {x : S}
  {c c' : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}

/-- A representative of the fundamental class of a closed manifold is a cycle. -/
theorem IsFundamentalGroupCycle.d₂₁_eq_zero [BoundarylessManifold J S]
    (hc : IsFundamentalGroupCycle o x c) :
    (groupHomology.d₂₁ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ)).hom c = 0 := by
  obtain ⟨z, q, hz, hcz⟩ := hc
  have : PathConnectedSpace S := ⟨⟨x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
  have h0 : (groupHomology.d₂₁ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ)).hom
      (c - Finsupp.mapDomain (edgePair q) z) = 0 := groupHomology.boundaries₂_le_cycles₂ _ hcz
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, d₂₁_trivial_apply, linearCombination_boundary_edgePair, hz.boundary_eq_zero,
    Finsupp.mapDomain_zero]

variable [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [BoundarylessManifold J S]

/-- **The fundamental class in the bar complex is unique**: two representatives differ by a
boundary. -/
theorem IsFundamentalGroupCycle.sub_mem_boundaries₂ (hc : IsFundamentalGroupCycle o x c)
    (hc' : IsFundamentalGroupCycle o x c') :
    c' - c ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) :=
  sub_mem_boundaries₂_of_forall (hc'.d₂₁_eq_zero.trans hc.d₂₁_eq_zero.symm)
    fun hf h1 => hc'.linearCombination_congr hc hf h1

/-- The representatives of the fundamental class are the chains that differ by a boundary from one
of them. -/
theorem IsFundamentalGroupCycle.iff_sub_mem_boundaries₂ (hc : IsFundamentalGroupCycle o x c) :
    IsFundamentalGroupCycle o x c' ↔
      c' - c ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := by
  refine ⟨hc.sub_mem_boundaries₂, fun h => ?_⟩
  obtain ⟨z, q, hz, hcz⟩ := hc
  exact ⟨z, q, hz, by simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h hcz⟩

end Goldman
