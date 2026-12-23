/-
Maps near a branch in the coordinate of its first disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedVelocities

/-!
# The coordinate of the first disc

An affine map of the half plane takes a map near a branch to one that is near the branch without
another coordinate near the first disc.  Directions do not change under such maps.

## Main results

* `KnotContact.Gluing.HasBranchAt.affine_zero`: the coordinates of the image of a map near a branch.
* `KnotContact.Gluing.isBranchDirection_of_affine`: it suffices to find the direction of a branch
  for maps in the coordinate of the first disc.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

variable {ι : Type*} {N : Phase → Phase} {ρ ε σ : ℝ} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀}
  {p : ι → Fin k₁} {S : Subgroup ℝˣ}

private theorem exp_mul_sub_sub (a₀ b₀ a₁ b₁ b₂ : ℝ) :
    Real.exp (-(a₁ - a₀)) * (Real.exp (-a₀) * (b₂ - b₀) - Real.exp (-a₀) * (b₁ - b₀)) =
      Real.exp (-a₁) * (b₂ - b₁) := by
  rw [← mul_sub, ← mul_assoc, ← Real.exp_add, sub_sub_sub_cancel_right]
  congr 2
  ring

/-- An affine map makes the coordinate near the first disc that of the map. -/
theorem HasBranchAt.affine_zero {u : HalfMap} {R c a₀ b₀ a₁ b₁ : ℝ} {a' b' : ι → ℝ}
    (h : HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u R c a₀ b₀ a₁ b₁ a' b') (h₀ : D₀.IsSpread)
    (h₁ : D₁.IsSpread) (hE : ∀ i, (E i).IsSpread) (hε : 0 < ε) :
    HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε (u.affine (a₀, b₀, 0)) R c 0 0 (a₁ - a₀)
      (Real.exp (-a₀) * (b₁ - b₀)) (fun i => a' i - a₀) fun i => Real.exp (-a₀) * (b' i - b₀) where
  inv_lt := h.inv_lt
  eq_zero := h.eq_zero
  isNormal := h.isNormal.congr h₀ hε fun z hz => by simp [u.moved_affine _ _ _ _ _ hz]
  isNormal_middle := h.isNormal_middle.congr h₁ hε fun z hz => by
    rw [u.moved_affine _ _ _ _ _ hz, ← mul_assoc, ← Real.exp_add]
    simp
  isNormal_last i := (h.isNormal_last i).congr (hE i) hε fun z hz => by
    rw [u.moved_affine _ _ _ _ _ hz, ← mul_assoc, ← Real.exp_add]
    simp
  near_middle := by simpa using h.near_middle
  near_last i := by
    rw [exp_mul_sub_sub, sub_sub_sub_cancel_right]
    exact h.near_last i

/-- It suffices to consider maps in the coordinate of the first disc. -/
theorem isBranchDirection_of_affine {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ} {d : ℤ}
    (h₀ : D₀.IsSpread) (h₁ : D₁.IsSpread) (hE : ∀ i, (E i).IsSpread) (hA : HasSlices S A)
    (hκ : IsDirection S A κ) (h : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ (γ : ℝ → HalfMap) (t R c a₁ b₁ : ℝ) (a' b' : ι → ℝ) (r χ α₀ β₀ α₁ β₁ : ℝ),
        IsSmoothArcAt γ t → (∀ᶠ s in 𝓝 t, γ s ∈ A) → IsCrossing S (γ t) (arcVelocity γ t) →
          HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε (γ t) R c 0 0 a₁ b₁ a' b' → (S = ⊥ → χ = 0) →
            D₀.IsTangent N ρ ((γ t).moved 0 0 c) (movedVelocity γ t 0 0 c α₀ β₀ χ) →
              D₁.IsTangent N ρ ((γ t).moved a₁ b₁ (c + σ * R))
                (movedVelocity γ t a₁ b₁ (c + σ * R) α₁ β₁ (χ + σ * r)) →
                  0 < (d * κ (γ t) (arcVelocity γ t) : ℝ) * r) :
    IsBranchDirection N D₀ D₁ E p₀ p S σ A κ d := by
  filter_upwards [h] with ρ h
  filter_upwards [h, self_mem_nhdsWithin] with ε h hε γ t R c a₀ b₀ a₁ b₁ a' b' r χ α₀ β₀ α₁ β₁ α'
    β' hγ hγA hcr hn hχ ht₀ ht₁ _
  let g := toSL2R ⟨⟨b₀, Real.exp a₀⟩, Real.exp_pos _⟩
  have hg : g 1 0 = 0 := by simp [g]
  have h1 (u : HalfMap) : u.affine (a₀, b₀, 0) = HalfMap.move g ((1 : ℝˣ) : ℝ) u := by
    simp [HalfMap.affine, g]
  have h2 (u) (hu : u ∈ A) : HalfMap.move g ((1 : ℝˣ) : ℝ) u ∈ A :=
    hA.move_mem g 1 (one_mem _) hg u hu
  have h3 := hn.affine_zero h₀ h₁ hE hε
  have h4 {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {a b c α β χ : ℝ}
      (h : D.IsTangent N ρ ((γ t).moved a b c) (movedVelocity γ t a b c α β χ)) :
      D.IsTangent N ρ (((γ t).affine (a₀, b₀, 0)).moved (a - a₀) (Real.exp (-a₀) * (b - b₀)) c)
        (movedVelocity (fun s => (γ s).affine (a₀, b₀, 0)) t (a - a₀) (Real.exp (-a₀) * (b - b₀)) c
          α β χ) :=
    h.congr hD (fun z hz => by
      rw [HalfMap.moved_affine _ _ _ _ _ _ hz, ← mul_assoc, ← Real.exp_add]
      simp) fun z hz => by
      rw [movedVelocity_affine _ _ _ _ _ _ _ _ _ _ hz, ← mul_assoc, ← Real.exp_add]
      simp
  have h5 := h4 h₀ ht₀
  have h6 := h4 h₁ ht₁
  rw [sub_self, sub_self, mul_zero] at h5
  simp only [h1] at h3 h5 h6
  have h7 := h _ t R c _ _ _ _ r χ α₀ β₀ α₁ β₁ (hγ.move hg _) (hγA.mono fun s => h2 _) ?_ h3 hχ h5
    h6
  · rwa [arcVelocity_move hγ, hκ.move _ hγA.self_of_nhds _ _ _ (one_mem _)
      (h2 _ hγA.self_of_nhds)] at h7
  · rw [arcVelocity_move hγ]
    exact hcr.move hg (Units.ne_zero _) hγ.differentiableAt

end KnotContact.Gluing

end
