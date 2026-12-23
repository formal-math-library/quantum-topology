/-
Tongues which end in a given ball.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue

/-!
# The place of a host

A solid torus round a circle of a link is changed so that it reaches a ball by a tongue.  Then it
puts the place of the changes of a crossing into the three-manifold.

## Main result

* `FurtherProofs.SingularCube.exists_isTongueEnd`
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

namespace FurtherProofs.SingularCube

/-- The place of the changes of a crossing: the solid torus of radius one, the ball of radius `m`
at the end of the tongue, and the tongue between them. -/
def place (ε m : ℝ) : Set (Circle × ℂ) :=
  {x : Circle × ℂ | ‖x.2‖ ≤ 1} ∪ tonguePoint ε '' {p : EuclideanSpace ℝ (Fin 3) |
    ‖p‖ ≤ m ∨ p 1 ≤ 0 ∧ -1 ≤ 2 * ε * p 1 ∧ p 0 ^ 2 + p 2 ^ 2 ≤ m + |p 1|}

/-- The tongue of `Ψ` ends in the ball `B`: near the ball of radius `m` it is `B`, shrunk along the
rays by the factor `r`. -/
structure IsTongueEnd {Y : Type} (B : EuclideanSpace ℝ (Fin 3) → Y) (ε m : ℝ)
    (Ψ : Circle × ℂ → Y) (r : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  pos : ∀ p, 0 < r p
  norm_lt : ∀ p, ‖r p • p‖ < 3 / 2
  eq_one : ∀ {p}, ‖p‖ ≤ 1 → r p = 1
  one_le : ∀ {p}, 1 ≤ ‖p‖ → 1 ≤ ‖r p • p‖
  eventually_eq : ∀ᶠ p in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) m),
    Ψ (tonguePoint ε p) = B (r p • p)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {C Γ : Set Y} {τ : Circle × ℂ → Y}

/-- **The place of the changes** of a crossing in the ball `B`.  The solid torus `τ` goes round a
circle of the link `Γ`. -/
theorem exists_isTongueEnd (o : Manifold.Orientation (𝓡 3) Y) (hΓ : IsClosed Γ)
    {ι : Type*} [Countable ι] {c : ι → ℝ → Y} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i)
    (hC : IsClosed C)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hτo : (Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p))
    (hτΓ : ∀ x, τ x ∈ Γ ↔ x.2 = 0)
    (hτC : ∀ x, τ x ∈ C ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    {B : EuclideanSpace ℝ (Fin 3) → Y}
    (hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ B)
    (hBi : InjOn B (closedBall 0 2)) (hBo : (Orientation.euclidean 3).Preserves o B)
    (hBC : Disjoint (B '' closedBall 0 2) C) (hBτ : Disjoint (B '' closedBall 0 2) (range τ))
    (hBΓ : ∀ q, 1 ≤ ‖q‖ → ‖q‖ ≤ 2 → B q ∈ Γ → q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2)
    (hW : IsPreconnected (C ∪ range fun a => τ (a, 0))ᶜ) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (Ψ : Circle × ℂ → Y) (r : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
      ((Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) ∧
      (∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = τ x) ∧ (∀ x, Ψ x ∈ C ↔ τ x ∈ C) ∧
      IsTongueEnd B ε m Ψ r ∧ ∀ x ∈ place ε m, Ψ x ∈ Γ →
        x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_tongue o hΓ hD hc hΓc hC hτ hτi hτo hτΓ hτC hB hBi hBo hBC hBτ hBΓ
    hW (m := m + 1) (by linarith)
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, hΨC, hr, hΨB, hΨΓ⟩ := H ε hε hε'
  refine ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, hΨC, ⟨fun p => (hr p).1, fun p => (hr p).2.1,
    fun {p} => (hr p).2.2.1, fun {p} => (hr p).2.2.2, ?_⟩, ?_⟩
  · refine (eventually_nhdsSet_iff_exists.2 ⟨ball 0 (m + 1), isOpen_ball,
      closedBall_subset_ball (by linarith), fun p hp => hΨB p (mem_ball_zero_iff.1 hp).le⟩)
  rintro x (hx | ⟨p, hp, rfl⟩) h
  · exact .inl ((hτΓ x).1 (hΨτ.self_of_nhdsSet x hx ▸ h))
  by_cases hpm : ‖p‖ ≤ m
  · exact .inr (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hpm))
  obtain ⟨h1, h2, h3⟩ := hp.resolve_left hpm
  rcases le_total (m + 1) ‖p‖ with h4 | h4
  · exact absurd h (hΨΓ p h4 h1 h2 (by linarith))
  · -- near the ball the tongue runs along its axis, and the link does not
    have h5 := hr p
    have h6 : 1 ≤ ‖r p • p‖ := h5.2.2.2 (by linarith [not_le.1 hpm])
    have h7 := hBΓ _ h6 (h5.2.1.le.trans (by norm_num)) (hΨB p h4 ▸ h)
    have h8 : p 1 ^ 2 ≤ p 0 ^ 2 + p 2 ^ 2 := by
      have h9 : r p ^ 2 * p 1 ^ 2 ≤ r p ^ 2 * (p 0 ^ 2 + p 2 ^ 2) := by
        simpa [mul_pow, mul_add] using h7
      exact le_of_mul_le_mul_left h9 (pow_pos h5.1 2)
    have h9 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    have h10 : m ^ 2 < ‖p‖ ^ 2 := pow_lt_pow_left₀ (not_le.1 hpm) (by linarith) two_ne_zero
    exfalso
    rw [abs_of_nonpos h1] at h3
    nlinarith [sq_nonneg (p 1 + 4)]

end FurtherProofs.SingularCube
