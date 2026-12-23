/-
Pointwise limits of sequences of isometries of hyperbolic 3-space in discrete groups.
-/
import Canon.Hyperbolic.Manifold

/-!
# Limits of sequences of isometries

* `Hyperbolic.mem_of_tendsto_of_finite`: the pointwise limit of a sequence of isometries that
  eventually lie in a finite set lies in that set.
* `Hyperbolic.CompleteStructure.mem_Γ_of_tendsto`: the group of a complete hyperbolic structure
  is closed under pointwise limits of sequences.
-/

namespace Hyperbolic

/-- The limit of a sequence of isometries that eventually lie in a finite set lies in that set:
if the values at every point converge to the values of `γ`, then `γ` is in the set. -/
theorem mem_of_tendsto_of_finite
    {F : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hF : F.Finite)
    {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hδ : ∀ᶠ n in Filter.atTop, δ n ∈ F)
    (hlim : ∀ p, Filter.Tendsto (fun n => δ n p) Filter.atTop (nhds (γ p))) : γ ∈ F := by
  by_contra hγ
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hne : ∀ f ∈ F, ∃ p, f p ≠ γ p := by
    intro f hf
    by_contra hall
    push Not at hall
    exact hγ (IsometryEquiv.ext hall ▸ hf)
  choose! q hq using hne
  have hev : ∀ᶠ n in Filter.atTop, ∀ f ∈ F,
      dist (δ n (q f)) (γ (q f)) < dist (f (q f)) (γ (q f)) :=
    (Filter.eventually_all_finite hF).2 fun f hf =>
      Metric.tendsto_nhds.1 (hlim (q f)) _ (dist_pos.2 (hq f hf))
  obtain ⟨n, hn, hn'⟩ := (hδ.and hev).exists
  exact lt_irrefl _ (hn' (δ n) hn)

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The group of a complete hyperbolic structure is closed: if elements `δ n` of the group
converge at every point of `H³` to the values of an isometry `γ`, then `γ` is in the group. -/
theorem mem_Γ_of_tendsto {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : ∀ n, δ n ∈ S.Γ)
    (hlim : ∀ p, Filter.Tendsto (fun n => δ n p) Filter.atTop (nhds (γ p))) : γ ∈ S.Γ := by
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  set r : ℝ := dist (γ p₀) p₀ + 1 with hr
  have hr0 : 0 ≤ r := by positivity
  have hev : ∀ᶠ n in Filter.atTop, δ n ∈ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ S.Γ ∧ (g '' Metric.closedBall p₀ r ∩ Metric.closedBall p₀ r).Nonempty} := by
    filter_upwards [Metric.tendsto_nhds.1 (hlim p₀) 1 one_pos] with n hn
    refine ⟨hδ n, δ n p₀, ⟨p₀, Metric.mem_closedBall_self hr0, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have := dist_triangle (δ n p₀) (γ p₀) p₀
    linarith
  exact (mem_of_tendsto_of_finite (S.properlyDiscontinuous p₀ r) hev hlim).1

end CompleteStructure

end Hyperbolic
