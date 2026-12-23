/-
Coverings of surfaces by the plane whose symmetries are half-translations.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Half-translation coverings

Let the plane cover a surface `X` in such a way that points over one point differ by a symmetry
`z ↦ ± z + b`, with a square root singularity at the cone points.  On a surface `M` that covers
`X`, possibly with simple branch points, the local lifts to the plane are unique up to these
symmetries, and near a singular point they are the branches of a root of a power of a coordinate.

## Main definitions

* `FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover π C`
* `FurtherTheorems.CurveGraphDiameter.IsSimplyBranched q B`

## Main results

* `FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover.eventually_eq`
* `FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover.exists_prongs`
-/

open Filter Metric Set Topology

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {M S X : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace X]

/-- The map `π` of the plane onto `X` has fibres related by symmetries `z ↦ ± z + b` of `π`, and it
is a local homeomorphism except over `C`, where it is the square of a coordinate. -/
structure IsHalfTranslationCover (π : ℂ → X) (C : Set X) : Prop where
  surjective : Function.Surjective π
  exists_symmetry : ∀ z w, π z = π w → ∃ (σ : ℤˣ) (b : ℂ),
    w = ((σ : ℤ) : ℂ) * z + b ∧ ∀ v, π (((σ : ℤ) : ℂ) * v + b) = π v
  exists_chart : ∀ z₀, ∃ (r : ℝ) (k : OpenPartialHomeomorph X ℂ) (m : ℕ), 0 < r ∧
    k.source = π '' ball z₀ r ∧ (∀ z ∈ ball z₀ r, k (π z) = (z - z₀) ^ m) ∧
      (π z₀ ∈ C ∧ m = 2 ∨ π z₀ ∉ C ∧ m = 1)

/-- The map `q` is a covering with simple branch points at `B`: in suitable coordinates it is the
squaring map near the points of `B` and the identity near the others. -/
def IsSimplyBranched (q : M → X) (B : Set M) : Prop :=
  ∀ x, ∀ k : OpenPartialHomeomorph X ℂ, q x ∈ k.source → k (q x) = 0 →
    ∃ (h : OpenPartialHomeomorph M ℂ) (m : ℕ), x ∈ h.source ∧ h x = 0 ∧
      (∀ y ∈ h.source, q y ∈ k.source ∧ k (q y) = h y ^ m) ∧ (x ∈ B ∧ m = 2 ∨ x ∉ B ∧ m = 1)

/-- A covering with simple branch points stays one when followed by a homeomorphism. -/
theorem IsSimplyBranched.homeomorph_comp {Y : Type*} [TopologicalSpace Y] {q : M → X} {B : Set M}
    (hq : IsSimplyBranched q B) (e : X ≃ₜ Y) : IsSimplyBranched (e ∘ q) B := fun x k hx hk => by
  obtain ⟨h, m, h1, h2, h3, h4⟩ := hq x (e.toOpenPartialHomeomorph.trans k) (by simpa using hx)
    (by simpa using hk)
  exact ⟨h, m, h1, h2, fun y hy => by simpa using h3 y hy, h4⟩

namespace IsHalfTranslationCover

variable {π : ℂ → X} {C : Set X}

/-- Two lifts of one map to the plane differ, away from the cone points, by a symmetry. -/
theorem eventually_eq (hπ : IsHalfTranslationCover π C) {x : S} {f f' : S → ℂ}
    (hf : ContinuousAt f x) (hf' : ContinuousAt f' x) (h : ∀ᶠ w in 𝓝 x, π (f w) = π (f' w))
    (hC : π (f' x) ∉ C) :
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ w in 𝓝 x, f' w = ((σ : ℤ) : ℂ) * f w + b := by
  obtain ⟨σ, b, hx, hσ⟩ := hπ.exists_symmetry _ _ h.self_of_nhds
  obtain ⟨r, k, m, hr, -, hk, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := hπ.exists_chart (f' x)
  · exact absurd h1 hC
  have hg : ContinuousAt (fun w => ((σ : ℤ) : ℂ) * f w + b) x :=
    (continuousAt_const.mul hf).add continuousAt_const
  have hgr : ((σ : ℤ) : ℂ) * f x + b ∈ ball (f' x) r := hx ▸ mem_ball_self hr
  refine ⟨σ, b, ?_⟩
  filter_upwards [h, hf'.eventually (ball_mem_nhds _ hr),
    hg.eventually (isOpen_ball.mem_nhds hgr)] with w h1 h2 h3
  have e := congrArg k ((hσ (f w)).trans h1)
  rw [hk _ h2, hk _ h3, pow_one, pow_one] at e
  exact (sub_left_inj.1 e).symm

/-- Near every point of the covering surface the lifts to the plane are, up to a constant, the
branches of the root of some power of a coordinate, and the power is at least the second except
at cone points which are not branch points. -/
theorem exists_prongs (hπ : IsHalfTranslationCover π C) {q : M → X} {B : Set M}
    (hq : IsSimplyBranched q B) {ι : S → M} (hι : Continuous ι) (y : M) :
    ∃ (p : ℕ) (h : OpenPartialHomeomorph M ℂ), 1 ≤ p ∧ ((q y ∈ C → y ∈ B) → 2 ≤ p) ∧
      y ∈ h.source ∧ h y = 0 ∧ ∀ e : OpenPartialHomeomorph S ℂ,
        (∀ w ∈ e.source, π (e w) = q (ι w)) → ∀ x ∈ e.source, ι x ∈ h.source →
          ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p := by
  obtain ⟨z₀, hz₀⟩ := hπ.surjective (q y)
  obtain ⟨r, k, m, hr, hks, hk, hm⟩ := hπ.exists_chart z₀
  have hz₀r := mem_ball_self (x := z₀) hr
  obtain ⟨h, m', hy, hy0, hh, hm'⟩ := hq y k (by rw [hks]; exact ⟨z₀, hz₀r, hz₀⟩) (by
    rw [← hz₀, hk _ hz₀r, sub_self]
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
  -- the coordinate of the covering surface in terms of a lift
  have key : ∀ e : OpenPartialHomeomorph S ℂ, (∀ w ∈ e.source, π (e w) = q (ι w)) →
      ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, ∃ σ : ℤˣ, (((σ : ℤ) : ℂ) * (e w - a)) ^ m = h (ι w) ^ m' := by
    intro e he x hx hxh
    obtain ⟨z₁, hz₁, hz₁x⟩ : q (ι x) ∈ π '' ball z₀ r := hks ▸ (hh _ hxh).1
    obtain ⟨σ, b, hσx, hσ⟩ := hπ.exists_symmetry (e x) z₁ ((he x hx).trans hz₁x.symm)
    have hσσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hc : ContinuousAt (fun w => ((σ : ℤ) : ℂ) * e w + b) x :=
      (continuousAt_const.mul (e.continuousAt hx)).add continuousAt_const
    refine ⟨((σ : ℤ) : ℂ) * (z₀ - b), ?_⟩
    filter_upwards [e.open_source.mem_nhds hx,
      hι.continuousAt.eventually (h.open_source.mem_nhds hxh),
      hc.eventually (isOpen_ball.mem_nhds (hσx ▸ hz₁))] with w h1 h2 h3
    refine ⟨σ, ?_⟩
    rw [← (hh _ h2).2, ← he w h1, ← hσ (e w), hk _ h3]
    congr 1
    linear_combination (b - z₀) * hσσ
  have hsq : ∀ (σ : ℤˣ) (v : ℂ), (((σ : ℤ) : ℂ) * v) ^ 2 = v ^ 2 := fun σ v => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rcases hm with ⟨hC, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨m', h, ?_, fun hB => ?_, hy, hy0, fun e he x hx hxh => ?_⟩
    · rcases hm' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    · rcases hm' with ⟨-, rfl⟩ | ⟨h', -⟩
      exacts [le_rfl, absurd (hB (hz₀ ▸ hC)) h']
    · obtain ⟨a, ha⟩ := key e he x hx hxh
      exact ⟨a, ha.mono fun w ⟨σ, hw⟩ => (hsq σ _).symm.trans hw⟩
  · refine ⟨m' * 2, h, ?_, fun _ => ?_, hy, hy0, fun e he x hx hxh => ?_⟩
    · rcases hm' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    · rcases hm' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    · obtain ⟨a, ha⟩ := key e he x hx hxh
      exact ⟨a, ha.mono fun w ⟨σ, hw⟩ => by rw [pow_mul, ← hw, pow_one, hsq]⟩

end IsHalfTranslationCover

end FurtherTheorems.CurveGraphDiameter

end
