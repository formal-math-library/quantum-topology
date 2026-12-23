/-
Functions that move at constant speed along collars.
-/
import Canon.Bordism.Basic
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Manifold.IntervalMorse
import Canon.Lemmas.Manifold.NormalisedField

/-!
# Functions that move at constant speed along collars

## Main results

* `Published2.isRegularValue_of_collar`: a level set that is covered by a collar on which the
  function moves at constant speed is regular.
* `Published2.isRegularValue_ends`: the levels of the two ends of a bordism are regular for a
  function that moves at constant speed along its collars.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2

open BordismB Manifold

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin m)) L]
  {φ : EuclideanHalfSpace 1 × L → X} {f : X → ℝ} {a : ℝ}

/-- The points of the domain of a collar have a neighbourhood in the domain. -/
theorem eventually_coord_lt {ε : ℝ} {p : EuclideanHalfSpace 1 × L} (hp : p.1.1 0 < ε) :
    ∀ᶠ q in 𝓝 p, q.1.1 0 < ε :=
  (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp

/-- A level set that is covered by a collar on which the function moves at constant speed is
regular. -/
theorem isRegularValue_of_collar (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ x, f x = a → ∃ p, φ p = x ∧ ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ φ p ∧
      ∀ᶠ q in 𝓝 p, f (φ q) = a + σ * halfLineCoord q.1) :
    IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f a := by
  intro x hx
  obtain ⟨p, rfl, hp, hfp⟩ := h x hx
  have hd := (hf (φ p)).mdifferentiableAt (by simp)
  refine ⟨hd, surjective_mfderiv_real_iff.2 fun h0 => hσ ?_⟩
  rw [← mfderiv_apply_mfderiv_collar (hp.mdifferentiableAt (by simp)) hd hfp, h0]
  rfl

/-- Let `f` be a smooth function on a bordism that rises from the value `a` on the incoming end to
the value `b` on the outgoing end, at the constant speed `σ` along the two collars.  Then `a` and
`b` are regular values. -/
theorem isRegularValue_ends {A B : ClosedOrientedManifold m} {W : BordismB A B} {f : W.carrier → ℝ}
    {a b σ : ℝ} (hσ : 0 < σ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (W.inCollar p) = a + σ * p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (W.outCollar p) = b - σ * p.1.1 0)
    (hint : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo a b) :
    IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f a ∧ IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f b ∧
      ∀ x, f x ∈ Icc a b := by
  obtain ⟨ε, hε, h1⟩ := hin
  obtain ⟨ε', hε', h2⟩ := hout
  have h : ∀ x, f x ∈ Ioo a b ∨ (∃ p, W.inCollar p = x ∧ p.1.1 0 = 0 ∧ f x = a) ∨
      ∃ p, W.outCollar p = x ∧ p.1.1 0 = 0 ∧ f x = b := fun x => by
    by_cases hx : x ∈ (𝓡∂ (m + 1)).boundary W.carrier
    · rw [W.boundary_eq] at hx
      rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inr (Or.inl ⟨p, rfl, hp, by rw [h1 p (hp.trans_lt hε), hp, mul_zero, add_zero]⟩)
      · exact Or.inr (Or.inr ⟨p, rfl, hp, by rw [h2 p (hp.trans_lt hε'), hp, mul_zero, sub_zero]⟩)
    · exact Or.inl (hint x hx)
  refine ⟨isRegularValue_of_collar (φ := W.inCollar) hf hσ.ne' fun x hx => ?_,
    isRegularValue_of_collar (φ := W.outCollar) hf (neg_ne_zero.2 hσ.ne') fun x hx => ?_,
    fun x => ?_⟩
  · rcases h x with h3 | ⟨p, hp, hp', -⟩ | ⟨-, -, -, h3⟩
    · exact absurd hx h3.1.ne'
    · exact ⟨p, hp, (W.isLocalDiffeomorph_inCollar p).contMDiffAt,
        (eventually_coord_lt (hp'.trans_lt hε)).mono fun q hq => h1 q hq⟩
    · exact absurd (hx.symm.trans h3) hab.ne
  · rcases h x with h3 | ⟨-, -, -, h3⟩ | ⟨p, hp, hp', -⟩
    · exact absurd hx h3.2.ne
    · exact absurd (h3.symm.trans hx) hab.ne
    · refine ⟨p, hp, (W.isLocalDiffeomorph_outCollar p).contMDiffAt,
        (eventually_coord_lt (hp'.trans_lt hε')).mono fun q hq => ?_⟩
      rw [neg_mul, ← sub_eq_add_neg]
      exact h2 q hq
  · rcases h x with h3 | ⟨-, -, -, h3⟩ | ⟨-, -, -, h3⟩
    · exact ⟨h3.1.le, h3.2.le⟩
    · exact ⟨h3.ge, h3.le.trans hab.le⟩
    · exact ⟨hab.le.trans h3.ge, h3.le⟩

end Published2
