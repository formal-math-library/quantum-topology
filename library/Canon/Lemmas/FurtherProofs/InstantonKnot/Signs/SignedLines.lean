/-
Coherent signs of operators over a cylinder whose limits move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Coherent signs over a cylinder

The operators over a cylinder with given limits are glued from each other, and coherent signs
multiply.  The classes of these operators may move with a parameter, and coherent signs may be given
for two parameters.  Then an operator which moves through invertible ones changes its sign by the
product of two numbers, which belong to its limits.

## Main definition

* `FurtherProofs.InstantonKnot.IsSignedLine l Y 𝒟 σ`: coherent signs over a cylinder.

## Main results

* `FurtherProofs.InstantonKnot.IsSignedLine.exists_orientsMoving`: coherent signs are continued.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_eq_mul`: **signs at both ends** of a path.
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : ι → ι → Pieces E F (E × E) (F × F)}

/-- The operators over a cylinder with the limits `s` and `t` form the class `𝒟 s t`.  They are
glued from each other if the cylinder is cut, and their signs `σ` multiply. -/
structure IsSignedLine (l : Filter ι) (Y : ι → ι → Pieces E F (E × E) (F × F))
    (𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)) (σ : 𝓛 → 𝓛 → BorderFunction E F) : Prop where
  isGlueing (r s t : 𝓛) : ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t)
  orients (s t : 𝓛) : Orients (𝒟 s t) (σ s t)
  multiplies (r s t : 𝓛) : ∀ᶠ i in l,
    Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t)

/-- Signs in normal form are coherent. -/
theorem IsNormalLine.isSignedLine {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [Group Γ]
    [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
    {σ τ : 𝓛 → 𝓛 → BorderFunction E F} (hσ : IsNormalLine l Y 𝒟 a b C τ σ)
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t)) :
    IsSignedLine l Y 𝒟 σ :=
  ⟨h, hσ.orients, hσ.multiplies⟩

namespace IsSignedLine

variable [l.NeBot]

/-- The operators with given limits form a class. -/
theorem isOperatorClass {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : IsSignedLine l Y 𝒟 σ) (s t : 𝓛) : IsOperatorClass (𝒟 s t) :=
  (hσ.isGlueing s s t).exists.choose_spec.second

variable [CompleteSpace E] [CompleteSpace F]

/-- **Coherent signs are unique** up to one sign for each limit. -/
theorem exists_isMultiple {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}
    (hσ : IsSignedLine l Y 𝒟 σ) (hτ : IsSignedLine l Y 𝒟 τ) : ∃ ρ : 𝓛 → ℤ,
      (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) (τ s t) :=
  exists_isMultiple_mul hσ.isGlueing hσ.orients hτ.orients hσ.multiplies hτ.multiplies

variable {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
  {𝒟 : Z → 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ τ : 𝓛 → 𝓛 → BorderFunction E F} {z₀ z₁ : Z}

omit [l.NeBot] in
/-- **Coherent signs are continued** while the classes of operators move. -/
theorem exists_orientsMoving (hσ : IsSignedLine l Y (𝒟 z₀) σ)
    (h : ∀ z r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c) {D : 𝓛 → 𝓛 → Z → E →L[ℝ] F}
    (hD : ∀ s t, IsMoving (D s t) fun z => 𝒟 z s t) :
    ∃ ς : 𝓛 → 𝓛 → Z → BorderFunction E F,
      (∀ s t, OrientsMoving (D s t) (fun z => 𝒟 z s t) (ς s t) ∧
        IsMultiple 1 (𝒟 z₀ s t) (σ s t) (ς s t z₀)) ∧
      ∀ z, IsSignedLine l Y (𝒟 z) fun s t => ς s t z := by
  choose ς hς hς' using fun s t => (hD s t).exists_orientsMoving (hσ.orients s t)
  refine ⟨ς, fun s t => ⟨hς s t, hς' s t⟩, fun z => ⟨h z, fun s t => (hς s t).orients z,
    fun r s t => (hς r t).eventually_multiplies (hς r s) (hς s t) hc (fun z => h z r s t) (z₀ := z₀)
      ?_ z⟩⟩
  filter_upwards [hσ.isGlueing r s t, hσ.multiplies r s t] with i h2 h3
  have h4 := h2.multiplies_of_isMultiple h3 (hς' r t) (hς' r s) (hς' s t) (one_mul 1) (one_mul 1)
  rwa [one_mul, one_mul, one_mul] at h4

/-- **Signs at both ends of a path.**  The classes of operators move with a parameter, and coherent
signs are given for the parameters `z₀` and `z₁`. -/
theorem exists_eq_mul (hσ : IsSignedLine l Y (𝒟 z₀) σ) (hτ : IsSignedLine l Y (𝒟 z₁) τ)
    (h : ∀ z r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 z r t) (𝒟 z r s) (𝒟 z s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c)
    (hD : ∀ s t, ∃ D, IsMoving D fun z => 𝒟 z s t) : ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧
      ∀ s t {m n : ℕ} {S : Z → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}, Continuous S →
        (∀ z, corner (S z) ∈ 𝒟 z s t) → (∀ z, (S z).IsInvertible) →
          τ s t (S z₁) = ρ s * ρ t * σ s t (S z₀) := by
  choose D hD using hD
  obtain ⟨ς, hς, h1⟩ := hσ.exists_orientsMoving h hc hD
  obtain ⟨ρ, hρ, h2⟩ := (h1 z₁).exists_isMultiple hτ
  refine ⟨ρ, hρ, fun s t m n S hS hS' hi => ?_⟩
  rw [h2 s t _ (hS' z₁) (hi z₁), (hς s t).1.eq_of_continuous hS hS' hi z₁ z₀,
    (hς s t).2 _ (hS' z₀) (hi z₀), one_mul]

end IsSignedLine

end FurtherProofs.InstantonKnot
