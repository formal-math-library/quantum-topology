/-
Signs for the operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Associative

/-!
# Signs on a cylinder

Let `𝒟 t` be the operators with the limit `t` over a manifold with an end, for example over a
cylinder whose limit at the other end is fixed.  Any signs for all `𝒟 t` come from unique signs for
the operators over the cylinder over the end, and these are coherent: they multiply if the cylinder
is cut at a late place.

All this needs one fact: if the cylinder becomes longer, the signs of one operator for each pair of
limits do not change.

## Main definition

* `FurtherProofs.InstantonKnot.IsNeutral l P 𝒟 K V`: the operator `K` in front of `V` does not
  change the signs of `V`.

## Main results

* `FurtherProofs.InstantonKnot.exists_cylinderSigns`: the signs over the cylinder exist and are
  coherent.
* `FurtherProofs.InstantonKnot.isMultiple_one_of_multiplies`: they are unique.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι 𝓛 : Type*} {l : Filter ι} {E F E₀ F₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

/-- An operator in `𝒟` which is glued from `K` and `V` at a late place has the signs of `V`. -/
def IsNeutral (l : Filter ι) (P : ι → Pieces E F (E₀ × E) (F₀ × F)) (𝒟 : Set (E →L[ℝ] F))
    {p q p' q' : ℕ} (K : E₀ × (Fin p → ℝ) →L[ℝ] F₀ × (Fin q → ℝ))
    (V : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)) : Prop :=
  ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟, (P i).IsSplit T ((corner K).prodMap (corner V)) ε →
    sign V ((P i).glued T (together K V)) = 1

theorem IsNeutral.hasGluedSign [CompleteSpace E] [CompleteSpace F]
    {P : ι → Pieces E F (E₀ × E) (F₀ × F)} {𝒟 : Set (E →L[ℝ] F)} {p q p' q' : ℕ}
    {K : E₀ × (Fin p → ℝ) →L[ℝ] F₀ × (Fin q → ℝ)} {V : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}
    {σ : BorderFunction E F} (h : IsNeutral l P 𝒟 K V) (hP : IsExhausting l P) (hσ : Orients 𝒟 σ)
    (hV : corner V ∈ 𝒟) (iK : K.IsInvertible) (iV : V.IsInvertible) :
    HasGluedSign l P 𝒟 σ K V (σ V) := by
  obtain ⟨ε, hε, e⟩ := h
  obtain ⟨ε', hε', e'⟩ := hP.exists_isInvertible_glued (isInvertible_together iK iV)
  rw [corner_together] at e'
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [e, e'] with i f f' T hT s
  rw [hσ.eq_mul_sign hV (by rwa [Pieces.corner_glued]) iV (f' T (s.mono (min_le_right _ _))),
    f T hT (s.mono (min_le_left _ _)), mul_one]

variable {P : ι → Pieces E F (E × E₀) (F × F₀)} {Y : ι → ι → Pieces E₀ F₀ (E₀ × E₀) (F₀ × F₀)}
  {𝒟 : 𝓛 → Set (E →L[ℝ] F)} {𝒟₀ : 𝓛 → 𝓛 → Set (E₀ →L[ℝ] F₀)} {α : 𝓛 → BorderFunction E F}
  {χ : 𝓛 → 𝓛 → ℤ} [CompleteSpace E] [CompleteSpace F]

/-- **Signs over the cylinder exist**: any signs for the operators with each limit over a manifold
with an end come from signs over the cylinder, and these are coherent. -/
theorem exists_cylinderSigns [l.NeBot] [CompleteSpace E₀] [CompleteSpace F₀]
    (h : ∀ r s t, IsTriple l P P P Y (𝒟 t) (𝒟 s) (𝒟₀ r t) (𝒟 r) (𝒟₀ r s) (𝒟₀ s t))
    (hα : ∀ t, Orients (𝒟 t) (α t))
    (hN : ∀ s t, ∃ (p q p' q' : ℕ) (K : E₀ × (Fin p → ℝ) →L[ℝ] F₀ × (Fin q → ℝ))
      (V : E₀ × (Fin p' → ℝ) →L[ℝ] F₀ × (Fin q' → ℝ)), corner K ∈ 𝒟₀ s s ∧ corner V ∈ 𝒟₀ s t ∧
        K.IsInvertible ∧ V.IsInvertible ∧ ∃ᶠ a in l, IsNeutral l (Y a) (𝒟₀ s t) K V)
    (hχ : ∀ s t, χ s t * χ s t = 1) :
    ∃ σ : 𝓛 → 𝓛 → BorderFunction E₀ F₀, (∀ s t, Orients (𝒟₀ s t) (σ s t)) ∧
      (∀ s t, Multiplies l P (χ s t) (𝒟 t) (α t) (𝒟 s) (α s) (𝒟₀ s t) (σ s t)) ∧
      ∀ r s t, ∀ᶠ a in l, Multiplies l (Y a) (χ s t * χ r s * χ r t) (𝒟₀ r t) (σ r t) (𝒟₀ r s)
        (σ r s) (𝒟₀ s t) (σ s t) := by
  have hβ : ∀ s t, ∃ β, Orients (𝒟₀ s t) β := fun s t => by
    have h1 := (h s s t).later.second
    obtain ⟨p, q, S, hS, i⟩ := h1.exists_isInvertible
    exact (h1.exists_orients hS i (one_mul 1)).imp fun _ => And.left
  choose β hβ using hβ
  have hρ : ∀ s t, ∃ ρ, ρ * ρ = 1 ∧
      Multiplies l P ρ (𝒟 t) (α t) (𝒟 s) (α s) (𝒟₀ s t) (β s t) := fun s t => by
    obtain ⟨p, q, p', q', K, V, hK, hV, iK, iV, hN⟩ := hN s t
    exact (h s s t).exists_multiplies_later (hα t) (hα s) (hβ s t) (hβ s t) hK hV iK iV
      ((hN.and_eventually (h s s t).last).mono fun a ha =>
        ⟨_, ha.1.hasGluedSign ha.2.isExhausting (hβ s t) hV iK iV⟩)
  choose ρ hρ hρ' using hρ
  have hc : ∀ s t, χ s t * ρ s t * (χ s t * ρ s t) = 1 := fun s t => by
    rw [mul_mul_mul_comm, hχ, hρ, one_mul]
  have hσ : ∀ s t, Orients (𝒟₀ s t) ⟨fun S => χ s t * ρ s t * β s t S⟩ := fun s t =>
    (hβ s t).of_isMultiple (fun _ _ _ _ _ => rfl) (hc s t)
  have hσ' : ∀ s t, Multiplies l P (χ s t) (𝒟 t) (α t) (𝒟 s) (α s) (𝒟₀ s t)
      ⟨fun S => χ s t * ρ s t * β s t S⟩ := fun s t => by
    convert (h s s t).later.multiplies_of_isMultiple (τ₂ := ⟨fun S => χ s t * ρ s t * β s t S⟩)
      (hρ' s t) (.refl _ _) (.refl _ _) (fun _ _ _ _ _ => rfl) (one_mul 1) (hc s t) using 1
    linear_combination -χ s t * hρ s t
  exact ⟨_, hσ, hσ', fun r s t => (h r s t).eventually_multiplies_last (hα t) (hσ r t) (hα r)
    (hσ r s) (hσ s t) (hσ' s t) (hσ' r s) (hσ' r t)⟩

/-- **Signs over the cylinder are unique.** -/
theorem isMultiple_one_of_multiplies [l.NeBot] {𝒟₀ : Set (E₀ →L[ℝ] F₀)} {σ τ : BorderFunction E₀ F₀}
    {s t : 𝓛} {χ : ℤ} (h : IsGlueing l P (𝒟 t) (𝒟 s) 𝒟₀) (hα : ∀ t, Orients (𝒟 t) (α t))
    (hσ : Orients 𝒟₀ σ) (hτ : Orients 𝒟₀ τ) (hχ : χ * χ = 1)
    (hσ' : Multiplies l P χ (𝒟 t) (α t) (𝒟 s) (α s) 𝒟₀ σ)
    (hτ' : Multiplies l P χ (𝒟 t) (α t) (𝒟 s) (α s) 𝒟₀ τ) : IsMultiple 1 𝒟₀ σ τ := by
  obtain ⟨c, hc, h1⟩ := hσ.exists_isMultiple hτ h.second
  have h2 := h.multiplies_unique (hα s) hτ
    (h.multiplies_of_isMultiple hσ' (.refl _ _) (.refl _ _) h1 (one_mul 1) hc) hτ'
  have h3 : c = 1 := by linear_combination χ * h2 - (c - 1) * hχ
  rwa [h3] at h1

end FurtherProofs.InstantonKnot
