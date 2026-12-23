/-
Isomorphisms carry signs in normal form along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Signs in normal form and isomorphisms

Signs of the operators over a cylinder which are in normal form are carried along by isomorphisms
that respect the cuts of the cylinder.

## Main result

* `FurtherProofs.InstantonKnot.IsNormalLine.carried`
-/

open Set Filter

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 𝓛₀ : Type*} {l : Filter ι} {E F E₀ F₀ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {Y₀ : ι → ι → Pieces E₀ F₀ (E₀ × E₀) (F₀ × F₀)}
  {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {𝒟₀ : 𝓛₀ → 𝓛₀ → Set (E₀ →L[ℝ] F₀)} {Γ Γ₀ : Type*} [Group Γ]
  [Group Γ₀] [MulAction Γ 𝓛] [MulAction Γ₀ 𝓛₀] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F}
  {a₀ : Γ₀ →* E₀ ≃L[ℝ] E₀} {b₀ : Γ₀ →* F₀ ≃L[ℝ] F₀} {C : Set 𝓛} {C₀ : Set 𝓛₀}
  {τ : 𝓛 → 𝓛 → BorderFunction E F} {τ₀ σ₀ : 𝓛₀ → 𝓛₀ → BorderFunction E₀ F₀} {α : E ≃L[ℝ] E₀}
  {β : F ≃L[ℝ] F₀} {f : 𝓛 → 𝓛₀} {φ : Γ → Γ₀}

omit [Group Γ] in
private theorem carried_carried {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {c : E ≃L[ℝ] E} {d : F ≃L[ℝ] F} {c₀ : E₀ ≃L[ℝ] E₀}
    {d₀ : F₀ ≃L[ℝ] F₀} (hc : ∀ x, c₀ (α x) = α (c x)) (hd : ∀ y, d₀ (β y) = β (d y))
    (S : E × U →L[ℝ] F × W) : carried α β (carried c d S) = carried c₀ d₀ (carried α β S) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : c.symm (α.symm x.1) = α.symm (c₀.symm x.1) :=
    c.symm_apply_eq.2 (α.injective (by rw [α.apply_symm_apply, ← hc, α.apply_symm_apply,
      c₀.apply_symm_apply]))
  change (β (d (S (c.symm (α.symm x.1), x.2)).1), (S (c.symm (α.symm x.1), x.2)).2) =
    (d₀ (β (S (α.symm (c₀.symm x.1), x.2)).1), (S (α.symm (c₀.symm x.1), x.2)).2)
  rw [h1, hd]

/-- **Isomorphisms** carry signs in normal form along. -/
theorem IsNormalLine.carried [CompleteSpace E] [CompleteSpace F]
    (h : IsNormalLine l Y₀ 𝒟₀ a₀ b₀ C₀ τ₀ σ₀) (h𝒟₀ : ∀ s t, IsOperatorClass (𝒟₀ s t))
    (hY : ∀ i j, (Y i j).IsCarried (Y₀ i j) α β (α.prodCongr α) (β.prodCongr β))
    (h𝒟 : ∀ s t, ∀ T ∈ 𝒟 s t,
      β.toContinuousLinearMap ∘L T ∘L α.symm.toContinuousLinearMap ∈ 𝒟₀ (f s) (f t))
    (hf : ∀ g s, f (g • s) = φ g • f s) (ha : ∀ g u, a₀ (φ g) (α u) = α (a g u))
    (hb : ∀ g w, b₀ (φ g) (β w) = β (b g w)) (hC : MapsTo f C C₀)
    (hτ : ∀ s ∈ C, ∀ t ∈ C,
      IsMultiple 1 (𝒟 s t) (τ s t) ((τ₀ (f s) (f t)).carried α.symm β.symm)) :
    IsNormalLine l Y 𝒟 a b C τ fun s t => (σ₀ (f s) (f t)).carried α.symm β.symm where
  orients s t := by
    have h1 := (h.orients (f s) (f t)).carried (a := α.symm) (b := β.symm) (h𝒟₀ _ _)
    exact ⟨fun hS hS' => h1.mul_eq_sign (h𝒟 s t _ hS) (h𝒟 s t _ hS')⟩
  multiplies r s t := by
    filter_upwards [h.multiplies (f r) (f s) (f t)] with i h1
    have h2 := h1.carried (Q := Y i) (a := α.symm) (b := β.symm) (a₁ := α.symm) (b₁ := β.symm)
      (a₂ := α.symm) (b₂ := β.symm) (.of_forall fun j => (hY i j).symm)
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h3⟩ := h2 S₁ S₂ (h𝒟 r s _ hS₁) (h𝒟 s t _ hS₂) i₁ i₂
    exact ⟨ε, hε, h3.mono fun j hj T hT => hj T (h𝒟 r t T hT)⟩
  isKept g s t p q S hS i := by
    have h1 := h.isKept (φ g) (f s) (f t) (InstantonKnot.carried α β S)
      (by rw [corner_carried]; exact h𝒟 s t _ hS) (isInvertible_carried i)
    refine Eq.trans ?_ h1
    rw [hf, hf]
    exact congrArg (fun S => σ₀ (φ g • f s) (φ g • f t) S) (carried_carried (ha g) (hb g) S)
  eq_given {s t} hs ht p q S hS i := by
    have h1 := h.eq_given (hC hs) (hC ht) (InstantonKnot.carried α β S)
      (by rw [corner_carried]; exact h𝒟 s t _ hS) (isInvertible_carried i)
    exact ((one_mul _).symm.trans (hτ s hs t ht S hS i).symm).trans h1

end FurtherProofs.InstantonKnot
