/-
Normal form of the signs over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits

/-!
# Normal form of the signs over a cylinder

Signs for the operators over a cylinder which multiply if the cylinder is cut are unique up to one
sign for each limit.  Let a group, for example of gauge transformations, act on the operators and on
their limits.  For some of the limits, which the group keeps, let signs be given, for example the
complex signs.  If the stabilisers of the other limits act trivially, then signs can be chosen such
that the group keeps all of them, and such that they are the given ones where these are defined.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLineAction l Y 𝒟 a b`: a group acts on the operators over a
  cylinder and on their limits.
* `FurtherProofs.InstantonKnot.IsNormalLine l Y 𝒟 a b C τ σ`: signs which multiply, which the
  group keeps, and which are equal to `τ` for limits in `C`.

## Main results

* `FurtherProofs.InstantonKnot.IsLineAction.exists_isNormalLine`: **the normal form** exists.
* `FurtherProofs.InstantonKnot.IsNormalLine.twist`: it can be changed by one sign for each orbit.
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : ι → ι → Pieces E F (E × E) (F × F)}
  {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [Group Γ] [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E}
  {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}

/-- A group acts on the operators over a cylinder and on their limits, and it respects the cuts of
the cylinder. -/
structure IsLineAction (l : Filter ι) (Y : ι → ι → Pieces E F (E × E) (F × F))
    (𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)) (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) : Prop where
  isCarried (g : Γ) : ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsCarried (Y i j) (a g) (b g)
    ((a g).prodCongr (a g)) ((b g).prodCongr (b g))
  mem (g : Γ) {s t : 𝓛} {T : E →L[ℝ] F} : T ∈ 𝒟 s t →
    (b g).toContinuousLinearMap ∘L T ∘L (a g).symm.toContinuousLinearMap ∈ 𝒟 (g • s) (g • t)

/-- The signs `σ` multiply if the cylinder is cut, the group keeps them, and they are equal to the
signs `τ` for limits in `C`. -/
structure IsNormalLine (l : Filter ι) (Y : ι → ι → Pieces E F (E × E) (F × F))
    (𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)) (a : Γ →* E ≃L[ℝ] E) (b : Γ →* F ≃L[ℝ] F) (C : Set 𝓛)
    (τ σ : 𝓛 → 𝓛 → BorderFunction E F) : Prop where
  orients (s t : 𝓛) : Orients (𝒟 s t) (σ s t)
  multiplies (r s t : 𝓛) : ∀ᶠ i in l,
    Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t)
  isKept (g : Γ) (s t : 𝓛) :
    IsMultiple 1 (𝒟 s t) (σ s t) ((σ (g • s) (g • t)).carried (a g).symm (b g).symm)
  eq_given {s t : 𝓛} : s ∈ C → t ∈ C → IsMultiple 1 (𝒟 s t) (σ s t) (τ s t)

section Twist

/-- The signs `σ`, changed by one sign for each limit. -/
def twistedSigns (ρ : 𝓛 → ℤ) (σ : 𝓛 → 𝓛 → BorderFunction E F) (s t : 𝓛) :
    BorderFunction E F :=
  ⟨fun S => ρ s * ρ t * σ s t S⟩

variable {ρ : 𝓛 → ℤ} (hρ : ∀ s, ρ s * ρ s = 1)

include hρ

private theorem mul_mul_self (s t : 𝓛) : ρ s * ρ t * (ρ s * ρ t) = 1 := by
  rw [mul_mul_mul_comm, hρ, hρ, one_mul]

private theorem orients_twist {s t : 𝓛} (hσ : Orients (𝒟 s t) (σ s t)) :
    Orients (𝒟 s t) (twistedSigns ρ σ s t) :=
  hσ.of_isMultiple (c := ρ s * ρ t) (fun _ _ _ _ _ => rfl) (mul_mul_self hρ s t)

variable [CompleteSpace E] [CompleteSpace F]
  (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))

include h

private theorem multiplies_twist {r s t : 𝓛} (hσ : ∀ᶠ i in l,
    Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t)) :
    ∀ᶠ i in l, Multiplies l (Y i) 1 (𝒟 r t) (twistedSigns ρ σ r t) (𝒟 r s)
      (twistedSigns ρ σ r s) (𝒟 s t) (twistedSigns ρ σ s t) := by
  filter_upwards [h r s t, hσ] with i h1 h2
  have h0 (s t : 𝓛) : IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) (twistedSigns ρ σ s t) :=
    fun _ _ _ _ _ => rfl
  have h3 := h1.multiplies_of_isMultiple h2 (h0 r t) (h0 r s) (h0 s t) (mul_mul_self hρ r s)
    (mul_mul_self hρ s t)
  have h4 : ρ r * ρ t * (ρ r * ρ s * (ρ s * ρ t)) = 1 := by
    linear_combination ρ t * ρ t * (ρ s * ρ s * hρ r + hρ s) + hρ t
  rwa [mul_one, h4] at h3

/-- The normal form can be changed by **one sign for each orbit**. -/
theorem IsNormalLine.twist (hσ : IsNormalLine l Y 𝒟 a b C τ σ) (hC : ∀ s ∈ C, ρ s = 1)
    (hΓ : ∀ (g : Γ) s, ρ (g • s) = ρ s) : IsNormalLine l Y 𝒟 a b C τ (twistedSigns ρ σ) where
  orients s t := orients_twist hρ (hσ.orients s t)
  multiplies r s t := multiplies_twist hρ h (hσ.multiplies r s t)
  isKept g s t p q S hS i := by
    change ρ (g • s) * ρ (g • t) * (σ (g • s) (g • t)).carried (a g).symm (b g).symm S =
      1 * (ρ s * ρ t * σ s t S)
    rw [hσ.isKept g s t S hS i, hΓ, hΓ, one_mul, one_mul]
  eq_given {s t} hs ht p q S hS i := by
    change τ s t S = 1 * (ρ s * ρ t * σ s t S)
    simp only [hσ.eq_given hs ht S hS i, hC s hs, hC t ht, one_mul]

end Twist

namespace IsLineAction

variable [l.NeBot] [CompleteSpace E] [CompleteSpace F] (hΓ : IsLineAction l Y 𝒟 a b)
  (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
  (hσ : ∀ s t, Orients (𝒟 s t) (σ s t))
  (hσ' : ∀ r s t, ∀ᶠ i in l,
    Multiplies l (Y i) 1 (𝒟 r t) (σ r t) (𝒟 r s) (σ r s) (𝒟 s t) (σ s t))

include hΓ h hσ hσ'

/-- An element of the group changes coherent signs by one sign for each limit. -/
private theorem exists_isMultiple (g : Γ) : ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t,
    IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t)
      ((σ (g • s) (g • t)).carried (a g).symm (b g).symm) := by
  refine exists_isMultiple_mul h hσ (fun s t => ?_) hσ' fun r s t => ?_
  · have h1 := (hσ (g • s) (g • t)).carried (a := (a g).symm) (b := (b g).symm)
      (h (g • s) (g • s) (g • t)).exists.choose_spec.second
    exact ⟨fun hS hS' => h1.mul_eq_sign (hΓ.mem g hS) (hΓ.mem g hS')⟩
  · filter_upwards [hσ' (g • r) (g • s) (g • t), hΓ.isCarried g] with i h1 h2
    have h3 := h1.carried (P := Y i) (Q := Y i) (a := (a g).symm) (b := (b g).symm)
      (a₁ := (a g).symm) (b₁ := (b g).symm) (a₂ := (a g).symm) (b₂ := (b g).symm)
      (h2.mono fun j hj => hj.symm)
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h4⟩ := h3 S₁ S₂ (hΓ.mem g hS₁) (hΓ.mem g hS₂) i₁ i₂
    exact ⟨ε, hε, h4.mono fun j hj T hT hTs => hj T (hΓ.mem g hT) hTs⟩

variable {c : 𝓛} (hc : c ∈ C) (hC : ∀ (g : Γ), ∀ s ∈ C, g • s ∈ C)

include hc hC

/-- These signs are one where the group keeps the signs. -/
private theorem exists_changes (hτ : ∀ (g : Γ), ∀ s ∈ C, ∀ t ∈ C, IsMultiple 1 (𝒟 s t) (σ s t)
      ((σ (g • s) (g • t)).carried (a g).symm (b g).symm)) :
    ∃ χ : Γ → 𝓛 → ℤ, (∀ g s, χ g s * χ g s = 1) ∧ (∀ g, ∀ s ∈ C, χ g s = 1) ∧
      (∀ g h s, χ (g * h) s = χ g (h • s) * χ h s) ∧ ∀ g s t,
      IsMultiple (χ g s * χ g t) (𝒟 s t) (σ s t)
        ((σ (g • s) (g • t)).carried (a g).symm (b g).symm) := by
  choose ρ hρ h1 using hΓ.exists_isMultiple h hσ hσ'
  have h2 (g : Γ) (s : 𝓛) (hs : s ∈ C) : ρ g s * ρ g c = 1 := by
    obtain ⟨p, q, S, hS, i⟩ := (h s s c).exists.choose_spec.second.exists_isInvertible
    have h3 := (h1 g s c S hS i).symm.trans (hτ g s hs c hc S hS i)
    linear_combination σ s c S * h3 - (ρ g s * ρ g c - 1) * (hσ s c).mul_self hS i
  have h3 (g : Γ) (s t : 𝓛) : IsMultiple (ρ g s * ρ g c * (ρ g t * ρ g c)) (𝒟 s t) (σ s t)
      ((σ (g • s) (g • t)).carried (a g).symm (b g).symm) := by
    rw [mul_mul_mul_comm, hρ, mul_one]
    exact h1 g s t
  refine ⟨fun g s => ρ g s * ρ g c, fun g s => ?_, h2, fun g k s => ?_, h3⟩
  · rw [mul_mul_mul_comm, hρ, hρ, one_mul]
  · obtain ⟨p, q, S, hS, i⟩ := (h s s c).exists.choose_spec.second.exists_isInvertible
    have h4 := h3 (g * k) s c S hS i
    have h5 := h3 k s c S hS i
    have h6 := h3 g (k • s) (k • c) (carried (a k) (b k) S)
      (by rw [corner_carried]; exact hΓ.mem k hS) (isInvertible_carried i)
    have h7 : (σ ((g * k) • s) ((g * k) • c)).carried (a (g * k)).symm (b (g * k)).symm S =
        (σ (g • k • s) (g • k • c)).carried (a g).symm (b g).symm (carried (a k) (b k) S) := by
      rw [mul_smul, mul_smul, map_mul, map_mul]
      rfl
    rw [h7, h6] at h4
    have h8 : σ (k • s) (k • c) (carried (a k) (b k) S) = _ := h5
    rw [h8, h2 _ _ (hC k c hc), h2 _ _ hc, h2 _ _ hc] at h4
    linear_combination (ρ g (k • s) * ρ g c * (ρ k s * ρ k c) - ρ (g * k) s * ρ (g * k) c) *
      (hσ s c).mul_self hS i - σ s c S * h4

/-- Signs which the group keeps for some limits can be changed at the others such that the group
keeps them. -/
private theorem exists_isKept (hτ : ∀ (g : Γ), ∀ s ∈ C, ∀ t ∈ C, IsMultiple 1 (𝒟 s t) (σ s t)
      ((σ (g • s) (g • t)).carried (a g).symm (b g).symm))
    (hs : ∀ s ∉ C, ∀ g : Γ, g • s = s → a g = 1 ∧ b g = 1 ∧ ∀ t : 𝓛, g • t = t) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ (∀ s ∈ C, ρ s = 1) ∧ ∀ (g : Γ) s t,
      IsMultiple 1 (𝒟 s t) (twistedSigns ρ σ s t)
        ((twistedSigns ρ σ (g • s) (g • t)).carried (a g).symm (b g).symm) := by
  obtain ⟨χ, hχ, hχC, hχΓ, h1⟩ := hΓ.exists_changes h hσ hσ' hc hC hτ
  have h2 (g : Γ) (s : 𝓛) (hg : g • s = s) : χ g s = 1 := by
    by_cases h2 : s ∈ C
    · exact hχC g s h2
    obtain ⟨p, q, S, hS, i⟩ := (h s s c).exists.choose_spec.second.exists_isInvertible
    obtain ⟨ha, hb, h3⟩ := hs s h2 g hg
    have h4 := h1 g s c S hS i
    rw [ha, hb, h3, h3, hχC g c hc, mul_one] at h4
    have h5 : σ s c S = χ g s * σ s c S := h4
    linear_combination (1 - χ g s) * (hσ s c).mul_self hS i - σ s c S * h5
  let r (s : 𝓛) : 𝓛 := (Quotient.mk (MulAction.orbitRel Γ 𝓛) s).out
  have hr (s : 𝓛) : ∃ g : Γ, g • r s = s := by
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel Γ 𝓛) s
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  have hr' (g : Γ) (s : 𝓛) : r (g • s) = r s :=
    congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel Γ 𝓛) ⟨g, rfl⟩)
  choose k hk using hr
  have h3 (g : Γ) (s : 𝓛) : χ (k (g • s)) (r s) = χ g s * χ (k s) (r s) := by
    have h3 : ((k (g • s))⁻¹ * (g * k s)) • r s = r s := by
      rw [mul_smul, mul_smul, hk, inv_smul_eq_iff, ← hr' g s, hk]
    have h4 := hχΓ (k (g • s)) ((k (g • s))⁻¹ * (g * k s)) (r s)
    rw [mul_inv_cancel_left, h3, h2 _ _ h3, mul_one, hχΓ, hk] at h4
    exact h4.symm
  refine ⟨fun s => χ (k s) (r s), fun s => hχ _ _, fun s hs => hχC _ _ ?_,
    fun g s t p q S hS i => ?_⟩
  · have h4 := hC (k s)⁻¹ s hs
    rwa [inv_smul_eq_iff.2 (hk s).symm] at h4
  · change χ (k (g • s)) (r (g • s)) * χ (k (g • t)) (r (g • t)) *
      (σ (g • s) (g • t)).carried (a g).symm (b g).symm S =
        1 * (χ (k s) (r s) * χ (k t) (r t) * σ s t S)
    rw [h1 g s t S hS i, hr', hr', h3, h3]
    linear_combination (χ (k s) (r s) * χ (k t) (r t) * σ s t S) * (χ g t * χ g t * hχ g s + hχ g t)

/-- **The normal form** of the signs over a cylinder. -/
theorem exists_isNormalLine {ρ : C → ℤ} (hρ : ∀ s, ρ s * ρ s = 1)
    (hτ : ∀ s t : C, IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) (τ s t))
    (hτ' : ∀ (g : Γ), ∀ s ∈ C, ∀ t ∈ C, IsMultiple 1 (𝒟 s t) (τ s t)
      ((τ (g • s) (g • t)).carried (a g).symm (b g).symm))
    (hs : ∀ s ∉ C, ∀ g : Γ, g • s = s → a g = 1 ∧ b g = 1 ∧ ∀ t : 𝓛, g • t = t) :
    ∃ σ', IsNormalLine l Y 𝒟 a b C τ σ' := by
  classical
  let ρ' (s : 𝓛) : ℤ := if hs : s ∈ C then ρ ⟨s, hs⟩ else 1
  have hρ' (s : 𝓛) : ρ' s * ρ' s = 1 := by
    by_cases hs : s ∈ C <;> simp [ρ', hs, hρ]
  have h1 (s : 𝓛) (hs : s ∈ C) (t : 𝓛) (ht : t ∈ C) :
      IsMultiple 1 (𝒟 s t) (twistedSigns ρ' σ s t) (τ s t) := fun p q S hS i => by
    change τ s t S = 1 * (ρ' s * ρ' t * σ s t S)
    rw [hτ ⟨s, hs⟩ ⟨t, ht⟩ S hS i, one_mul]
    simp only [ρ', dif_pos hs, dif_pos ht]
  have h2 := fun s t => orients_twist hρ' (hσ s t)
  have h3 := fun r s t => multiplies_twist hρ' h (hσ' r s t)
  obtain ⟨μ, hμ, hμC, h4⟩ := hΓ.exists_isKept h h2 h3 hc hC (fun g s hs t ht p q S hS i => by
    have h4 := h1 (g • s) (hC g s hs) (g • t) (hC g t ht) (carried (a g) (b g) S)
      (by rw [corner_carried]; exact hΓ.mem g hS) (isInvertible_carried i)
    have h5 := hτ' g s hs t ht S hS i
    have h6 := h1 s hs t ht S hS i
    rw [one_mul] at h4 h5 h6 ⊢
    exact (h4.symm.trans h5).trans h6) hs
  refine ⟨twistedSigns μ (twistedSigns ρ' σ), fun s t => orients_twist hμ (h2 s t),
    fun r s t => multiplies_twist hμ h (h3 r s t), h4, fun {s t} hs ht p q S hS i => ?_⟩
  change τ s t S = 1 * (μ s * μ t * twistedSigns ρ' σ s t S)
  simp only [h1 s hs t ht S hS i, hμC s hs, hμC t ht, one_mul]

end IsLineAction

end FurtherProofs.InstantonKnot
