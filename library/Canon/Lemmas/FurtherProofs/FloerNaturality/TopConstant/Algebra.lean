/-
Products of classes that are unique in complexes with marked chains.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products of unique classes

In a complex with a submodule of marked chains let the marked cycles that are no boundaries form one
class.  Products of such complexes take these classes to the class of the target or to a boundary.
When products are associative up to boundaries, two of them take the classes to classes exactly when
the two of the other bracketing do.

## Main definitions

* `FurtherProofs.FloerNaturality.IsTopIn d T t`: a marked cycle that is no boundary.
* `FurtherProofs.FloerNaturality.HasOneTop d T`: these cycles form one class.
* `FurtherProofs.FloerNaturality.IsTopProduct`: a product that keeps marked chains.
* `FurtherProofs.FloerNaturality.IsUnital`: a product of the classes that is the class.

## Main results

* `FurtherProofs.FloerNaturality.IsTopProduct.isUnital_of_top`,
  `FurtherProofs.FloerNaturality.IsTopProduct.isUnital_of_bijective`: one product decides.
* `FurtherProofs.FloerNaturality.isUnital_and_isUnital_iff`: the two bracketings.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {R : Type*} [CommRing R]

section One

variable {C : Type*} [AddCommGroup C] [Module R C] (d : C →ₗ[R] C) (T : Submodule R C)

/-- A marked cycle that is no boundary. -/
structure IsTopIn (t : C) : Prop where
  /-- The chain is marked. -/
  mem : t ∈ T
  /-- It is a cycle. -/
  map_eq_zero : d t = 0
  /-- It is no boundary. -/
  notMem_range : t ∉ LinearMap.range d

/-- The marked cycles that are no boundaries form one class. -/
structure HasOneTop : Prop where
  /-- There are such cycles. -/
  exists_isTopIn : ∃ t, IsTopIn d T t
  /-- They differ by boundaries. -/
  sub_mem_range : ∀ s t, IsTopIn d T s → IsTopIn d T t → s - t ∈ LinearMap.range d

variable {d T}

/-- A marked cycle that differs from a top cycle by a boundary is one. -/
theorem IsTopIn.of_sub_mem_range {s t : C} (ht : IsTopIn d T t) (hs : s ∈ T) (h0 : d s = 0)
    (h : s - t ∈ LinearMap.range d) : IsTopIn d T s :=
  ⟨hs, h0, fun hr => ht.notMem_range (by simpa using sub_mem hr h)⟩

end One

variable {C₁ C₂ C₃ : Type*} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup C₃] [Module R C₃]

/-- A product with the rule of Leibniz that keeps marked chains. -/
structure IsTopProduct (d₁ : C₁ →ₗ[R] C₁) (T₁ : Submodule R C₁) (d₂ : C₂ →ₗ[R] C₂)
    (T₂ : Submodule R C₂) (d₃ : C₃ →ₗ[R] C₃) (T₃ : Submodule R C₃) (m : C₁ ⊗[R] C₂ →ₗ[R] C₃) :
    Prop where
  /-- The rule of Leibniz. -/
  leibniz : ∀ s t, d₃ (m (s ⊗ₜ t)) = m (d₁ s ⊗ₜ t) + m (s ⊗ₜ d₂ t)
  /-- Products of marked chains are marked. -/
  mem : ∀ s ∈ T₁, ∀ t ∈ T₂, m (s ⊗ₜ t) ∈ T₃

/-- The products of top cycles are top cycles. -/
def IsUnital (d₁ : C₁ →ₗ[R] C₁) (T₁ : Submodule R C₁) (d₂ : C₂ →ₗ[R] C₂)
    (T₂ : Submodule R C₂) (d₃ : C₃ →ₗ[R] C₃) (T₃ : Submodule R C₃) (m : C₁ ⊗[R] C₂ →ₗ[R] C₃) :
    Prop :=
  ∀ s t, IsTopIn d₁ T₁ s → IsTopIn d₂ T₂ t → IsTopIn d₃ T₃ (m (s ⊗ₜ t))

variable {d₁ : C₁ →ₗ[R] C₁} {T₁ : Submodule R C₁} {d₂ : C₂ →ₗ[R] C₂} {T₂ : Submodule R C₂}
  {d₃ : C₃ →ₗ[R] C₃} {T₃ : Submodule R C₃} {m m' : C₁ ⊗[R] C₂ →ₗ[R] C₃}

namespace IsTopProduct

variable (h : IsTopProduct d₁ T₁ d₂ T₂ d₃ T₃ m)
include h

/-- A boundary times a cycle is a boundary. -/
theorem left_mem_range (a : C₁) {t : C₂} (ht : d₂ t = 0) :
    m (d₁ a ⊗ₜ t) ∈ LinearMap.range d₃ :=
  ⟨m (a ⊗ₜ t), by rw [h.leibniz, ht, TensorProduct.tmul_zero, map_zero, add_zero]⟩

/-- A cycle times a boundary is a boundary. -/
theorem right_mem_range {s : C₁} (hs : d₁ s = 0) (b : C₂) :
    m (s ⊗ₜ d₂ b) ∈ LinearMap.range d₃ :=
  ⟨m (s ⊗ₜ b), by rw [h.leibniz, hs, TensorProduct.zero_tmul, map_zero, zero_add]⟩

/-- Products of top cycles are marked cycles. -/
theorem mem_and_eq_zero {s : C₁} {t : C₂} (hs : IsTopIn d₁ T₁ s) (ht : IsTopIn d₂ T₂ t) :
    m (s ⊗ₜ t) ∈ T₃ ∧ d₃ (m (s ⊗ₜ t)) = 0 :=
  ⟨h.mem s hs.mem t ht.mem, by rw [h.leibniz, hs.map_eq_zero, ht.map_eq_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, add_zero]⟩

/-- Products of two pairs of top cycles differ by a boundary. -/
theorem sub_mem_range (h₁ : HasOneTop d₁ T₁) (h₂ : HasOneTop d₂ T₂) {s s' : C₁} {t t' : C₂}
    (hs : IsTopIn d₁ T₁ s) (hs' : IsTopIn d₁ T₁ s') (ht : IsTopIn d₂ T₂ t)
    (ht' : IsTopIn d₂ T₂ t') : m (s ⊗ₜ t) - m (s' ⊗ₜ t') ∈ LinearMap.range d₃ := by
  obtain ⟨a, ha⟩ := h₁.sub_mem_range s s' hs hs'
  obtain ⟨b, hb⟩ := h₂.sub_mem_range t t' ht ht'
  have e : m (s ⊗ₜ t) - m (s' ⊗ₜ t') = m (d₁ a ⊗ₜ t) + m (s' ⊗ₜ d₂ b) := by
    rw [ha, hb, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, map_sub]
    abel
  rw [e]
  exact add_mem (h.left_mem_range a ht.map_eq_zero) (h.right_mem_range hs'.map_eq_zero b)

/-- **One product of top cycles decides.** -/
theorem isUnital_of_top (h₁ : HasOneTop d₁ T₁) (h₂ : HasOneTop d₂ T₂) {s : C₁} {t : C₂}
    (hs : IsTopIn d₁ T₁ s) (ht : IsTopIn d₂ T₂ t) (hst : m (s ⊗ₜ t) ∉ LinearMap.range d₃) :
    IsUnital d₁ T₁ d₂ T₂ d₃ T₃ m := fun s' t' hs' ht' => by
  obtain ⟨hm, h0⟩ := h.mem_and_eq_zero hs' ht'
  obtain ⟨hm', h0'⟩ := h.mem_and_eq_zero hs ht
  exact IsTopIn.of_sub_mem_range ⟨hm', h0', hst⟩ hm h0 (h.sub_mem_range h₁ h₂ hs' hs ht' ht)

/-- **A top cycle with a bijective product** on chains decides. -/
theorem isUnital_of_bijective (h₁ : HasOneTop d₁ T₁) (h₂ : HasOneTop d₂ T₂) {t : C₂}
    (ht : IsTopIn d₂ T₂ t) (hb : Function.Bijective fun s => m (s ⊗ₜ t)) :
    IsUnital d₁ T₁ d₂ T₂ d₃ T₃ m := by
  obtain ⟨s, hs⟩ := h₁.exists_isTopIn
  refine h.isUnital_of_top h₁ h₂ hs ht ?_
  rintro ⟨w, hw⟩
  obtain ⟨a, rfl⟩ := hb.2 w
  refine hs.notMem_range ⟨a, hb.1 (Eq.trans ?_ hw)⟩
  simp only [h.leibniz, ht.map_eq_zero, TensorProduct.tmul_zero, map_zero, add_zero]

/-- Products that agree on cycles up to boundaries take top cycles to top cycles together. -/
theorem isUnital_of_sub_mem_range (h' : IsUnital d₁ T₁ d₂ T₂ d₃ T₃ m')
    (hsub : ∀ s t, d₁ s = 0 → d₂ t = 0 → m (s ⊗ₜ t) - m' (s ⊗ₜ t) ∈ LinearMap.range d₃) :
    IsUnital d₁ T₁ d₂ T₂ d₃ T₃ m := fun s t hs ht =>
  let ⟨hm, h0⟩ := h.mem_and_eq_zero hs ht
  (h' s t hs ht).of_sub_mem_range hm h0 (hsub s t hs.map_eq_zero ht.map_eq_zero)

end IsTopProduct

section Four

variable {C₁₂ C₂₃ C₃₄ C₁₃ C₂₄ C₁₄ : Type*} [AddCommGroup C₁₂] [Module R C₁₂] [AddCommGroup C₂₃]
  [Module R C₂₃] [AddCommGroup C₃₄] [Module R C₃₄] [AddCommGroup C₁₃] [Module R C₁₃]
  [AddCommGroup C₂₄] [Module R C₂₄] [AddCommGroup C₁₄] [Module R C₁₄]
  {d₁₂ : C₁₂ →ₗ[R] C₁₂} {T₁₂ : Submodule R C₁₂} {d₂₃ : C₂₃ →ₗ[R] C₂₃} {T₂₃ : Submodule R C₂₃}
  {d₃₄ : C₃₄ →ₗ[R] C₃₄} {T₃₄ : Submodule R C₃₄} {d₁₃ : C₁₃ →ₗ[R] C₁₃} {T₁₃ : Submodule R C₁₃}
  {d₂₄ : C₂₄ →ₗ[R] C₂₄} {T₂₄ : Submodule R C₂₄} {d₁₄ : C₁₄ →ₗ[R] C₁₄} {T₁₄ : Submodule R C₁₄}
  {m₁₂₃ : C₁₂ ⊗[R] C₂₃ →ₗ[R] C₁₃} {m₁₃₄ : C₁₃ ⊗[R] C₃₄ →ₗ[R] C₁₄}
  {m₂₃₄ : C₂₃ ⊗[R] C₃₄ →ₗ[R] C₂₄} {m₁₂₄ : C₁₂ ⊗[R] C₂₄ →ₗ[R] C₁₄}
  (h₁₂ : HasOneTop d₁₂ T₁₂) (h₂₃ : HasOneTop d₂₃ T₂₃) (h₃₄ : HasOneTop d₃₄ T₃₄)
  (h₁₃ : HasOneTop d₁₃ T₁₃) (h₂₄ : HasOneTop d₂₄ T₂₄)
  (p₁₂₃ : IsTopProduct d₁₂ T₁₂ d₂₃ T₂₃ d₁₃ T₁₃ m₁₂₃)
  (p₁₃₄ : IsTopProduct d₁₃ T₁₃ d₃₄ T₃₄ d₁₄ T₁₄ m₁₃₄)
  (p₂₃₄ : IsTopProduct d₂₃ T₂₃ d₃₄ T₃₄ d₂₄ T₂₄ m₂₃₄)
  (p₁₂₄ : IsTopProduct d₁₂ T₁₂ d₂₄ T₂₄ d₁₄ T₁₄ m₁₂₄)
  (hassoc : ∀ s t r, d₁₂ s = 0 → d₂₃ t = 0 → d₃₄ r = 0 →
    m₁₃₄ (m₁₂₃ (s ⊗ₜ t) ⊗ₜ r) - m₁₂₄ (s ⊗ₜ m₂₃₄ (t ⊗ₜ r)) ∈ LinearMap.range d₁₄)

include h₁₂ h₂₃ h₃₄ h₁₃ h₂₄ p₁₂₃ p₁₃₄ p₂₃₄ p₁₂₄ hassoc

/-- **The two bracketings**: the products of one take top cycles to top cycles exactly when those of
the other do. -/
theorem isUnital_and_isUnital_iff :
    IsUnital d₁₂ T₁₂ d₂₃ T₂₃ d₁₃ T₁₃ m₁₂₃ ∧ IsUnital d₁₃ T₁₃ d₃₄ T₃₄ d₁₄ T₁₄ m₁₃₄ ↔
      IsUnital d₂₃ T₂₃ d₃₄ T₃₄ d₂₄ T₂₄ m₂₃₄ ∧ IsUnital d₁₂ T₁₂ d₂₄ T₂₄ d₁₄ T₁₄ m₁₂₄ := by
  obtain ⟨s, hs⟩ := h₁₂.exists_isTopIn
  obtain ⟨t, ht⟩ := h₂₃.exists_isTopIn
  obtain ⟨r, hr⟩ := h₃₄.exists_isTopIn
  have ha := hassoc s t r hs.map_eq_zero ht.map_eq_zero hr.map_eq_zero
  constructor
  · rintro ⟨u₁, u₂⟩
    have hbig := (u₂ _ r (u₁ s t hs ht) hr).notMem_range
    have hbig' : m₁₂₄ (s ⊗ₜ m₂₃₄ (t ⊗ₜ r)) ∉ LinearMap.range d₁₄ := fun h =>
      hbig (by simpa using add_mem ha h)
    have htr : m₂₃₄ (t ⊗ₜ r) ∉ LinearMap.range d₂₄ := by
      rintro ⟨b, hb⟩
      exact hbig' (hb ▸ p₁₂₄.right_mem_range hs.map_eq_zero b)
    have u₃ := p₂₃₄.isUnital_of_top h₂₃ h₃₄ ht hr htr
    exact ⟨u₃, p₁₂₄.isUnital_of_top h₁₂ h₂₄ hs (u₃ t r ht hr) hbig'⟩
  · rintro ⟨u₁, u₂⟩
    have hbig := (u₂ s _ hs (u₁ t r ht hr)).notMem_range
    have hbig' : m₁₃₄ (m₁₂₃ (s ⊗ₜ t) ⊗ₜ r) ∉ LinearMap.range d₁₄ := fun h =>
      hbig (by simpa using sub_mem h ha)
    have hst : m₁₂₃ (s ⊗ₜ t) ∉ LinearMap.range d₁₃ := by
      rintro ⟨a, ha⟩
      exact hbig' (ha ▸ p₁₃₄.left_mem_range a hr.map_eq_zero)
    have u₃ := p₁₂₃.isUnital_of_top h₁₂ h₂₃ hs ht hst
    exact ⟨u₃, p₁₃₄.isUnital_of_top h₁₃ h₃₄ (u₃ s t hs ht) hr hbig'⟩

end Four

end FurtherProofs.FloerNaturality

end
