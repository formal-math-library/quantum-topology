/-
A subgroup of a free group which does not tell two conjugates of a primitive element apart.
-/
import Canon.GroupTheory.PrimitiveElement
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Conjugates of a primitive element in a subgroup

Let a subgroup `Γ` of a free group contain a primitive element `κ` and its conjugate `t⁻¹ κ t`.  If
`t` is not in `Γ` then some homomorphism from `Γ` to the integers is `1` on `κ` and `0` on the
conjugate: it counts how often the path of an element in the graph of the cosets of `Γ` runs along
the edge `κ` at the coset of `1`.

## Main results

* `FurtherTheorems.BergeKnots.mem_of_conj_mem`: the element `t` lies in `Γ` when every homomorphism
  from `Γ` to the integers that kills the conjugate kills `κ`.
-/

namespace FurtherTheorems.BergeKnots

variable {G : Type*} [Group G] {κ t : G} {Γ : Subgroup G}

/-- **Conjugates of a primitive element.** A subgroup `Γ` contains a primitive element `κ` and
`t⁻¹ κ t`, and every homomorphism from `Γ` to the integers that kills `t⁻¹ κ t` kills `κ`.  Then
`t` lies in `Γ`. -/
theorem mem_of_conj_mem (hκ : IsFreeGroup.IsPrimitiveElement κ) (h₁ : κ ∈ Γ)
    (h₂ : t⁻¹ * κ * t ∈ Γ)
    (h : ∀ f : Γ →* Multiplicative ℤ, f ⟨t⁻¹ * κ * t, h₂⟩ = 1 → f ⟨κ, h₁⟩ = 1) : t ∈ Γ := by
  classical
  obtain ⟨ι, b, i, rfl⟩ := hκ
  by_contra ht
  let φ : G →* MulAut (G ⧸ Γ → Multiplicative ℤ) := mulAutArrow
  let δ : G ⧸ Γ → Multiplicative ℤ := Pi.mulSingle ((1 : G) : G ⧸ Γ) (Multiplicative.ofAdd 1)
  let Φ : G →* (G ⧸ Γ → Multiplicative ℤ) ⋊[φ] G :=
    b.lift fun j => if j = i then ⟨δ, b j⟩ else ⟨1, b j⟩
  have hb : ∀ j, Φ (b j) = if j = i then ⟨δ, b j⟩ else ⟨1, b j⟩ := fun j => by simp [Φ]
  have hΦ : ∀ g, (Φ g).right = g := fun g => by
    have : SemidirectProduct.rightHom.comp Φ = MonoidHom.id G := b.ext_hom _ _ fun j => by
      rw [MonoidHom.comp_apply, hb]
      split_ifs <;> rfl
    exact DFunLike.congr_fun this g
  have hφ : ∀ (g : G) (d : G ⧸ Γ → Multiplicative ℤ) (x : G ⧸ Γ), φ g d x = d (g⁻¹ • x) :=
    fun _ _ _ => rfl
  have hmul : ∀ g h, (Φ (g * h)).left = (Φ g).left * φ g (Φ h).left := fun g h => by
    rw [map_mul, SemidirectProduct.mul_left, hΦ]
  have hone : ∀ γ ∈ Γ, γ • ((1 : G) : G ⧸ Γ) = ((1 : G) : G ⧸ Γ) := fun γ hγ => by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.2 (by simpa using inv_mem hγ)
  let f : Γ →* Multiplicative ℤ := MonoidHom.mk' (fun γ => (Φ γ).left ((1 : G) : G ⧸ Γ))
    fun γ γ' => by
      rw [Subgroup.coe_mul, hmul, Pi.mul_apply, hφ, hone _ (inv_mem γ.2)]
  have hκ : (Φ (b i)).left = δ := by simp [hb]
  have hf : f ⟨b i, h₁⟩ = 1 := h f <| by
    show (Φ (t⁻¹ * b i * t)).left ((1 : G) : G ⧸ Γ) = 1
    have h0 : (Φ (t * t⁻¹)).left (t : G ⧸ Γ) = 1 := by simp
    have h3 : (t⁻¹ * b i)⁻¹ • ((1 : G) : G ⧸ Γ) = t := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using h₂)
    have h4 : (t⁻¹)⁻¹ • ((1 : G) : G ⧸ Γ) = t := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, inv_inv]
    have h5 : δ t = 1 := Pi.mulSingle_eq_of_ne (fun h => ht (by simpa using QuotientGroup.eq.1 h)) _
    rw [hmul, hmul, Pi.mul_apply, Pi.mul_apply, hφ, hφ, h3, h4, hκ, h5, mul_one]
    rw [hmul, Pi.mul_apply, hφ, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel,
      mul_comm] at h0
    exact h0
  have : f ⟨b i, h₁⟩ = Multiplicative.ofAdd 1 := by
    show (Φ (b i)).left ((1 : G) : G ⧸ Γ) = _
    rw [hκ]
    exact Pi.mulSingle_eq_same _ _
  rw [this] at hf
  exact one_ne_zero (α := ℤ) (Multiplicative.ofAdd.injective hf)

end FurtherTheorems.BergeKnots
