/-
Ore's theorem for monoids, in the form used for Garside's embedding theorem.
-/
import Mathlib.GroupTheory.OreLocalization.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Ore's embedding theorem for cancellative monoids

A cancellative monoid in which any two elements have a common left multiple embeds in a group.
The group is the group of units of Mathlib's left Ore localisation at the whole monoid.

* `Garside.oreSetTop`: the whole monoid is a left Ore set.
* `Garside.oreUnitHom`: the monoid homomorphism into the units of the localisation.
* `Garside.oreUnitHom_injective`: it is injective.
* `Garside.injective_of_common_left_mul`: a homomorphism `φ : M →* G` through which every
  homomorphism from `M` to a group factors is injective.
* `Garside.injective_of_common_right_mul`: the same with common right multiples.
-/

namespace Garside

universe u v

variable {M : Type u} [Monoid M]

/-- In a right cancellative monoid where any two elements have a common left multiple, the whole
monoid is a left Ore set. The numerator and the denominator are chosen by choice. -/
@[reducible] noncomputable def oreSetTop (hr : ∀ a b c : M, a * c = b * c → a = b)
    (hm : ∀ a b : M, ∃ c d : M, c * a = d * b) :
    OreLocalization.OreSet (⊤ : Submonoid M) where
  ore_right_cancel r₁ r₂ s h := ⟨1, by rw [hr r₁ r₂ s h]⟩
  oreNum r s := (hm r s).choose_spec.choose
  oreDenom r s := ⟨(hm r s).choose, Submonoid.mem_top _⟩
  ore_eq r s := (hm r s).choose_spec.choose_spec

/-- The homomorphism from a monoid to the group of units of its left Ore localisation at a left
Ore set containing everything, sending `m` to the fraction `m / 1`. -/
noncomputable def oreUnitHom [OreLocalization.OreSet (⊤ : Submonoid M)] :
    M →* (OreLocalization (⊤ : Submonoid M) M)ˣ where
  toFun m := OreLocalization.numeratorUnit ⟨m, Submonoid.mem_top m⟩
  map_one' := Units.ext (by
    change (OreLocalization.numeratorHom (1 : M) : OreLocalization (⊤ : Submonoid M) M) = 1
    exact map_one _)
  map_mul' a b := Units.ext (by
    change (OreLocalization.numeratorHom (a * b) : OreLocalization (⊤ : Submonoid M) M) =
      OreLocalization.numeratorHom a * OreLocalization.numeratorHom b
    exact map_mul _ a b)

/-- The value of `oreUnitHom` at `m` is the fraction `m / 1`. -/
theorem oreUnitHom_val [OreLocalization.OreSet (⊤ : Submonoid M)] (m : M) :
    ((oreUnitHom m : (OreLocalization (⊤ : Submonoid M) M)ˣ) :
      OreLocalization (⊤ : Submonoid M) M) = OreLocalization.numeratorHom m :=
  rfl

/-- In a left cancellative monoid, the map to the units of the Ore localisation at the whole
monoid is injective. -/
theorem oreUnitHom_injective [OreLocalization.OreSet (⊤ : Submonoid M)]
    (hl : ∀ a b c : M, a * b = a * c → b = c) :
    Function.Injective (oreUnitHom : M →* (OreLocalization (⊤ : Submonoid M) M)ˣ) := by
  intro a b hab
  have h : (OreLocalization.numeratorHom a : OreLocalization (⊤ : Submonoid M) M) =
      OreLocalization.numeratorHom b := by
    rw [← oreUnitHom_val, ← oreUnitHom_val, hab]
  rw [OreLocalization.numeratorHom_apply, OreLocalization.numeratorHom_apply,
    OreLocalization.oreDiv_eq_iff] at h
  obtain ⟨u, v, h₁, h₂⟩ := h
  have huv : (u : M) = v := by simpa using h₂
  have h₃ : (u : M) * b = (u : M) * a := by
    rw [huv]
    simpa [Submonoid.smul_def, smul_eq_mul, huv] using h₁
  exact (hl _ _ _ h₃).symm

/-- **Ore's theorem.** A cancellative monoid in which any two elements have a common left
multiple admits an injective homomorphism to a group. -/
theorem exists_injective_hom_group_of_common_left_mul
    (hl : ∀ a b c : M, a * b = a * c → b = c) (hr : ∀ a b c : M, a * c = b * c → a = b)
    (hm : ∀ a b : M, ∃ c d : M, c * a = d * b) :
    ∃ (H : Type u) (_ : Group H) (ι : M →* H), Function.Injective ι := by
  let _ := oreSetTop hr hm
  exact ⟨(OreLocalization (⊤ : Submonoid M) M)ˣ, inferInstance, oreUnitHom,
    oreUnitHom_injective hl⟩

/-- Let `M` be a cancellative monoid with common left multiples and `φ : M →* G` a homomorphism
to a group through which every homomorphism from `M` to a group (in the universe of `M`)
factors. Then `φ` is injective. This applies to the map from a presented monoid to the group
with the same presentation. -/
theorem injective_of_common_left_mul {G : Type v} [Group G] (φ : M →* G)
    (hl : ∀ a b c : M, a * b = a * c → b = c) (hr : ∀ a b c : M, a * c = b * c → a = b)
    (hm : ∀ a b : M, ∃ c d : M, c * a = d * b)
    (huniv : ∀ (H : Type u) [Group H] (ι : M →* H), ∃ ψ : G →* H, ∀ m, ψ (φ m) = ι m) :
    Function.Injective φ := by
  obtain ⟨H, _, ι, hι⟩ := exists_injective_hom_group_of_common_left_mul hl hr hm
  obtain ⟨ψ, hψ⟩ := huniv H ι
  intro a b hab
  apply hι
  rw [← hψ a, ← hψ b, hab]

/-- The variant of `injective_of_common_left_mul` for common right multiples, obtained by
passing to the opposite monoid. -/
theorem injective_of_common_right_mul {G : Type v} [Group G] (φ : M →* G)
    (hl : ∀ a b c : M, a * b = a * c → b = c) (hr : ∀ a b c : M, a * c = b * c → a = b)
    (hm : ∀ a b : M, ∃ c d : M, a * c = b * d)
    (huniv : ∀ (H : Type u) [Group H] (ι : M →* H), ∃ ψ : G →* H, ∀ m, ψ (φ m) = ι m) :
    Function.Injective φ := by
  have hinj : Function.Injective (MonoidHom.op φ) := by
    apply injective_of_common_left_mul (MonoidHom.op φ)
    · intro a b c h
      have h' := congrArg MulOpposite.unop h
      simp only [MulOpposite.unop_mul] at h'
      exact MulOpposite.unop_injective (hr _ _ _ h')
    · intro a b c h
      have h' := congrArg MulOpposite.unop h
      simp only [MulOpposite.unop_mul] at h'
      exact MulOpposite.unop_injective (hl _ _ _ h')
    · intro a b
      obtain ⟨c, d, h⟩ := hm a.unop b.unop
      exact ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.unop_injective (by simpa using h)⟩
    · intro H _ ι
      let ι' : M →* Hᵐᵒᵖ :=
        { toFun := fun m => MulOpposite.op (ι (MulOpposite.op m))
          map_one' := by simp
          map_mul' := fun a b => by simp }
      obtain ⟨ψ, hψ⟩ := huniv Hᵐᵒᵖ ι'
      let ψ' : Gᵐᵒᵖ →* H :=
        { toFun := fun g => (ψ g.unop).unop
          map_one' := by simp
          map_mul' := fun a b => by simp }
      refine ⟨ψ', fun m => ?_⟩
      change (ψ (φ m.unop)).unop = ι m
      rw [hψ m.unop]
      rfl
  intro a b hab
  have := hinj (a₁ := MulOpposite.op a) (a₂ := MulOpposite.op b) (by simp [hab])
  exact MulOpposite.op_injective this

end Garside
