/-
Injective endomorphisms of all finite groups that commute with homomorphisms up to conjugation.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Natural endomorphisms of finite groups are inner

An injective endomorphism of every finite group, commuting with every homomorphism up to an inner
automorphism, is inner. For the group `G` one applies it to `W = (ℤ/3) ≀ G`. The homomorphisms
from `ℤ/3` show that each function `G → ℤ/3` goes to a translate of one fixed non-zero multiple of
itself; the delta function at `1` names an element `g`, and the function `δ_1 + 2 δ_h`, whose two
values differ, shows that the endomorphism of `G` is conjugation by `g`.

* `FusionFieldTheory.exists_conj_eq_of_natural`: the statement.
-/

namespace FusionFieldTheory

open RegularWreathProduct

/-- A function `G → ℤ/3` as an element of the wreath product. -/
def baseElement {G : Type} [Group G] (a : G → ZMod 3) : Multiplicative (ZMod 3) ≀ᵣ G :=
  ⟨fun j => Multiplicative.ofAdd (a j), 1⟩

/-- The functions form a subgroup. -/
theorem baseElement_add {G : Type} [Group G] (a b : G → ZMod 3) :
    baseElement (a + b) = baseElement a * baseElement b := by
  ext j <;> simp [baseElement]

/-- Conjugation moves a function by a translation. -/
theorem conj_baseElement {G : Type} [Group G] (z : Multiplicative (ZMod 3) ≀ᵣ G)
    (a : G → ZMod 3) :
    z * baseElement a * z⁻¹ = baseElement fun j => a (z.right⁻¹ * j) := by
  ext j
  · simp [baseElement, mul_comm (z.left j)]
  · simp [baseElement]

/-- Injective endomorphisms of all finite groups that commute with every homomorphism up to an
inner automorphism are inner. -/
theorem exists_conj_eq_of_natural (φ : ∀ (H : Type) [Group H] [Finite H], H →* H)
    (hinj : ∀ (H : Type) [Group H] [Finite H], Function.Injective (φ H))
    (hnat : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      ∃ x : K, ∀ h, f (φ H h) * x = x * φ K (f h))
    (G : Type) [Group G] [Finite G] : ∃ g : G, ∀ h, φ G h = g * h * g⁻¹ := by
  have h₁₁ : (1 : ZMod 3) + 1 ≠ 1 ∧ (1 : ZMod 3) + 1 ≠ 0 := by decide
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- normalise on the copy of `G` in the wreath product
  obtain ⟨x, hx⟩ := hnat (inl : G →* Multiplicative (ZMod 3) ≀ᵣ G)
  let ψ : Multiplicative (ZMod 3) ≀ᵣ G →* Multiplicative (ZMod 3) ≀ᵣ G :=
    (MulAut.conj x).toMonoidHom.comp (φ _)
  have hψ : ∀ h, ψ (inl h) = inl (φ G h) := fun h => by
    change x * φ _ (inl h) * x⁻¹ = _
    rw [← hx h, mul_inv_cancel_right]
  -- every function goes to a translate of the multiple by `r`
  let r : ZMod 3 := Multiplicative.toAdd (φ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1))
  have hr : r ≠ 0 := fun h => by
    have e : φ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) = 1 :=
      Multiplicative.toAdd.injective h
    exact one_ne_zero (α := ZMod 3)
      (Multiplicative.ofAdd.injective (hinj _ (e.trans (map_one _).symm)))
  have hshift : ∀ a : G → ZMod 3,
      ∃ g : G, ψ (baseElement a) = baseElement fun j => r * a (g⁻¹ * j) := by
    intro a
    let f : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3) ≀ᵣ G :=
      MonoidHom.mk' (fun t => baseElement fun j => Multiplicative.toAdd t * a j) fun s t => by
        rw [← baseElement_add]
        congr 1
        funext j
        simp [add_mul]
    obtain ⟨y, hy⟩ := hnat f
    refine ⟨(x * y⁻¹).right, ?_⟩
    have hf : f (Multiplicative.ofAdd 1) = baseElement a := by simp [f]
    have e : φ _ (baseElement a) = y⁻¹ * f (φ _ (Multiplicative.ofAdd 1)) * y := by
      rw [mul_assoc, hy, hf, inv_mul_cancel_left]
    change x * φ _ (baseElement a) * x⁻¹ = _
    rw [e, ← conj_baseElement (x * y⁻¹) (fun j => r * a j), mul_inv_rev, inv_inv]
    simp only [mul_assoc]
    rfl
  obtain ⟨g, hg⟩ := hshift (Pi.single 1 1)
  refine ⟨g, fun h => ?_⟩
  rcases eq_or_ne h 1 with rfl | hh
  · simp
  -- the images of the two delta functions
  have hδ : ψ (baseElement (Pi.single h 1)) =
      baseElement fun j => r * (Pi.single 1 1 : G → ZMod 3) (g⁻¹ * ((φ G h)⁻¹ * j)) := by
    have e : inl h * baseElement (Pi.single 1 1) * (inl h)⁻¹ =
        (baseElement (Pi.single h 1) : Multiplicative (ZMod 3) ≀ᵣ G) := by
      rw [conj_baseElement]
      congr 1
      funext j
      simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
    rw [← e, map_mul, map_mul, map_inv, hψ, hg, conj_baseElement]
    rfl
  obtain ⟨u, hu⟩ := hshift (Pi.single 1 1 + (Pi.single h 1 + Pi.single h 1))
  have key : ∀ j, r * (Pi.single 1 1 : G → ZMod 3) (g⁻¹ * j) +
      (r * (Pi.single 1 1 : G → ZMod 3) (g⁻¹ * ((φ G h)⁻¹ * j)) +
        r * (Pi.single 1 1 : G → ZMod 3) (g⁻¹ * ((φ G h)⁻¹ * j))) =
      r * (Pi.single 1 1 + (Pi.single h 1 + Pi.single h 1) : G → ZMod 3) (u⁻¹ * j) := fun j => by
    have e : ψ (baseElement (Pi.single 1 1 + (Pi.single h 1 + Pi.single h 1))) =
        ψ (baseElement (Pi.single 1 1)) *
          (ψ (baseElement (Pi.single h 1)) * ψ (baseElement (Pi.single h 1))) := by
      rw [baseElement_add, baseElement_add, map_mul, map_mul]
    rw [hu, hg, hδ, ← baseElement_add, ← baseElement_add] at e
    exact (congrArg (fun w : Multiplicative (ZMod 3) ≀ᵣ G => Multiplicative.toAdd (w.left j))
      e).symm
  have hφ : φ G h ≠ 1 := fun e => hh (hinj G (e.trans (map_one _).symm))
  -- the value at `g` says that the translation is by `g`
  have hu' : u = g := by
    have h₁ := key g
    have e₁ : g⁻¹ * ((φ G h)⁻¹ * g) ≠ 1 := by
      rw [Ne, inv_mul_eq_one, eq_inv_mul_iff_mul_eq, mul_eq_right]
      exact hφ
    simp only [inv_mul_cancel, Pi.single_eq_same, Pi.single_eq_of_ne e₁, Pi.add_apply, mul_zero,
      add_zero, mul_one] at h₁
    by_contra hne
    have e₂ : u⁻¹ * g ≠ 1 := fun e => hne (inv_mul_eq_one.1 e)
    rw [Pi.single_eq_of_ne e₂, zero_add] at h₁
    by_cases e₃ : u⁻¹ * g = h
    · rw [e₃, Pi.single_eq_same] at h₁
      exact hr (mul_right_eq_self₀.1 h₁.symm |>.resolve_left h₁₁.1)
    · rw [Pi.single_eq_of_ne e₃, add_zero, mul_zero] at h₁
      exact hr h₁
  -- the value at `g * h` locates the image of `h`
  have h₂ := key (g * h)
  subst hu'
  simp only [inv_mul_cancel_left, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hh,
    zero_add, mul_zero] at h₂
  by_contra hne
  have e₃ : u⁻¹ * ((φ G h)⁻¹ * (u * h)) ≠ 1 := fun e => hne (by
    rw [inv_mul_eq_one, eq_inv_mul_iff_mul_eq] at e
    rw [eq_mul_inv_iff_mul_eq, e])
  rw [Pi.single_eq_of_ne e₃, mul_zero, add_zero] at h₂
  exact hr ((mul_eq_zero.1 h₂.symm).resolve_right h₁₁.2)

end FusionFieldTheory
