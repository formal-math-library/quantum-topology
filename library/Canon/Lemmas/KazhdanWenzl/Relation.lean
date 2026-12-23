import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The relation between two idempotents on a threefold tensor product

Let `X` be an object of a linear monoidal category and `e` an idempotent endomorphism of
`X ⊗ X` that splits through an object `S`. On `(X ⊗ X) ⊗ X` there are the two idempotents
`P = e ▷ X` and `Q = α (X ◁ e) α⁻¹`. If an object `H` with scalar endomorphisms is a direct
summand of `S ⊗ X` and of `X ⊗ S`, and the two complements give the same idempotent `z` of
`(X ⊗ X) ⊗ X`, then there is ONE scalar `τ` with

`P Q P - τ P = (1 - τ) z = Q P Q - τ Q`.

For a category with the fusion rules of `SL_n`, `S` and `H` are the objects labelled by the
diagrams `(1,1)` and `(2,1)`, the complement is the object labelled by `(1,1,1)` (zero for
`n = 2`), and this is the relation from which the Hecke algebra relations follow.

* `KazhdanWenzl.exists_scalar_of_minimal`: two nonzero idempotents `p`, `q` of an algebra with
  `p A p = F p`, `q A q = F q` satisfy `p q p = τ p`, `q p q = τ q` with the same `τ`.
* `KazhdanWenzl.exists_scalar_of_minimal_sub`: the same for `P = p + z`, `Q = q + z`.
* `KazhdanWenzl.comp_eq_comp_of_span`: two idempotents that split through the same object,
  which occurs at most once, are equal.
* `KazhdanWenzl.exists_scalar_whisker_relation`: the relation on `(X ⊗ X) ⊗ X`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

section Algebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Two nonzero idempotents `p`, `q` of an algebra over a field, each of which cuts the
algebra down to its scalar multiples, satisfy `p q p = τ p` and `q p q = τ q` with one and the
same scalar `τ`. -/
theorem exists_scalar_of_minimal {p q : A} (hp : ∀ a, ∃ c : F, p * a * p = c • p)
    (hq : ∀ a, ∃ c : F, q * a * q = c • q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ∃ τ : F, p * q * p = τ • p ∧ q * p * q = τ • q := by
  obtain ⟨τ, hτ⟩ := hp q
  obtain ⟨τ', hτ'⟩ := hq p
  have h1 : (τ - τ') • (p * q) = 0 := by
    have e1 : p * q * p * q = τ • (p * q) := by rw [hτ, smul_mul_assoc]
    have e2 : p * q * p * q = τ' • (p * q) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc q p q, hτ', mul_smul_comm]
    rw [sub_smul, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.mp h1 with h | h
  · exact ⟨τ, hτ, by rw [hτ', sub_eq_zero.mp h]⟩
  · have h2 : τ • p = 0 := by rw [← hτ, h, zero_mul]
    have h3 : τ' • q = 0 := by rw [← hτ', mul_assoc, h, mul_zero]
    have hτ0 : τ = 0 := (smul_eq_zero.mp h2).resolve_right hp0
    have hτ'0 : τ' = 0 := (smul_eq_zero.mp h3).resolve_right hq0
    exact ⟨τ, hτ, by rw [hτ', hτ0, hτ'0]⟩

/-- Let `P`, `Q` be elements of an algebra over a field and `z` an idempotent absorbed by both,
such that `P - z` and `Q - z` are nonzero and each cuts the algebra down to its scalar
multiples. Then `P Q P - τ P = (1 - τ) z = Q P Q - τ Q` for one scalar `τ`. -/
theorem exists_scalar_of_minimal_sub {P Q z : A} (hzz : z * z = z) (hzP : z * P = z)
    (hPz : P * z = z) (hzQ : z * Q = z) (hQz : Q * z = z)
    (hp : ∀ a, ∃ c : F, (P - z) * a * (P - z) = c • (P - z))
    (hq : ∀ a, ∃ c : F, (Q - z) * a * (Q - z) = c • (Q - z)) (hp0 : P ≠ z) (hq0 : Q ≠ z) :
    ∃ τ : F, P * Q * P - τ • P = (1 - τ) • z ∧ Q * P * Q - τ • Q = (1 - τ) • z := by
  obtain ⟨τ, h1, h2⟩ := exists_scalar_of_minimal hp hq (sub_ne_zero.mpr hp0) (sub_ne_zero.mpr hq0)
  refine ⟨τ, ?_, ?_⟩
  · have e : P * Q * P = (P - z) * (Q - z) * (P - z) + z := by
      have e1 : P * Q * z = z := by rw [mul_assoc, hQz, hPz]
      have e2 : z * Q * P = z := by rw [hzQ, hzP]
      have e3 : P * z * P = z := by rw [hPz, hzP]
      have e4 : z * z * P = z := by rw [hzz, hzP]
      have e5 : P * z * z = z := by rw [hPz, hzz]
      have e6 : z * Q * z = z := by rw [hzQ, hzz]
      have e7 : z * z * z = z := by rw [hzz, hzz]
      have : (P - z) * (Q - z) * (P - z) = P * Q * P - P * Q * z - P * z * P + P * z * z
          - z * Q * P + z * Q * z + z * z * P - z * z * z := by noncomm_ring
      rw [this, e1, e2, e3, e4, e5, e6, e7]
      abel
    rw [e, h1]
    module
  · have e : Q * P * Q = (Q - z) * (P - z) * (Q - z) + z := by
      have e1 : Q * P * z = z := by rw [mul_assoc, hPz, hQz]
      have e2 : z * P * Q = z := by rw [hzP, hzQ]
      have e3 : Q * z * Q = z := by rw [hQz, hzQ]
      have e4 : z * z * Q = z := by rw [hzz, hzQ]
      have e5 : Q * z * z = z := by rw [hQz, hzz]
      have e6 : z * P * z = z := by rw [hzP, hzz]
      have e7 : z * z * z = z := by rw [hzz, hzz]
      have : (Q - z) * (P - z) * (Q - z) = Q * P * Q - Q * P * z - Q * z * Q + Q * z * z
          - z * P * Q + z * P * z + z * z * Q - z * z * z := by noncomm_ring
      rw [this, e1, e2, e3, e4, e5, e6, e7]
      abel
    rw [e, h2]
    module

end Algebra

section Category

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Two idempotents that split through the same object `Z` are equal, if all morphisms from
`Z` are multiples of one of the two inclusions and all morphisms to `Z` are multiples of its
projection. -/
theorem comp_eq_comp_of_span {Z W : C} {u v : Z ⟶ W} {s t : W ⟶ Z} (hus : u ≫ s = 𝟙 Z)
    (hvt : v ≫ t = 𝟙 Z) (hu : ∃ c : k, v = c • u) (hs : ∃ c : k, t = c • s) :
    s ≫ u = t ≫ v := by
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨c', rfl⟩ := hs
  rw [Linear.smul_comp, Linear.comp_smul, hus, smul_smul] at hvt
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  by_cases h0 : 𝟙 Z = 0
  · have : s ≫ u = 0 := by rw [← Category.comp_id s, h0, Limits.comp_zero, Limits.zero_comp]
    rw [this, smul_zero]
  · have h1 : (c * c' - 1) • 𝟙 Z = 0 := by rw [sub_smul, hvt, one_smul, sub_self]
    have h2 : c * c' = 1 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h0)
    rw [mul_comm, h2, one_smul]

/-- An idempotent that splits through an object with scalar endomorphisms cuts the
endomorphisms of its object down to its scalar multiples. -/
theorem exists_smul_of_split {H W : C} (hH : ∀ f : H ⟶ H, ∃ t : k, f = t • 𝟙 H) {u : H ⟶ W}
    {s : W ⟶ H} (g : W ⟶ W) : ∃ c : k, (s ≫ u) ≫ g ≫ (s ≫ u) = c • (s ≫ u) := by
  obtain ⟨c, hc⟩ := hH (u ≫ g ≫ s)
  refine ⟨c, ?_⟩
  have : (s ≫ u) ≫ g ≫ (s ≫ u) = s ≫ (u ≫ g ≫ s) ≫ u := by simp only [Category.assoc]
  rw [this, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

variable [MonoidalCategory C]

/-- **The relation on a threefold tensor product.** Let `e = r ≫ i` be an idempotent of `X ⊗ X`
that splits through `S`, and let `H` be a nonzero object with scalar endomorphisms that is a
direct summand of `S ⊗ X` (inclusion `a`, projection `b`) and of `X ⊗ S` (inclusion `c`,
projection `d`), with complementary idempotents `zR` and `zL`. Suppose that the two
idempotents of `(X ⊗ X) ⊗ X` that `zR` and `zL` give are equal, to `z` say. Then `P = e ▷ X` and
`Q = α (X ◁ e) α⁻¹` satisfy `P Q P - τ P = (1 - τ) z = Q P Q - τ Q` for one scalar `τ`. -/
theorem exists_scalar_whisker_relation {X S H : C} (i : S ⟶ X ⊗ X) (r : X ⊗ X ⟶ S)
    (hir : i ≫ r = 𝟙 S) (a : H ⟶ S ⊗ X) (b : S ⊗ X ⟶ H) (zR : S ⊗ X ⟶ S ⊗ X)
    (hab : a ≫ b = 𝟙 H) (hsum : b ≫ a + zR = 𝟙 (S ⊗ X))
    (c : H ⟶ X ⊗ S) (d : X ⊗ S ⟶ H) (zL : X ⊗ S ⟶ X ⊗ S)
    (hcd : c ≫ d = 𝟙 H) (hsum' : d ≫ c + zL = 𝟙 (X ⊗ S))
    (hH : ∀ f : H ⟶ H, ∃ t : k, f = t • 𝟙 H) (hH0 : 𝟙 H ≠ 0)
    (hZ : r ▷ X ≫ zR ≫ i ▷ X = (α_ X X X).hom ≫ X ◁ r ≫ zL ≫ X ◁ i ≫ (α_ X X X).inv) :
    ∃ τ : k,
      (r ≫ i) ▷ X ≫ ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv) ≫ (r ≫ i) ▷ X
          - τ • (r ≫ i) ▷ X = (1 - τ) • (r ▷ X ≫ zR ≫ i ▷ X) ∧
      ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv) ≫ (r ≫ i) ▷ X ≫
          ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv)
          - τ • ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv) =
        (1 - τ) • (r ▷ X ≫ zR ≫ i ▷ X) := by
  have hiX : i ▷ X ≫ r ▷ X = 𝟙 (S ⊗ X) := by rw [← comp_whiskerRight, hir, id_whiskerRight]
  have hXi : X ◁ i ≫ X ◁ r = 𝟙 (X ⊗ S) := by rw [← whiskerLeft_comp, hir, whiskerLeft_id]
  -- `zR` is idempotent
  have hzR : zR ≫ zR = zR := by
    have e1 : zR = 𝟙 (S ⊗ X) - b ≫ a := by rw [← hsum, add_sub_cancel_left]
    have e2 : (b ≫ a) ≫ (b ≫ a) = b ≫ a := by
      rw [Category.assoc, ← Category.assoc a, hab, Category.id_comp]
    rw [e1, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, e2, sub_self, sub_zero]
  -- the two decompositions `P = p + z`, `Q = q + z`
  have hP : (r ≫ i) ▷ X = (r ▷ X ≫ b) ≫ (a ≫ i ▷ X) + r ▷ X ≫ zR ≫ i ▷ X := by
    have : (r ≫ i) ▷ X = r ▷ X ≫ 𝟙 (S ⊗ X) ≫ i ▷ X := by
      rw [Category.id_comp, ← comp_whiskerRight]
    rw [this, ← hsum]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have hQ : (α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv =
      ((α_ X X X).hom ≫ X ◁ r ≫ d) ≫ (c ≫ X ◁ i ≫ (α_ X X X).inv) +
        (α_ X X X).hom ≫ X ◁ r ≫ zL ≫ X ◁ i ≫ (α_ X X X).inv := by
    have : (α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv =
        (α_ X X X).hom ≫ X ◁ r ≫ 𝟙 (X ⊗ S) ≫ X ◁ i ≫ (α_ X X X).inv := by
      rw [Category.id_comp, ← whiskerLeft_comp_assoc]
    rw [this, ← hsum']
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have hPz : (r ≫ i) ▷ X - r ▷ X ≫ zR ≫ i ▷ X = (r ▷ X ≫ b) ≫ (a ≫ i ▷ X) := by
    rw [hP, add_sub_cancel_right]
  have hQz : (α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv - r ▷ X ≫ zR ≫ i ▷ X =
      ((α_ X X X).hom ≫ X ◁ r ≫ d) ≫ (c ≫ X ◁ i ≫ (α_ X X X).inv) := by
    rw [hQ, hZ, add_sub_cancel_right]
  -- the splittings of `p` and `q` through `H`
  have hp1 : (a ≫ i ▷ X) ≫ (r ▷ X ≫ b) = 𝟙 H := by
    rw [Category.assoc, ← Category.assoc (i ▷ X), hiX, Category.id_comp, hab]
  have hq1 : (c ≫ X ◁ i ≫ (α_ X X X).inv) ≫ ((α_ X X X).hom ≫ X ◁ r ≫ d) = 𝟙 H := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (X ◁ i), hXi, Category.id_comp, hcd]
  have hne : ∀ {W : C} (u : H ⟶ W) (s : W ⟶ H), u ≫ s = 𝟙 H → s ≫ u ≠ 0 := by
    intro W u s hus h
    apply hH0
    have : 𝟙 H = u ≫ (s ≫ u) ≫ s := by
      rw [Category.assoc, ← Category.assoc u s, hus, Category.id_comp]
    rw [this, h, Limits.zero_comp, Limits.comp_zero]
  -- the idempotent `z` is absorbed by `P` and by `Q`
  have hzz : (r ▷ X ≫ zR ≫ i ▷ X) ≫ (r ▷ X ≫ zR ≫ i ▷ X) = r ▷ X ≫ zR ≫ i ▷ X := by
    simp only [Category.assoc]
    rw [← Category.assoc (i ▷ X), hiX, Category.id_comp, ← Category.assoc zR, hzR]
  have hPz' : (r ≫ i) ▷ X ≫ (r ▷ X ≫ zR ≫ i ▷ X) = r ▷ X ≫ zR ≫ i ▷ X := by
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc (i ▷ X), hiX, Category.id_comp]
  have hzP' : (r ▷ X ≫ zR ≫ i ▷ X) ≫ (r ≫ i) ▷ X = r ▷ X ≫ zR ≫ i ▷ X := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (i ▷ X), hiX, Category.id_comp]
  have hQz' : ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv) ≫ (r ▷ X ≫ zR ≫ i ▷ X) =
      r ▷ X ≫ zR ≫ i ▷ X := by
    rw [hZ]
    simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (X ◁ i), hXi, Category.id_comp]
  have hzQ' : (r ▷ X ≫ zR ≫ i ▷ X) ≫ ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv) =
      r ▷ X ≫ zR ≫ i ▷ X := by
    rw [hZ]
    simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (X ◁ i), hXi, Category.id_comp]
  -- apply the lemma on minimal idempotents in the algebra of endomorphisms of `(X ⊗ X) ⊗ X`
  obtain ⟨τ, h1, h2⟩ := exists_scalar_of_minimal_sub (F := k) (A := End ((X ⊗ X) ⊗ X))
    (P := (r ≫ i) ▷ X) (Q := (α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv)
    (z := r ▷ X ≫ zR ≫ i ▷ X) hzz hPz' hzP' hQz' hzQ'
    (fun g => by
      obtain ⟨t, ht⟩ := exists_smul_of_split (k := k) hH (u := a ≫ i ▷ X) (s := r ▷ X ≫ b) g
      refine ⟨t, ?_⟩
      change ((r ≫ i) ▷ X - r ▷ X ≫ zR ≫ i ▷ X) ≫ g ≫
        ((r ≫ i) ▷ X - r ▷ X ≫ zR ≫ i ▷ X) =
          t • ((r ≫ i) ▷ X - r ▷ X ≫ zR ≫ i ▷ X)
      rw [hPz]
      exact ht)
    (fun g => by
      obtain ⟨t, ht⟩ := exists_smul_of_split (k := k) hH (u := c ≫ X ◁ i ≫ (α_ X X X).inv)
        (s := (α_ X X X).hom ≫ X ◁ r ≫ d) g
      refine ⟨t, ?_⟩
      change ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv - r ▷ X ≫ zR ≫ i ▷ X) ≫ g ≫
        ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv - r ▷ X ≫ zR ≫ i ▷ X) =
          t • ((α_ X X X).hom ≫ X ◁ (r ≫ i) ≫ (α_ X X X).inv - r ▷ X ≫ zR ≫ i ▷ X)
      rw [hQz]
      exact ht)
    (fun h => hne _ _ hp1 (by rw [← hPz, h, sub_self]))
    (fun h => hne _ _ hq1 (by rw [← hQz, h, sub_self]))
  exact ⟨τ, by simpa only [End.mul_def, Category.assoc] using h1,
    by simpa only [End.mul_def, Category.assoc] using h2⟩

end Category

end KazhdanWenzl
