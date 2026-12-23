/-
The double braidings along two steps of tensoring with a self-dual object.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Monodromy
import Mathlib.Tactic.Module

/-!
# The monodromy along two steps

Let the braiding of the self-dual object `X` with itself have the eigenvalues `a`, `b` and `c` on
the unit object (`KazhdanWenzl.SelfDual.CrossingData`).

* `TubaWenzl.monodromy_step`: the double braidings with `X` along two steps `V`, `W`, `U` with `U`
  without morphisms to `V`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory KazhdanWenzl KazhdanWenzl.SelfDual

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {X : C}

/-- The double braidings along two steps when the braiding of `X` is a scalar there. -/
theorem monodromy_eq_of_comp_braiding {V W U : C} {i : W ⟶ V ⊗ X} {j : U ⟶ W ⊗ X} {m n z : k}
    (hi : i ≫ monodromy V X = m • i) (hj : j ≫ monodromy W X = n • j) (hne : j ≫ i ▷ X ≠ 0)
    (hz : (j ≫ i ▷ X) ≫ lastTwo (β_ X X).hom V = z • (j ≫ i ▷ X)) : n = z ^ 2 * m := by
  refine smul_left_injective k hne ?_
  change n • (j ≫ i ▷ X) = (z ^ 2 * m) • (j ≫ i ▷ X)
  have h1 : (j ≫ i ▷ X) ≫ monodromy (V ⊗ X) X = n • (j ≫ i ▷ X) := by
    rw [Category.assoc, monodromy_naturality_left, ← Category.assoc, hj, Linear.smul_comp]
  rw [← h1, monodromy_tensor_self, ← Category.assoc, hz, Linear.smul_comp, Category.assoc,
    ← comp_whiskerRight_assoc, hi, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, ← Category.assoc, hz, smul_smul, smul_smul]
  congr 1
  ring

variable [ExactPairing X X] {a b c δ : k} (h : CrossingData X a b c δ)
include h

/-- Where the last two factors are not closed, the braiding satisfies a quadratic equation. -/
theorem comp_lastTwo_braiding_sq {V U : C} (hU : ∀ g : U ⟶ V, g = 0) (f : U ⟶ (V ⊗ X) ⊗ X) :
    (f ≫ lastTwo (β_ X X).hom V) ≫ lastTwo (β_ X X).hom V =
      (a + b) • (f ≫ lastTwo (β_ X X).hom V) - (a * b) • f := by
  have h0 : f ≫ lastTwo (cupcap X) V = 0 := by
    have h1 : f ≫ (α_ V X X).hom ≫ V ◁ ε_ X X = 0 := by
      rw [← cancel_mono (ρ_ V).hom]
      exact (hU _).trans Limits.zero_comp.symm
    rw [lastTwo, cupcap, whiskerLeft_comp_assoc, reassoc_of% h1, Limits.zero_comp]
  rw [Category.assoc, lastTwo_braiding_sq h]
  simp [h0]

/-- The double braidings along two steps, when there are no morphisms from the last object to the
first: the second is that of another summand of the first product, unless the braiding of `X` is a
scalar along the two steps. -/
theorem monodromy_step {V W U : C} {i : W ⟶ V ⊗ X} {j : U ⟶ W ⊗ X} {m n : k}
    (hi : i ≫ monodromy V X = m • i) (hj : j ≫ monodromy W X = n • j) (hne : j ≫ i ▷ X ≠ 0)
    (hU : ∀ g : U ⟶ V, g = 0) : n = a ^ 2 * m ∨ n = b ^ 2 * m ∨
      ∃ f : U ⟶ (V ⊗ X) ⊗ X, f ≠ 0 ∧ f ≫ monodromy V X ▷ X = (-(a * b * n)) • f := by
  set L := lastTwo (β_ X X).hom V
  set e := j ≫ i ▷ X with he
  have hab : (a * b) * (a * b) = 1 := by rw [← sq, h.mul_sq_eq_one]
  have hB : e ≫ monodromy V X ▷ X = m • e := by
    rw [he, Category.assoc, ← comp_whiskerRight, hi, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]
  have hR : ((e ≫ L) ≫ monodromy V X ▷ X) ≫ L = n • e := by
    rw [Category.assoc, Category.assoc, ← monodromy_tensor_self, he, Category.assoc,
      monodromy_naturality_left, ← Category.assoc, hj, Linear.smul_comp]
  have hq : ∀ f : U ⟶ (V ⊗ X) ⊗ X, (f ≫ L) ≫ L = (a + b) • (f ≫ L) - (a * b) • f :=
    comp_lastTwo_braiding_sq h hU
  have hLB : (e ≫ L) ≫ monodromy V X ▷ X =
      (a * b * n) • ((a + b) • e - e ≫ L) := by
    have e1 := hq ((e ≫ L) ≫ monodromy V X ▷ X)
    rw [hR, Linear.smul_comp, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at e1
    rw [← one_smul k ((e ≫ L) ≫ monodromy V X ▷ X), ← hab, mul_smul, e1]
    module
  by_cases hw : (m + a * b * n) • (e ≫ L) = (a * b * n * (a + b)) • e
  · by_cases hm : m + a * b * n = 0
    · exact Or.inr (Or.inr ⟨e, hne, by rw [hB, eq_neg_of_add_eq_zero_left hm]⟩)
    · have hz : e ≫ L = ((m + a * b * n)⁻¹ * (a * b * n * (a + b))) • e := by
        rw [mul_smul, ← hw, smul_smul, inv_mul_cancel₀ hm, one_smul]
      have hn := monodromy_eq_of_comp_braiding hi hj hne hz
      generalize (m + a * b * n)⁻¹ * (a * b * n * (a + b)) = z at hz hn
      have e1 := hq e
      rw [hz, Linear.smul_comp, hz, smul_smul, smul_smul, ← sub_smul] at e1
      have e2 : (z - a) * (z - b) = 0 := by linear_combination smul_left_injective k hne e1
      rcases mul_eq_zero.1 e2 with e2 | e2
      · exact Or.inl (by rw [hn, sub_eq_zero.1 e2])
      · exact Or.inr (Or.inl (by rw [hn, sub_eq_zero.1 e2]))
  · refine Or.inr (Or.inr ⟨(m + a * b * n) • (e ≫ L) - (a * b * n * (a + b)) • e,
      sub_ne_zero.2 hw, ?_⟩)
    rw [Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp, hLB, hB]
    module

/-- The double braiding with a summand of `X ⊗ X`, when that with `X` satisfies a quadratic
equation with the roots `p` and `q`. -/
theorem monodromy_summand {V U T : C} {ι : T ⟶ X ⊗ X} (hι : ι ≫ (β_ X X).hom = a • ι)
    {f : U ⟶ V ⊗ T} {m p q : k} (hm : f ≫ monodromy V T = m • f) (hf : f ≫ V ◁ ι ≠ 0)
    (hU : ∀ g : U ⟶ V, g = 0) (hpq : p * q ≠ 0)
    (hq : monodromy V X ≫ monodromy V X + (p * q) • 𝟙 _ = (p + q) • monodromy V X) :
    m = p ^ 2 ∨ m = q ^ 2 ∨ m * a = -(p * q * b) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul h.mul_ne_zero
  set L := lastTwo (β_ X X).hom V with hLdef
  set B := monodromy V X ▷ X with hBdef
  set F := f ≫ V ◁ ι ≫ (α_ V X X).inv with hFdef
  have hF : F ≠ 0 := fun h0 => hf (by
    rw [← cancel_mono (α_ V X X).inv, Category.assoc, Limits.zero_comp]
    exact h0)
  have hFL : F ≫ L = a • F := by
    simp only [hFdef, hLdef, lastTwo, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hι]
    simp
  have hL : ∀ f : U ⟶ (V ⊗ X) ⊗ X, (f ≫ L) ≫ L = (a + b) • (f ≫ L) - (a * b) • f :=
    comp_lastTwo_braiding_sq h hU
  have hB : ∀ f : U ⟶ (V ⊗ X) ⊗ X, (f ≫ B) ≫ B = (p + q) • (f ≫ B) - (p * q) • f := fun f => by
    rw [eq_sub_iff_add_eq, Category.assoc, ← Linear.comp_smul, hBdef,
      ← MonoidalLinear.smul_whiskerRight, ← hq]
    simp
  have hBLB : ((F ≫ B) ≫ L) ≫ B = (m * a) • F := by
    have e1 : F ≫ (α_ V X X).hom ≫ monodromy V (X ⊗ X) ≫ (α_ V X X).inv = m • F := by
      simp only [hFdef, Category.assoc, Iso.inv_hom_id_assoc]
      rw [monodromy_naturality_right_assoc, ← Category.assoc f, hm, Linear.smul_comp]
    have e2 := monodromy_square V X
    rw [Category.assoc, Category.assoc, hBdef, hLdef, ← e2, ← hLdef]
    simp only [← Category.assoc] at e1 ⊢
    rw [e1, Linear.smul_comp, hFL, smul_smul]
  -- the image of `F` under the double braiding, and that under the braiding of `X`
  set G := F ≫ B
  have hGL : (p * q) • (G ≫ L) = (m * a) • ((p + q) • F - G) := by
    have e1 := hB (G ≫ L)
    rw [hBLB, Linear.smul_comp, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at e1
    rw [e1]
    module
  have e3 : ((m * a + p * q * b) * (m + p * q)) • G =
      ((m * a + p * q * b) * (m * (p + q))) • F := by
    have e1 := congrArg (fun g => (p * q) • (g ≫ L)) hGL
    simp only [Linear.smul_comp, Preadditive.sub_comp, hFL, hL G] at e1
    have e2 : (p * q) • (p * q) • ((a + b) • (G ≫ L) - (a * b) • G) =
        (a + b) • (p * q) • (p * q) • (G ≫ L) - (p * q) • (p * q) • (a * b) • G := by module
    rw [e2, hGL] at e1
    have e4 : (p * q) • (m * a) • ((p + q) • a • F - G ≫ L) =
        (m * a) • ((p + q) • (p * q) • a • F - (p * q) • (G ≫ L)) := by module
    rw [e4, hGL] at e1
    refine smul_right_injective _ ha (?_ : a • _ = a • _)
    linear_combination (norm := module) -e1
  by_cases h1 : m * a + p * q * b = 0
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
  have e5 : (m + p * q) • G = (m * (p + q)) • F := by
    rwa [mul_smul, mul_smul, smul_right_inj h1] at e3
  by_cases h2 : m + p * q = 0
  · rw [h2, zero_smul, eq_comm, smul_eq_zero_iff_left hF] at e5
    have hm0 : m ≠ 0 := fun e => hpq (by rwa [e, zero_add] at h2)
    have e6 := (mul_eq_zero.1 e5).resolve_left hm0
    exact Or.inl (by linear_combination h2 - p * e6)
  · obtain ⟨z, hz⟩ : ∃ z : k, G = z • F := ⟨(m + p * q)⁻¹ * (m * (p + q)), by
      rw [mul_smul, ← e5, smul_smul, inv_mul_cancel₀ h2, one_smul]⟩
    have hFB : F ≫ B = z • F := hz
    have e6 := hB F
    rw [hFB, Linear.smul_comp, hFB, smul_smul, smul_smul, ← sub_smul] at e6
    rw [hz, Linear.smul_comp, hFL, Linear.smul_comp, Linear.smul_comp, hFB, smul_smul,
      smul_smul] at hBLB
    have e7 : (z - p) * (z - q) = 0 := by linear_combination smul_left_injective k hF e6
    have e8 : m = z ^ 2 := mul_right_cancel₀ ha (by
      linear_combination -smul_left_injective k hF hBLB)
    rcases mul_eq_zero.1 e7 with e7 | e7
    · exact Or.inl (by rw [e8, sub_eq_zero.1 e7])
    · exact Or.inr (Or.inl (by rw [e8, sub_eq_zero.1 e7]))

end TubaWenzl
