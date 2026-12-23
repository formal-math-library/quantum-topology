/-
The double braidings of an object with a self-dual object, when their product has two summands.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Monodromy

/-!
# The monodromy there and back, and products with two summands

Let the braiding of the self-dual object `X` with itself have the eigenvalues `a`, `b` and `c` on
the unit object (`KazhdanWenzl.SelfDual.CrossingData`).

* `TubaWenzl.monodromy_back`: the double braiding with `X` on the way back from a summand of `V ⊗ X`
  to `V`.
* `TubaWenzl.mul_mul_eq_neg_of_idempotent`: the product of the two values of the double braiding of
  `V` and `X` if `V ⊗ X` has two summands.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory KazhdanWenzl KazhdanWenzl.SelfDual

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {X : C} [ExactPairing X X] {a b c δ : k}

/-- Two copies of `X` created on the right of `V`. -/
def coevRight (V X : C) [ExactPairing X X] : V ⟶ (V ⊗ X) ⊗ X :=
  (ρ_ V).inv ≫ V ◁ η_ X X ≫ (α_ V X X).inv

omit [BraidedCategory C] in
/-- A morphism out of `V ⊗ X` vanishes with its mate. -/
theorem eq_zero_of_coevRight_comp {V W : C} {f : V ⊗ X ⟶ W} (h : coevRight V X ≫ f ▷ X = 0) :
    f = 0 := by
  refine (tensorRightHomEquiv V X X W).injective ?_
  have e : ∀ g : V ⊗ X ⟶ W, tensorRightHomEquiv V X X W g = coevRight V X ≫ g ▷ X := fun g => by
    simp [tensorRightHomEquiv, coevRight]
  rw [e, e, h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- The crossing of the two new copies. -/
theorem coevRight_comp_lastTwo (h : CrossingData X a b c δ) (V : C) :
    coevRight V X ≫ lastTwo (β_ X X).hom V = c • coevRight V X := by
  simp only [coevRight, lastTwo, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h.coev_braiding]
  simp

/-- Both double braidings after two copies of `X` are created. -/
theorem coevRight_comp_monodromy (h : CrossingData X a b c δ) (V : C) :
    coevRight V X ≫ monodromy V X ▷ X ≫ monodromy (V ⊗ X) X = c ^ 2 • coevRight V X := by
  have e1 : V ◁ η_ X X ≫ monodromy V (X ⊗ X) = V ◁ η_ X X := by
    rw [monodromy_naturality_right, monodromy]
    simp
  have e2 : coevRight V X ≫ (α_ V X X).hom ≫ monodromy V (X ⊗ X) ≫ (α_ V X X).inv =
      coevRight V X := by
    simp only [coevRight, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% e1]
  have e3 := congrArg (coevRight V X ≫ · ≫ lastTwo (β_ X X).hom V) (monodromy_square V X)
  simp only [Category.assoc] at e3
  rw [monodromy_tensor_self, ← e3, reassoc_of% e2, ← Category.assoc, coevRight_comp_lastTwo h,
    Linear.smul_comp, coevRight_comp_lastTwo h, smul_smul, sq]

/-- The double braiding on the way back from a summand of `V ⊗ X` to `V`. -/
theorem monodromy_back (h : CrossingData X a b c δ) {V W : C} {p : V ⊗ X ⟶ W} {m : k}
    (hp : monodromy V X ≫ p = m • p) :
    m • (coevRight V X ≫ p ▷ X) ≫ monodromy W X = c ^ 2 • (coevRight V X ≫ p ▷ X) := by
  rw [Category.assoc, ← Linear.comp_smul, ← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight,
    ← hp, comp_whiskerRight_assoc, monodromy_naturality_left, ← Category.assoc, ← Category.assoc,
    Category.assoc (coevRight V X), coevRight_comp_monodromy h, Linear.smul_comp]

/-- On morphisms from `V` to `(V ⊗ X) ⊗ X` the crossing of the last two factors is, up to the
creation of two copies of `X`, the scalar `a` if `b` is no eigenvalue there. -/
theorem exists_comp_lastTwo_eq (h : CrossingData X a b c δ) (hbc : b ≠ c) {V : C}
    (hV : ∀ f : V ⟶ V, ∃ t : k, f = t • 𝟙 V)
    (hb : ∀ f : V ⟶ (V ⊗ X) ⊗ X, f ≫ lastTwo (β_ X X).hom V = b • f → f = 0)
    (f : V ⟶ (V ⊗ X) ⊗ X) :
    ∃ t : k, f ≫ lastTwo (β_ X X).hom V = a • f + t • coevRight V X := by
  set L := lastTwo (β_ X X).hom V with hL
  obtain ⟨t, ht⟩ := hV (f ≫ (α_ V X X).hom ≫ V ◁ ε_ X X ≫ (ρ_ V).hom)
  have hcup : f ≫ lastTwo (cupcap X) V = t • coevRight V X := by
    have e : f ≫ lastTwo (cupcap X) V =
        (f ≫ (α_ V X X).hom ≫ V ◁ ε_ X X ≫ (ρ_ V).hom) ≫ coevRight V X := by
      simp [lastTwo, cupcap, coevRight]
    rw [e, ht, Linear.smul_comp, Category.id_comp]
  have hq : (f ≫ L) ≫ L = (a + b) • (f ≫ L) - (a * b) • f +
      (c * (a * b) * (a + b) * t) • coevRight V X := by
    rw [Category.assoc, hL, lastTwo_braiding_sq h, mul_smul _ t, ← hcup]
    simp
  have hF := coevRight_comp_lastTwo h V
  rw [← hL] at hF
  have hcb : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  set r := (c - b)⁻¹ * (c * (a * b) * (a + b) * t) with hr
  have hr' : (c - b) * r = c * (a * b) * (a + b) * t := by rw [hr, mul_inv_cancel_left₀ hcb]
  refine ⟨r, ?_⟩
  rw [← sub_eq_zero]
  refine hb _ ?_
  rw [Preadditive.sub_comp, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, hF, hq,
    ← hr']
  module

/-- **Two summands.** If `V ⊗ X` has two summands and `b` is no eigenvalue of the crossing over `V`,
the product of the two values of the double braiding of `V` and `X` is `-c * a⁻¹`. -/
theorem mul_mul_eq_neg_of_idempotent (h : CrossingData X a b c δ) (hac : a ≠ c) (hbc : b ≠ c)
    {V : C} (hV : ∀ f : V ⟶ V, ∃ t : k, f = t • 𝟙 V)
    (hb : ∀ f : V ⟶ (V ⊗ X) ⊗ X, f ≫ lastTwo (β_ X X).hom V = b • f → f = 0)
    {e : V ⊗ X ⟶ V ⊗ X} (he : e ≫ e = e) (h0 : e ≠ 0) (h1 : e ≠ 𝟙 _) {m n : k}
    (hM : monodromy V X = m • e + n • (𝟙 _ - e)) : m * n * a = -c := by
  set L := lastTwo (β_ X X).hom V with hL
  set B := monodromy V X ▷ X with hB
  set F := coevRight V X with hF
  set f := F ≫ e ▷ X with hf
  set g := F ≫ (𝟙 _ - e) ▷ X with hg
  have hc := h.mu_ne_zero
  have hf0 : f ≠ 0 := mt eq_zero_of_coevRight_comp h0
  have hg0 : g ≠ 0 := mt eq_zero_of_coevRight_comp (sub_ne_zero.2 h1.symm)
  have hfg : F = f + g := by
    rw [hf, hg, ← Preadditive.comp_add, ← MonoidalPreadditive.add_whiskerRight]
    simp
  have he' : (𝟙 _ - e) ≫ (𝟙 _ - e) = 𝟙 _ - e := by simp [he]
  have hee : e ≫ (𝟙 _ - e) = 0 := by simp [he]
  have hee' : (𝟙 _ - e) ≫ e = 0 := by simp [he]
  have hff : f ≫ e ▷ X = f := by rw [hf, Category.assoc, ← comp_whiskerRight, he]
  have hgg : g ≫ (𝟙 _ - e) ▷ X = g := by rw [hg, Category.assoc, ← comp_whiskerRight, he']
  have hgf : g ≫ e ▷ X = 0 := by
    rw [hg, Category.assoc, ← comp_whiskerRight, hee', MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]
  have hfg' : f ≫ (𝟙 _ - e) ▷ X = 0 := by
    rw [hf, Category.assoc, ← comp_whiskerRight, hee, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]
  -- the two morphisms are independent
  have hind : ∀ {x y : k}, x • f + y • g = 0 → x = 0 ∧ y = 0 := fun {x y} hxy => by
    constructor
    · have e1 := congrArg (· ≫ e ▷ X) hxy
      simpa [hff, hgf, hf0] using e1
    · have e1 := congrArg (· ≫ (𝟙 _ - e) ▷ X) hxy
      simpa only [Preadditive.add_comp, Linear.smul_comp, hfg', hgg, smul_zero, zero_add,
        Limits.zero_comp, smul_eq_zero, hg0, or_false] using e1
  have hfB : f ≫ B = m • f := by
    rw [hf, hB, Category.assoc, ← comp_whiskerRight, hM]
    simp [he]
  have hgB : g ≫ B = n • g := by
    rw [hg, hB, Category.assoc, ← comp_whiskerRight, hM, Preadditive.comp_add, Linear.comp_smul,
      Linear.comp_smul, he', hee', smul_zero, zero_add, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]
  have hR := monodromy_tensor_self V X
  rw [← hL, ← hB] at hR
  have hfR : m • (f ≫ L ≫ B ≫ L) = c ^ 2 • f := by
    rw [← hR]
    exact monodromy_back h (by rw [hM]; simp [he])
  have hgR : n • (g ≫ L ≫ B ≫ L) = c ^ 2 • g := by
    rw [← hR]
    exact monodromy_back h (by rw [hM]; simp [he])
  obtain ⟨s, hs⟩ := exists_comp_lastTwo_eq h hbc hV hb f
  obtain ⟨t, ht⟩ := exists_comp_lastTwo_eq h hbc hV hb g
  rw [← hL, ← hF, hfg] at hs ht
  have hFL : F ≫ L = c • F := coevRight_comp_lastTwo h V
  have e1 : a + s + t = c := by
    rw [hfg, Preadditive.add_comp, hs, ht] at hFL
    exact sub_eq_zero.1 (hind (x := a + s + t - c) (y := a + s + t - c)
      (by linear_combination (norm := module) hFL)).1
  have hrow : ∀ x y : k, (x • f + y • g) ≫ B ≫ L =
      (x * m * (a + s) + y * n * t) • f + (x * m * s + y * n * (a + t)) • g := fun x y => by
    rw [← Category.assoc, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, hfB, hgB,
      Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp,
      hs, ht]
    module
  have hs' : f ≫ L = (a + s) • f + s • g := by rw [hs]; module
  have ht' : g ≫ L = t • f + (a + t) • g := by rw [ht]; module
  rw [← Category.assoc, hs', hrow] at hfR
  rw [← Category.assoc, ht', hrow] at hgR
  obtain ⟨e2, e3⟩ := hind (x := m * ((a + s) * m * (a + s) + s * n * t) - c ^ 2)
    (y := m * ((a + s) * m * s + s * n * (a + t))) (by linear_combination (norm := module) hfR)
  obtain ⟨e4, e5⟩ := hind (x := n * (t * m * (a + s) + (a + t) * n * t))
    (y := n * (t * m * s + (a + t) * n * (a + t)) - c ^ 2)
    (by linear_combination (norm := module) hgR)
  have hm : m ≠ 0 := fun e => by simp [e, hc] at e2
  have hn : n ≠ 0 := fun e => by simp [e, hc] at e5
  have e6 : (a + s) * m + (a + t) * n = 0 := by
    by_contra e
    have e7 : s = 0 := by
      have : (m * ((a + s) * m + (a + t) * n)) * s = 0 := by linear_combination e3
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hm e)
    have e8 : t = 0 := by
      have : (n * ((a + s) * m + (a + t) * n)) * t = 0 := by linear_combination e4
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hn e)
    exact hac (by rw [← e1, e7, e8]; ring)
  exact mul_left_cancel₀ hc (by linear_combination -e2 + m * (a + s) * e6 - m * n * a * e1)

end TubaWenzl
