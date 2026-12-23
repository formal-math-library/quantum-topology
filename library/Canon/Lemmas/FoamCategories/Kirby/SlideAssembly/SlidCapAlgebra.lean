/-
Fingers natural in a cap at the slid component, from one square of saddles back.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMaps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandNestCaps

/-!
# Fingers and a cap at the slid component

A cap at the slid component takes a band of `w + 2` caps to one of `w`.  If the saddles back of
the wide band followed by it are a sum of two dots, the cap at the band's parallels of `i`, the cap
without the band and the saddles back of the narrow band, then the fingers are natural in it: the
cap joins two cups of the nest into one, which compatible maps kill unless it is dotted.

## Main results

* `FoamCat.BandLevels.exists_bwdMap_cap`: the fingers are natural.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k]

namespace BandLevels

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {F F' F₁ F₁' : ShiftedDottedTL k ⥤ E} {w W : ℕ}

omit [CharZero k] in
/-- A map between the bottom levels of two lines read from one side passes maps of powers. -/
theorem low_natural (L : BandLevels k E F F' W) (L₁ : BandLevels k E F₁ F₁' w)
    (hmir : L₁.mirror = L.mirror) (τ' : F' ⟶ F₁') {n m : ℕ} {t s : ℤ}
    (f : obj k t n ⟶ obj k s m) :
    L.low f ≫ (L.bot s m).hom ≫ τ'.app _ ≫ (L₁.bot s m).inv =
      (L.bot t n).hom ≫ τ'.app _ ≫ (L₁.bot t n).inv ≫ L₁.low f := by
  simp [low, hmir]

omit [CharZero k] in
/-- A dot on the band passes a nest of cups at the bottom level up to a scalar. -/
theorem exists_low_nest_bandDot (L : BandLevels k E F F' W) {p : ℕ} (hp : p < W) :
    ∀ (j : ℕ) {o b n N : ℕ} {t s : ℤ} (hn : o + b = n) (hN : n + 2 * j = N)
      (hd : DottedTLGen.dot.degree = t - s),
    ∃ e : k, L.low (cupNest t o b j hn hN) ≫ L.bandDot 0 p hd =
      e • (L.bandDot 0 p hd ≫ L.low (cupNest s o b j hn hN))
  | 0, o, b, n, N, t, s, hn, hN, hd => by
    obtain rfl : N = n := by omega
    exact ⟨1, by simp [cupNest, L.low_id]⟩
  | j + 1, o, b, n, N, t, s, hn, hN, hd => by
    obtain ⟨e, he⟩ := exists_low_nest_bandDot L hp j (t := t) (s := s) hn rfl hd
    have h₁ : o + j + DottedTLGen.cup.dom + (b + j) = n + 2 * j := by
      simp only [DottedTLGen.dom]; omega
    have h₂ : o + j + DottedTLGen.cup.cod + (b + j) = N := by
      simp only [DottedTLGen.cod]; omega
    obtain ⟨e', he'⟩ := L.bandDot_cup 0 (Or.inl rfl) p hp (t := t) (s := s) h₁ h₂ hd
    obtain ⟨x, hx⟩ := L.exists_low_gen .cup (o + j) (b + j) h₁ h₂ (degree_cup t)
    obtain ⟨y, hy⟩ := L.exists_low_gen .cup (o + j) (b + j) h₁ h₂ (degree_cup s)
    refine ⟨x * e' * (y : k)⁻¹ * e, ?_⟩
    simp only [cupNest_succ _ j o b hn hN (M := n + 2 * j) rfl, L.low_comp, hx, hy,
      Category.assoc, Linear.smul_comp, Linear.comp_smul, he', reassoc_of% he, smul_smul]
    congr 1
    field_simp

omit [CharZero k] in
/-- A cap on two left legs of a nest of cups at the bottom level, up to a unit. -/
theorem exists_low_nest_cap (L : BandLevels k E F F' W) {p d w o b a c a' c' n N M M₀ : ℕ} {t : ℤ}
    (hn : o + b = n) (hN : n + 2 * (w + 2) = N) (hM₀ : n + 2 * w = M₀) (hp : p + d = w)
    (ha : a = o + p) (ha' : a' = o + w + d) (h₁ : a + DottedTLGen.cap.dom + c = N)
    (h₂ : a + DottedTLGen.cap.cod + c = M) (h₃ : a' + DottedTLGen.cup.dom + c' = M₀)
    (h₄ : a' + DottedTLGen.cup.cod + c' = M) :
    ∃ u : kˣ, L.low (cupNest t o b (w + 2) hn hN) ≫ L.gen 0 .cap a c h₁ h₂ (degree_cap t) =
      (u : k) • L.low (cupNest t o b w hn hM₀ ≫
        ShiftedDottedTL.gen .cup a' c' h₃ h₄ (degree_cup t)) := by
  obtain ⟨x, hx⟩ := L.exists_low_gen .cap a c h₁ h₂ (degree_cap t)
  refine ⟨x⁻¹, ?_⟩
  rw [← cupNest_cap_legs d hn hN hM₀ hp ha ha' h₁ h₂ h₃ h₄, L.low_comp, hx, Linear.comp_smul,
    smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ x.ne_zero, one_smul]

omit [CharZero k] in
/-- A cap on two left legs of a nest, one of them dotted, at the bottom level, up to a unit. -/
theorem exists_low_nest_dot_cap (L : BandLevels k E F F' W)
    {p d w o b a c a' c' x y z v n N M M₀ : ℕ} {t s : ℤ} (hn : o + b = n)
    (hN : n + 2 * (w + 2) = N) (hM₀ : n + 2 * w = M₀) (hp : p + d = w) (ha : a = o + p)
    (ha' : a' = o + w + d) (hx : x = a ∧ z = a' + 1 ∨ x = a + 1 ∧ z = a')
    (h₁ : x + DottedTLGen.dot.dom + y = N) (h₂ : x + DottedTLGen.dot.cod + y = N)
    (hd : DottedTLGen.dot.degree = t - s) (h₃ : a + DottedTLGen.cap.dom + c = N)
    (h₄ : a + DottedTLGen.cap.cod + c = M) (h₅ : a' + DottedTLGen.cup.dom + c' = M₀)
    (h₆ : a' + DottedTLGen.cup.cod + c' = M) (h₇ : z + DottedTLGen.dot.dom + v = M)
    (h₈ : z + DottedTLGen.dot.cod + v = M) :
    ∃ u : kˣ, L.low (cupNest t o b (w + 2) hn hN) ≫ L.gen 0 .dot x y h₁ h₂ hd ≫
        L.gen 0 .cap a c h₃ h₄ (degree_cap s) =
      (u : k) • L.low (cupNest t o b w hn hM₀ ≫
        ShiftedDottedTL.gen .cup a' c' h₅ h₆ (degree_cup t) ≫
        ShiftedDottedTL.gen .dot z v h₇ h₈ hd) := by
  obtain ⟨e, he⟩ := L.exists_low_gen .dot x y h₁ h₂ hd
  obtain ⟨e', he'⟩ := L.exists_low_gen .cap a c h₃ h₄ (degree_cap s)
  refine ⟨(e' * e)⁻¹, ?_⟩
  rw [← cupNest_dot_cap hn hN hM₀ hp ha ha' hx h₁ h₂ hd h₃ h₄ h₅ h₆ h₇ h₈, L.low_comp, L.low_comp,
    he, he', Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, smul_smul,
    smul_smul, Units.val_inv_eq_inv_val, Units.val_mul]
  rw [show ((e' : k) * e)⁻¹ * e * e' = 1 by field_simp, one_smul]

variable [F₁.Additive] [F₁.Linear k] (L : BandLevels k E F F' (w + 2))
  (L₁ : BandLevels k E F₁ F₁' w)

/-- **The fingers are natural in a cap at the slid component** if the saddles back of the wide band
followed by it are the two dots, the cap at the band, the cap below and the saddles back. -/
theorem exists_bwdMap_cap (hmir : L₁.mirror = L.mirror) (τ : F ⟶ F₁) (τ' : F' ⟶ F₁') {p d : ℕ}
    (hp : p + d = w)
    (hkey : ∀ l : ℕ, ∃ (c : kˣ) (e : k) (q x : ℕ) (_ : q < w + 2) (hx : x = p ∨ x = p + 1),
      L.backs (w + 2) (t := -(l : ℤ)) (m := l + (w + 2) + (w + 2)) (s := -((l + (w + 2) : ℕ) : ℤ))
          (n := l + (w + 2)) (by omega) (by omega) ≫
          (L.top _ _).hom ≫ τ.app (strandPower k (l + (w + 2))) =
        (c : k) • ((L.gen 0 .dot x (l + (w + 2) + (w + 2) - (x + 1))
              (show x + DottedTLGen.dot.dom + _ = l + (w + 2) + (w + 2) by
                simp only [DottedTLGen.dom]; omega)
              (show x + DottedTLGen.dot.cod + _ = l + (w + 2) + (w + 2) by
                simp only [DottedTLGen.cod]; omega)
              (show DottedTLGen.dot.degree = -(l : ℤ) - (-(l : ℤ) - 2) by
                simp only [DottedTLGen.degree]; omega) +
            e • L.bandDot 0 q (show DottedTLGen.dot.degree = -(l : ℤ) - (-(l : ℤ) - 2) by
                simp only [DottedTLGen.degree]; omega)) ≫
          L.gen 0 .cap p (l + w + d + 2)
            (show p + DottedTLGen.cap.dom + _ = _ by simp only [DottedTLGen.dom]; omega)
            (show p + DottedTLGen.cap.cod + _ = l + 2 * w + 2 by
              simp only [DottedTLGen.cod]; omega)
            (degree_cap _) ≫
          (L.bot _ _).hom ≫ τ'.app _ ≫ (L₁.bot _ _).inv ≫
          L₁.backs w (s := -((l + (w + 2) : ℕ) : ℤ)) (n := l + (w + 2)) (by omega) (by omega) ≫
            (L₁.top _ _).hom)) (l : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁ h →
      τ'.app (strandPower k l) ≫ L₁.bwdMap l ≫ h (l + w) =
        (c : k) • (L.bwdMap l ≫ τ.app (strandPower k (l + (w + 2))) ≫ h (l + (w + 2))) := by
  obtain ⟨c, e, q, x, hq, hx, key⟩ := hkey l
  obtain ⟨e', he'⟩ := L.exists_low_nest_bandDot hq (w + 2) (o := 0) (b := l)
    (N := l + (w + 2) + (w + 2)) (t := -(l : ℤ)) (s := -(l : ℤ) - 2) (Nat.zero_add l) (by omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨z, hz, hz'⟩ : ∃ z, (x = p ∧ z = w + d + 1 ∨ x = p + 1 ∧ z = w + d) ∧ w ≤ z := by
    rcases hx with e | e
    · exact ⟨w + d + 1, Or.inl ⟨e, rfl⟩, by omega⟩
    · exact ⟨w + d, Or.inr ⟨e, rfl⟩, by omega⟩
  obtain ⟨y₀, hy₀⟩ := L.exists_low_nest_cap (o := 0) (b := l) (N := l + (w + 2) + (w + 2))
    (a := p)
    (c := l + w + d + 2) (a' := w + d) (c' := l + p) (M := l + 2 * w + 2) (M₀ := l + w + w)
    (t := -(l : ℤ) - 2) (Nat.zero_add l) (by omega) (by omega) hp (Nat.zero_add p).symm (by omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨y₁, hy₁⟩ := L.exists_low_nest_dot_cap (o := 0) (b := l) (N := l + (w + 2) + (w + 2))
    (a := p)
    (c := l + w + d + 2) (a' := w + d) (c' := l + p) (M := l + 2 * w + 2) (M₀ := l + w + w)
    (x := x) (y := l + (w + 2) + (w + 2) - (x + 1)) (z := z) (v := l + 2 * w + 2 - (z + 1))
    (t := -(l : ℤ)) (s := -(l : ℤ) - 2) (Nat.zero_add l) (by omega) (by omega) hp
    (Nat.zero_add p).symm
    (by omega) hz (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨v₁, hv₁⟩ := L₁.exists_low_gen .cup (w + d) (l + p) (n := l + w + w)
    (m := l + 2 * w + 2) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup (-(l : ℤ)))
  obtain ⟨v₂, hv₂⟩ := L₁.exists_low_gen .dot z (l + 2 * w + 2 - (z + 1)) (n := l + 2 * w + 2)
    (m := l + 2 * w + 2) (t := -(l : ℤ)) (s := -(l : ℤ) - 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨v₃, hv₃⟩ := L₁.exists_low_gen .cup (w + d) (l + p) (n := l + w + w)
    (m := l + 2 * w + 2) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup (-(l : ℤ) - 2))
  obtain ⟨u₁, hu₁⟩ := L₁.gen_backs w le_rfl (t' := -(l : ℤ)) (t := -((l + w : ℕ) : ℤ))
    (s' := -(l : ℤ)) (s := -((l + w : ℕ) : ℤ)) .cup (by simp) d (w + d) (l + p)
    (n := l + w) (m := l + (w + 2)) (n' := l + w + w) (m' := l + 2 * w + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (degree_cup _) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨u₂, hu₂⟩ := L₁.gen_backs w le_rfl (t' := -(l : ℤ)) (t := -((l + w : ℕ) : ℤ))
    (s' := -(l : ℤ) - 2) (s := -((l + (w + 2) : ℕ) : ℤ)) .dot (by simp) (z - w) z
    (l + 2 * w + 2 - (z + 1)) (n := l + (w + 2)) (m := l + (w + 2)) (n' := l + 2 * w + 2)
    (m' := l + 2 * w + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨u₃, hu₃⟩ := L₁.gen_backs w le_rfl (t' := -(l : ℤ) - 2)
    (t := -((l + (w + 2) : ℕ) : ℤ)) (s' := -(l : ℤ) - 2)
    (s := -((l + (w + 2) : ℕ) : ℤ)) .cup (by simp) d (w + d) (l + p)
    (n := l + w) (m := l + (w + 2)) (n' := l + w + w) (m' := l + 2 * w + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (degree_cup _) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨u₄, hu₄⟩ := L₁.exists_gen_top_cup_dot (n := l + w) (m := l + (w + 2)) (a := d)
    (b := l + p) (a₁ := z - w) (b₁ := l + 2 * w + 2 - (z + 1))
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by omega) (by simp only [DottedTLGen.degree]; omega)
  refine ⟨(c * y₁ * v₁ * v₂ * u₁ * u₂ * u₄)⁻¹, fun {Z h} hh => ?_⟩
  rw [Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ (Units.ne_zero _)]
  simp only [bwdMap, Category.assoc]
  rw [reassoc_of% key]
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, reassoc_of% he', reassoc_of% hy₀, reassoc_of% hy₁,
    reassoc_of% L.low_natural L₁ hmir τ', L₁.low_comp, hv₁, hv₂, hv₃, reassoc_of% hu₂,
    reassoc_of% hu₁, reassoc_of% hu₃, L₁.gen_top_cup hh, comp_zero, smul_zero, add_zero,
    hu₄ hh, Iso.inv_hom_id_assoc, smul_smul]
  congr 1
  push_cast
  ring

end BandLevels

end FoamCat

end
