/-
The pairs related by the handles under linking colourings.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.Kirby.HandleColouring

/-!
# Linking colourings of the handles

Under linking colourings in a group `G` the eight handles relate pairs `(h, k)` by the formulas of
the braided Hopf algebra of the double of `G`: the product multiplies the second entries of pairs
with conjugate first entries, the coproduct factors the first entry, and the ribbon morphism
multiplies the second entry by the first.
-/

namespace Kirby.HandlebodyCat

open CategoryTheory MonoidalCategory KirbyDiagram

variable {G : Type*} [Group G]


/-- The product multiplies the second entries of matching pairs. -/
theorem mulHandle_pairs (s t u : G × G) :
    pairColours mulHandle [s, t] [u] ↔
      s.1 = t.2 * t.1 * t.2⁻¹ ∧ u.1 = t.1 ∧ u.2 = s.2 * t.2 := by
  obtain ⟨a, k⟩ := s
  obtain ⟨b, l⟩ := t
  obtain ⟨c, m⟩ := u
  refine (pairColours_ofDiagram (g := 2) (h := 1) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, hB, P, Q, P', Q', rfl, rfl,
      ⟨C, D, C', D', rfl, rfl, ⟨rfl, hC⟩, rfl, w, rfl⟩, rfl, hQ⟩
    obtain ⟨y, z, eA⟩ := spans_pair.1 hA
    obtain ⟨x, eB⟩ := spans_single.1 hB
    obtain ⟨C₁, rfl⟩ := List.length_eq_one_iff.1 hC
    obtain ⟨Q₁, rfl⟩ := List.length_eq_one_iff.1 hQ
    simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq, and_true]
      at eA eB
    obtain ⟨rfl, rfl, e₁, rfl⟩ := eA
    obtain ⟨e₂, e₃⟩ := eB
    simp only [bar_bar] at e₁
    simp only [shift, bar, Prod.mk.injEq, inv_inj] at e₁ e₂ e₃
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl⟩ := e₃
    refine ⟨rfl, rfl, mul_right_cancel (b := z) ?_⟩
    simpa [mul_assoc] using e₂.2.symm
  · rintro ⟨h₁, rfl, rfl⟩
    obtain rfl : a = l * c * l⁻¹ := h₁
    exact ⟨[shift k (l * c * l⁻¹, l), bar (l * c * l⁻¹, l), shift l (c, 1), bar (c, 1)],
      [shift (k * l) (c, 1), bar (c, 1)], spans_pair.2 ⟨l, 1, rfl⟩, spans_single.2 ⟨1, rfl⟩,
      [shift k (l * c * l⁻¹, l), bar (l * c * l⁻¹, l), shift l (c, 1)], [bar (c, 1)],
      [shift (k * l) (c, 1)], [bar (c, 1)], rfl, rfl,
      ⟨[shift k (l * c * l⁻¹, l)], [bar (l * c * l⁻¹, l), shift l (c, 1)],
        [shift k (l * c * l⁻¹, l)], [], rfl, by simp [shift, mul_assoc], ⟨rfl, rfl⟩,
        rfl, bar (l * c * l⁻¹, l), by simp [shift, bar]⟩, rfl, rfl⟩

/-- The unit gives every first entry and the second entry one. -/
theorem unitHandle_pairs (u : G × G) : pairColours unitHandle [] [u] ↔ u.2 = 1 := by
  obtain ⟨c, m⟩ := u
  refine (pairColours_ofDiagram (g := 0) (h := 1) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, -, hB, rfl, w, rfl⟩
    obtain ⟨x, eB⟩ := spans_single.1 hB
    simp only [List.cons.injEq, and_true] at eB
    obtain ⟨rfl, e⟩ := eB
    simpa using bar_injective e
  · rintro rfl
    exact ⟨[], [shift 1 (c, 1), bar (c, 1)], rfl, spans_single.2 ⟨1, rfl⟩, rfl, (c, 1), by simp⟩

/-- The counit asks for the first entry one and forgets the second. -/
theorem counitHandle_pairs (s : G × G) : pairColours counitHandle [s] [] ↔ s.1 = 1 := by
  obtain ⟨a, k⟩ := s
  refine (pairColours_ofDiagram (g := 1) (h := 0) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, -, Z, ⟨P, Q, P', Q', rfl, rfl, ⟨rfl, hP⟩, hQ, hq, d, rfl⟩, -⟩
    obtain ⟨y, eA⟩ := spans_single.1 hA
    obtain ⟨P₁, rfl⟩ := List.length_eq_one_iff.1 hP
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at eA
    obtain ⟨-, rfl⟩ := eA
    simpa [bar] using hq
  · rintro rfl
    exact ⟨[shift k (1, 1), bar (1, 1)], [], spans_single.2 ⟨1, rfl⟩, rfl,
      [shift k (1, 1), bar (shift k (1, 1))],
      ⟨[shift k (1, 1)], [bar (1, 1)], [shift k (1, 1)], [bar (shift k (1, 1))], rfl, rfl,
        ⟨rfl, rfl⟩, rfl, by simp [bar], k, by simp [shift_bar]⟩, rfl, _, rfl⟩

/-- The coproduct factors the first entry, the two factors in order, and keeps the second on the
right. -/
theorem comulHandle_pairs (s u v : G × G) :
    pairColours comulHandle [s] [u, v] ↔
      v.2 = s.2 ∧ u.2 = s.2 * (v.1 * s.2 * v.1⁻¹ * s.2⁻¹) ∧
        u.1 = (v.1 * s.2 * v.1⁻¹ * s.2⁻¹)⁻¹ * (s.1 * v.1⁻¹) *
          (v.1 * s.2 * v.1⁻¹ * s.2⁻¹) := by
  obtain ⟨a, k⟩ := s
  obtain ⟨b, l⟩ := u
  obtain ⟨c, m⟩ := v
  refine (pairColours_ofDiagram (g := 1) (h := 2) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, hB, Z₂, ⟨Z₁, ⟨P₁, Q₁, P₁', Q₁', rfl, rfl, ⟨rfl, hP₁⟩, hcup⟩,
      P₂, Q₂, P₂', Q₂', e₂, rfl, ⟨W, ⟨P₃, Q₃, P₃', Q₃', rfl, rfl, ⟨rfl, hP₃⟩, hQ₃, hq, d, rfl⟩,
        P₄, Q₄, P₄', Q₄', e₄, rfl, ⟨rfl, w, rfl⟩, rfl, hQ₄⟩, rfl, hQ₂⟩,
      P₅, Q₅, P₅', Q₅', e₅, rfl, ⟨rfl, hP₅⟩, U, V, hU, hV, rfl, rfl⟩
    obtain ⟨rfl, o, ho, rfl⟩ := (colours_nestedCup 2 _ _).1 hcup
    obtain ⟨⟨o₁, x₁⟩, ⟨o₂, x₂⟩, rfl⟩ := List.length_eq_two.1 ho
    obtain ⟨y, eA⟩ := spans_single.1 hA
    obtain ⟨x, z, eB⟩ := spans_pair.1 hB
    obtain ⟨q₁, rfl⟩ := List.length_eq_one_iff.1 hP₃
    obtain ⟨q₂, q₃, q₄, rfl⟩ := List.length_eq_three.1 hQ₃
    obtain ⟨r₁, r₂, rfl⟩ := List.length_eq_two.1 hQ₄
    obtain ⟨p₁, rfl⟩ := List.length_eq_one_iff.1 hP₅
    obtain ⟨U₁, U₂, rfl⟩ := List.length_eq_two.1 hU
    obtain ⟨V₁, rfl⟩ := List.length_eq_one_iff.1 hV
    obtain ⟨t₁, t₂, rfl⟩ := List.length_eq_two.1 hQ₂
    simp only [List.append_nil] at eA
    subst eA
    simp only [List.cons_append, List.nil_append, mirror_cons, mirror_nil, raise_cons, raise_nil,
      List.cons.injEq, and_true] at e₂ e₄ e₅ eB
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e₂
    obtain ⟨rfl, e₄, rfl, rfl⟩ := e₄
    obtain rfl : d = k := by simpa [shift, bar] using congrArg Prod.snd e₄
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e₅
    obtain ⟨e₁, e₆, e₇, e₈⟩ := eB
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (bar_injective e₈)
    obtain rfl : m = d := mul_right_cancel (congrArg Prod.snd e₇).symm
    simp only [charge_cons, charge_nil, mul_one, shift, bar, Prod.mk.injEq] at e₁ e₆ hq
    obtain rfl : o₁ = a * o₂⁻¹ := by
      rw [inv_mul_eq_one] at hq
      simp [hq, mul_assoc]
    obtain ⟨e₆, rfl⟩ := e₆
    refine ⟨rfl, mul_right_cancel (b := (m * o₂ * m⁻¹) * o₂⁻¹ * x₁) ?_,
      inv_injective (e₆.symm.trans ?_)⟩
    · rw [← e₁.2]
      simp [mul_assoc]
    · simp [mul_assoc]
  · rintro ⟨h₁, h₂, h₃⟩
    obtain rfl : m = k := h₁
    obtain rfl : l = m * (c * m * c⁻¹ * m⁻¹) := h₂
    obtain rfl : b = (c * m * c⁻¹ * m⁻¹)⁻¹ * (a * c⁻¹) * (c * m * c⁻¹ * m⁻¹) := h₃
    let u₁ : Colour G := (a * c⁻¹, 1)
    let u₂ : Colour G := (c, 1)
    let D : G := charge [shift m u₂, bar u₂]
    refine ⟨[shift m (a, 1), bar (a, 1)], [shift m u₁, shift D (bar u₁), shift m u₂, bar u₂],
      spans_single.2 ⟨1, rfl⟩, spans_pair.2 ⟨(shift D u₁).2, 1, ?_⟩,
      [shift m u₁, shift m u₂, bar u₂, bar u₁],
      ⟨[shift m (a, 1), bar (a, 1), u₁, u₂, bar u₂, bar u₁],
        ⟨[shift m (a, 1), bar (a, 1)], [], [shift m (a, 1), bar (a, 1)],
          [u₁, u₂, bar u₂, bar u₁], rfl, rfl, ⟨rfl, rfl⟩,
          (colours_nestedCup 2 _ _).2 ⟨rfl, [u₁, u₂], rfl, rfl⟩⟩,
        [shift m (a, 1), bar (a, 1), u₁, u₂], [bar u₂, bar u₁], [shift m u₁, shift m u₂],
        [bar u₂, bar u₁], rfl, rfl,
        ⟨[shift m (a, 1), bar (shift m (a, 1)), shift m u₁, shift m u₂],
          ⟨[shift m (a, 1)], [bar (a, 1), u₁, u₂], [shift m (a, 1)],
            [bar (shift m (a, 1)), shift m u₁, shift m u₂], rfl, rfl, ⟨rfl, rfl⟩, rfl,
            by simp [u₁, u₂, bar, mul_assoc], m, by simp [shift_bar]⟩,
          [shift m (a, 1), bar (shift m (a, 1))], [shift m u₁, shift m u₂], [],
          [shift m u₁, shift m u₂], rfl, rfl, ⟨rfl, _, rfl⟩, rfl, rfl⟩, rfl, rfl⟩,
      [shift m u₁], [shift m u₂, bar u₂, bar u₁], [shift m u₁],
      [shift D (bar u₁), shift m u₂, bar u₂], rfl, rfl, ⟨rfl, rfl⟩,
      [shift m u₂, bar u₂], [bar u₁], rfl, rfl, rfl, rfl⟩
    simp [D, u₁, u₂, shift, bar, mul_assoc]

/-- The antipode inverts the first entry, conjugated by the second, and the second up to the
first. -/
theorem antipodeHandle_pairs (s u : G × G) :
    pairColours antipodeHandle [s] [u] ↔
      u.1 = s.2 * s.1⁻¹ * s.2⁻¹ ∧ u.2 = s.2 * s.1 * s.2⁻¹ * s.1⁻¹ * s.2⁻¹ := by
  obtain ⟨a, k⟩ := s
  obtain ⟨c, m⟩ := u
  refine (pairColours_ofDiagram (g := 1) (h := 1) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, hB, Z, ⟨U, V, hU, hV, rfl, rfl⟩,
      P, Q, P', Q', e, rfl, hk, rfl, hQ⟩
    obtain ⟨hP, rfl⟩ := (colours_bundleKink _ _ _ _).1 hk
    obtain ⟨U₁, rfl⟩ := List.length_eq_one_iff.1 hU
    obtain ⟨V₁, rfl⟩ := List.length_eq_one_iff.1 hV
    obtain ⟨P₁, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨Q₁, rfl⟩ := List.length_eq_one_iff.1 hQ
    obtain ⟨y, eA⟩ := spans_single.1 hA
    obtain ⟨z, eB⟩ := spans_single.1 hB
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq,
      and_true] at e eA eB
    obtain ⟨rfl, rfl⟩ := eA
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨e₁, e₂⟩ := eB
    simp only [signed_true, charge_cons, charge_nil, mul_one, shift, bar, Prod.mk.injEq] at e₁ e₂
    obtain ⟨e₂, rfl⟩ := e₂
    refine ⟨inv_injective (e₂.symm.trans (by simp [mul_assoc])),
      mul_right_cancel (b := k * y) ?_⟩
    rw [← e₁.2]
    simp [mul_assoc]
  · rintro ⟨h₁, h₂⟩
    obtain rfl : c = k * a⁻¹ * k⁻¹ := h₁
    obtain rfl : m = k * a * k⁻¹ * a⁻¹ * k⁻¹ := h₂
    let x : Colour G := shift k (a, 1)
    let w : Colour G := shift x.1 (bar (a, 1))
    exact ⟨[x, bar (a, 1)], [shift w.1 w, x], spans_single.2 ⟨1, rfl⟩,
      spans_single.2 ⟨k, by simp [x, w, shift, bar, mul_assoc]⟩, [w, x],
      ⟨[x], [bar (a, 1)], rfl, rfl, rfl, by simp [w]⟩, [w], [x], [shift w.1 w], [x], rfl, rfl,
      (colours_bundleKink _ _ _ _).2 ⟨rfl, by simp⟩, rfl, rfl⟩

/-- The ribbon morphism multiplies the second entry by the first. -/
theorem ribbonHandle_pairs (s u : G × G) :
    pairColours ribbonHandle [s] [u] ↔ u.1 = s.1 ∧ u.2 = s.2 * s.1 := by
  obtain ⟨a, k⟩ := s
  obtain ⟨c, m⟩ := u
  refine (pairColours_ofDiagram (g := 1) (h := 1) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, hB, P, Q, P', Q', rfl, rfl, hk, rfl, hQ⟩
    obtain ⟨hP, rfl⟩ := (colours_bundleKink _ _ _ _).1 hk
    obtain ⟨P₁, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨Q₁, rfl⟩ := List.length_eq_one_iff.1 hQ
    obtain ⟨y, eA⟩ := spans_single.1 hA
    obtain ⟨z, eB⟩ := spans_single.1 hB
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq,
      and_true] at eA eB
    obtain ⟨rfl, rfl⟩ := eA
    obtain ⟨e₁, e₂⟩ := eB
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (bar_injective e₂)
    simp only [signed_true, charge_cons, charge_nil, mul_one, shift, Prod.mk.injEq] at e₁
    refine ⟨rfl, mul_right_cancel (b := y) ?_⟩
    rw [← e₁.2]
    simp [mul_assoc]
  · rintro ⟨rfl, rfl⟩
    exact ⟨[shift k (c, 1), bar (c, 1)], [shift (k * c) (c, 1), bar (c, 1)],
      spans_single.2 ⟨1, rfl⟩, spans_single.2 ⟨1, rfl⟩, [shift k (c, 1)], [bar (c, 1)],
      [shift (k * c) (c, 1)], [bar (c, 1)], rfl, rfl,
      (colours_bundleKink _ _ _ _).2 ⟨rfl, by simp [shift, mul_assoc]⟩, rfl, rfl⟩

/-- The integral form asks for the second entry one and forgets the first. -/
theorem integralHandle_pairs (s : G × G) : pairColours integralHandle [s] [] ↔ s.2 = 1 := by
  obtain ⟨a, k⟩ := s
  refine (pairColours_ofDiagram (g := 1) (h := 0) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, hA, -, -, w, rfl⟩
    obtain ⟨y, eA⟩ := spans_single.1 hA
    simp only [List.cons.injEq, and_true] at eA
    obtain ⟨rfl, e⟩ := eA
    simpa using bar_injective e
  · rintro rfl
    exact ⟨[shift 1 (a, 1), bar (a, 1)], [], spans_single.2 ⟨1, rfl⟩, rfl, rfl, (a, 1), by simp⟩

/-- The integral element gives the first entry one and every second entry. -/
theorem cointegralHandle_pairs (u : G × G) :
    pairColours cointegralHandle [] [u] ↔ u.1 = 1 := by
  obtain ⟨c, m⟩ := u
  refine (pairColours_ofDiagram (g := 0) (h := 1) _ _ _).trans ?_
  dsimp only
  constructor
  · rintro ⟨A, B, -, hB, Z, ⟨rfl, w, rfl⟩, P, Q, P', Q', e, rfl, ⟨rfl, hP⟩, hQ, hq, d, rfl⟩
    obtain ⟨P₁, rfl⟩ := List.length_eq_one_iff.1 hP
    obtain ⟨Q₁, rfl⟩ := List.length_eq_one_iff.1 hQ
    obtain ⟨x, eB⟩ := spans_single.1 hB
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq,
      and_true] at e eB
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨-, eB⟩ := eB
    have h1 : w.1 = 1 := by simpa [bar] using hq
    simpa [shift, bar, h1] using congrArg Prod.fst eB.symm
  · rintro rfl
    exact ⟨[], [shift m (1, 1), bar (1, 1)], rfl, spans_single.2 ⟨1, rfl⟩,
      [shift m (1, 1), bar (shift m (1, 1))], ⟨rfl, _, rfl⟩,
      [shift m (1, 1)], [bar (shift m (1, 1))], [shift m (1, 1)], [bar (1, 1)], rfl, rfl,
      ⟨rfl, rfl⟩, rfl, by simp [shift, bar], m⁻¹, by simp [shift_bar]⟩

end Kirby.HandlebodyCat
