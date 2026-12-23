/-
Linking colourings of morphisms of 2-handlebodies.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.Kirby.LinkingColouring.Deformation

/-!
# Linking colourings between pairs of ends

The identity diagram of a pair of ends lets through the colours `shift k c`, `bar c` for any
colour `c` and any `k`, and remembers `k` and the charge of `c` only.  A morphism of
2-handlebodies therefore relates lists of pairs `(h, k)`, one for each summand.
-/

namespace Kirby

open CategoryTheory KirbyDiagram

variable {G : Type*} [Group G]

namespace KirbyDiagram

/-- The colours on pairs of ends over a list of pairs. -/
def Spans : List (G × G) → List (Colour G) → Prop
  | [], X => X = []
  | s :: p, X => ∃ y X', X = shift s.2 (s.1, y) :: bar (s.1, y) :: X' ∧ Spans p X'

/-- No pairs span no ends. -/
@[simp] theorem spans_nil {X : List (Colour G)} : Spans [] X ↔ X = [] := Iff.rfl

/-- One pair spans one arc. -/
theorem spans_single {s : G × G} {X : List (Colour G)} :
    Spans [s] X ↔ ∃ y, X = [shift s.2 (s.1, y), bar (s.1, y)] := by
  simp [Spans]

/-- Two pairs span two arcs. -/
theorem spans_pair {s t : G × G} {X : List (Colour G)} :
    Spans [s, t] X ↔ ∃ y z,
      X = [shift s.2 (s.1, y), bar (s.1, y), shift t.2 (t.1, z), bar (t.1, z)] := by
  simp [Spans]

/-- Spanned colours determine the pairs. -/
theorem spans_injective : ∀ {p q : List (G × G)} {X : List (Colour G)},
    Spans p X → Spans q X → p = q
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, ⟨_, _, e, _⟩ => by cases h; simp at e
  | _ :: _, [], _, ⟨_, _, e, _⟩, h => by cases h; simp at e
  | (g, k) :: p, (g', k') :: q, _, ⟨y, X', rfl, h⟩, ⟨y', X'', e, h'⟩ => by
    simp only [List.cons.injEq] at e
    obtain ⟨e, e', rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (bar_injective e')
    obtain rfl : k = k' := mul_right_cancel (congrArg Prod.snd e)
    rw [spans_injective h h']

/-- All lists of pairs span some colours. -/
theorem exists_spans : ∀ p : List (G × G), ∃ X, Spans p X
  | [] => ⟨[], rfl⟩
  | _ :: p => let ⟨X, h⟩ := exists_spans p; ⟨_, 1, X, rfl, h⟩

/-- Each pair spans two ends. -/
theorem spans_length : ∀ {p : List (G × G)} {X : List (Colour G)},
    Spans p X → X.length = 2 * p.length
  | [], _, h => by cases h; rfl
  | _ :: p, _, ⟨_, X', rfl, h⟩ => by simp [spans_length h]; omega

/-- Pairs side by side span ends side by side. -/
theorem spans_append : ∀ {p q : List (G × G)} {X : List (Colour G)},
    Spans (p ++ q) X ↔ ∃ X₁ X₂, X = X₁ ++ X₂ ∧ Spans p X₁ ∧ Spans q X₂
  | [], q, X => by simp
  | s :: p, q, X => by
    constructor
    · rintro ⟨y, X', rfl, h⟩
      obtain ⟨X₁, X₂, rfl, h₁, h₂⟩ := spans_append.1 h
      exact ⟨_, X₂, rfl, ⟨y, X₁, rfl, h₁⟩, h₂⟩
    · rintro ⟨_, X₂, rfl, ⟨y, X', rfl, h⟩, h₂⟩
      exact ⟨y, X' ++ X₂, rfl, spans_append.2 ⟨X', X₂, rfl, h, h₂⟩⟩

/-- The identity diagram of one pair. -/
theorem colours_idDiagramOne (X Y : List (Colour G)) :
    colours idDiagramOne X Y ↔ ∃ s, Spans [s] X ∧ Spans [s] Y := by
  constructor
  · rintro ⟨Z, ⟨P, Q, P', Q', rfl, rfl, ⟨rfl, hP⟩, rfl, ⟨r, z⟩, rfl⟩,
      A, B, A', B', e, rfl, ⟨W, ⟨S, T, S', T', rfl, rfl, ⟨rfl, hS⟩, hT, hq, d, rfl⟩,
        U, V, U', V', e', rfl, ⟨rfl, c, rfl⟩, rfl, hV⟩, rfl, hB⟩
    obtain ⟨p₁, ⟨g', y⟩, rfl⟩ := List.length_eq_two.1 hP
    obtain ⟨s₁, rfl⟩ := List.length_eq_one_iff.1 hS
    obtain ⟨t₁, t₂, rfl⟩ := List.length_eq_two.1 hT
    obtain ⟨v₁, rfl⟩ := List.length_eq_one_iff.1 hV
    obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq,
      and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, e', rfl⟩ := e'
    obtain rfl : r = g'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using hq)
    refine ⟨(g'⁻¹, d), spans_single.2 ⟨y, ?_⟩, spans_single.2 ⟨z, rfl⟩⟩
    rw [← bar_bar p₁, ← e', ← shift_bar]
    simp [bar]
  · rintro ⟨⟨g, k⟩, hX, hY⟩
    obtain ⟨y, rfl⟩ := spans_single.1 hX
    obtain ⟨z, rfl⟩ := spans_single.1 hY
    exact ⟨[shift k (g, y), bar (g, y), (g, z), bar (g, z)],
      ⟨[shift k (g, y), bar (g, y)], [], [shift k (g, y), bar (g, y)], [(g, z), bar (g, z)], rfl,
        rfl, ⟨rfl, rfl⟩, rfl, _, rfl⟩,
      [shift k (g, y), bar (g, y), (g, z)], [bar (g, z)], [shift k (g, z)], [bar (g, z)], rfl, rfl,
      ⟨[shift k (g, y), bar (shift k (g, y)), shift k (g, z)],
        ⟨[shift k (g, y)], [bar (g, y), (g, z)], [shift k (g, y)],
          [bar (shift k (g, y)), shift k (g, z)], rfl, rfl, ⟨rfl, rfl⟩,
          rfl, by simp [bar], k, by simp [shift_bar]⟩,
        [shift k (g, y), bar (shift k (g, y))], [shift k (g, z)], [], [shift k (g, z)], rfl, rfl,
        ⟨rfl, _, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The identity diagrams let through exactly the spanned colours, keeping the pairs. -/
theorem colours_idDiagram : ∀ (n : ℕ) (X Y : List (Colour G)),
    colours (idDiagram n) X Y ↔ ∃ p, p.length = n ∧ Spans p X ∧ Spans p Y
  | 0, X, Y => by
    constructor
    · rintro ⟨rfl, h⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h
      exact ⟨[], rfl, rfl, rfl⟩
    · rintro ⟨p, hp, hX, hY⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hp
      cases hX; cases hY
      exact ⟨rfl, rfl⟩
  | n + 1, X, Y => by
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h₁, h₂⟩
      obtain ⟨p, hp, hX, hY⟩ := (colours_idDiagram n _ _).1 h₁
      obtain ⟨s, hX', hY'⟩ := (colours_idDiagramOne _ _).1 h₂
      exact ⟨p ++ [s], by simp [hp], spans_append.2 ⟨_, _, rfl, hX, hX'⟩,
        spans_append.2 ⟨_, _, rfl, hY, hY'⟩⟩
    · rintro ⟨p, hp, hX, hY⟩
      rcases p.eq_nil_or_concat with rfl | ⟨p, s, rfl⟩
      · simp at hp
      rw [List.concat_eq_append] at hp hX hY
      obtain ⟨X₁, X₂, rfl, hX, hX'⟩ := spans_append.1 hX
      obtain ⟨Y₁, Y₂, rfl, hY, hY'⟩ := spans_append.1 hY
      exact ⟨X₁, X₂, Y₁, Y₂, rfl, rfl,
        (colours_idDiagram n _ _).2 ⟨p, by simpa using hp, hX, hY⟩,
        (colours_idDiagramOne _ _).2 ⟨s, hX', hY'⟩⟩

end KirbyDiagram

namespace KirbyTangleCat

/-- The colours of a class of diagrams. -/
def classColours {a b : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩) :
    List (Colour G) → List (Colour G) → Prop :=
  Quotient.lift (fun T : KirbyDiagram a b => colours (G := G) T)
    (fun T T' (h : TwoDeformation T T') => funext fun X => funext fun Y =>
      propext (h.colours_iff X Y)) f

end KirbyTangleCat

namespace HandlebodyCat

open KirbyTangleCat

/-- The lists of pairs that a morphism relates. -/
def pairColours {X Y : HandlebodyCat} (f : X ⟶ Y) (p q : List (G × G)) : Prop :=
  ∃ A B, Spans p A ∧ Spans q B ∧ classColours (tangle f) A B

/-- The pairs related by a diagram closed off by identity diagrams are those spanning colours of
the diagram itself. -/
theorem pairColours_ofDiagram {g h : ℕ} (T : KirbyDiagram (2 * g) (2 * h))
    (p q : List (G × G)) :
    pairColours (ofDiagram (g := g) (h := h) T) p q ↔
      ∃ A B, Spans p A ∧ Spans q B ∧ colours T A B := by
  constructor
  · rintro ⟨A, B, hA, hB, Z, hZ, W, hT, hW⟩
    obtain ⟨p', hp, hA', hZ⟩ := (colours_idDiagram g _ _).1 hZ
    obtain ⟨q', hq, hW', hB'⟩ := (colours_idDiagram h _ _).1 hW
    obtain rfl := spans_injective hA hA'
    obtain rfl := spans_injective hB hB'
    exact ⟨Z, W, hZ, hW', hT⟩
  · rintro ⟨A, B, hA, hB, hT⟩
    have la := (colours_length hT).1
    have lb := (colours_length hT).2
    rw [spans_length hA] at la
    rw [spans_length hB] at lb
    exact ⟨A, B, hA, hB, A, (colours_idDiagram g _ _).2 ⟨p, by omega, hA, hA⟩, B, hT,
      (colours_idDiagram h _ _).2 ⟨q, by omega, hB, hB⟩⟩

/-- The identity relates each list of pairs to itself alone. -/
theorem pairColours_id (g : ℕ) (p q : List (G × G)) :
    pairColours (𝟙 (HandlebodyCat.mk g)) p q ↔ p.length = g ∧ p = q := by
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨r, hr, hA', hB'⟩ := (colours_idDiagram g _ _).1 h
    obtain rfl := spans_injective hA hA'
    obtain rfl := spans_injective hB hB'
    exact ⟨hr, rfl⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨A, hA⟩ := exists_spans p
    exact ⟨A, A, hA, hA, (colours_idDiagram g _ _).2 ⟨p, hp, hA, hA⟩⟩

end HandlebodyCat

end Kirby
