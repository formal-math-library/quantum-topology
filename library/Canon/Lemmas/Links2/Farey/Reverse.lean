import Canon.Published2.Farey.Dart

/-!
# The reversal of a dart does not depend on the lift

The reversal `Published2.Farey.reverse` of a dart of a triangulated surface is defined by means of a
lift of the dart whose edge has a triangle on both sides. It does not depend on the lift when the
group permutes the triangles upstairs and these do not overlap.
-/

namespace Published2.Farey

open FareySet FareySet.IdealTriangulation

variable {C ι : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  {label : Sym2 C → Option ι}

/-- The image of a dart under an element of a group that permutes the labelled pairs of cusps and
preserves their cyclic order. -/
def Dart.smul (hl : ∀ (g : G) (s : Sym2 C), label (s.map fun x => g • x) = label s)
    (hG : ∀ (g : G) (a b c : C), sbtw a b c → sbtw (g • a) (g • b) (g • c)) (g : G)
    (a : Dart label) : Dart label where
  source := g • a.source
  target := g • a.target
  apex := g • a.apex
  isCorner := by
    have e (x y : C) : label s(g • x, g • y) = label s(x, y) := by rw [← hl g s(x, y), Sym2.map_mk]
    obtain ⟨h, h1, h2, h3⟩ := a.isCorner
    exact ⟨hG g _ _ _ h, by rwa [e], by rwa [e], by rwa [e]⟩

/-- A dart is determined by its ends when the labelled pairs of cusps do not cross. -/
theorem Dart.ext_of_source_of_target
    (hn : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t) {a b : Dart label}
    (h1 : a.source = b.source) (h2 : a.target = b.target) : a = b := by
  obtain ⟨v, x, y, h⟩ := a
  obtain ⟨v', x', y', h'⟩ := b
  obtain rfl : v = v' := h1
  obtain rfl : x = x' := h2
  obtain rfl := h.unique hn h'
  rfl

/-- The dart that runs along the edge of a lifted dart in the other direction lies above the
reversed dart. -/
theorem reverse_mk (hl : ∀ (g : G) (s : Sym2 C), label (s.map fun x => g • x) = label s)
    (hG : ∀ (g : G) (a b c : C), sbtw a b c → sbtw (g • a) (g • b) (g • c))
    (hn : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t) {a b : Dart label}
    (h1 : b.source = a.target) (h2 : b.target = a.source) :
    reverse G label (Quotient.mk _ a) = Quotient.mk _ b := by
  have key (a' b' : Dart label) (h : Quotient.mk (dartSetoid G label) a' = Quotient.mk _ a ∧
      b'.source = a'.target ∧ b'.target = a'.source) :
      Quotient.mk (dartSetoid G label) b' = Quotient.mk _ b := by
    obtain ⟨h3, h4, h5⟩ := h
    obtain ⟨g, hg⟩ := Quotient.exact h3
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    have e : Dart.smul hl hG g b' = b :=
      Dart.ext_of_source_of_target hn (by rw [h1, ← hg.2.1, ← h4]; rfl)
        (by rw [h2, ← hg.1, ← h5]; rfl)
    exact Quotient.sound ⟨g, by rw [← e]; rfl⟩
  have h : ∃ a' b' : Dart label, Quotient.mk (dartSetoid G label) a' = Quotient.mk _ a ∧
      b'.source = a'.target ∧ b'.target = a'.source := ⟨a, b, rfl, h1, h2⟩
  rw [reverse, dif_pos h]
  exact key _ _ h.choose_spec.choose_spec

/-- A dart on the boundary is fixed by the reversal. -/
theorem reverse_mk_of_forall_ne
    (hl : ∀ (g : G) (s : Sym2 C), label (s.map fun x => g • x) = label s)
    (hG : ∀ (g : G) (a b c : C), sbtw a b c → sbtw (g • a) (g • b) (g • c)) {a : Dart label}
    (h : ∀ b : Dart label, b.source = a.target → b.target ≠ a.source) :
    reverse G label (Quotient.mk _ a) = Quotient.mk _ a := by
  rw [reverse, dif_neg]
  rintro ⟨a', b', h3, h4, h5⟩
  obtain ⟨g, hg⟩ := Quotient.exact h3
  simp only [Prod.smul_mk, Prod.mk.injEq] at hg
  exact h (Dart.smul hl hG g b') (by rw [← hg.2.1, ← h4]; rfl) (by rw [← hg.1, ← h5]; rfl)

end Published2.Farey
