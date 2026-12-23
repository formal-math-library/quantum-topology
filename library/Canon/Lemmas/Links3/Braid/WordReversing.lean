import Canon.Published3.Braid.WordComplement
import Canon.Lemmas.Garside.ArtinCube
import Mathlib.Logic.Relation

/-!
# Lemmas on word reversing

Left reversing for a complement is compatible with concatenation, its end words are unique, and
an end word gives equal products in the monoid that the complement presents. Reversing grids are
instances of left reversing, and the complement of the Coxeter matrix of type `A` is coherent.
-/

namespace Published3.WordComplement

variable {α : Type*} {f : WordComplement α}

@[simp]
theorem signed_one : signed (1 : FreeMonoid α) = [] := rfl

@[simp]
theorem signed_mul (u v : FreeMonoid α) : signed (u * v) = signed u ++ signed v := by
  simp [signed]

theorem signed_of (x : α) : signed (FreeMonoid.of x) = [(x, true)] := rfl

theorem invRev_append (u v : List (α × Bool)) :
    FreeGroup.invRev (u ++ v) = FreeGroup.invRev v ++ FreeGroup.invRev u := by
  simp [FreeGroup.invRev]

/-- Reversing can be continued. -/
theorem Reverses.trans {w w' w'' : List (α × Bool)} (h : f.Reverses w w')
    (h' : f.Reverses w' w'') : f.Reverses w w'' :=
  Relation.ReflTransGen.trans h h'

/-- Reversing may be carried out inside a longer word. -/
theorem Reverses.append {w w' : List (α × Bool)} (h : f.Reverses w w')
    (a b : List (α × Bool)) : f.Reverses (a ++ w ++ b) (a ++ w' ++ b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    obtain ⟨w₁, w₂, x, y, rfl, rfl⟩ := hs
    exact ⟨a ++ w₁, w₂ ++ b, x, y, by simp, by simp⟩

/-- A factor `x⁻¹ y` is reversed in one step. -/
theorem reverses_cell (x y : α) : f.Reverses [(x, false), (y, true)]
    (signed (f.word x y) ++ FreeGroup.invRev (signed (f.word y x))) :=
  Relation.ReflTransGen.single ⟨[], [], x, y, rfl, by simp⟩

/-- A reversing grid gives a left reversing from its left and top sides to its bottom and right
sides. -/
theorem Reverses.of_grid {u v v' u' : List α}
    (h : Complemented.Grid (fun x y => (f.word x y).toList) u v v' u') :
    f.Reverses (FreeGroup.invRev (signed (FreeMonoid.ofList u)) ++ signed (FreeMonoid.ofList v))
      (signed (FreeMonoid.ofList v') ++ FreeGroup.invRev (signed (FreeMonoid.ofList u'))) := by
  induction h with
  | nil_left v => simp [signed, FreeGroup.invRev, Reverses, Relation.ReflTransGen.refl]
  | nil_right u => simp [signed, FreeGroup.invRev, Reverses, Relation.ReflTransGen.refl]
  | cell a b => simpa [signed, FreeGroup.invRev] using reverses_cell (f := f) a b
  | @hcomp u v₁ v₂ v₁' v₂' u₁ u' _ _ ih₁ ih₂ =>
    have h₁ := ih₁.append [] (signed (FreeMonoid.ofList v₂))
    have h₂ := ih₂.append (signed (FreeMonoid.ofList v₁')) []
    simp only [List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂
    simpa using Reverses.trans h₁ h₂
  | @vcomp u₁ u₂ v v₁ v' u₁' u₂' _ _ ih₁ ih₂ =>
    have h₁ := ih₁.append (FreeGroup.invRev (signed (FreeMonoid.ofList u₂))) []
    have h₂ := ih₂.append [] (FreeGroup.invRev (signed (FreeMonoid.ofList u₁')))
    simp only [List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂
    simpa [invRev_append] using Reverses.trans h₁ h₂

/-! ### The end word of a reversing is unique -/

/-- A positive word followed by the inverse of a positive word has no factor `x⁻¹ y`. -/
theorem not_reversingStep_signed (u v : FreeMonoid α) (w : List (α × Bool)) :
    ¬ f.ReversingStep (signed u ++ FreeGroup.invRev (signed v)) w := by
  rintro ⟨w₁, w₂, x, y, h, -⟩
  have h1 : List.Pairwise (fun a b : α × Bool => b.2 = true → a.2 = true)
      (signed u ++ FreeGroup.invRev (signed v)) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ => rfl)
    · simp only [signed, FreeGroup.invRev, List.pairwise_reverse, List.pairwise_map]
      exact List.pairwise_of_forall (by simp)
    · simp +contextual [signed, FreeGroup.invRev]
  rw [h, List.append_assoc, List.pairwise_append] at h1
  simp at h1

/-- Two steps from one word lead to words with a common continuation. -/
theorem ReversingStep.diamond {w a b : List (α × Bool)} (ha : f.ReversingStep w a) (hb : f.ReversingStep w b) :
    ∃ c, Relation.ReflGen f.ReversingStep a c ∧ Relation.ReflTransGen f.ReversingStep b c := by
  have key : ∀ (a₁ c b₂ : List (α × Bool)) (x y x' y' : α),
      ∃ d, f.ReversingStep (a₁ ++ (signed (f.word x y) ++ FreeGroup.invRev (signed (f.word y x))) ++
          (c ++ (x', false) :: (y', true) :: b₂)) d ∧
        f.ReversingStep (a₁ ++ (x, false) :: (y, true) :: c ++
          (signed (f.word x' y') ++ FreeGroup.invRev (signed (f.word y' x'))) ++ b₂) d := by
    intro a₁ c b₂ x y x' y'
    exact ⟨a₁ ++ (signed (f.word x y) ++ FreeGroup.invRev (signed (f.word y x))) ++ c ++
      (signed (f.word x' y') ++ FreeGroup.invRev (signed (f.word y' x'))) ++ b₂,
      ⟨a₁ ++ (signed (f.word x y) ++ FreeGroup.invRev (signed (f.word y x))) ++ c, b₂, x', y',
        by simp, by simp⟩, ⟨a₁, c ++ (signed (f.word x' y') ++
        FreeGroup.invRev (signed (f.word y' x'))) ++ b₂, x, y, by simp, by simp⟩⟩
  obtain ⟨a₁, a₂, x, y, rfl, rfl⟩ := ha
  obtain ⟨b₁, b₂, x', y', h, rfl⟩ := hb
  rw [List.append_assoc, List.append_assoc, List.append_eq_append_iff] at h
  obtain ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ := h
  · match c, h with
    | [], h =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, .refl, by simpa using Relation.ReflTransGen.refl⟩
    | [p], h => simp at h
    | p :: q :: c, h =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨d, h1, h2⟩ := key a₁ c b₂ x y x' y'
      exact ⟨d, .single (by simpa using h1), .single (by simpa using h2)⟩
  · match c, h with
    | [], h =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, .refl, by simpa using Relation.ReflTransGen.refl⟩
    | [p], h => simp at h
    | p :: q :: c, h =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨d, h1, h2⟩ := key b₁ c a₂ x' y' x y
      exact ⟨d, .single (by simpa using h2), .single (by simpa using h1)⟩

/-- A signed word is reversible to at most one word of the form `u v⁻¹` with positive words `u`
and `v`. -/
theorem Reverses.unique {w : List (α × Bool)} {u v u' v' : FreeMonoid α}
    (h : f.Reverses w (signed u ++ FreeGroup.invRev (signed v)))
    (h' : f.Reverses w (signed u' ++ FreeGroup.invRev (signed v'))) : u = u' ∧ v = v' := by
  obtain ⟨c, h1, h2⟩ := Relation.church_rosser (fun _ _ _ => ReversingStep.diamond) h h'
  have hend : ∀ (p q : FreeMonoid α) (c : List (α × Bool)),
      Relation.ReflTransGen f.ReversingStep (signed p ++ FreeGroup.invRev (signed q)) c →
        c = signed p ++ FreeGroup.invRev (signed q) := by
    intro p q c hc
    rcases hc.cases_head with h | ⟨d, hd, -⟩
    · exact h.symm
    · exact absurd hd (not_reversingStep_signed p q d)
  have h3 := (hend _ _ _ h1).symm.trans (hend _ _ _ h2)
  have hpos : ∀ p q : FreeMonoid α, (signed p ++ FreeGroup.invRev (signed q)).filterMap
      (fun a => if a.2 then some a.1 else none) = p.toList := by
    intro p q
    simp [signed, FreeGroup.invRev]
  have hneg : ∀ p q : FreeMonoid α, (signed p ++ FreeGroup.invRev (signed q)).filterMap
      (fun a => if a.2 then none else some a.1) = q.toList.reverse := by
    intro p q
    simp [signed, FreeGroup.invRev]
  constructor
  · exact (hpos u v).symm.trans ((congrArg _ h3).trans (hpos u' v'))
  · exact List.reverse_injective ((hneg u v).symm.trans ((congrArg _ h3).trans (hneg u' v')))

/-! ### The end word of a reversing gives equal products -/

/-- The relation on a monoid given by a signed word for a family of its elements: going through
the word from the left, a letter takes its element off on the left and an inverse letter puts it
there. -/
def Moves {M : Type*} [Monoid M] (g : α → M) : List (α × Bool) → M → M → Prop
  | [], a, b => a = b
  | (x, true) :: w, a, b => ∃ c, a = g x * c ∧ Moves g w c b
  | (x, false) :: w, a, b => Moves g w (g x * a) b

theorem moves_append {M : Type*} [Monoid M] (g : α → M) (w w' : List (α × Bool)) (a b : M) :
    Moves g (w ++ w') a b ↔ ∃ c, Moves g w a c ∧ Moves g w' c b := by
  induction w generalizing a with
  | nil => simp [Moves]
  | cons p w ih =>
    obtain ⟨x, _ | _⟩ := p
    · simp [Moves, ih]
    · simp only [List.cons_append, Moves, ih]
      constructor
      · rintro ⟨c, rfl, d, h1, h2⟩
        exact ⟨d, ⟨c, rfl, h1⟩, h2⟩
      · rintro ⟨d, ⟨c, rfl, h1⟩, h2⟩
        exact ⟨c, rfl, d, h1, h2⟩

theorem moves_signed {M : Type*} [Monoid M] (g : α → M) (u : FreeMonoid α) (a b : M) :
    Moves g (signed u) a b ↔ a = FreeMonoid.lift g u * b := by
  induction u using FreeMonoid.inductionOn' generalizing a with
  | one => simp [Moves]
  | of_mul x u ih =>
    simp only [signed_mul, signed_of, List.singleton_append, Moves, ih, map_mul,
      FreeMonoid.lift_eval_of, mul_assoc]
    exact ⟨fun ⟨c, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, h, rfl⟩⟩

theorem moves_invRev_signed {M : Type*} [Monoid M] (g : α → M) (u : FreeMonoid α) (a b : M) :
    Moves g (FreeGroup.invRev (signed u)) a b ↔ b = FreeMonoid.lift g u * a := by
  induction u using FreeMonoid.inductionOn' generalizing b with
  | one => simp [Moves, FreeGroup.invRev, eq_comm]
  | of_mul x u ih =>
    rw [signed_mul, invRev_append, moves_append]
    simp only [ih, exists_eq_left]
    simp only [signed_of, FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, Bool.not_true, Moves, map_mul, FreeMonoid.lift_eval_of,
      mul_assoc]
    exact eq_comm

/-- In a monoid with elements that satisfy the relations of a complement, a word reached by
reversing gives no more than the word that it was reached from. -/
theorem Reverses.moves {M : Type*} [Monoid M] {g : α → M}
    (hg : ∀ x y, g x * FreeMonoid.lift g (f.word x y) = g y * FreeMonoid.lift g (f.word y x))
    {w w' : List (α × Bool)} (h : f.Reverses w w') {a b : M} (hab : Moves g w' a b) :
    Moves g w a b := by
  induction h with
  | refl => exact hab
  | tail _ hs ih =>
    refine ih ?_
    obtain ⟨w₁, w₂, x, y, rfl, rfl⟩ := hs
    simp only [List.append_assoc, moves_append, moves_signed, moves_invRev_signed] at hab ⊢
    obtain ⟨c, h1, d, rfl, e, rfl, h2⟩ := hab
    refine ⟨_, h1, _, ?_, h2⟩
    refine ⟨FreeMonoid.lift g (f.word y x) * d, ?_, rfl⟩
    rw [← mul_assoc, hg, mul_assoc]

/-- The defining relation of the monoid presented by a complement. -/
theorem wordClass_rel (f : WordComplement α) (x y : α) :
    f.wordClass (FreeMonoid.of x * f.word x y) = f.wordClass (FreeMonoid.of y * f.word y x) :=
  PresentedMonoid.mk_eq_mk_of_rel ⟨x, y, rfl, rfl⟩

/-- If `u⁻¹ v` is left reversible to `v' u'⁻¹`, then `u v'` and `v u'` represent the same element
of the monoid that the complement presents. -/
theorem Reverses.wordClass_mul_eq {u v u' v' : FreeMonoid α}
    (h : f.Reverses (FreeGroup.invRev (signed u) ++ signed v)
      (signed v' ++ FreeGroup.invRev (signed u'))) :
    f.wordClass (u * v') = f.wordClass (v * u') := by
  have hl : FreeMonoid.lift (fun x => f.wordClass (FreeMonoid.of x)) = f.wordClass :=
    FreeMonoid.hom_eq fun x => by simp
  have h1 := h.moves (g := fun x => f.wordClass (FreeMonoid.of x)) (a := f.wordClass v')
    (b := f.wordClass u') (fun x y => by rw [hl, ← map_mul, ← map_mul, wordClass_rel]) (by
      rw [moves_append]
      exact ⟨1, by rw [moves_signed, hl, mul_one], by rw [moves_invRev_signed, hl, mul_one]⟩)
  rw [moves_append] at h1
  obtain ⟨c, h2, h3⟩ := h1
  rw [moves_invRev_signed, hl] at h2
  rw [moves_signed, hl] at h3
  rw [map_mul, map_mul, ← h2, h3]

end Published3.WordComplement

namespace Published3

/-- The complement of the Coxeter matrix of type `A`. -/
theorem artinComplement_A_word (m : ℕ) (i j : Fin m) :
    (artinComplement (CoxeterMatrix.A m)).word i j =
      if i = j then 1
      else if j.val + 1 = i.val ∨ i.val + 1 = j.val then FreeMonoid.of j * FreeMonoid.of i
      else FreeMonoid.of j := by
  by_cases h : i = j
  · subst h
    rw [(artinComplement _).word_self, if_pos rfl]
  · rw [if_neg h]
    by_cases h' : j.val + 1 = i.val ∨ i.val + 1 = j.val
    · rw [if_pos h']
      have : CoxeterMatrix.A m i j = 3 := by simp [CoxeterMatrix.A, h, h']
      simp only [artinComplement, this]
      rfl
    · rw [if_neg h']
      have : CoxeterMatrix.A m i j = 2 := by simp [CoxeterMatrix.A, h, h']
      simp only [artinComplement, this]
      rfl

/-- Coherence at three letters from two reversing grids whose bottom sides represent the same
element. -/
theorem WordComplement.exists_of_grids {α : Type*} {f : WordComplement α} {x y z : α}
    {p q r s : List α}
    (h : Complemented.Grid (fun x y => (f.word x y).toList) (f.word x y).toList
      (f.word x z).toList p r)
    (h' : Complemented.Grid (fun x y => (f.word x y).toList) (f.word y x).toList
      (f.word y z).toList q s)
    (hpq : f.wordClass (FreeMonoid.ofList p) = f.wordClass (FreeMonoid.ofList q)) :
    ∃ u v : FreeMonoid α, f.IsCompletion (f.word x y) (f.word x z) u ∧
      f.IsCompletion (f.word y x) (f.word y z) v ∧ f.wordClass u = f.wordClass v :=
  ⟨_, _, ⟨_, Reverses.of_grid h⟩, ⟨_, Reverses.of_grid h'⟩, hpq⟩

open Complemented Garside in
/-- The complement of the Coxeter matrix of type `A` is coherent on the left. -/
theorem isCoherent_artinComplement_A (m : ℕ) :
    (artinComplement (CoxeterMatrix.A m)).IsCoherent := by
  set f := artinComplement (CoxeterMatrix.A m) with hf
  set F : Fin m → Fin m → List (Fin m) := fun x y => (f.word x y).toList with hF
  have h0 : ∀ x, F x x = [] := fun x => by simp [hF, f.word_self]
  have hnear : ∀ x y : Fin m, (y.val + 1 = x.val ∨ x.val + 1 = y.val) → Near F x y := by
    intro x y h
    have hxy : x ≠ y := by rintro rfl; omega
    constructor
    · simp only [hF, hf, artinComplement_A_word, if_neg hxy, if_pos h]; rfl
    · simp only [hF, hf, artinComplement_A_word, if_neg hxy.symm, if_pos h.symm]; rfl
  have hfar : ∀ x y : Fin m, x ≠ y → ¬ (y.val + 1 = x.val ∨ x.val + 1 = y.val) → Far F x y := by
    intro x y hxy h
    constructor
    · simp only [hF, hf, artinComplement_A_word, if_neg hxy, if_neg h]; rfl
    · simp only [hF, hf, artinComplement_A_word, if_neg hxy.symm, if_neg (mt Or.symm h)]; rfl
  intro x y z
  by_cases hxy : x = y
  · subst hxy
    refine WordComplement.exists_of_grids (p := F x z) (q := F x z) (r := []) (s := []) ?_ ?_ rfl
    · rw [f.word_self]; exact Grid.nil_left _
    · rw [f.word_self]; exact Grid.nil_left _
  by_cases hxz : x = z
  · subst hxz
    refine WordComplement.exists_of_grids (p := []) (q := []) (r := F x y) (s := []) ?_ ?_ rfl
    · rw [f.word_self]; exact Grid.nil_right _
    · exact Grid.diag h0 _
  by_cases hyz : y = z
  · subst hyz
    refine WordComplement.exists_of_grids (p := []) (q := []) (r := []) (s := F y x) ?_ ?_ rfl
    · exact Grid.diag h0 _
    · rw [f.word_self]; exact Grid.nil_right _
  -- a letter against a word of three letters, where `a` braids with `b` and `c`
  have corner : ∀ a b c : Fin m, Near F a b → Near F a c → Far F b c →
      Grid F [b, a] [c, a] [c, a, b] [b, a, c] ∧ Grid F [b] [c, a] [c, a, b] [b, a] := by
    intro a b c hab hac hbc
    have h₁ : Grid F [b] [c, a] [c, a, b] [b, a] :=
      Grid.hcomp (grid_cell hbc.1 hbc.2) (grid_cell hab.2 hab.1)
    have h₂ : Grid F [a] [a, b] [b] [] :=
      Grid.hcomp (grid_cell (h0 a) (h0 a)) (Grid.nil_left [b])
    have h₃ : Grid F [a, c] [a, b] [b] [c] := Grid.vcomp h₂ (grid_cell hbc.2 hbc.1)
    have h₄ : Grid F [a] [c, a, b] [c, a, b] [c] := Grid.hcomp (grid_cell hac.1 hac.2) h₃
    exact ⟨Grid.vcomp h₁ h₄, h₁⟩
  by_cases h₁ : y.val + 1 = x.val ∨ x.val + 1 = y.val <;>
    by_cases h₂ : z.val + 1 = x.val ∨ x.val + 1 = z.val <;>
      by_cases h₃ : z.val + 1 = y.val ∨ y.val + 1 = z.val
  · omega
  · have a := hnear x y h₁
    have b := hnear x z h₂
    have c := hfar y z hyz h₃
    obtain ⟨g₁, g₂⟩ := corner x y z a b c
    refine WordComplement.exists_of_grids (p := [z, x, y]) (q := [z, x, y])
      (r := [y, x, z]) (s := [x, z, y, x]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact g₁
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact Grid.vcomp (grid_cell b.1 b.2) g₂
  · have a := hnear x y h₁
    have b := hfar x z hxz h₂
    have c := hnear y z h₃
    obtain ⟨g₁, g₂⟩ := corner y x z a.symm c b
    refine WordComplement.exists_of_grids (p := [z, y, x]) (q := [z, y, x])
      (r := [y, z, x, y]) (s := [x, y, z]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact Grid.vcomp (grid_cell c.1 c.2) g₂
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact g₁
  · have a := hnear x y h₁
    have b := hfar x z hxz h₂
    have c := hfar y z hyz h₃
    refine WordComplement.exists_of_grids (p := [z]) (q := [z]) (r := [y, x]) (s := [x, y]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact Grid.vcomp (grid_cell c.1 c.2) (grid_cell b.1 b.2)
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact Grid.vcomp (grid_cell b.1 b.2) (grid_cell c.1 c.2)
  · have a := hfar x y hxy h₁
    have b := hnear x z h₂
    have c := hnear y z h₃
    have g : ∀ u v : Fin m, Far F u v → Near F u z → Near F v z →
        Grid F [u] [z, v] [z, u, v, z] [u, z, v] := fun u v h₁ h₂ h₃ =>
      Grid.hcomp (grid_cell h₂.1 h₂.2) (Grid.vcomp (grid_cell h₁.1 h₁.2) (grid_cell h₃.2 h₃.1))
    refine WordComplement.exists_of_grids (p := [z, y, x, z]) (q := [z, x, y, z])
      (r := [y, z, x]) (s := [x, z, y]) ?_ ?_ ?_
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact g y x a.symm c b
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact g x y a b c
    · have h := f.wordClass_rel y x
      have h₄ : f.word x y = FreeMonoid.of y := a.1
      have h₅ : f.word y x = FreeMonoid.of x := a.2
      rw [h₄, h₅] at h
      have h₆ : ∀ u v : Fin m, FreeMonoid.ofList [z, u, v, z] =
          FreeMonoid.of z * (FreeMonoid.of u * FreeMonoid.of v) * FreeMonoid.of z := fun _ _ => rfl
      rw [h₆, h₆, map_mul, map_mul, h, ← map_mul, ← map_mul]
  · have a := hfar x y hxy h₁
    have b := hnear x z h₂
    have c := hfar y z hyz h₃
    refine WordComplement.exists_of_grids (p := [z, x]) (q := [z, x]) (r := [y]) (s := [x, z]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact Grid.hcomp (grid_cell c.1 c.2) (grid_cell a.2 a.1)
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact grid_cell b.1 b.2
  · have a := hfar x y hxy h₁
    have b := hfar x z hxz h₂
    have c := hnear y z h₃
    refine WordComplement.exists_of_grids (p := [z, y]) (q := [z, y]) (r := [y, z]) (s := [x]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact grid_cell c.1 c.2
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact Grid.hcomp (grid_cell b.1 b.2) (grid_cell a.1 a.2)
  · have a := hfar x y hxy h₁
    have b := hfar x z hxz h₂
    have c := hfar y z hyz h₃
    refine WordComplement.exists_of_grids (p := [z]) (q := [z]) (r := [y]) (s := [x]) ?_ ?_ rfl
    · show Grid F (F x y) (F x z) _ _
      rw [a.1, b.1]
      exact grid_cell c.1 c.2
    · show Grid F (F y x) (F y z) _ _
      rw [a.2, c.1]
      exact grid_cell b.1 b.2

end Published3
