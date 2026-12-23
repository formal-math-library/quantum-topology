/-
The effect of a Kempe move on the sign of a colouring.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass

/-!
# The sign rule for Kempe moves

A Kempe move of two neighbouring pigments on a union `A` of components of their bichrome surface
changes the sign exponent by half the Euler characteristic of `A`, modulo two.

The circles with a third pigment keep their number modulo two, as at every side the move only
retags which of the two pigments it belongs to. The circles of the two pigments inside `A` change
their sign, and their number has the parity of the Euler characteristic of the part of `A` with
the second pigment.

* `GlFoam.Colouring.even_positiveCircleCount_kempe_other`: the circles with a third pigment.
* `GlFoam.Colouring.even_positiveCircleCount_kempe`: the circles of the two pigments.
* `GlFoam.Colouring.eulerChar_kempeClosed`: the Euler characteristics on a union of components.
* `GlFoam.Colouring.even_sign_kempe`: the sign rule.
-/

namespace GlFoam

open Triangulation Foam LinkPoly.FoamEvaluation
open scoped symmDiff

/-- Two disjoint unions of classes of points that differ only in the tag, exchanged on `T`,
correspond by a bijection that keeps the points. -/
theorem exists_retag {β : Type*} (p q p' q' : β → Prop) (T : β → Prop)
    (hp : ∀ s, p' s ↔ (T s ∧ q s) ∨ (¬ T s ∧ p s))
    (hq : ∀ s, q' s ↔ (T s ∧ p s) ∨ (¬ T s ∧ q s)) :
    ∃ ψ : Subtype p ⊕ Subtype q ≃ Subtype p' ⊕ Subtype q',
      ∀ x, Sum.elim Subtype.val Subtype.val (ψ x) = Sum.elim Subtype.val Subtype.val x := by
  classical
  let f : Subtype p ⊕ Subtype q → Subtype p' ⊕ Subtype q' :=
    Sum.elim
      (fun s => if h : T s.1 then Sum.inr ⟨s.1, (hq _).2 (Or.inl ⟨h, s.2⟩)⟩
        else Sum.inl ⟨s.1, (hp _).2 (Or.inr ⟨h, s.2⟩)⟩)
      fun s => if h : T s.1 then Sum.inl ⟨s.1, (hp _).2 (Or.inl ⟨h, s.2⟩)⟩
        else Sum.inr ⟨s.1, (hq _).2 (Or.inr ⟨h, s.2⟩)⟩
  have hval : ∀ x, Sum.elim Subtype.val Subtype.val (f x) =
      Sum.elim Subtype.val Subtype.val x := by
    rintro (s | s) <;> by_cases h : T s.1 <;> simp [f, h]
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hval⟩
  · intro x y h
    have hv := congrArg (Sum.elim Subtype.val Subtype.val) h
    rw [hval, hval] at hv
    rcases x with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rcases y with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hv <;> subst hv <;>
      by_cases hT : T s <;> simp [f, hT] at h ⊢
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · rcases (hp s).1 hs with ⟨hT, h⟩ | ⟨hT, h⟩
      · exact ⟨Sum.inr ⟨s, h⟩, by simp [f, hT]⟩
      · exact ⟨Sum.inl ⟨s, h⟩, by simp [f, hT]⟩
    · rcases (hq s).1 hs with ⟨hT, h⟩ | ⟨hT, h⟩
      · exact ⟨Sum.inl ⟨s, h⟩, by simp [f, hT]⟩
      · exact ⟨Sum.inr ⟨s, h⟩, by simp [f, hT]⟩

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- A point of the edge of a side is a vertex of its triangle. -/
theorem exists_vertex_of_mem_edge {T : ℕ} (vertex : Fin T → Fin 3 → α) {r : Fin T × Fin 3}
    {v : α} (h : v ∈ edge vertex r) : ∃ k, vertex r.1 k = v := by
  rcases Sym2.mem_iff.1 h with rfl | rfl
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The count of a union of two sets of cells from their common cells. -/
theorem card_biUnion_parts {τ β : Type*} [DecidableEq τ] [DecidableEq β] (img : τ → Finset β)
    {X Y A P Q : Finset τ} {o : Finset β} (hA : A = P ∪ Q) (hPX : P ⊆ X) (hQY : Q ⊆ Y)
    (hX : ∀ u ∈ Q, ∀ t ∈ X, ∀ x ∈ img u, x ∈ img t → x ∈ o)
    (hY : ∀ u ∈ P, ∀ t ∈ Y, ∀ x ∈ img u, x ∈ img t → x ∈ o)
    (ho : ∀ x ∈ o, x ∈ P.biUnion img ∧ x ∈ Q.biUnion img) :
    X.biUnion img ∩ A.biUnion img = P.biUnion img ∧
      Y.biUnion img ∩ A.biUnion img = Q.biUnion img ∧
      (A.biUnion img).card + o.card = (P.biUnion img).card + (Q.biUnion img).card := by
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨t, ht, hxt⟩, u, hu | hu, hxu⟩
      · exact ⟨u, hu, hxu⟩
      · exact Finset.mem_biUnion.1 (ho x (hX u hu t ht x hxu hxt)).1
    · rintro ⟨u, hu, hxu⟩
      exact ⟨⟨u, hPX hu, hxu⟩, u, Or.inl hu, hxu⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨t, ht, hxt⟩, u, hu | hu, hxu⟩
      · exact Finset.mem_biUnion.1 (ho x (hY u hu t ht x hxu hxt)).2
      · exact ⟨u, hu, hxu⟩
    · rintro ⟨u, hu, hxu⟩
      exact ⟨⟨u, hQY hu, hxu⟩, u, Or.inr hu, hxu⟩
  · have hinter : P.biUnion img ∩ Q.biUnion img = o := by
      ext x
      refine ⟨fun h => ?_, fun h => Finset.mem_inter.2 (ho x h)⟩
      simp only [Finset.mem_inter, Finset.mem_biUnion] at h
      obtain ⟨⟨u, hu, hxu⟩, t, ht, hxt⟩ := h
      exact hY u hu t (hQY ht) x hxu hxt
    rw [Finset.union_biUnion, ← hinter]
    exact Finset.card_union_add_card_inter _ _

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F) {i j a b : Fin N}

/-! ### Classes of circle sides -/

/-- The number of circles formed by a class `P` of circle sides. -/
noncomputable def circleClassCard (i j : Fin N) (P : F.Side → Prop) : ℕ :=
  Nat.card (Quot fun x y : {s // c.IsCircleSide i j s ∧ P s} =>
    ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1)

/-- The class `P` holds at both or neither of two successive circle sides. -/
def IsSuccInvariant (i j : Fin N) (P : F.Side → Prop) : Prop :=
  ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    head F.vertex s' = tail F.vertex s → (P s ↔ P s')

/-- The positive sides are such a class. -/
theorem isSuccInvariant_positive (hF : F.IsClosed) :
    c.IsSuccInvariant i j (c.IsPositiveSide i j) :=
  (c.circlesLocal hF i j).positive

/-- Positive circles are the circles of the class of positive sides. -/
theorem positiveCircleCount_eq_classCard (hF : F.IsClosed) :
    c.positiveCircleCount i j =
      c.circleClassCard i j (c.IsPositiveSide i j) := by
  have hL := c.circlesLocal hF i j
  obtain ⟨σ, hσ⟩ := c.exists_circleSucc _ hL.tail_inj hL.step hL.positive
  rw [c.positiveCircleCount_eq_card_cycles hL.head_inj hL.tail_inj σ hσ]
  exact (c.card_quot_meet_circleSides _ hL.head_inj hL.tail_inj σ hσ).symm

/-- An empty class has no circles. -/
theorem circleClassCard_false : c.circleClassCard i j (fun _ => False) = 0 := by
  have : IsEmpty (Quot fun x y : {s // c.IsCircleSide i j s ∧ False} =>
      ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) :=
    ⟨fun q => Quot.inductionOn q fun x => x.2.2.elim⟩
  exact Nat.card_of_isEmpty

/-- If two disjoint unions of classes of circle sides, of any colourings and pairs of pigments,
differ only in the tags, the four classes have together an even number of circles. -/
theorem even_circleClassCard_retag (hF : F.IsClosed) (c₁ c₂ c₃ c₄ : Colouring N F)
    {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : Fin N} {P₁ P₂ P₃ P₄ : F.Side → Prop}
    (h₁ : c₁.IsSuccInvariant i₁ j₁ P₁) (h₂ : c₂.IsSuccInvariant i₂ j₂ P₂)
    (h₃ : c₃.IsSuccInvariant i₃ j₃ P₃) (h₄ : c₄.IsSuccInvariant i₄ j₄ P₄) (T : F.Side → Prop)
    (hp : ∀ s, (c₃.IsCircleSide i₃ j₃ s ∧ P₃ s) ↔
      (T s ∧ c₂.IsCircleSide i₂ j₂ s ∧ P₂ s) ∨ (¬ T s ∧ c₁.IsCircleSide i₁ j₁ s ∧ P₁ s))
    (hq : ∀ s, (c₄.IsCircleSide i₄ j₄ s ∧ P₄ s) ↔
      (T s ∧ c₁.IsCircleSide i₁ j₁ s ∧ P₁ s) ∨ (¬ T s ∧ c₂.IsCircleSide i₂ j₂ s ∧ P₂ s)) :
    Even (c₁.circleClassCard i₁ j₁ P₁ + c₂.circleClassCard i₂ j₂ P₂ +
      c₃.circleClassCard i₃ j₃ P₃ + c₄.circleClassCard i₄ j₄ P₄) := by
  have L₁ := c₁.circlesLocal hF i₁ j₁
  have L₂ := c₂.circlesLocal hF i₂ j₂
  have L₃ := c₃.circlesLocal hF i₃ j₃
  have L₄ := c₄.circlesLocal hF i₄ j₄
  obtain ⟨σ₁, e₁⟩ := c₁.exists_circleSucc P₁ L₁.tail_inj L₁.step h₁
  obtain ⟨σ₂, e₂⟩ := c₂.exists_circleSucc P₂ L₂.tail_inj L₂.step h₂
  obtain ⟨σ₃, e₃⟩ := c₃.exists_circleSucc P₃ L₃.tail_inj L₃.step h₃
  obtain ⟨σ₄, e₄⟩ := c₄.exists_circleSucc P₄ L₄.tail_inj L₄.step h₄
  obtain ⟨ψ, hψ⟩ := exists_retag (fun s => c₁.IsCircleSide i₁ j₁ s ∧ P₁ s)
    (fun s => c₂.IsCircleSide i₂ j₂ s ∧ P₂ s) (fun s => c₃.IsCircleSide i₃ j₃ s ∧ P₃ s)
    (fun s => c₄.IsCircleSide i₄ j₄ s ∧ P₄ s) T hp hq
  unfold circleClassCard
  rw [c₁.card_quot_meet_circleSides P₁ L₁.head_inj L₁.tail_inj σ₁ e₁,
    c₂.card_quot_meet_circleSides P₂ L₂.head_inj L₂.tail_inj σ₂ e₂,
    c₃.card_quot_meet_circleSides P₃ L₃.head_inj L₃.tail_inj σ₃ e₃,
    c₄.card_quot_meet_circleSides P₄ L₄.head_inj L₄.tail_inj σ₄ e₄]
  exact even_card_cycles_of_sum_equiv σ₁ σ₂ σ₃ σ₄
    (fun x => tail F.vertex x.1) (fun x => head F.vertex x.1)
    (fun x => tail F.vertex x.1) (fun x => head F.vertex x.1)
    (fun x => tail F.vertex x.1) (fun x => head F.vertex x.1)
    (fun x => tail F.vertex x.1) (fun x => head F.vertex x.1)
    (fun x y h => Subtype.ext (L₁.tail_inj _ _ x.2.1 y.2.1 h))
    (fun x y h => Subtype.ext (L₂.tail_inj _ _ x.2.1 y.2.1 h))
    (fun x y h => Subtype.ext (L₃.tail_inj _ _ x.2.1 y.2.1 h))
    (fun x y h => Subtype.ext (L₄.tail_inj _ _ x.2.1 y.2.1 h))
    e₁ e₂ e₃ e₄ ψ
    (fun x => by
      have h := congrArg (tail F.vertex) (hψ x)
      generalize ψ x = y at h
      rcases x with u | u <;> rcases y with v | v <;> simpa using h)
    (fun x => by
      have h := congrArg (head F.vertex) (hψ x)
      generalize ψ x = y at h
      rcases x with u | u <;> rcases y with v | v <;> simpa using h)

/-! ### Circle sides and a union of components -/

variable {c} {A : Finset (Fin F.numTriangles)}

/-- A bichrome triangle with a point in common with a triangle of `A` lies in `A`. -/
theorem IsKempeClosed.mem_of_point (hA : c.IsKempeClosed a b A) {r r' : F.Side} {v : α}
    (hr : r.1 ∈ A) (hr' : r'.1 ∈ c.bichrome a b) (h : v ∈ edge F.vertex r)
    (h' : v ∈ edge F.vertex r') : r'.1 ∈ A := by
  obtain ⟨k, hk⟩ := exists_vertex_of_mem_edge F.vertex h'
  obtain ⟨l, hl⟩ := exists_vertex_of_mem_edge F.vertex h
  exact hA.2 _ hr _ hr' k l (hk.trans hl.symm)

variable (c) in
/-- The circle side `s` lies in `A`: so does its first thin facet. -/
def IsCircleSideIn (A : Finset (Fin F.numTriangles)) (s : F.Side) : Prop := (F.prev s).1 ∈ A

/-- The two thin sides along a circle side are bichrome. -/
theorem thin_mem_bichrome {s : F.Side} (hs : c.IsCircleSide a b s) :
    (F.prev s).1 ∈ c.bichrome a b ∧ (F.prev (F.prev s)).1 ∈ c.bichrome a b := by
  obtain ⟨-, -, h⟩ := c.pigments_of_circleSide hs
  rw [mem_bichrome, mem_bichrome]
  tauto

/-- A point of a circle side is one of both its thin sides. -/
theorem mem_edge_thin {s : F.Side} (hs : c.IsCircleSide a b s) {v : α}
    (hv : v ∈ edge F.vertex s) :
    v ∈ edge F.vertex (F.prev s) ∧ v ∈ edge F.vertex (F.prev (F.prev s)) := by
  rw [edge_prev (isBinding_prev hs.1.1), edge_prev hs.1.1]
  exact ⟨hv, hv⟩

/-- The two thin sides of a circle side lie both in `A` or both outside. -/
theorem IsKempeClosed.prev_prev_mem_iff (hA : c.IsKempeClosed a b A) {s : F.Side}
    (hs : c.IsCircleSide a b s) : (F.prev (F.prev s)).1 ∈ A ↔ (F.prev s).1 ∈ A := by
  obtain ⟨h1, h2⟩ := thin_mem_bichrome hs
  obtain ⟨m1, m2⟩ := mem_edge_thin hs (Sym2.mem_mk_left (tail F.vertex s) (head F.vertex s))
  exact ⟨fun h => hA.mem_of_point h h1 m2 m1, fun h => hA.mem_of_point h h2 m1 m2⟩

/-- The circle sides in `A` are a class closed under succession. -/
theorem IsKempeClosed.isSuccInvariant (hA : c.IsKempeClosed a b A) :
    c.IsSuccInvariant a b (IsCircleSideIn A) := by
  intro s s' hs hs' h
  have m1 := (mem_edge_thin hs (Sym2.mem_mk_left (tail F.vertex s) (head F.vertex s))).1
  have m2 := (mem_edge_thin hs' (Sym2.mem_mk_right (tail F.vertex s') (head F.vertex s'))).1
  rw [h] at m2
  exact ⟨fun e => hA.mem_of_point e (thin_mem_bichrome hs').1 m1 m2,
    fun e => hA.mem_of_point e (thin_mem_bichrome hs).1 m2 m1⟩

/-! ### The positive circles after a move -/

variable (c) in
/-- A side is on a positive circle when the pigments sit on the thin facets in the right order. -/
theorem isCircleSide_and_isPositiveSide (x k : Fin N) (s : F.Side) :
    (c.IsCircleSide x k s ∧ c.IsPositiveSide x k s) ↔
      IsThick F.vertex F.prev s ∧
        x ∈ c.pigments (F.prev (F.prev s)).1 ∧ k ∈ c.pigments (F.prev s).1 := by
  simp only [IsCircleSide, IsPositiveSide]
  tauto

/-- The pigment `a` after a move, by cases. -/
theorem mem_kempe_left_iff (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    a ∈ (c.kempe hA).pigments t ↔
      (t ∈ A ∧ b ∈ c.pigments t) ∨ (t ∉ A ∧ a ∈ c.pigments t) := by
  rw [pigments_kempe]
  split_ifs with h <;> simp [h, Finset.mem_map_equiv, Equiv.symm_swap]

/-- The pigment `b` after a move, by cases. -/
theorem mem_kempe_right_iff (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    b ∈ (c.kempe hA).pigments t ↔
      (t ∈ A ∧ a ∈ c.pigments t) ∨ (t ∉ A ∧ b ∈ c.pigments t) := by
  rw [pigments_kempe]
  split_ifs with h <;> simp [h, Finset.mem_map_equiv, Equiv.symm_swap]

/-- **Lemma 2.7 of Robert and Wagner.**  A Kempe move of `a` and `b` keeps the number of positive
circles of types `(a, k)` and `(b, k)` modulo two, and so for the types `(k, a)` and `(k, b)`. -/
theorem even_positiveCircleCount_kempe_other (hF : F.IsClosed) (hA : c.IsKempeClosed a b A)
    {k : Fin N} (hka : k ≠ a) (hkb : k ≠ b) :
    Even (c.positiveCircleCount a k + c.positiveCircleCount b k +
        (c.kempe hA).positiveCircleCount a k + (c.kempe hA).positiveCircleCount b k) ∧
      Even (c.positiveCircleCount k a + c.positiveCircleCount k b +
        (c.kempe hA).positiveCircleCount k a + (c.kempe hA).positiveCircleCount k b) := by
  simp only [positiveCircleCount_eq_classCard _ hF]
  constructor
  · refine even_circleClassCard_retag hF c c _ _ (c.isSuccInvariant_positive hF)
      (c.isSuccInvariant_positive hF) (isSuccInvariant_positive _ hF)
      (isSuccInvariant_positive _ hF) (fun s => (F.prev (F.prev s)).1 ∈ A)
      (fun s => ?_) fun s => ?_ <;>
    · simp only [isCircleSide_and_isPositiveSide, mem_kempe_left_iff, mem_kempe_right_iff,
        mem_pigments_kempe_of_ne hA hka hkb]
      tauto
  · refine even_circleClassCard_retag hF c c _ _ (c.isSuccInvariant_positive hF)
      (c.isSuccInvariant_positive hF) (isSuccInvariant_positive _ hF)
      (isSuccInvariant_positive _ hF) (fun s => (F.prev s).1 ∈ A) (fun s => ?_) fun s => ?_ <;>
    · simp only [isCircleSide_and_isPositiveSide, mem_kempe_left_iff, mem_kempe_right_iff,
        mem_pigments_kempe_of_ne hA hka hkb]
      tauto

/-- The circle sides of the moved pair are unchanged. -/
theorem isCircleSide_kempe (hA : c.IsKempeClosed a b A) (s : F.Side) :
    (c.kempe hA).IsCircleSide a b s ↔ c.IsCircleSide a b s := by
  by_cases hs : IsThick F.vertex F.prev s
  swap
  · exact iff_of_false (fun h => hs h.1) fun h => hs h.1
  have key : (F.prev s).1 ∈ c.bichrome a b → (F.prev (F.prev s)).1 ∈ c.bichrome a b →
      ((F.prev (F.prev s)).1 ∈ A ↔ (F.prev s).1 ∈ A) := by
    intro h1 h2
    have m : tail F.vertex s ∈ edge F.vertex (F.prev s) ∧
        tail F.vertex s ∈ edge F.vertex (F.prev (F.prev s)) := by
      rw [edge_prev (isBinding_prev hs.1), edge_prev hs.1]
      exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    exact ⟨fun h => hA.mem_of_point h h1 m.2 m.1, fun h => hA.mem_of_point h h2 m.1 m.2⟩
  have body : (F.prev s).1 ∈ c.bichrome a b → (F.prev (F.prev s)).1 ∈ c.bichrome a b →
      ((c.kempe hA).IsCircleSide a b s ↔ c.IsCircleSide a b s) := by
    intro h1 h2
    have := key h1 h2
    simp only [IsCircleSide, mem_kempe_left_iff, mem_kempe_right_iff]
    tauto
  constructor
  · intro h
    have h' := thin_mem_bichrome h
    rw [bichrome_kempe] at h'
    exact (body h'.1 h'.2).1 h
  · intro h
    exact (body (thin_mem_bichrome h).1 (thin_mem_bichrome h).2).2 h

variable (c) in
/-- The class of all circle sides in `A` has the circles inside `A`. -/
theorem classCard_in_emod_two (hF : F.IsClosed) (hA : c.IsKempeClosed a b A) :
    eulerChar F.vertex (A.filter fun t => a ∈ c.pigments t) % 2 =
      (c.circleClassCard a b (IsCircleSideIn A) : ℤ) % 2 := by
  have hL := c.circlesLocal hF a b
  obtain ⟨σ, hσ⟩ := c.exists_circleSucc _ hL.tail_inj hL.step hA.isSuccInvariant
  rw [circleClassCard, c.card_quot_meet_circleSides _ hL.head_inj hL.tail_inj σ hσ]
  exact c.eulerChar_kempePart_emod_two hF hA σ hσ

/-- The move turns over the circles in `A` and no others. -/
theorem even_positiveCircleCount_kempe (hF : F.IsClosed) (hA : c.IsKempeClosed a b A) :
    Even (c.positiveCircleCount a b +
      (c.kempe hA).positiveCircleCount a b +
      c.circleClassCard a b (IsCircleSideIn A)) := by
  let pos := c.IsPositiveSide a b
  let I : F.Side → Prop := IsCircleSideIn A
  have hpos : c.IsSuccInvariant a b pos := c.isSuccInvariant_positive hF
  have hI : c.IsSuccInvariant a b I := hA.isSuccInvariant
  have h0 : ∀ d : Colouring N F, d.IsSuccInvariant a b fun _ => False :=
    fun _ _ _ _ _ _ => Iff.rfl
  have hP1 : c.IsSuccInvariant a b fun s => pos s ∧ I s :=
    fun s s' h h' e => and_congr (hpos s s' h h' e) (hI s s' h h' e)
  have hP2 : c.IsSuccInvariant a b fun s => pos s ∧ ¬ I s :=
    fun s s' h h' e => and_congr (hpos s s' h h' e) (not_congr (hI s s' h h' e))
  have hP3 : c.IsSuccInvariant a b fun s => ¬ pos s ∧ I s :=
    fun s s' h h' e => and_congr (not_congr (hpos s s' h h' e)) (hI s s' h h' e)
  have hd : ∀ s, ((c.kempe hA).IsCircleSide a b s ∧
      (c.kempe hA).IsPositiveSide a b s) ↔
      c.IsCircleSide a b s ∧ ((¬ pos s ∧ I s) ∨ (pos s ∧ ¬ I s)) := by
    intro s
    rw [isCircleSide_kempe]
    refine and_congr_right fun hs => ?_
    have hswap := c.isPositiveSide_swap_iff_not hs
    have hn := hA.prev_prev_mem_iff hs
    simp only [pos, I, IsCircleSideIn, IsPositiveSide] at hswap ⊢
    simp only [mem_kempe_left_iff, mem_kempe_right_iff] at hswap ⊢
    tauto
  have E1 := even_circleClassCard_retag hF c c c c hP1 hP2 hpos (h0 c) (fun s => ¬ I s)
    (fun s => by tauto) fun s => by tauto
  have E2 := even_circleClassCard_retag hF c c c c hP1 hP3 hI (h0 c) (fun s => ¬ pos s)
    (fun s => by tauto) fun s => by tauto
  have E3 := even_circleClassCard_retag hF c c (c.kempe hA) c hP2 hP3
    (isSuccInvariant_positive _ hF) (h0 c) I
    (fun s => (hd s).trans (by tauto)) fun s => by tauto
  simp only [circleClassCard_false] at E1 E2 E3
  rw [positiveCircleCount_eq_classCard _ hF, positiveCircleCount_eq_classCard _ hF]
  rw [Nat.even_iff] at E1 E2 E3 ⊢
  simp only [pos, I] at E1 E2 E3
  omega

/-- A point which a triangle of `A` shares with a triangle of another part lies on a circle in
`A`, and is the end of a circle side there. -/
theorem exists_circleSideIn_of_vertex (hF : F.IsClosed) (hA : c.IsKempeClosed a b A)
    {r r' : F.Side} (hr : r.1 ∈ A) (hr' : a ∈ c.pigments r'.1 ∨ b ∈ c.pigments r'.1)
    (hne : ¬((a ∈ c.pigments r.1 ↔ a ∈ c.pigments r'.1) ∧
      (b ∈ c.pigments r.1 ↔ b ∈ c.pigments r'.1)))
    (hv : tail F.vertex r = tail F.vertex r') :
    ∃ d, c.IsCircleSide a b d ∧ IsCircleSideIn A d ∧ tail F.vertex d = tail F.vertex r := by
  have hab := (mem_bichrome c a b).1 (hA.1 hr)
  obtain ⟨d, hd, he⟩ : ∃ d, c.IsCircleSide a b d ∧
      (tail F.vertex d = tail F.vertex r ∨ head F.vertex d = tail F.vertex r) := by
    by_cases hbi : r'.1 ∈ c.bichrome a b
    · have hbi' := (mem_bichrome c a b).1 hbi
      have hw : ∀ t, c.indicator a t - c.indicator b t ≠ 0 ↔
          ¬ (a ∈ c.pigments t ↔ b ∈ c.pigments t) := fun t => by
        rw [← mem_bichrome, ← pairWeight_ne_zero]; rfl
      by_cases ha : a ∈ c.pigments r.1
      · exact c.exists_circleSide_of_vertex hF (c.isUnitCycle_sub a b)
          (fun t => a ∈ c.pigments t) (fun t ht => by have := (hw t).1 ht; tauto)
          (fun t t' _ _ h h' e => h' (e.1.1 h)) ((hw _).2 hab) ((hw _).2 hbi') ha
          (by tauto) hv
      · exact c.exists_circleSide_of_vertex hF (c.isUnitCycle_sub a b)
          (fun t => b ∈ c.pigments t) (fun t ht => by have := (hw t).1 ht; tauto)
          (fun t t' _ _ h h' e => h' (e.2.1 h)) ((hw _).2 hab) ((hw _).2 hbi') (by tauto)
          (by tauto) hv
    · rw [mem_bichrome, not_not] at hbi
      have hi : ∀ x t, c.indicator x t ≠ 0 ↔ x ∈ c.pigments t := fun x t => by simp [indicator]
      by_cases ha : a ∈ c.pigments r.1
      · exact c.exists_circleSide_of_vertex hF (c.isUnitCycle_indicator a)
          (fun t => b ∉ c.pigments t) (fun t ht => Or.inl ((hi a t).1 ht))
          (fun t t' _ _ h h' e => h' fun hb => h (e.2.2 hb)) ((hi a _).2 ha)
          ((hi a _).2 (by tauto)) (by tauto) (by tauto) hv
      · exact c.exists_circleSide_of_vertex hF (c.isUnitCycle_indicator b)
          (fun t => a ∉ c.pigments t) (fun t ht => Or.inr ((hi b t).1 ht))
          (fun t t' _ _ h h' e => h' fun hb => h (e.1.2 hb)) ((hi b _).2 (by tauto))
          ((hi b _).2 (by tauto)) ha (by tauto) hv
  have inA : ∀ x, c.IsCircleSide a b x → tail F.vertex r ∈ edge F.vertex x →
      IsCircleSideIn A x := fun x hx hm =>
    hA.mem_of_point hr (thin_mem_bichrome hx).1 (Sym2.mem_mk_left _ _) (mem_edge_thin hx hm).1
  rcases he with he | he
  · exact ⟨d, hd, inA d hd (he ▸ Sym2.mem_mk_left _ _), he⟩
  · obtain ⟨d', hd', h'⟩ := c.exists_circleSide_pred hF hd
    exact ⟨d', hd', inA d' hd' (h'.trans he ▸ Sym2.mem_mk_left _ _), h'.trans he⟩

/-- An edge which a triangle of `A` shares with a triangle of another part carries a circle side
in `A`. -/
theorem exists_circleSideIn_of_edge (hF : F.IsClosed) (hA : c.IsKempeClosed a b A)
    {r r' : F.Side} (hr : r.1 ∈ A) (hr' : a ∈ c.pigments r'.1 ∨ b ∈ c.pigments r'.1)
    (hne : ¬((a ∈ c.pigments r.1 ↔ a ∈ c.pigments r'.1) ∧
      (b ∈ c.pigments r.1 ↔ b ∈ c.pigments r'.1)))
    (he : edge F.vertex r' = edge F.vertex r) :
    ∃ d, c.IsCircleSide a b d ∧ IsCircleSideIn A d ∧ edge F.vertex d = edge F.vertex r := by
  have hab := (mem_bichrome c a b).1 (hA.1 hr)
  obtain ⟨d, hd, hde⟩ := c.exists_circleSide_of_edge hF he (by tauto) hr' hne
  refine ⟨d, hd, hA.mem_of_point hr (thin_mem_bichrome hd).1
    (Sym2.mem_mk_left (tail F.vertex r) (head F.vertex r)) ?_, hde⟩
  rw [edge_prev hd.1.1, hde]
  exact Sym2.mem_mk_left _ _

/-- Along a circle side in `A` lie sides of both parts of `A`. -/
theorem exists_parts_of_circleSideIn (hA : c.IsKempeClosed a b A) {d : F.Side}
    (hd : c.IsCircleSide a b d) (hin : IsCircleSideIn A d) :
    ∃ u v : F.Side, edge F.vertex u = edge F.vertex d ∧ edge F.vertex v = edge F.vertex d ∧
      u.1 ∈ A.filter (fun t => a ∈ c.pigments t) ∧
      v.1 ∈ A.filter (fun t => a ∉ c.pigments t) := by
  obtain ⟨u, v, eu, ev, hu, hv, -⟩ := c.mem_parts_of_circleSide hd
  simp only [only, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have near : ∀ x : F.Side, edge F.vertex x = edge F.vertex d → x.1 ∈ c.bichrome a b →
      x.1 ∈ A := fun x ex hx => by
    refine hA.mem_of_point hin hx (v := tail F.vertex d) ?_ (ex ▸ Sym2.mem_mk_left _ _)
    exact (mem_edge_thin hd (Sym2.mem_mk_left _ _)).1
  exact ⟨u, v, eu, ev,
    Finset.mem_filter.2 ⟨near u eu ((mem_bichrome c a b).2 (by tauto)), hu.1⟩,
    Finset.mem_filter.2 ⟨near v ev ((mem_bichrome c a b).2 (by tauto)), hv.2⟩⟩

/-- **The Euler characteristics on a union of components.**  The two parts of `A` are glued along
circles, and exchanging the two pigments there exchanges the parts in the monochrome surfaces. -/
theorem eulerChar_kempeClosed (hF : F.IsClosed) (hA : c.IsKempeClosed a b A) :
    eulerChar F.vertex A = eulerChar F.vertex (A.filter fun t => a ∈ c.pigments t) +
        eulerChar F.vertex (A.filter fun t => a ∉ c.pigments t) ∧
      eulerChar F.vertex ((c.kempe hA).monochrome a) = eulerChar F.vertex (c.monochrome a) +
        eulerChar F.vertex (A.filter fun t => a ∉ c.pigments t) -
        eulerChar F.vertex (A.filter fun t => a ∈ c.pigments t) := by
  classical
  let O : Finset F.Side := Finset.univ.filter fun d => c.IsCircleSide a b d ∧ IsCircleSideIn A d
  let P := A.filter fun t => a ∈ c.pigments t
  let Q := A.filter fun t => a ∉ c.pigments t
  have hPQ : A = P ∪ Q := (Finset.filter_union_filter_not_eq _ _).symm
  have hPX : P ⊆ c.monochrome a := fun t ht => by
    simpa [monochrome] using (Finset.mem_filter.1 ht).2
  have hQY : Q ⊆ c.monochrome b := fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    have := (mem_bichrome c a b).1 (hA.1 h1)
    simp only [monochrome, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hXmem : ∀ {u t}, u ∈ Q → t ∈ c.monochrome a → u ∈ A ∧
      (a ∈ c.pigments t ∨ b ∈ c.pigments t) ∧
      ¬((a ∈ c.pigments u ↔ a ∈ c.pigments t) ∧ (b ∈ c.pigments u ↔ b ∈ c.pigments t)) := by
    intro u t hu ht
    simp only [monochrome, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨h1, Or.inl ht, fun e => h2 (e.1.2 ht)⟩
  have hYmem : ∀ {u t}, u ∈ P → t ∈ c.monochrome b → u ∈ A ∧
      (a ∈ c.pigments t ∨ b ∈ c.pigments t) ∧
      ¬((a ∈ c.pigments u ↔ a ∈ c.pigments t) ∧ (b ∈ c.pigments u ↔ b ∈ c.pigments t)) := by
    intro u t hu ht
    simp only [monochrome, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have := (mem_bichrome c a b).1 (hA.1 h1)
    exact ⟨h1, Or.inr ht, fun e => by tauto⟩
  have vtx : ∀ {u t : Fin F.numTriangles} {x : α}, u ∈ A →
      (a ∈ c.pigments t ∨ b ∈ c.pigments t) →
      ¬((a ∈ c.pigments u ↔ a ∈ c.pigments t) ∧ (b ∈ c.pigments u ↔ b ∈ c.pigments t)) →
      x ∈ triVertices F.vertex u → x ∈ triVertices F.vertex t →
      x ∈ O.image fun d => tail F.vertex d := by
    intro u t x hu ht hne hxu hxt
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hxu
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hxt
    obtain ⟨d, h1, h2, h3⟩ := exists_circleSideIn_of_vertex hF hA (r := (u, k)) (r' := (t, l))
      hu ht hne (hk.trans hl.symm)
    exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, h3.trans hk⟩
  have edg : ∀ {u t : Fin F.numTriangles} {x : Sym2 α}, u ∈ A →
      (a ∈ c.pigments t ∨ b ∈ c.pigments t) →
      ¬((a ∈ c.pigments u ↔ a ∈ c.pigments t) ∧ (b ∈ c.pigments u ↔ b ∈ c.pigments t)) →
      x ∈ triEdges F.vertex u → x ∈ triEdges F.vertex t →
      x ∈ O.image fun d => edge F.vertex d := by
    intro u t x hu ht hne hxu hxt
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hxu
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hxt
    obtain ⟨d, h1, h2, h3⟩ := exists_circleSideIn_of_edge hF hA (r := (u, k)) (r' := (t, l))
      hu ht hne (hl.trans hk.symm)
    exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, h3.trans hk⟩
  have onV : ∀ x ∈ O.image (fun d => tail F.vertex d),
      x ∈ P.biUnion (triVertices F.vertex) ∧ x ∈ Q.biUnion (triVertices F.vertex) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hd1, hd2⟩ := (Finset.mem_filter.1 hd).2
    obtain ⟨u, v, eu, ev, hu, hv⟩ := exists_parts_of_circleSideIn hA hd1 hd2
    have : ∀ r : F.Side, edge F.vertex r = edge F.vertex d →
        tail F.vertex d ∈ triVertices F.vertex r.1 := fun r er => by
      obtain ⟨k, hk⟩ := exists_vertex_of_mem_edge F.vertex (r := r)
        (v := tail F.vertex d) (by rw [er]; exact Sym2.mem_mk_left _ _)
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
    exact ⟨Finset.mem_biUnion.2 ⟨_, hu, this u eu⟩, Finset.mem_biUnion.2 ⟨_, hv, this v ev⟩⟩
  have onE : ∀ x ∈ O.image (fun d => edge F.vertex d),
      x ∈ P.biUnion (triEdges F.vertex) ∧ x ∈ Q.biUnion (triEdges F.vertex) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hd1, hd2⟩ := (Finset.mem_filter.1 hd).2
    obtain ⟨u, v, eu, ev, hu, hv⟩ := exists_parts_of_circleSideIn hA hd1 hd2
    exact ⟨Finset.mem_biUnion.2 ⟨_, hu, Finset.mem_image.2 ⟨u.2, Finset.mem_univ _, eu⟩⟩,
      Finset.mem_biUnion.2 ⟨_, hv, Finset.mem_image.2 ⟨v.2, Finset.mem_univ _, ev⟩⟩⟩
  obtain ⟨v1, v2, v3⟩ := card_biUnion_parts (triVertices F.vertex) hPQ hPX hQY
    (fun u hu t ht x h h' => vtx (hXmem hu ht).1 (hXmem hu ht).2.1 (hXmem hu ht).2.2 h h')
    (fun u hu t ht x h h' => vtx (hYmem hu ht).1 (hYmem hu ht).2.1 (hYmem hu ht).2.2 h h') onV
  obtain ⟨e1, e2, e3⟩ := card_biUnion_parts (triEdges F.vertex) hPQ hPX hQY
    (fun u hu t ht x h h' => edg (hXmem hu ht).1 (hXmem hu ht).2.1 (hXmem hu ht).2.2 h h')
    (fun u hu t ht x h h' => edg (hYmem hu ht).1 (hYmem hu ht).2.1 (hYmem hu ht).2.2 h h') onE
  obtain ⟨f1, f2, f3⟩ := card_biUnion_parts (singleton : _ → Finset (Fin F.numTriangles))
    (o := ∅) hPQ hPX hQY
    (fun u hu t ht x h h' => by
      obtain rfl : u = t := (Finset.mem_singleton.1 h).symm.trans (Finset.mem_singleton.1 h')
      exact absurd ⟨Iff.rfl, Iff.rfl⟩ (hXmem hu ht).2.2)
    (fun u hu t ht x h h' => by
      obtain rfl : u = t := (Finset.mem_singleton.1 h).symm.trans (Finset.mem_singleton.1 h')
      exact absurd ⟨Iff.rfl, Iff.rfl⟩ (hYmem hu ht).2.2)
    (fun x hx => absurd hx (Finset.notMem_empty x))
  have hO : (O.image fun d => tail F.vertex d).card = (O.image fun d => edge F.vertex d).card := by
    rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro d hd d' hd' e
      obtain ⟨q, -, hq⟩ := Foam.existsUnique_thick (Finset.mem_filter.1 hd).2.1.1.1
      exact (hq d ⟨(Finset.mem_filter.1 hd).2.1.1, rfl⟩).trans
        (hq d' ⟨(Finset.mem_filter.1 hd').2.1.1, e.symm⟩).symm
    · intro d hd d' hd' e
      exact (c.circlesLocal hF a b).tail_inj d d' (Finset.mem_filter.1 hd).2.1
        (Finset.mem_filter.1 hd').2.1 e
  have hm : (c.kempe hA).monochrome a = c.monochrome a ∆ A := by
    ext t
    simp only [monochrome, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_pigments_kempe_left hA t]
    tauto
  have hS : c.monochrome a ∆ c.bichrome a b = c.monochrome b := by
    ext t
    simp only [Finset.mem_symmDiff, mem_bichrome, monochrome, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  rw [Finset.card_empty, add_zero] at f3
  refine ⟨?_, ?_⟩
  · simp only [eulerChar_eq_biUnion]
    simp only [P, Q] at v3 e3 f3
    omega
  · rw [hm, eulerChar_symmDiff F.vertex _ hA.1 hA.2]
    simp only [eulerShift, hS, v1, v2, e1, e2, f1, f2, eulerChar_eq_biUnion]
    ring

/-! ### The sign rule -/

/-- A sum over ordered pairs of something that vanishes away from `a` and `b` has, modulo two,
the value at `(a, b)`, if the values with each third index add up to something even. -/
theorem even_sum_pairs (g : Fin N → Fin N → ℤ) (hab : a < b)
    (hside : ∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k))
    (h0 : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → g i j = 0)
    (hk : ∀ k, k ≠ a → k ≠ b → (a < k → Even (g a k + g b k)) ∧ (k < a → Even (g k a + g k b))) :
    Even ((∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), g p.1 p.2) - g a b) := by
  classical
  have split : ∀ i j, (if i < j then g i j else 0) =
      (if i = a then (if a < j then g a j else 0) else 0) +
        (if i = b then (if b < j then g b j else 0) else 0) +
        (if j = a then (if i ≠ b ∧ i < a then g i a else 0) else 0) +
        (if j = b then (if i ≠ a ∧ i < b then g i b else 0) else 0) := by
    intro i j
    by_cases hia : i = a
    · subst hia
      simp [hab.ne]
    by_cases hib : i = b
    · subst hib
      simp [hab.ne']
    by_cases hja : j = a
    · subst hja
      simp [hia, hib, hab.ne]
    by_cases hjb : j = b
    · subst hjb
      simp [hia, hib, hja]
    simp [hia, hib, hja, hjb, h0 i j hia hib hja hjb]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j =>
      if i = a then (if a < j then g a j else 0) else 0),
    Finset.sum_comm (f := fun i j => if i = b then (if b < j then g b j else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hgab : g a b = ∑ k, if k = b then g a b else 0 := by simp
  rw [hgab, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun k _ => ?_
  by_cases hka : k = a
  · subst hka
    simp [hab.ne, hab.asymm]
  by_cases hkb : k = b
  · subst hkb
    simp [hab, hab.asymm]
  have hs := hside k hka hkb
  obtain ⟨h1, h2⟩ := hk k hka hkb
  simp only [hka, hkb, ne_eq, not_false_eq_true, true_and, if_false, sub_zero]
  rcases lt_or_gt_of_ne hka with h | h
  · have hkb' : k < b := lt_trans h hab
    simp only [h.asymm, hkb'.asymm, h, hkb', if_true, if_false, zero_add]
    exact h2 h
  · have hbk : b < k := hs.1 h
    simp only [h, hbk, h.asymm, hbk.asymm, if_true, if_false, add_zero]
    exact h1 h

/-- **The sign rule.**  A Kempe move of neighbouring pigments on `A` changes the sign exponent by
half the Euler characteristic of `A`, modulo two. -/
theorem even_sign_kempe (hF : F.IsClosed) (hab : a < b)
    (hside : ∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k)) (hA : c.IsKempeClosed a b A) :
    Even ((c.kempe hA).sign - c.sign - eulerChar F.vertex A / 2) := by
  classical
  set d := c.kempe hA with hd
  have hsucc : (b : ℕ) = a + 1 := by
    by_contra hne
    have hlt : (a : ℕ) + 1 < b := by have := Fin.lt_def.1 hab; omega
    have := hside ⟨a + 1, lt_trans hlt b.2⟩
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at this
    omega
  let th : Colouring N F → Fin N → Fin N → ℤ :=
    fun e i j => (e.positiveCircleCount i j : ℤ)
  let x : Colouring N F → Fin N → ℤ := fun e i => eulerChar F.vertex (e.monochrome i) / 2
  -- the circles
  have hθ : Even ((∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (th d p.1 p.2 - th c p.1 p.2)) - (th d a b - th c a b)) := by
    refine even_sum_pairs (fun i j => th d i j - th c i j) hab hside (fun i j hia hib hja hjb => ?_)
      fun k hka hkb => ?_
    · have h1 : d.IsCircleSide i j = c.IsCircleSide i j := by
        funext s
        simp [hd, IsCircleSide, mem_pigments_kempe_of_ne hA hia hib,
          mem_pigments_kempe_of_ne hA hja hjb]
      have h2 : d.IsPositiveSide i j = c.IsPositiveSide i j := by
        funext s
        simp [hd, IsPositiveSide, mem_pigments_kempe_of_ne hA hia hib,
          mem_pigments_kempe_of_ne hA hja hjb]
      simp only [th, sub_eq_zero, Nat.cast_inj]
      unfold positiveCircleCount circleGraph
      rw [h1, h2]
    · constructor <;> intro _
      · have := (even_positiveCircleCount_kempe_other hF hA hka hkb).1
        rw [Nat.even_iff] at this
        rw [Int.even_iff]
        simp only [th, hd]
        omega
      · have := (even_positiveCircleCount_kempe_other hF hA hka hkb).2
        rw [Nat.even_iff] at this
        rw [Int.even_iff]
        simp only [th, hd]
        omega
  -- the monochrome surfaces
  have hrest : ∀ i, i ≠ a → i ≠ b → x d i = x c i := fun i hia hib => by
    have : d.monochrome i = c.monochrome i := by
      ext t; simp [hd, monochrome, mem_pigments_kempe_of_ne hA hia hib]
    simp [x, this]
  have hsum : x d a + x d b = x c a + x c b := by
    have h1 := c.eulerChar_bichrome hF (c.circlesLocal hF a b)
    have h2 := d.eulerChar_bichrome hF (d.circlesLocal hF a b)
    have hC : d.common a b = c.common a b := by
      ext t
      simp only [hd, common, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_pigments_kempe_left, mem_pigments_kempe_right]
      have : t ∈ A → ¬ (a ∈ c.pigments t ↔ b ∈ c.pigments t) :=
        fun h => (mem_bichrome c a b).1 (hA.1 h)
      tauto
    rw [hd, bichrome_kempe, ← hd, hC] at h2
    obtain ⟨u1, hu1⟩ := c.even_eulerChar_monochrome hF a
    obtain ⟨u2, hu2⟩ := c.even_eulerChar_monochrome hF b
    obtain ⟨u3, hu3⟩ := d.even_eulerChar_monochrome hF a
    obtain ⟨u4, hu4⟩ := d.even_eulerChar_monochrome hF b
    simp only [x]
    omega
  have hmono : (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * x d i) -
      ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * x c i = x d b - x c b := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_add a b hab.ne (fun i _ hi => by rw [hrest i hi.1 hi.2, sub_self])
        (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
    have hs : ((b : ℕ) : ℤ) = (a : ℕ) + 1 := by omega
    rw [hs]
    linear_combination (((a : ℕ) : ℤ) + 1) * hsum
  have hsplit : d.sign - c.sign = (x d b - x c b) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        (th d p.1 p.2 - th c p.1 p.2) := by
    rw [Finset.sum_sub_distrib, ← hmono]
    simp only [sign, th, x]
    exact add_sub_add_comm _ _ _ _
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨hχ, hΔ⟩ := eulerChar_kempeClosed hF hA
  have hn := c.classCard_in_emod_two hF hA
  have hp := even_positiveCircleCount_kempe hF hA
  rw [Nat.even_iff] at hp
  obtain ⟨u1, hu1⟩ := c.even_eulerChar_monochrome hF a
  obtain ⟨u3, hu3⟩ := d.even_eulerChar_monochrome hF a
  rw [hsplit, Int.even_iff]
  simp only [th, x, hd] at hsum hm hu3 ⊢
  omega

end Colouring

end GlFoam
