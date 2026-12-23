/-
Products of two-legged diagrams, one at each colour.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Chordwise diagrams

A coloured open diagram is chordwise when it has two legs of each colour and no component has
legs of two colours. These are what takes the place of the chords in a substitution.

## Main definitions

* `Jacobi.IsChordwiseFor`, `Jacobi.chordwisePart`: the diagrams and their span, in a degree.
* `Jacobi.chordFactor`: the strut or a higher term of a series, by how much it raises the degree.

## Main statement

* `Jacobi.prod_atChord_mem`: the product of one chordwise factor at each colour is in the span of
  chordwise diagrams.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {n : ℕ}

/-- The diagram has `2 · m y` legs of the colour `y` and a colouring of all its vertices that
extends that of the legs and is constant on every component. -/
def IsChordwiseFor (m : Colour n → ℕ) (D : TangleDiagram (Colour n)) : Prop :=
  (∀ y, (D.legs y).length = 2 * m y) ∧ ∃ f : D.V ⊕ D.L → Colour n,
    (∀ a b, D.graph.Adj a b → f a = f b) ∧ ∀ y, ∀ l ∈ D.legs y, f (Sum.inr l) = y

/-- The span of the chordwise diagrams of degree `d` with `2 · m y` legs of the colour `y`. -/
def chordwisePart (m : Colour n → ℕ) (d : ℕ) : Submodule k (TangleSpace k (colourKinds n)) :=
  Submodule.span k {x | ∃ D, IsChordwiseFor m D ∧ D.degree = d ∧ x = of k (colourKinds n) D}

/-- The empty diagram is chordwise without legs. -/
theorem isChordwiseFor_empty : IsChordwiseFor (fun _ : Colour n => 0) (TangleDiagram.empty _) :=
  ⟨fun _ => rfl, Sum.elim (fun a => (a : Empty).elim) (fun a => (a : Empty).elim),
    fun a _ _ => by rcases a with a | a <;> exact (a : Empty).elim,
    fun _ l => (l : Empty).elim⟩

/-- A diagram with two legs put at one colour is chordwise for that colour. -/
theorem isChordwiseFor_colourLegs (i : Colour n) (D : TangleDiagram Unit)
    (hD : Fintype.card D.L = 2) :
    IsChordwiseFor (fun y => if y = i then 1 else 0) (D.colourLegs i) := by
  refine ⟨fun y => ?_, fun _ => i, fun _ _ _ => rfl, fun y l hl => ?_⟩
  · change (if y = i then D.legs () else []).length = _
    have h2 : (D.legs ()).length = 2 := by
      rw [← List.toFinset_card_of_nodup (D.legs_nodup ()),
        Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (D.mem_legs_unit l),
        Finset.card_univ, hD]
    split_ifs with h
    · simp only [if_pos h, h2]
    · simp only [if_neg h, List.length_nil]
  · change l ∈ (if y = i then D.legs () else []) at hl
    split_ifs at hl with h
    · exact h.symm
    · exact absurd hl List.not_mem_nil

/-- The disjoint union of chordwise diagrams is chordwise. -/
theorem IsChordwiseFor.stack {m m' : Colour n → ℕ} {D E : TangleDiagram (Colour n)}
    (hD : IsChordwiseFor m D) (hE : IsChordwiseFor m' E) :
    IsChordwiseFor (fun y => m y + m' y) (D.stack E) := by
  obtain ⟨hlD, f, hf, hfl⟩ := hD
  obtain ⟨hlE, g, hg, hgl⟩ := hE
  refine ⟨fun y => ?_, Sum.elim (Sum.elim (fun v => f (Sum.inl v)) fun v => g (Sum.inl v))
    (Sum.elim (fun l => f (Sum.inr l)) fun l => g (Sum.inr l)), ?_, ?_⟩
  · change ((D.legs y).map Sum.inl ++ (E.legs y).map Sum.inr).length = _
    rw [List.length_append, List.length_map, List.length_map, hlD, hlE, mul_add]
  · rintro a b ⟨z, rfl, rfl⟩
    set F := Sum.elim (Sum.elim (fun v => f (Sum.inl v)) fun v => g (Sum.inl v))
      (Sum.elim (fun l => f (Sum.inr l)) fun l => g (Sum.inr l)) with hF
    have e : ∀ w : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
        F (Diagram.vertexOf (Diagram.sumEquiv D.V E.V D.L E.L w)) =
          Sum.elim (fun h => f (Diagram.vertexOf h)) (fun h => g (Diagram.vertexOf h)) w := by
      rintro ((⟨v, i⟩ | l) | (⟨v, i⟩ | l)) <;> rfl
    obtain ⟨w, rfl⟩ := (Diagram.sumEquiv D.V E.V D.L E.L).surjective z
    have hp : (D.stack E).graph.pair (Diagram.sumEquiv D.V E.V D.L E.L w) =
        Diagram.sumEquiv D.V E.V D.L E.L (Equiv.sumCongr D.graph.pair E.graph.pair w) := by
      change Diagram.sumEquiv D.V E.V D.L E.L (Equiv.sumCongr D.graph.pair E.graph.pair
        ((Diagram.sumEquiv D.V E.V D.L E.L).symm (Diagram.sumEquiv D.V E.V D.L E.L w))) = _
      exact congrArg (fun u => Diagram.sumEquiv D.V E.V D.L E.L
        (Equiv.sumCongr D.graph.pair E.graph.pair u)) (Equiv.symm_apply_apply _ w)
    refine (e w).trans (Eq.trans ?_ ((congrArg (fun x => F (Diagram.vertexOf x)) hp).trans
      (e _)).symm)
    rcases w with h | h
    · exact hf _ _ ⟨h, rfl, rfl⟩
    · exact hg _ _ ⟨h, rfl, rfl⟩
  · intro y l hl
    change l ∈ (D.legs y).map Sum.inl ++ (E.legs y).map Sum.inr at hl
    rcases List.mem_append.mp hl with hl | hl <;> obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    · exact hfl y l' hl'
    · exact hgl y l' hl'

omit [CharZero k] in
/-- The classes of chordwise diagrams multiply. -/
theorem mul_mem_chordwisePart {m m' : Colour n → ℕ} {d d' : ℕ}
    {x y : TangleSpace k (colourKinds n)} (hx : x ∈ chordwisePart k m d)
    (hy : y ∈ chordwisePart k m' d') :
    x * y ∈ chordwisePart k (fun z => m z + m' z) (d + d') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, rfl, rfl⟩ := hy
      exact Submodule.subset_span ⟨D.stack E, hD.stack hE, degree_stack ..,
        colouredOpenAlgebra.of_mul_of k n D E⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- Putting the class of a diagram at a colour. -/
theorem atChord_of (i : Colour n) (D : TangleDiagram Unit) :
    atChord k i (of k _ D) = of k (colourKinds n) (D.colourLegs i) :=
  lift_of _ _ _ _ _ _ _

/-- What takes the place of a chord and raises the degree by `e`: the strut for `e = 0`, and the
term of degree `e + 1` of the series for `e ≥ 1`. -/
def chordFactor (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (e : ℕ) : OpenSpace k :=
  if e = 0 then of k _ SmallDiagram.strut else GradedCompletion.component _ (e + 1) β

variable {k}

variable {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- A two-legged series has no term of degree zero. -/
theorem IsTwoLegged.component_zero (hβ : IsTwoLegged k β) :
    GradedCompletion.component _ 0 β = 0 := by
  refine (Submodule.mem_bot k).mp (Submodule.span_le.mpr ?_ (hβ 0))
  rintro _ ⟨D, -, hD, hd, rfl⟩
  rw [TangleDiagram.degree, hD] at hd
  omega

/-- A term of a two-legged series, put at the colour `i`, is chordwise with two legs of that
colour. -/
theorem atChord_component_mem (hβ : IsTwoLegged k β) (i : Colour n) (d : ℕ) :
    atChord k i (GradedCompletion.component _ d β) ∈
      chordwisePart k (fun y => if y = i then 1 else 0) d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (hβ d)
  · rintro _ ⟨D, -, hD, hd, rfl⟩
    exact Submodule.subset_span
      ⟨D.colourLegs i, isChordwiseFor_colourLegs i D hD, hd, atChord_of k i D⟩
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- What takes the place of a chord of colour `i` is chordwise with two legs of that colour. -/
theorem atChord_chordFactor_mem (hβ : IsTwoLegged k β) (i : Colour n) (e : ℕ) :
    atChord k i (chordFactor k β e) ∈
      chordwisePart k (fun y => if y = i then 1 else 0) (e + 1) := by
  rw [chordFactor]
  split_ifs with he
  · subst he
    exact Submodule.subset_span ⟨SmallDiagram.strut.colourLegs i,
      isChordwiseFor_colourLegs i _ (Fintype.card_fin 2),
      (rfl : SmallDiagram.strut.degree = 0 + 1), atChord_of k i _⟩
  · exact atChord_component_mem hβ i (e + 1)

/-- A product over a list of colours is chordwise. -/
theorem prod_map_atChord_mem {F : Colour n → OpenSpace k} {d : Colour n → ℕ}
    (hF : ∀ i, atChord k i (F i) ∈ chordwisePart k (fun y => if y = i then 1 else 0) (d i))
    (s : List (Colour n)) :
    (s.map fun i => atChord k i (F i)).prod ∈
      chordwisePart k (fun y => s.count y) (s.map d).sum := by
  induction s with
  | nil =>
    exact Submodule.subset_span ⟨_, isChordwiseFor_empty, TangleDiagram.degree_empty, rfl⟩
  | cons i t ih =>
    have h := mul_mem_chordwisePart k (hF i) ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [show (fun y => (i :: t).count y) = fun y => (if y = i then 1 else 0) + t.count y from
      funext fun y => by rw [List.count_cons]; simp [eq_comm (a := i), add_comm]]
    exact h

/-- The product of one factor for each colour is chordwise, of the sum of the degrees. -/
theorem prod_atChord_mem {F : Colour n → OpenSpace k} {d : Colour n → ℕ}
    (hF : ∀ i, atChord k i (F i) ∈ chordwisePart k (fun y => if y = i then 1 else 0) (d i)) :
    (List.ofFn fun i => atChord k i (F i)).prod ∈ chordwisePart k (fun _ => 1) (∑ i, d i) := by
  have h := prod_map_atChord_mem hF (List.finRange n)
  rw [show (fun y => (List.finRange n).count y) = fun _ => 1 from funext fun y =>
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange y),
    ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn] at h
  exact h

/-- The product of one factor for each chord is chordwise, of the degree raised by all. -/
theorem prod_atChord_chordFactor_mem (hβ : IsTwoLegged k β) (e : Fin n → ℕ) :
    (List.ofFn fun i => atChord k i (chordFactor k β (e i))).prod ∈
      chordwisePart k (fun _ => 1) (n + ∑ i, e i) := by
  have h := prod_atChord_mem fun i => atChord_chordFactor_mem hβ i (e i)
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, add_comm] at h

end Jacobi

end
