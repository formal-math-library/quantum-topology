/-
The local moves as isomorphisms of the functors of small diagrams.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceFunctor

/-!
# The local moves between diagrams

Each local move is a pair of small diagrams at places of a row given by their numbers from the
left.  The list of moves asks that the functors of the two diagrams of every move are isomorphic,
after the renaming of equal rows.  A diagram represents the isomorphism class of functors that
contains its own functor.

## Main definitions

* `FloerLinks.Webster.castFunctor`: the renaming of equal labels.
* `FloerLinks.Webster.FunctorsAgree`: diagrams between equal rows have isomorphic functors.
* `FloerLinks.Webster.HasDiagramMoves`: the list of moves.

## Main results

* `FloerLinks.Webster.Represents.eq`: agreeing diagrams represent one class of functors.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- A diagram with its two rows renamed by equalities. -/
def castRows {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
    (hr : r = r') (hs : s = s') (T : Diagram r s) : Diagram r' s' := by
  subst hr hs
  exact T

variable {C : CartanDatum I} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ} [NeZero D]

/-- The identification of the categories of equal labels. -/
def castFunctor {l : ℕ} {ls ls' : Fin l → I → ℕ} (h : ls = ls') :
    Cat C Q D ls ⥤ Cat C Q D ls' := by
  subst h
  exact 𝟭 _

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The class of an identification is an identification. -/
theorem classOf_castFunctor {l : ℕ} {ls ls' : Fin l → I → ℕ} (h : ls = ls') :
    classOf (castFunctor (C := C) (Q := Q) (D := D) h) =
      eqToHom (congrArg (fun x => (⟨x⟩ : LabelRow C Q D)) h) := by
  subst h
  rfl

variable (C Q w D) in
/-- Two diagrams between equal rows have isomorphic functors, once the rows are identified. -/
def FunctorsAgree {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) (T' : Diagram r' s') : Prop :=
  ∀ (hr : r = r') (hs : s = s') Φ Φ', IsDiagramFunctor C D Q w T Φ →
    IsDiagramFunctor C D Q w T' Φ' →
    Nonempty (Φ ⋙ castFunctor (congrArg (labels C w) hs) ≅
      castFunctor (congrArg (labels C w) hr) ⋙ Φ')

section Diagrams

variable {P : Type u} {n : ℕ}

/-- A positive curl: a cup at `j`, a crossing at `i`, a cap at `j`. -/
def curlDiagram (r : Fin (n + 2) → P × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h' : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ = (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
      !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2)) :
    Diagram (r ∘ gapSkip j) (r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) :=
  .cup r j h (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))

/-- A negative curl: a cup at `j`, an opposite crossing at `i`, a cap at `j`. -/
def curlInvDiagram (r : Fin (n + 2) → P × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (h : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ = (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
      !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2))
    (h' : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    Diagram (r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) (r ∘ gapSkip j) :=
  .cup (r ∘ ⇑(crossingPerm i)⁻¹) j h (.negative r i (.cap r j h' (.nil _)))

end Diagrams

variable (C Q w D) in
/-- The moves: the functors of the two diagrams of each are isomorphic.  Places are numbered from
the left; where two consecutive rows of a diagram are equal without being the same expression, the
upper part of the diagram is renamed by an equality of rows. -/
structure HasDiagramMoves : Prop where
  /-- Distant crossings commute. -/
  crossing_crossing {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 2 ≤ j) :
    FunctorsAgree C Q w D (.positive r j (.positive _ i (.nil _)))
      (.positive r i (.positive _ j (.nil _)))
  /-- A crossing commutes with a distant cup. -/
  crossing_cup {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (h h') (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹) :
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))))
  /-- A crossing commutes with a distant cap. -/
  crossing_cap {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) (h h') :
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))
  /-- Distant cups commute. -/
  cup_cup {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j) (h₁ h₂ h₃ h₄) :
    FunctorsAgree C Q w D
      (.cup (r ∘ gapSkip (l := n + 2) i) j₀ h₁ (.cup (n := n + 2) r i h₂ (.nil r)))
      (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₃ (.cup (n := n + 2) r j h₄ (.nil r)))
  /-- Distant caps commute. -/
  cap_cap {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j) (h₁ h₂ h₃ h₄) :
    FunctorsAgree C Q w D
      (.cap (n := n + 2) r j h₁ (.cap (r ∘ gapSkip (l := n + 2) j) i₀ h₂ (.nil _)))
      (.cap (n := n + 2) r i h₃ (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₄ (.nil _)))
  /-- A cup commutes with a distant cap. -/
  cup_cap {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j))
    (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) :
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _))))
  /-- The third move. -/
  braid {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1) :
    FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
      (.positive r j (.positive _ i (.positive _ j (.nil _))))
  /-- A strand slides over a cup from its right. -/
  slide_cup_left {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))
  /-- A strand slides over a cup from its left. -/
  slide_cup_right {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) + 1 = j) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))
  /-- A strand slides over a cap from its right. -/
  slide_cap_left {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (h h') :
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _))
  /-- A strand slides over a cap from its left. -/
  slide_cap_right {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) + 1 = j) (h h') :
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _))
  /-- A zigzag of the elementary cup and cap is straight. -/
  zigzag {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (hj : (j' : ℕ) + 1 = j ∨ (j' : ℕ) = j + 1) (hdown : (r j.castSucc).2 = false) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j))
  /-- The positive curl of an upward strand, then the negative one, is straight. -/
  curl_curlInv {n : ℕ} (r r' : Fin (n + 2) → (I → ℕ) × Bool) (i i' : Fin (n + 2 - 1))
    (j j' : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (hi' : (i' : ℕ) + 1 = j')
    (hj : (j' : ℕ) = j + 1) (hdown : (r j.castSucc).2 = false)
    (hup : (r' j'.castSucc).2 = true) (h₁ h₂ h₃ h₄)
    (e : r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j' = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) :
    FunctorsAgree C Q w D
      ((curlDiagram r i j h₁ h₂).append (castRows e rfl (curlInvDiagram r' i' j' h₃ h₄)))
      (.nil (r ∘ gapSkip j))
  /-- The negative curl of an upward strand, then the positive one, is straight. -/
  curlInv_curl {n : ℕ} (r r' : Fin (n + 2) → (I → ℕ) × Bool) (i i' : Fin (n + 2 - 1))
    (j j' : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (hi' : (i' : ℕ) + 1 = j')
    (hj : (j' : ℕ) = j + 1) (hdown : (r j.castSucc).2 = false)
    (hup : (r' j'.castSucc).2 = true) (h₁ h₂ h₃ h₄)
    (e : r ∘ gapSkip j = r' ∘ gapSkip j') :
    FunctorsAgree C Q w D
      ((curlInvDiagram r' i' j' h₃ h₄).append (castRows e rfl (curlDiagram r i j h₁ h₂)))
      (.nil (r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j'))
  /-- The reversed cup is the elementary one, an opposite crossing and a negative curl. -/
  cupRev_eq {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j) (hj : (j' : ℕ) = j + 1)
    (hup : (r j.castSucc).2 = true) (hup' : (r' j'.castSucc).2 = true) (h₀ h h₁ h₂)
    (e : r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := n + 2) j' = r) :
    FunctorsAgree C Q w D (.cup r j h₀ (.nil r))
      ((Diagram.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h (.negative r i (.nil r))).append
        (castRows e rfl (curlInvDiagram (n := n + 2) r' i' j' h₁ h₂)))
  /-- The reversed cup is the elementary one, a positive crossing and a positive curl. -/
  cupRev_eq' {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1) (hj : (j' : ℕ) = j)
    (hup : (r j.castSucc).2 = true) (hdown : (r' j'.castSucc).2 = false) (h₀ h h₁ h₂)
    (e : r' ∘ gapSkip (l := n + 2) j' = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) :
    FunctorsAgree C Q w D (.cup r j h₀ (.nil r))
      ((Diagram.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h (.positive _ i (.nil _))).append
        (castRows e rfl (curlDiagram (n := n + 2) r' i' j' h₁ h₂)))
  /-- The reversed cap is a positive curl, a positive crossing and the elementary one. -/
  capRev_eq {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 2) (hj : (j' : ℕ) = j + 1)
    (hdown : (r j.castSucc).2 = false) (hdown' : (r' j'.castSucc).2 = false) (h₀ h h₁ h₂)
    (e : r = r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := n + 2) j') :
    FunctorsAgree C Q w D (.cap r j h₀ (.nil _))
      ((curlDiagram (n := n + 2) r' i' j' h₁ h₂).append
        (castRows e rfl (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h (.nil _)))))
  /-- The reversed cap is a negative curl, an opposite crossing and the elementary one. -/
  capRev_eq' {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1) (hj : (j' : ℕ) = j + 2)
    (hup : (r j.castSucc).2 = true) (hup' : (r' j'.castSucc).2 = true) (h₀ h h₁ h₂)
    (e : r ∘ ⇑(crossingPerm i)⁻¹ = r' ∘ gapSkip (l := n + 2) j') :
    FunctorsAgree C Q w D (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h₀ (.nil _))
      ((curlInvDiagram (n := n + 2) r' i' j' h₁ h₂).append
        (castRows e rfl (.negative r i (.cap r j h (.nil _)))))

section Rows

variable {n : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The two ends at a known place of the list of a row. -/
theorem ends_of_rowList_eq {r : Fin n → (I → ℕ) × Bool} {L R : List ((I → ℕ) × Bool)}
    {x y : (I → ℕ) × Bool} (h : rowList id r = L ++ ([x, y] ++ R)) (a b : Fin n)
    (ha : (a : ℕ) = R.length + 1) (hb : (b : ℕ) = R.length) :
    L.length + R.length + 2 = n ∧ r a = x ∧ r b = y := by
  have hn : (L ++ ([x, y] ++ R)).length = n := by rw [← h]; simp [rowList]
  obtain rfl : r = rowOf _ hn := eq_of_rowList_eq (h.trans (rowList_rowOf _ hn).symm)
  have hlen : L.length + R.length + 2 = n := (length_mark L R x y).symm.trans hn
  exact ⟨hlen, ends_rowOf hn a b (by omega) (by omega)⟩

omit [Fintype I] [DecidableEq I] in
/-- A crossing at a known place exchanges two neighbours of the list. -/
theorem rowList_swap_of_eq {r : Fin n → (I → ℕ) × Bool} {i : Fin (n - 1)}
    {L R : List ((I → ℕ) × Bool)} {a b : (I → ℕ) × Bool}
    (h : rowList id r = L ++ ([a, b] ++ R)) (hR : R.length = i) :
    rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([b, a] ++ R) := by
  have hi := i.isLt
  obtain ⟨hlen, ha, hb⟩ := ends_of_rowList_eq h (KLRAlgebra.hi i) (KLRAlgebra.lo i)
    (by show (i : ℕ) + 1 = _; omega) (by show (i : ℕ) = _; omega)
  obtain ⟨ht, hd⟩ := take_drop_mark (L := L) (R := R) (M := [a, b]) (p := n - 2 - i)
    (by omega) rfl
  rw [rowList_crossingPerm, h, ht, hd, ha, hb]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Leaving out two neighbours at a known place of the list. -/
theorem rowList_gapSkip_of_eq {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)}
    {L R : List ((I → ℕ) × Bool)} {x y : (I → ℕ) × Bool}
    (h : rowList id r = L ++ ([x, y] ++ R)) (hR : R.length = j) :
    rowList id (r ∘ gapSkip j) = L ++ ([] ++ R) := by
  have hj := j.isLt
  have hlen : (L ++ ([x, y] ++ R)).length = n + 2 := by rw [← h]; simp [rowList]
  rw [length_mark] at hlen
  obtain ⟨ht, hd⟩ := take_drop_mark (L := L) (R := R) (M := [x, y]) (p := n - j) (by omega) rfl
  rw [rowList_gapSkip, h, ht, hd]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The ends at a known place of a cup or cap are those of an arc. -/
theorem arc_of_rowList_eq {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)}
    {L R : List ((I → ℕ) × Bool)} {c : I → ℕ} {b : Bool}
    (h : rowList id r = L ++ ([(c, !b), (c, b)] ++ R)) (hR : R.length = j) :
    r j.castSucc = (c, b) ∧ r j.succ = ((r j.castSucc).1, !(r j.castSucc).2) := by
  obtain ⟨-, ha, hb⟩ := ends_of_rowList_eq h j.succ j.castSucc (by simp [hR]) (by simp [hR])
  exact ⟨hb, by rw [ha, hb]⟩

end Rows

section Represents

variable (hfun : HasDiagramFunctors C k Q w D)

/-- A morphism is the class of a diagram, up to equalities of lists of ends. -/
def Represents {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) {K K' : List ((I → ℕ) × Bool)}
    (f : labelObj C Q w D K ⟶ labelObj C Q w D K') : Prop :=
  ∃ (h : rowList id r = K) (h' : rowList id s = K'),
    f = eqToHom (congrArg _ h.symm) ≫ diagramClass hfun T ≫ eqToHom (congrArg _ h')

variable {hfun}

/-- Agreeing diagrams represent one morphism. -/
theorem Represents.eq {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
    {T : Diagram r s} {T' : Diagram r' s'} {K K' : List ((I → ℕ) × Bool)}
    {f f' : labelObj C Q w D K ⟶ labelObj C Q w D K'} (h : Represents hfun T f)
    (h' : Represents hfun T' f') (hagree : FunctorsAgree C Q w D T T') : f = f' := by
  obtain ⟨e, e', rfl⟩ := h
  obtain ⟨d, d', rfl⟩ := h'
  obtain rfl := eq_of_rowList_eq (e.trans d.symm)
  obtain rfl := eq_of_rowList_eq (e'.trans d'.symm)
  obtain ⟨i⟩ := hagree rfl rfl _ _ (hfun T).1.choose_spec (hfun T').1.choose_spec
  have h₀ : classOf (hfun T).1.choose = classOf (hfun T').1.choose :=
    classOf_eq_iff.2 ⟨(Functor.rightUnitor _).symm ≪≫ i ≪≫ Functor.leftUnitor _⟩
  rw [diagramClass, diagramClass, h₀]

/-- Composites are represented by stacks. -/
theorem Represents.comp {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {t : Fin p → (I → ℕ) × Bool} {T : Diagram r s} {T' : Diagram s t}
    {A B B' : List ((I → ℕ) × Bool)} {f : labelObj C Q w D A ⟶ labelObj C Q w D B}
    {g : labelObj C Q w D B ⟶ labelObj C Q w D B'} (h : Represents hfun T f)
    (h' : Represents hfun T' g) : Represents hfun (T.append T') (f ≫ g) := by
  obtain ⟨e, e', rfl⟩ := h
  obtain ⟨d, d', rfl⟩ := h'
  refine ⟨e, d', ?_⟩
  subst e e' d'
  simp [diagramClass_append]

/-- Renaming the rows of a diagram keeps what it represents. -/
theorem Represents.castRows {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} {T : Diagram r s} {K K' : List ((I → ℕ) × Bool)}
    {f : labelObj C Q w D K ⟶ labelObj C Q w D K'} (h : Represents hfun T f) (hr : r = r')
    (hs : s = s') : Represents hfun (Webster.castRows hr hs T) f := by
  subst hr hs
  exact h

variable (hequiv : HasCrossingEquivalences C k Q w D) {n : ℕ}
  {L R K K' : List ((I → ℕ) × Bool)} {a b : (I → ℕ) × Bool}

/-- A positive crossing represents its slice. -/
theorem represents_crossing {r : Fin n → (I → ℕ) × Bool} {i : Fin (n - 1)}
    (hr : rowList id r = K) (hR : R.length = i) (h : K = L ++ ([a, b] ++ R))
    (h' : K' = L ++ ([b, a] ++ R)) :
    Represents hfun (.positive r i (.nil _))
      (((functorSlices hfun hequiv).crossingFam a b).between L R h h') := by
  subst hr
  obtain rfl := h'.trans (rowList_swap_of_eq h hR).symm
  refine ⟨rfl, rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl]
  exact (between_crossingFam hfun hequiv r i hR h h').trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An opposite crossing represents its slice. -/
theorem represents_crossingInv {r : Fin n → (I → ℕ) × Bool} {i : Fin (n - 1)}
    (hr : rowList id r = K') (hR : R.length = i) (h : K = L ++ ([b, a] ++ R))
    (h' : K' = L ++ ([a, b] ++ R)) :
    Represents hfun (.negative r i (.nil r))
      (((functorSlices hfun hequiv).crossingInvFam a b).between L R h h') := by
  subst hr
  obtain rfl := h.trans (rowList_swap_of_eq h' hR).symm
  refine ⟨rfl, rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl]
  exact (between_crossingInvFam hfun hequiv r i hR h' h).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A cup represents its slice. -/
theorem represents_cup {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} {c : I → ℕ}
    {e : Bool} (hr : rowList id r = K') (hR : R.length = j) (h : K = L ++ ([] ++ R))
    (h' : K' = L ++ ([(c, !e), (c, e)] ++ R))
    (hj : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    Represents hfun (.cup r j hj (.nil r))
      (((functorSlices hfun hequiv).cupFam c e).between L R h h') := by
  subst hr
  obtain rfl := h.trans (rowList_gapSkip_of_eq h' hR).symm
  refine ⟨rfl, rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl]
  exact (between_cupFam hfun hequiv r j hj hR h h').trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A cap represents its slice. -/
theorem represents_cap {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} {c : I → ℕ}
    {e : Bool} (hr : rowList id r = K) (hR : R.length = j)
    (h : K = L ++ ([(c, !e), (c, e)] ++ R)) (h' : K' = L ++ ([] ++ R))
    (hj : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    Represents hfun (.cap r j hj (.nil _))
      (((functorSlices hfun hequiv).capFam c e).between L R h h') := by
  subst hr
  obtain rfl := h'.trans (rowList_gapSkip_of_eq h hR).symm
  refine ⟨rfl, rfl, ?_⟩
  rw [eqToHom_refl, eqToHom_refl]
  exact (between_capFam hfun hequiv r j hj hR h h').trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- No slice represents an identification. -/
theorem represents_cast {X : List ((I → ℕ) × Bool)} {r : Fin n → (I → ℕ) × Bool}
    (hr : rowList id r = K) (h : K = L ++ (X ++ R)) (h' : K' = L ++ (X ++ R)) :
    Represents hfun (.nil r)
      ((SliceValues.Fam.cast rfl : (functorSlices hfun hequiv).Fam X X).between L R h h') := by
  subst hr
  obtain rfl := h'.trans h.symm
  refine ⟨rfl, rfl, ?_⟩
  rw [SliceValues.Fam.between_cast, diagramClass_nil]
  simp
  rfl

end Represents

end FloerLinks.Webster
