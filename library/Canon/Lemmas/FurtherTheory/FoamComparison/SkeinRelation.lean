/-
The Euler characteristics of the closures of braids of two strands, with the skein relation.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.BraidMoves
import Canon.Lemmas.FurtherTheory.FoamComparison.StateSum

/-!
# The skein relation for coloured homology

At a large stage the coloured homology of a diagram with forward crossings is the dual foam homology
in other degrees, so its Euler characteristic is a sum over the states of the diagram.  For the
closures of braids of two strands of colour `1` this gives Laurent polynomials that satisfy the
skein relation of the `sl_n` polynomial.

* `FurtherTheory.FoamComparison.colouredEulerChar`: the Euler characteristic.
* `FurtherTheory.FoamComparison.exists_closurePolynomial`: **the polynomials of the closures**.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody FoamCat LaurentPolynomial Diagram.Layered

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The coefficients of a multiple. -/
theorem coeff_C_mul_T_mul (a c : ℤ) (P : LaurentPolynomial ℤ) (j : ℤ) :
    (C a * T c * P).coeff j = a * P.coeff (-c + j) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]

/-- The Euler characteristic of the coloured homology of a diagram in one quantum degree, both
parities together. -/
def colouredEulerChar (k : Type) [Field k] [CharZero k] (D : LinkDiagram n) (j : ℤ) : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℤ) fun i =>
    ModuleCat.of k (colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j)

/-- Diagrams with the same homology have the same Euler characteristic. -/
theorem colouredEulerChar_congr {D D' : LinkDiagram n} (h : ∀ i j, Nonempty
    ((colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) ≃ₗ[k]
      colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j)) (j : ℤ) :
    colouredEulerChar k D' j = colouredEulerChar k D j :=
  finsum_congr fun i => congrArg (fun d : ℕ => (i.negOnePow : ℤ) * (d : ℤ)) (h i j).some.finrank_eq

/-- At all large stages it is a signed sum over the states of the diagram. -/
theorem exists_colouredEulerChar_eq_stateSum (k : Type) [Field k] [CharZero k] (hn : 2 ≤ n) :
    ∃ M : ℕ → List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ,
      (∀ D : LinkDiagram n, (∀ l ∈ D.1, IsForwardLayer l) → ∃ s₀, ∀ s, s₀ ≤ s → ∀ j,
        colouredEulerChar k D j =
          (C ((diagramConstants n D.1).1.negOnePow : ℤ) * T (diagramConstants n D.1).2.1 *
            invert (stateSum (M s) s D.1 [])).coeff j) ∧
      ∀ s u e v, (∀ x ∈ e, x.2.2 = 0) → M s (u ++ (e ++ v)) = M s (u ++ v) := by
  have h := fun s => exists_eulerChar_dualFoamHomology
    (respectsRelations : RespectsRelations k n (2 * s)).isFoamation hn
  choose M hM hM' using h
  refine ⟨M, fun D hD => ?_, hM'⟩
  obtain ⟨s₀, h₀⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D hD
  obtain ⟨s₁, h₁⟩ := exists_stage_fitsStage D.1
  refine ⟨max s₀ s₁, fun s hs j => ?_⟩
  have e := hM s D hD (h₁ s ((le_max_right _ _).trans hs)) (-(diagramConstants n D.1).2.1 + j)
  have f := eulerChar_shift (diagramConstants n D.1).1
    (Y := fun i => ModuleCat.of k (colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j))
    fun i => by
      have g := h₀ s ((le_max_left _ _).trans hs) _
        (respectsRelations : RespectsRelations k n (2 * s)).isFoamation i
        (-(diagramConstants n D.1).2.1 + j)
      rwa [neg_add_cancel_comm] at g
  rw [coeff_C_mul_T_mul, invert_apply]
  exact f.trans (congrArg (((diagramConstants n D.1).1.negOnePow : ℤ) * ·) e)

/-- A crossing of two forward strands of colour `1` beside the two strands that close them. -/
def closureCrossing (hn : 2 ≤ n) (b : Bool) : LinkLayer n :=
  ([], Piece.cross (thinStrand hn) (thinStrand hn) b,
    [(thinStrand hn).reverse, (thinStrand hn).reverse])

/-- The two cups of the closure of a braid of two strands, and its first crossings. -/
def closureFront (hn : 2 ≤ n) (o : List Bool) : List (LinkLayer n) :=
  ([], Piece.cup (thinStrand hn), []) ::
    ([thinStrand hn], Piece.cup (thinStrand hn), [(thinStrand hn).reverse]) ::
      o.map (closureCrossing hn)

/-- The last crossings of the closure of a braid of two strands, and its two caps. -/
def closureBack (hn : 2 ≤ n) (o : List Bool) : List (LinkLayer n) :=
  o.map (closureCrossing hn) ++
    [([thinStrand hn], Piece.cap (thinStrand hn).reverse, [(thinStrand hn).reverse]),
      ([], Piece.cap (thinStrand hn).reverse, [])]

/-- The closure of a braid of two forward strands of colour `1`, whose crossings are given by the
truth values of their first strands. -/
def braidClosure (hn : 2 ≤ n) (o : List Bool) : LinkDiagram n :=
  ⟨closureFront hn [] ++ closureBack hn o, rfl, rfl, by
    induction o with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons b o ih => exact ⟨rfl, ih⟩⟩

/-- Its layers can be cut at any crossing. -/
theorem braidClosure_append (hn : 2 ≤ n) (u v : List Bool) :
    (braidClosure hn (u ++ v)).1 = closureFront hn u ++ closureBack hn v := by
  simp [braidClosure, closureFront, closureBack]

/-- Its crossings are forward. -/
theorem isForwardLayer_braidClosure (hn : 2 ≤ n) (o : List Bool) :
    ∀ l ∈ (braidClosure hn o).1, IsForwardLayer l := by
  intro l hl
  have h : l ∈ closureFront hn [] ++ closureBack hn o := hl
  simp only [closureFront, closureBack, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | ⟨b, -, rfl⟩ | rfl | rfl
  exacts [trivial, trivial, ⟨rfl, rfl⟩, trivial, trivial]

/-- The polynomials of the closures, with the relations that the Reidemeister moves and the skein
relation give. -/
theorem exists_closurePolynomial (k : Type) [Field k] [CharZero k] (hn : 2 ≤ n) :
    ∃ E : List Bool → LaurentPolynomial ℤ,
      (∀ o j, colouredEulerChar k (braidClosure hn o) j = (E o).coeff j) ∧
      (∀ u v, T (-n) * E (u ++ false :: v) - T n * E (u ++ true :: v) =
        (T (-1) - T 1) * E (u ++ v)) ∧
      ∀ u b v, E (u ++ b :: (!b) :: v) = E (u ++ v) := by
  obtain ⟨M, hM, hM'⟩ := exists_colouredEulerChar_eq_stateSum k hn
  choose s₀ h₀ using fun o => hM (braidClosure hn o) (isForwardLayer_braidClosure hn o)
  let P : ℕ → List Bool → LaurentPolynomial ℤ := fun s o =>
    C ((diagramConstants n (braidClosure hn o).1).1.negOnePow : ℤ) *
      T (diagramConstants n (braidClosure hn o).1).2.1 *
        invert (stateSum (M s) s (braidClosure hn o).1 [])
  have hP : ∀ o s, s₀ o ≤ s → P (s₀ o) o = P s o := fun o s hs =>
    LaurentPolynomial.ext fun j => (h₀ o _ le_rfl j).symm.trans (h₀ o s hs j)
  refine ⟨fun o => P (s₀ o) o, fun o => h₀ o _ le_rfl, fun u v => ?_, fun u b v =>
    LaurentPolynomial.ext fun j => ?_⟩
  · obtain ⟨s, h₁, h₂, h₃⟩ : ∃ s, s₀ (u ++ false :: v) ≤ s ∧ s₀ (u ++ true :: v) ≤ s ∧
        s₀ (u ++ v) ≤ s :=
      ⟨max (s₀ (u ++ false :: v)) (max (s₀ (u ++ true :: v)) (s₀ (u ++ v))),
        by omega, by omega, by omega⟩
    have hc : ∀ b, diagramConstants n (closureFront hn u ++ closureBack hn (b :: v)) =
        diagramConstants n (closureFront hn u ++ closureBack hn v) +
          layerConstants n (closureCrossing hn b) := fun b => by
      rw [diagramConstants_append, diagramConstants_append]
      simp only [diagramConstants, closureBack, List.map_cons, List.cons_append, List.sum_cons]
      abel
    have hb : ∀ b, layerConstants n (closureCrossing hn b) =
        (if b then 1 else -1, if b then -(n : ℤ) else n, 1) := fun b => by
      cases b <;> simp [layerConstants, closureCrossing, Piece.cross, strandCrossingSign,
        thinStrand, ColouredKR.commonColour]
    have hs :
        stateSum (M s) s (closureFront hn u ++ closureCrossing hn false :: closureBack hn v) [] -
          stateSum (M s) s (closureFront hn u ++ closureCrossing hn true :: closureBack hn v) [] =
        (T (-1) - T 1) * stateSum (M s) s (closureFront hn u ++ closureBack hn v) [] :=
      stateSum_crossing hn [] _ (fun u v => hM' s u _ v (by simp)) _ _ []
    have hi := congrArg invert hs
    simp only [map_sub, map_mul, invert_T, neg_neg] at hi
    simp only [hP _ s h₁, hP _ s h₂, hP _ s h₃, P, braidClosure_append, hc, hb]
    generalize diagramConstants n (closureFront hn u ++ closureBack hn v) = c
    have hB : ∀ b, closureBack hn (b :: v) = closureCrossing hn b :: closureBack hn v :=
      fun _ => rfl
    have hT : T (-(n : ℤ)) * T n = (1 : LaurentPolynomial ℤ) := by
      rw [← T_add, neg_add_cancel, T_zero]
    simp only [hB, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, if_true,
      if_false, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg, mul_one,
      Units.val_neg, map_neg, T_add]
    linear_combination (-C (c.1.negOnePow : ℤ) * T c.2.1) * hi +
      (C (c.1.negOnePow : ℤ) * T c.2.1) * (invert (stateSum (M s) s (closureFront hn u ++
        closureCrossing hn true :: closureBack hn v) []) - invert (stateSum (M s) s
          (closureFront hn u ++ closureCrossing hn false :: closureBack hn v) [])) * hT
  · have h : (braidClosure hn (u ++ b :: (!b) :: v)).1 =
        closureFront hn u ++ [closureCrossing hn b, closureCrossing hn !b] ++ closureBack hn v := by
      rw [braidClosure_append]
      simp [closureBack]
    rw [← h₀ _ _ le_rfl, ← h₀ _ _ le_rfl]
    exact colouredEulerChar_congr (fun i j => nonempty_colouredKRHomology_inverse hn
      (isForwardLayer_braidClosure hn _) rfl rfl (braidClosure_append hn u v) h i j) j

end FurtherTheory.FoamComparison
