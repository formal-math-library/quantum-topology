/-
The two type D structures above a line are homotopy equivalent, and so are the complexes.
-/
import Canon.Lemmas.BorderedKnot.Multigraded.UpperProduct
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Canon.Lemmas.FurtherNotions.UpperDiagram.Alexander
import Canon.Lemmas.StatementNotions.BorderedKnot.ClosingHomotopy

/-!
# Comparison of the two type D structures of an upper diagram

A chain of equivalences that keep the gradings on the strands joins the two type D structures of the
part of a diagram above a line.  It gives a homotopy equivalence of type D structures, and on the
last line one of the complexes closed up by the terminal module.

## Main results

* `ComparisonTheorems.Strands.exists_strandHomotopyEquivalent`: the type D structures.
* `ComparisonTheorems.Strands.exists_bigradedHomotopyEquivalent`: the complexes.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory IteratedProduct FurtherNotions

variable {m k : ℕ} {S : Finset ℕ} {ι : Type} {e e' : ℕ → ι}

/-- Maps of type D structures that keep gradings on the strands keep them at the points of the
line. -/
theorem IsHomogeneous.keepsStrands {X Y : DAOperations m k S 0 0 ∅} {a : X.Gen → ι → ℚ}
    {b : Y.Gen → ι → ℚ} {f : DAMaps X Y} (h : IsHomogeneous e e' a b f) :
    KeepsStrands e (fun x t => a x (e t)) (fun y t => b y (e t)) f := fun x as y c hc t _ => by
  have h1 : strandWeight 0 ∅ e' (inputWeight as) (e t) = 0 := by simp [strandWeight]
  have h2 := h x as y c hc (e t)
  rw [h1, add_zero] at h2
  exact h2.trans (congrArg _ (Finset.sum_congr (by congr) fun u _ => by congr))

/-- The type D structure above a line is adapted to the strands, with its grading on them. -/
theorem isAdaptedAbove {D : MarkedSlicedDiagram} {i : ℕ} {r : Bool} {X : DAOperations m k S 0 0 ∅}
    {a : X.Gen → Strand D i → ℚ} (h : IsUpperProduct D i r i X fun x t => a x (strandAt D i i t))
    (hi : i < D.word.length) (hk : 2 * k = (D.dir.getD i []).length)
    (hS : S = upwardPoints (D.dir.getD i [])) (hX : X.IsDABimodule)
    (ha : KeepsStrands (strandAt D i i) (fun x t => a x (strandAt D i i t))
      (fun x t => a x (strandAt D i i t)) X.op) :
    IsAdaptedAbove D i X fun x t => a x (strandAt D i i t) := by
  obtain ⟨rfl, hx⟩ := alexander_eq_sum h hi le_rfl
  exact ⟨⟨rfl, hk.symm, hS⟩, hX, ha, fun x =>
    ⟨by rw [hx, mul_div_cancel_left₀ _ two_ne_zero], fun _ _ _ _ h => congrArg (a x) h⟩⟩

/-- **On every line the two type D structures are homotopy equivalent** by maps that keep the
gradings on the strands. -/
theorem exists_strandHomotopyEquivalent (D : MarkedSlicedDiagram) {i : ℕ} (hi : i < D.word.length) :
    ∃ (m k : ℕ) (S : Finset ℕ) (X Y : DAOperations m k S 0 0 ∅) (a : X.Gen → ℕ → ℚ)
      (b : Y.Gen → ℕ → ℚ),
      IsUpperProduct D i false i X a ∧ IsUpperProduct D i true i Y b ∧
        (∃ corners defined, IsIteratedProduct Y corners defined ∧ defined) ∧
        StrandHomotopyEquivalent D i Y X b a := by
  obtain ⟨hA, b, X, hX⟩ := areUpperProducts D le_rfl hi
  obtain ⟨h1, h2, f, g, h, h', ⟨⟨hf, hf0⟩, ⟨hg, hg0⟩, ⟨hh, hh0⟩, hh', hh0'⟩, kf, kg, kh, kh'⟩ :=
    hX.chain.keptEquivalent hA.bimodule
  exact ⟨_, _, _, _, _, _, _, hX.product, hX.reduced, ⟨_, _, PartialProduct.iterated _, hA.defined⟩,
    isAdaptedAbove hX.reduced hi hA.occupied hA.upward h1 hX.isGraded.1.keepsStrands,
    isAdaptedAbove hX.product hi hA.occupied hA.upward h2 hX.isGraded.2.keepsStrands, f, g, h, h',
    ⟨hf, kf.keepsStrands, hf0⟩, ⟨hg, kg.keepsStrands, hg0⟩, ⟨hh, kh.keepsStrands, hh0⟩, hh',
    kh'.keepsStrands, hh0'⟩

/-- A chain that keeps gradings is an equivalence of type D structures. -/
theorem IsKeptChain.isEquivalentD {f : ℕ → ℕ} {P Q : GradedOperations ι m k S 0 0 ∅}
    (h : IsKeptChain (Sum.map f id) e e' P Q) : IsEquivalentD f P.1 Q.1 := by
  induction h with
  | rel P Q h =>
    exact .rel _ _ (h.imp (fun ⟨F, H, hD, hW, _⟩ => ⟨F, H, hD, hW⟩) fun ⟨r, hr, _⟩ => ⟨r, hr⟩)
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Equivalent type D structures on a line of two points, all of whose states are the middle
interval, close up to homotopy equivalent complexes. -/
theorem bigradedHomotopyEquivalent_closeUp (hS : S = {1} ∨ S = {2})
    {X Y : DAOperations 2 1 S 0 0 ∅} (hX : X.IsDABimodule) (hY : Y.IsDABimodule) {f : ℕ → ℕ}
    (h : IsEquivalentD f X Y) (hX' : ∀ g, (X.left g).1 = {1}) (hY' : ∀ g, (Y.left g).1 = {1}) :
    BigradedHomotopyEquivalent (closeUp hS X) (closeUp hS Y) := by
  have heven : ∀ {Z : DAOperations 2 1 S 0 0 ∅}, (∀ g, (Z.left g).1 = {1}) → ∀ g h,
      Polynomial.expand (ZMod 2) 2 ((closeUp hS Z).restrictToSquare.coefficient g h) =
        (closeUp hS Z).coefficient g h := fun hZ g h =>
    BigradedVComplex.expand_contract_of_even fun n hn => closeUp_coeff_even hS _ hZ g h hn
  exact bigradedHomotopyEquivalent_iff.2 ⟨closeUp_isComplex hS X hX, closeUp_isComplex hS Y hY,
    homotopyEquivalent_of_restrictToSquare (heven hX') (heven hY')
      (((homotopyEquivalent_restrictToSquare hS X hX').trans
        (homotopyEquivalent_closeUpV hS h)).trans
          (homotopyEquivalent_restrictToSquare hS Y hY').symm)⟩

/-- **Above the global minimum the two type D structures close up to homotopy equivalent
complexes**, one of which is the complex of the diagram on partial Kauffman states. -/
theorem exists_bigradedHomotopyEquivalent (D : MarkedSlicedDiagram) {i : ℕ}
    (hi : i + 1 = D.word.length) :
    ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2}) (X Y : DAOperations 2 1 S 0 0 ∅) (a : X.Gen → ℕ → ℚ)
      (b : Y.Gen → ℕ → ℚ),
      IsUpperProduct D i false i X a ∧ IsUpperProduct D i true i Y b ∧
        D.vComplex = closeUp hS Y ∧ BigradedHomotopyEquivalent (closeUp hS Y) (closeUp hS X) := by
  obtain ⟨d, hd⟩ := D.isMarkedWord_pieces
  have hA := (wordAssembled_start id).foldl hd D.isCircleFree_pieces
  have h := (areUpperProducts D (j := i) le_rfl (by omega)).2
  have havoid := avoidsOuter_foldl D.pieces
  rw [List.take_of_length_le (by simp [MarkedSlicedDiagram.pieces]; omega)] at h
  rw [← D.partialProduct_eq_foldl_pieces] at h hA havoid
  unfold MarkedSlicedDiagram.vComplex
  generalize D.partialProduct = A at h hA havoid ⊢
  obtain ⟨-, hn, hS, hk, hYD, -⟩ := hA
  obtain ⟨b, X, h⟩ := h
  obtain ⟨m, k, S, Y, cY, dY, hcY, tY⟩ := A
  dsimp only at hn hS hk hYD b X h havoid
  simp only [List.length_cons, List.length_nil] at hn hk
  subst hn
  obtain rfl : k = 1 := by omega
  have hS' : S = {1} ∨ S = {2} := by
    rw [hS]
    cases d <;> decide
  refine ⟨S, hS', X.1, Y, _, _, h.product, h.reduced, ?_,
    bigradedHomotopyEquivalent_closeUp hS' hYD h.isDABimodule h.chain.isEquivalentD
      (fun g => congrArg Subtype.val (eq_middleState _ (havoid g)))
      fun g => congrArg Subtype.val (eq_middleState _ (h.avoidsOuter g))⟩
  erw [PartialProduct.close_eq hS']

end ComparisonTheorems.Strands
