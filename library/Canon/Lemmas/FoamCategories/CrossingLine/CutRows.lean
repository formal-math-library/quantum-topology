/-
The rows of a cut web as images of the rows at the two middles.
-/
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative
import Canon.Lemmas.FoamCategories.CrossingLine.CutSource
import Canon.Lemmas.FoamCategories.CrossingLine.Middle

/-!
# The rows of a cut web

The two vertices of a cut web carry the rows `e(TL + u) - e(BL + r)` and `e(m') - e(m)`, the
images of the rows at the two middles under the map that sends `L` to `BL + r`, `L'` to `TL + u`
and `m`, `m'` to the two halves of the right middle.

## Main definitions

* `FoamCat.cutMiddle`: the map of the middles into a cut web.
* `FoamCat.cutRow`: the rows of the middles as those of a cut web.

## Main results

* `FoamCat.cutRow_bijective`, `FoamCat.cutMiddle_rows`: **the rows are those at the middles.**
-/

open MvPolynomial

noncomputable section

namespace FoamCat

variable {a b : ℕ} (t : CrossingState a b) {K : Type} [Field K]

/-- The map from the ring of the middles into that of a cut web. -/
def cutMiddle (k : Type) [CommRing k] :
    MiddleRing k (a + t.1) (b - t.1) →ₐ[k] MvPolynomial (cutWeb a b t).Var k :=
  middleHom (unionAlphabet (a + t.1) (cutPart t k 0) (cutPart t k 1))
    (unionAlphabet (a + t.1) (cutPart t k 3) (cutPart t k 4)) (cutPart t k 2) (cutPart t k 5)

/-- The sizes of the two vertices of a cut web. -/
theorem size_cutWeb :
    (cutWeb a b t).size (0 : Fin 2) = a + t.1 ∧ (cutWeb a b t).size (1 : Fin 2) = b - t.1 := by
  have h₂ := t.2
  constructor
  · show ([Sum.inl 3, Sum.inl 4].map (cutWeb a b t).colour).sum = _
    simp [MarkedWeb.colour, cutColour]
    omega
  · show ([Sum.inl 5].map (cutWeb a b t).colour).sum = _
    simp [MarkedWeb.colour, cutColour]

/-- The row of a cut web at a position at the middles. -/
def cutRow : Fin ((a + t.1) + (b - t.1)) → Fin (cutWeb a b t).numRows :=
  Fin.addCases (fun j => (cutWeb a b t).rowAt (0 : Fin 2) (Fin.cast (size_cutWeb t).1.symm j))
    fun j => (cutWeb a b t).rowAt (1 : Fin 2) (Fin.cast (size_cutWeb t).2.symm j)

/-- The rows at the middles are all rows of a cut web. -/
theorem cutRow_bijective : Function.Bijective (cutRow t) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun r => ?_, ?_⟩
  · rw [← (cutWeb a b t).rowAt_row r]
    generalize (cutWeb a b t).row r = x
    obtain ⟨v, i⟩ := x
    revert v
    show ∀ v : Fin 2, _
    intro v
    fin_cases v <;> intro i
    · exact ⟨Fin.castAdd _ (Fin.cast (size_cutWeb t).1 i), by simp [cutRow]⟩
    · exact ⟨Fin.natAdd _ (Fin.cast (size_cutWeb t).2 i), by simp [cutRow]⟩
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact (congrArg₂ (· + ·) (size_cutWeb t).1 (size_cutWeb t).2).symm.trans
      (Fin.sum_univ_two fun v : Fin 2 => (cutWeb a b t).size v).symm

/-- A telescoping quotient at a number of variables given by an equal number. -/
theorem telescopingQuotient_cast {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {m m' : ℕ}
    (h : m' = m) (N : ℕ) (x y : Fin m' → A) (i : Fin m') :
    telescopingQuotient k (powerSumInElementary k m' N) x y i =
      telescopingQuotient k (powerSumInElementary k m N) (x ∘ Fin.cast h.symm)
        (y ∘ Fin.cast h.symm) (Fin.cast h i) := by
  subst h
  rfl

/-- The first entry of a row at a vertex. -/
theorem rowLeft_rowAt {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (N : ℕ)
    (v : Fin W.numVertices) (i : Fin (W.size v)) :
    W.rowLeft K N (W.rowAt v i) = telescopingQuotient K (powerSumInElementary K (W.size v) N)
      (fun j => W.esymmUnion K (W.outs v) ((j : ℕ) + 1))
      (fun j => W.esymmUnion K (W.ins v) ((j : ℕ) + 1)) i := by
  have h : ∀ x : (Σ v : Fin W.numVertices, Fin (W.size v)), x = ⟨v, i⟩ →
      telescopingQuotient K (powerSumInElementary K (W.size x.1) N)
        (fun j => W.esymmUnion K (W.outs x.1) ((j : ℕ) + 1))
        (fun j => W.esymmUnion K (W.ins x.1) ((j : ℕ) + 1)) x.2 =
      telescopingQuotient K (powerSumInElementary K (W.size v) N)
        (fun j => W.esymmUnion K (W.outs v) ((j : ℕ) + 1))
        (fun j => W.esymmUnion K (W.ins v) ((j : ℕ) + 1)) i := by
    rintro x rfl
    rfl
  exact h _ (W.row_rowAt v i)

/-- The rows of a cut web are the images of those at the middles. -/
theorem cutMiddle_rows (N : ℕ) (j : Fin ((a + t.1) + (b - t.1))) :
    cutMiddle t K (middleRight K _ _ j) = (cutWeb a b t).rowRight K (cutRow t j) ∧
      cutMiddle t K (middleLeft K _ _ N j) = (cutWeb a b t).rowLeft K N (cutRow t j) := by
  have hr := rowRight_cutWeb (K := K) t
  have e₅ : ∀ (x : Fin 6) (i : Fin (cutColour a b t x)),
      (cutWeb a b t).esymmUnion K [Sum.inl x] ((i : ℕ) + 1) = cutPart t K x i := fun x i => by
    rw [MarkedWeb.esymmUnion_eq, (cutWeb a b t).unionPoly_singleton, segmentPoly_cutPart,
      coeff_succ_alphabetPoly, dif_pos i.isLt]
  have hu : ∀ {p q m m' : ℕ} {A : Type} [CommRing A] (u : Fin p → A) (w : Fin q → A)
      (i : Fin m) {h : m = m'},
      unionAlphabet m u w i = unionAlphabet m' u w (Fin.cast h i) := fun _ _ _ => rfl
  refine Fin.addCases (fun i => ⟨?_, ?_⟩) (fun i => ⟨?_, ?_⟩) j
  · refine (middleHom_middleRight _ _ _ _ _).trans ?_
    rw [Fin.append_left, show cutRow t (Fin.castAdd _ i) = _ from Fin.addCases_left i]
    refine Eq.trans ?_ (hr.1 _).symm
    exact congrArg₂ (· - ·) (hu _ _ i) (hu _ _ i)
  · rw [show cutRow t (Fin.castAdd _ i) = _ from Fin.addCases_left i]
    refine Eq.trans ?_ (rowLeft_rowAt _ N _ _).symm
    refine (congrArg (cutMiddle t K) (Fin.append_left _ _ i)).trans
      ((map_telescopingQuotient _ _ _ _ i).trans ?_)
    refine Eq.trans ?_ (telescopingQuotient_cast (size_cutWeb t).1 N _ _ _).symm
    refine congr (congrArg₂ (fun x y => telescopingQuotient K _ x y) (funext fun l => ?_)
      (funext fun l => ?_)) (Fin.ext rfl)
    · exact (aeval_X _ _).trans (coeff_unionPoly_cut t 3 4 l)
    · exact (aeval_X _ _).trans (coeff_unionPoly_cut t 0 1 l)
  · refine (middleHom_middleRight _ _ _ _ _).trans ?_
    rw [Fin.append_right, show cutRow t (Fin.natAdd _ i) = _ from Fin.addCases_right i]
    exact Eq.trans rfl (hr.2 _).symm
  · rw [show cutRow t (Fin.natAdd _ i) = _ from Fin.addCases_right i]
    refine Eq.trans ?_ (rowLeft_rowAt _ N _ _).symm
    refine (congrArg (cutMiddle t K) (Fin.append_right _ _ i)).trans
      ((map_telescopingQuotient _ _ _ _ i).trans ?_)
    refine Eq.trans ?_ (telescopingQuotient_cast (size_cutWeb t).2 N _ _ _).symm
    refine congr (congrArg₂ (fun x y => telescopingQuotient K _ x y) (funext fun l => ?_)
      (funext fun l => ?_)) (Fin.ext rfl)
    · exact (aeval_X _ _).trans (e₅ 5 l).symm
    · exact (aeval_X _ _).trans (e₅ 2 l).symm

end FoamCat
