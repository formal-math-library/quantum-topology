/-
The Euler characteristic of foam homology as a sum over states, with the skein relation.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.EulerCharacteristic
import Canon.Lemmas.FurtherTheory.FoamComparison.WordPolynomials
import Canon.Lemmas.FoamCategories.Comparison.ModelComparison

/-!
# The Euler characteristic of foam homology

The foams from the complex of a diagram to a shift of the identity form a complex that is split
into the summands of the states of the diagram.  So the Euler characteristic of its homology is a
signed sum over the states.  The two states of a crossing of strands of colour `1` are the identity
and a product of two divided powers; the second is the same at both crossings, which gives the
skein relation.

* `FurtherTheory.FoamComparison.stateSum`: the sum over the states.
* `FurtherTheory.FoamComparison.stateSum_crossing`: **the skein relation**.
* `FurtherTheory.FoamComparison.exists_eulerChar_dualFoamHomology`: **the Euler characteristic**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat LaurentPolynomial
  Diagram.Layered

noncomputable section

universe u

namespace FurtherTheory.FoamComparison

variable {n : ℕ}

/-- The signed sum over the states of a sequence of layers of the polynomials of their words. -/
def stateSum (M : List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ) (s : ℕ) :
    List (LinkLayer n) → List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ
  | [], w => M w
  | l :: ls, w => ∑ t : LayerState l, C ((layerDegree l t).negOnePow : ℤ) * T (-layerDegree l t) *
      stateSum M s ls (stateLetters s l t ++ w)

variable {M : List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ} {s : ℕ}

/-- It is the sum over the tuples of states. -/
theorem stateSum_eq_sum : ∀ (ls : List (LinkLayer n)) (w : List (ℤˣ × ℕ × ℕ)),
    stateSum M s ls w = ∑ τ : PathState ls, C ((pathDegree τ).negOnePow : ℤ) * T (-pathDegree τ) *
      M (diagramLetters s ls τ ++ w)
  | [], w => by
    have : Unique (PathState ([] : List (LinkLayer n))) :=
      ⟨⟨fun i => i.elim0⟩, fun τ => funext fun i => i.elim0⟩
    rw [Fintype.sum_unique]
    simp [stateSum, pathDegree, diagramLetters]
  | l :: ls, w => by
    rw [← (pathStateEquiv l ls).sum_comp, Fintype.sum_prod_type, stateSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [stateSum_eq_sum ls, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : pathDegree (pathStateEquiv l ls (t, σ)) = layerDegree l t + pathDegree σ :=
      Fin.sum_univ_succ _
    have h2 : diagramLetters s (l :: ls) (pathStateEquiv l ls (t, σ)) =
        diagramLetters s ls σ ++ stateLetters s l t := rfl
    rw [h1, h2, Int.negOnePow_add, neg_add, T_add, List.append_assoc]
    push_cast
    rw [C.map_mul]
    ring

/-- Exponents that are zero can be left out. -/
theorem stateSum_insert {e : List (ℤˣ × ℕ × ℕ)} (hM : ∀ u v, M (u ++ (e ++ v)) = M (u ++ v)) :
    ∀ (ls : List (LinkLayer n)) (u v : List (ℤˣ × ℕ × ℕ)),
      stateSum M s ls (u ++ (e ++ v)) = stateSum M s ls (u ++ v)
  | [], u, v => hM u v
  | l :: ls, u, v => Finset.sum_congr rfl fun t _ => by
    rw [← List.append_assoc, stateSum_insert hM ls, List.append_assoc]

/-- A forward strand of colour `1`. -/
def thinStrand (hn : 2 ≤ n) : Strand n :=
  ⟨1, one_pos, hn, true⟩

/-- **The skein relation**: the states in which the strands run side by side tell the two crossings
of forward strands of colour `1` apart, and the others are the same at both. -/
theorem stateSum_crossing (hn : 2 ≤ n) (p q : List (Strand n))
    (hM : ∀ u v, M (u ++ ([(1, p.length, 0), (-1, p.length, 0)] ++ v)) = M (u ++ v))
    (B : List (LinkLayer n)) : ∀ (A : List (LinkLayer n)) (w : List (ℤˣ × ℕ × ℕ)),
    stateSum M s (A ++ (p, Piece.cross (thinStrand hn) (thinStrand hn) false, q) :: B) w -
        stateSum M s (A ++ (p, Piece.cross (thinStrand hn) (thinStrand hn) true, q) :: B) w =
      (T (-1) - T 1) * stateSum M s (A ++ B) w
  | [], w => by
    have key : ∀ over, stateSum M s
        ([] ++ (p, Piece.cross (thinStrand hn) (thinStrand hn) over, q) :: B) w =
      stateSum M s B ([(1, p.length, 1), (-1, p.length, 1)] ++ w) -
        T (if over then -1 else 1) * stateSum M s B w := fun over => by
      have hu : (Finset.univ : Finset (CrossingState 1 1)) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      refine (Finset.sum_congr hu fun _ _ => rfl).trans ((Finset.sum_pair (by decide)).trans ?_)
      have h0 : stateSum M s B ([(1, p.length, 0), (-1, p.length, 0)] ++ w) = stateSum M s B w :=
        stateSum_insert hM B [] w
      have e0 : stateLetters s ((p, Piece.cross (thinStrand hn) (thinStrand hn) over, q) :
          LinkLayer n) (⟨0, by decide⟩ : CrossingState 1 1) =
            [(1, p.length, 0), (-1, p.length, 0)] := rfl
      have e1 : stateLetters s ((p, Piece.cross (thinStrand hn) (thinStrand hn) over, q) :
          LinkLayer n) (⟨1, by decide⟩ : CrossingState 1 1) =
            [(1, p.length, 1), (-1, p.length, 1)] := rfl
      have d0 : layerDegree ((p, Piece.cross (thinStrand hn) (thinStrand hn) over, q) :
          LinkLayer n) (⟨0, by decide⟩ : CrossingState 1 1) = if over then 1 else -1 := by
        cases over <;> rfl
      have d1 : layerDegree ((p, Piece.cross (thinStrand hn) (thinStrand hn) over, q) :
          LinkLayer n) (⟨1, by decide⟩ : CrossingState 1 1) = 0 := by
        cases over <;> rfl
      rw [e0, e1, d0, d1, h0]
      cases over <;> simp <;> ring
    rw [key, key]
    simp
    ring
  | l :: A, w => by
    simp only [List.cons_append, stateSum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_sub, stateSum_crossing hn p q hM B A]
    ring

/-- The coefficients of a sum of multiples. -/
theorem coeff_sum_C_mul_T_mul {ι : Type*} [Fintype ι] (a b : ι → ℤ) (P : ι → LaurentPolynomial ℤ)
    (j : ℤ) : (∑ t, C (a t) * T (b t) * P t).coeff j = ∑ t, a t * (T (b t) * P t).coeff j := by
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_assoc, ← smul_eq_C_mul]
  rfl

variable {k : Type u} [Field k] [CharZero k]
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **The Euler characteristic of the dual foam homology** of a diagram with forward crossings is
the signed sum over its states, for polynomials of the words that do not see exponents that are
zero. -/
theorem exists_eulerChar_dualFoamHomology (hΦ : IsFoamation n Φ) (hn : 2 ≤ n) :
    ∃ M : List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ,
      (∀ D : LinkDiagram n, (∀ l ∈ D.1, IsForwardLayer l) → FitsStage s D.1 → ∀ j,
        GradedObject.eulerChar (ComplexShape.up ℤ)
            (fun i => dualFoamHomology (foamComplex hΦ D) i j) =
          (stateSum M s D.1 []).coeff (-j)) ∧
      ∀ u e v, (∀ x ∈ e, x.2.2 = 0) → M (u ++ (e ++ v)) = M (u ++ v) := by
  have hs : HasScalarEnd k n (eraseZeros (labels (stageWeight s ([] : List (Strand n))))) := by
    rw [eraseZeros_labels_stageWeight_empty (by omega)]
    exact hasScalarEnd_replicate (one_le_two.trans hn) s
  obtain ⟨M, hM, hM'⟩ := exists_wordPolynomial
    (hΦ.unitSurvives_of_hasScalarEnd isBounded_stageWeight_empty hs)
    not_isBounded_act_stageWeight_empty
  refine ⟨M, fun D hD hf j => ?_, hM'⟩
  obtain ⟨e⟩ := hΦ.nonempty_directComplex_killedDiagram D
  rw [← ladderComplex_eq_directComplex hΦ D.2 fun l hl _ _ _ => (hD l hl).forward] at e
  have hiso := fun i => hΦ.nonempty_dualFoamHomology_iso (ladderComplex hΦ D.1 D.2)
    (killedDiagram k s D) e i j
  obtain ⟨S, eS, hdeg, -, -⟩ := exists_pathSplitting (k := k) (s := s) D.1 [] [] D.2 hD
  obtain ⟨hw, φ, -⟩ := exists_pathForm (k := k) (s := s) D.1 [] [] D.2 hD hf (by simp)
  have hfin := fun τ => finrank_foamsTo hΦ isBounded_stageWeight_empty hs j
    ((hM (diagramLetters s D.1 τ) (hw τ) (-pathDegree τ)).of_iso (eS τ ≪≫ φ τ))
  let F : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{u} k :=
    hΦ.foamsTo (stageWeight s ([] : List (Strand n))) j
  have : F.Additive := hΦ.foamsTo_additive (stageWeight s ([] : List (Strand n))) j
  refine Eq.trans (finsum_congr fun i => ?_)
    ((homologyEulerChar_of_splitting (S.op.map F) fun τ => (hfin τ).1).trans ?_)
  · exact congrArg (fun d : ℕ => (i.negOnePow : ℤ) * (d : ℤ))
      (hiso i).some.toLinearEquiv.finrank_eq
  · rw [stateSum_eq_sum, coeff_sum_C_mul_T_mul]
    refine Finset.sum_congr rfl fun τ _ => congrArg₂ HMul.hMul ?_ ?_
    · exact congrArg Units.val ((Int.negOnePow_neg (S.deg τ)).trans (congrArg _ (hdeg τ)))
    · rw [List.append_nil]
      exact (hfin τ).2

end FurtherTheory.FoamComparison
