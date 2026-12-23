/-
An empty bordism that is cut like a disc.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSpace

/-!
# An empty surface

The height `5` has no points in a box that ends at the height `1`. So its graph is an empty bordism,
with the cuts of a disc.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace AdditionalLemmas.Discs

/-- An empty bordism, cut like a disc. -/
def emptyFamily : PlanarFamily 1 (fun i => ((consFunctor 2).obj
    (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len) 0 :=
  let I : ∀ i : Fin 3,
      IntSimplex ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len 0
    | 0 => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | 1 => IntSimplex.constPair 0 (-2) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | 2 => IntSimplex.const 0 0 0 1 one_pos
  have hI {t : Fin 3 → ℝ} {s : ExtSimplex 0} (ht : (t, s) ∈ boxFamily I) : 5 ≠ t 1 := by
    have h : t 1 < 1 := (ht 1).2
    linarith
  { I := I
    h _ _ := 5
    contDiff _ := contDiff_const
    bounded := ⟨0, fun _ _ _ _ ht h => (hI ht h).elim⟩
    disjoint _ _ _ _ _ ht h _ := (hI ht h).elim
    cut_zero _ _ _ _ _ ht h _ := (hI ht h).elim
    cut_one _ _ _ _ _ ht h _ := (hI ht h).elim }

/-- Its box. -/
theorem lt_of_mem_box_emptyFamily {t : Fin 3 → ℝ} {p : ExtSimplex 0}
    (h : (t, p) ∈ boxFamily emptyFamily.I) : t 1 < 1 :=
  (h 1).2

/-- It has no points. -/
theorem emptyFamily_eq_empty : emptyFamily.toTuple.1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, u, ⟨⟨hx, hx'⟩, -⟩, -⟩ := emptyFamily.mem_graphInf.1 hz
  have h₁ := lt_of_mem_box_emptyFamily hx'
  have h₂ : (5 : ℝ) = x.2.1 1 := hx
  linarith

end AdditionalLemmas.Discs

end
