/-
Dot migration at a merge.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites

/-!
# Dot migration at a merge

The relation is imposed at splits; bending the seam with a cup and an unzip turns it into the
migration at a merge.

* `FurtherTheory.dot_migration_merge`: the migration at a merge.
-/

universe u

open PresentedBicategory

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (L R : List ℕ) (a b : ℕ)

/-- An elementary symmetric function on the edge out of a merge passes to the two edges that
come into it. -/
theorem dot_migration_merge (h : a + b ≤ n) (j : Fin (a + b)) :
    FoamEq k n (some (eraseZeros (L ++ [a, b] ++ R))) (mergeWord L a b) (mergeWord L a b)
      (whisk k [] (mergeWord L a b) (facetDecor k L (a + b) R (MvPolynomial.X j)))
      (whisk k (mergeWord L a b) [] (∑ i ∈ Finset.range ((j : ℕ) + 2),
        facetDecor k L a (b :: R) (elemSymm k a i) *
          facetDecor k (L ++ [a]) b R (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))))) := by
  set M := mergeWord L a b
  set S := splitWord L a b
  set o := some (eraseZeros (L ++ [a, b] ++ R))
  set o' := some (eraseZeros (L ++ [a + b] ++ R))
  set D := ∑ i ∈ Finset.range ((j : ℕ) + 2),
    facetDecor k L a (b :: R) (elemSymm k a i) *
      facetDecor k (L ++ [a]) b R (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))) with hD
  have hM : wordAct (webAct n) M o = o' := wordAct_mergeWord L a b R h
  have hS : wordAct (webAct n) S o' = o := wordAct_splitWord L a b R
  have hE : facetDecor k L (a + b) R (MvPolynomial.X j) ∈ foamCells k n o' [] [] :=
    facetDecor_mem L (a + b) R _
  have hDm : D ∈ foamCells k n o [] [] :=
    Submodule.sum_mem _ fun i _ => mul_mem_cells (y := [])
      (by simpa [o] using facetDecor_mem (k := k) (n := n) L a (b :: R) (elemSymm k a i))
      (by simpa [o] using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R
            (elemSymm k b ((j : ℕ) + 1 - (i : ℤ))))
  have hcup : pieceCell k L (.cup a b) R ∈ foamCells k n o' [] (M ++ S) :=
    pieceCell_cup_mem L a b R h
  have hunzip : pieceCell k L (.unzip a b) R ∈ foamCells k n o (S ++ M) [] :=
    pieceCell_unzip_mem L a b R h
  set η := whisk k [] M (pieceCell k L (.cup a b) R) with hη'
  set ε := whisk k M [] (pieceCell k L (.unzip a b) R) with hε'
  have hη : η ∈ foamCells k n o M (M ++ S ++ M) := whisk_mem [] M hcup hM (by simp) (by simp)
  have hε : ε ∈ foamCells k n o (M ++ S ++ M) M :=
    whisk_mem M [] hunzip rfl (by simp) (by simp)
  have hzig : FoamEq k n o M M (η * ε) 1 := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells hη hε) (one_mem_cells _ _)
    exact .inl (.inl (.inl (.inl (.inr (.inl ⟨L, a, b, R, rfl, rfl, rfl, .inl rfl⟩)))))
  have hmig : FoamEq k n o' S S (whisk k S [] (facetDecor k L (a + b) R (MvPolynomial.X j)))
      (whisk k [] S D) := by
    rw [hD, map_sum]
    exact dot_migration (k := k) (n := n) L R a b j
  -- the decoration passes the cup and migrates at its split
  have hup : FoamEq k n o' [] (M ++ S)
      (facetDecor k L (a + b) R (MvPolynomial.X j) * pieceCell k L (.cup a b) R)
      (pieceCell k L (.cup a b) R * whisk k M S D) := by
    have e₁ := FoamEq.exchange hE (wordAct_nil o') hcup
    simp only [whisk_nil, List.append_nil] at e₁
    refine e₁.symm.trans (FoamEq.mul_left hcup ?_)
    have e₂ := hmig.whisk M [] (o := o') (wordAct_nil o') (X := M ++ S) (Y := M ++ S)
      (by simp) (by simp)
    simpa [whisk_whisk] using e₂
  -- on the split of the bent merge it passes the unzip
  have hdown : FoamEq k n o (S ++ M) []
      (whisk k [] (S ++ M) D * pieceCell k L (.unzip a b) R)
      (pieceCell k L (.unzip a b) R * D) := by
    have e := FoamEq.exchange hunzip (show wordAct (webAct n) (S ++ M) o = o by
      rw [wordAct_append, hM, hS]) hDm
    simpa [whisk_nil] using e
  have hE' : whisk k [] M (facetDecor k L (a + b) R (MvPolynomial.X j)) ∈
      foamCells k n o M M := whisk_mem [] M hE hM (by simp) (by simp)
  have hmid := hup.whisk [] M hM (X := M) (Y := M ++ S ++ M) (by simp) (by simp)
  have hlow := hdown.whisk M [] (wordAct_nil o) (X := M ++ S ++ M) (Y := M) (by simp) (by simp)
  simp only [map_mul, whisk_whisk, List.nil_append, List.append_nil] at hmid hlow
  rw [← hη'] at hmid
  rw [← hε'] at hlow
  have f₁ := (FoamEq.mul_left hE' hzig.symm)
  rw [mul_one, ← mul_assoc] at f₁
  refine f₁.trans ((hmid.mul_right hε).trans ?_)
  rw [mul_assoc]
  refine (FoamEq.mul_left hη hlow).trans ?_
  rw [← mul_assoc]
  simpa using hzig.mul_right (whisk_mem M [] hDm rfl (X := M) (Y := M) (by simp) (by simp))

end FurtherTheory
