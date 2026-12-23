/-
Words between the copies of sl_m, and relations of diagrams of gl_m as classes.
-/
import Canon.FoamCategories.Foamation
import Canon.KacMoody.TwoCategory

/-!
# Words and diagrams of the categorified quantum group of `gl_m`

A word in `E_i` and `F_i` keeps the sum of the labels of a weight, so there is no 1-morphism
between the copies of `sl_m` of different sums.  Two neighbouring colours cross twice to the
difference of their dots.

## Main results

* `FoamCat.isEmpty_glWeight_hom`, `FoamCat.glDiagram_cross_cross_next`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {m : ℕ}

/-- There is no word between weights with different sums: the copies of `sl_m` do not meet. -/
theorem isEmpty_glWeight_hom {lam mu : Fin m → ℤ} (h : ∑ a, lam a ≠ ∑ a, mu a)
    (F : glWeight k lam ⟶ glWeight k mu) : IsEmpty F.ι := by
  refine ⟨fun p => h ?_⟩
  have key : ∀ w : List (Letter (Fin (m - 1))),
      ∑ a, wordAct (act (glRoot m)) w lam a = ∑ a, lam a := fun w => by
    induction w with
    | nil => rfl
    | cons l w ih =>
      rw [← ih, wordAct_cons]
      simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (key (F.X p).1.1).symm.trans
    (Finset.sum_congr rfl fun a _ => congrFun (F.X p).1.2 a)

/-- Strands of the colours `i` and `i + 1` that cross twice are minus the dot on `i` plus the dot
on `i + 1`. -/
theorem glDiagram_cross_cross_next {i j : Fin (m - 1)} (hj : (j : ℕ) = i + 1)
    (lam mu : Fin m → ℤ)
    (hmu : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] lam = mu) :
    let f : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
        (glBubble k m) mu := homMk [((1 : ℤˣ), i), (1, j)] hmu
    glDiagram f f (gen k (glRoot m) lam [] (Gen.cross i j) [] *
        gen k (glRoot m) lam [] (Gen.cross j i) []) =
      glDiagram f f (-gen k (glRoot m) lam [] (Gen.dot i) [(1, j)] +
        gen k (glRoot m) lam [(1, i)] (Gen.dot j) []) := by
  intro f
  have hij : j ≠ i := fun e => by simp [e] at hj
  have h' : gen k (glRoot m) lam [] (Gen.cross i j) [] *
        gen k (glRoot m) lam [] (Gen.cross j i) [] -
      KLRAlgebra.evalTwo (glQ k m j i) 1 (gen k (glRoot m) lam [(1, i)] (Gen.dot j) [])
        (gen k (glRoot m) lam [] (Gen.dot i) [(1, j)]) ∈
      ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun a x y => coreRel k (glRoot m) (glQ k m) a x y ∪
          extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) a x y)
        lam [(1, i), (1, j)] [(1, i), (1, j)] :=
    mem_ideal_of_mem (Or.inl (Or.inl ⟨i, j, rfl, rfl, rfl⟩))
      (coreRel_subset_cells (glQ k m) lam _ _ (Or.inl ⟨i, j, rfl, rfl, rfl⟩))
  let cls := cells k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
    [((1 : ℤˣ), i), (1, j)] [((1 : ℤˣ), i), (1, j)]
  have hm₁ : gen k (glRoot m) lam [] (Gen.cross i j) [] *
      gen k (glRoot m) lam [] (Gen.cross j i) [] ∈ cls :=
    mul_mem_cells (gen_cross_mem_cells lam [] i j []) (gen_cross_mem_cells lam [] j i [])
  have hm₂ : -gen k (glRoot m) lam [] (Gen.dot i) [(1, j)] +
      gen k (glRoot m) lam [(1, i)] (Gen.dot j) [] ∈ cls :=
    Submodule.add_mem _ (Submodule.neg_mem _ (gen_dot_mem_cells lam [] i [((1 : ℤˣ), j)]))
      (gen_dot_mem_cells lam [((1 : ℤˣ), i)] j [])
  refine ((dif_pos hm₁).trans ?_).trans (dif_pos hm₂).symm
  refine cell_eq_cell_iff.2 ?_
  have hne : ¬(i : ℕ) = (i : ℕ) + 1 + 1 := by omega
  change _ - _ ∈ ideal k (act (glRoot m)) _ _ _ _ lam [((1 : ℤˣ), i), (1, j)]
    [((1 : ℤˣ), i), (1, j)]
  convert h' using 2
  rw [show glQ k m j i = MvPolynomial.monomial (Finsupp.single 0 1) 1 +
      MvPolynomial.monomial (Finsupp.single 1 1) (-1 : k) by
    simp [glQ, glScalar, hij, hj, hne, MvPolynomial.X],
    KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp [add_comm]

end FoamCat

end
