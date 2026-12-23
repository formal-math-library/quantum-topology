/-
Three strands of one colour in Rouquier's category of quiver Hecke algebras: the identity of
`E_s^3` is a sum of six orthogonal idempotents that factor through the idempotent `b_3`.
-/
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KLR.NilHeckeThree

/-!
# Three strands of one colour in the category `B`

On `E_s^3` the dots and the crossings satisfy the relations of the nilHecke ring on three
strands (`KacMoody.isNilHecke_cls`). With the Schubert polynomials `u_i` in the dots and the
dual basis `v_i` (`Canon.Lemmas.KLR.NilHeckeThree`), the six 2-morphisms
`KacMoody.B.threeProj`, `u_i` followed by the crossing of all the strands, and the six
2-morphisms `KacMoody.B.threeIncl`, the endomorphism `b_3` followed by `v_i`, satisfy

* `KacMoody.B.threeIncl_comp_threeProj`: `threeIncl i ≫ threeProj j` is `b_3` for `i = j` and
  zero otherwise;
* `KacMoody.B.sum_threeProj_comp_threeIncl`: the sum of the `threeProj i ≫ threeIncl i` is the
  identity of `E_s^3`.

So `E_s^3` is the sum of six copies of the image `E_s^{(3)}` of `b_3`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (s : I)

/-- The class of the dot on the strand `a` of `E_s^3`, in the opposite of the ring of
endomorphisms of `E_s^3`, where products are taken in the order of the diagrams. -/
noncomputable def threeDot (a : ℕ) :=
  cls (fun _ x y => halfRel k Q x y) (List.replicate 3 s) (oneDot k s a (3 - 1 - a))

/-- The class of the crossing of the strands `a` and `a + 1` of `E_s^3`, in the opposite of the
ring of endomorphisms of `E_s^3`. -/
noncomputable def threeCross (a : ℕ) :=
  cls (fun _ x y => halfRel k Q x y) (List.replicate 3 s) (oneCross k s a (3 - 2 - a))

/-- The dots and the crossings of `E_s^3` satisfy the relations of the nilHecke ring on three
strands. -/
theorem isNilHecke_threeDot_threeCross :
    KLRAlgebra.IsNilHecke (threeDot k Q s) (threeCross k Q s) 3 :=
  isNilHecke_cls (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s 3

/-- On `E_s^3`, the staircase of the classes of the dots is the class of the staircase of
dots. -/
theorem nilStair_threeDot :
    KLRAlgebra.nilStair (threeDot k Q s) 3 =
      cls (fun _ x y => halfRel k Q x y) (List.replicate 3 s) (halfStair k s 3) :=
  (cls_halfStair (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s 3).symm

/-- On `E_s^3`, the longest word in the classes of the crossings is the class of the crossing
of all the strands. -/
theorem nilLong_threeCross :
    KLRAlgebra.nilLong (threeCross k Q s) 3 =
      cls (fun _ x y => halfRel k Q x y) (List.replicate 3 s) (halfLong k s 3) :=
  (cls_halfLong s 3).symm

/-- The 2-morphism of `E_s^3` given by the `i`-th Schubert polynomial in the dots followed by
the crossing of all the strands: the projection of `E_s^3` to the `i`-th of its six summands
`E_s^{(3)}`, the image of `b_3`. -/
noncomputable def threeProj (i : Fin 6) : power k Q s 3 ⟶ power k Q s 3 :=
  (KLRAlgebra.schubert (threeDot k Q s) i * KLRAlgebra.nilLong (threeCross k Q s) 3).unop

/-- The 2-morphism of `E_s^3` given by the endomorphism `b_3` followed by the `i`-th polynomial
in the dots of the basis dual to the Schubert polynomials: the inclusion of the `i`-th of the
six summands `E_s^{(3)}` of `E_s^3`. -/
noncomputable def threeIncl (i : Fin 6) : power k Q s 3 ⟶ power k Q s 3 :=
  (KLRAlgebra.nilStair (threeDot k Q s) 3 * KLRAlgebra.nilLong (threeCross k Q s) 3 *
    KLRAlgebra.schubertDual (threeDot k Q s) i).unop

/-- On `E_s^3`, the inclusion of the `i`-th summand followed by the projection to the `j`-th
summand is the idempotent `b_3` for `i = j` and zero otherwise. -/
theorem threeIncl_comp_threeProj (i j : Fin 6) :
    threeIncl k Q s i ≫ threeProj k Q s j = if i = j then divIdem k Q s 3 else 0 := by
  refine (congrArg MulOpposite.unop ((isNilHecke_threeDot_threeCross k Q
    s).nilStair_mul_nilLong_mul_schubertDual_mul i j)).trans ?_
  split_ifs with hij
  · rw [nilStair_threeDot, nilLong_threeCross,
      ← cls_mul (halfStair_mem_cells s 3) (halfLong_mem_cells s 3),
      cls_of_mem (mul_mem_cells (halfStair_mem_cells s 3) (halfLong_mem_cells s 3))]
    rfl
  · rfl

/-- On `E_s^3`, the sum over the six summands of the projection followed by the inclusion is
the identity. -/
theorem sum_threeProj_comp_threeIncl :
    ∑ i, threeProj k Q s i ≫ threeIncl k Q s i = 𝟙 (power k Q s 3) := by
  have h := congrArg MulOpposite.unop
    (isNilHecke_threeDot_threeCross k Q s).sum_schubert_mul_nilLong_mul
  rw [Finset.unop_sum] at h
  exact h

end B

end KacMoody
