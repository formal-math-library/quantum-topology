/-
The endomorphism `b_2` of Rouquier's monoidal category of quiver Hecke algebras in the model on
two strands.
-/
import Canon.Lemmas.KacMoody.Half

/-!
# The endomorphism `b_2` in the two-strand model

For one colour over a nontrivial ring, the two-strand model `KacMoody.twoStrand` tells the
endomorphism `b_2 = x₁ ; τ` of `E E` apart from its neighbours:

* `KacMoody.halfDivCell_two_ne_cross_comp_dot`: `b_2` is not `τ ; x₁`;
* `KacMoody.halfDivCell_two_ne_dot`: `b_2` is not `x₁`;
* `KacMoody.halfDivCell_two_ne_id`: `b_2` is not the identity.
-/

universe w

open PresentedBicategory CategoryTheory Bicategory

namespace KacMoody

variable {k : Type w} [CommRing k]

/-- For one colour over a nontrivial ring, `b_2` is not the crossing followed by the dot on the
first strand: in `b_2` the dots come first. -/
theorem halfDivCell_two_ne_cross_comp_dot [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 2 ()))
          ≠
      halfCrossCell () () ≫ (halfWord [()] ◁ halfDotCell ()) := by
  intro h
  simp only [halfDivCell, halfCrossCell, halfDotCell, whiskerLeft_cell, cell_comp_cell] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h)
  have h3 := congrFun (congrFun h1 0) 0
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι,
    twoX, twoT, List.range_succ] at h3

/-- For one colour over a nontrivial ring, `b_2` is not the dot on the first strand alone: the
crossing of the two strands follows the dots. -/
theorem halfDivCell_two_ne_dot [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 2 ()))
          ≠
      halfWord [()] ◁ halfDotCell () := by
  intro h
  simp only [halfDivCell, halfDotCell, whiskerLeft_cell] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h)
  have h3 := congrFun (congrFun h1 0) 0
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι,
    twoX, twoT, List.range_succ] at h3

/-- For one colour over a nontrivial ring, `b_2` is not the identity of `E E`. -/
theorem halfDivCell_two_ne_id [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 2 ()))
          ≠ 𝟙 _ := by
  intro h
  rw [halfDivCell, id_eq_cell] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h)
  have h3 := congrFun (congrFun h1 1) 1
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, twoX, twoT,
    List.range_succ] at h3

end KacMoody
