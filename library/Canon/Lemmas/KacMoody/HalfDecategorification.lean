/-
Lemmas on the split Grothendieck rings of Rouquier's monoidal category of quiver Hecke algebras.
-/
import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.HalfTrace

/-!
# The split Grothendieck rings of the category `B`: lemmas

The unit and the products of classes of objects in the ring `B_i^{≤1}` of Rouquier's category
`B` of quiver Hecke algebras, the decomposition of `E_s E_s` into two copies of the second
divided power (`KacMoody.B.K0.of_E_mul_self`, and `KacMoody.B.gradedDivClass_two_smul` with
the grading shifts), and classes told apart by the traces of
`Canon.Lemmas.KacMoody.HalfTrace`:

* `KacMoody.B.divClass_two_ne_of_comp`: for one colour, the class of the second divided power
  is not the class of `E E`;
* `KacMoody.B.K0.of_mul_of_ne`: for two colours and `Q 0 1` without constant term, the classes
  of `E_0 E_1` and `E_1 E_0` are different;
* `KacMoody.B.gradedK0.of_mul_of_ne`: the same in the graded ring, with any grading shifts;
* `KacMoody.B.gradedK0.of_one_ne`: the classes of the unit object with different grading
  shifts are different.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The unit of `B_i^{≤1}` is the class of the unit object. -/
theorem K0.one_eq : (1 : K0 k Q) = K0.of k Q (𝟙 (obj k Q)) :=
  (SplitGrothendieck.classOf_id _).symm

/-- In `B_i^{≤1}` the product of the classes of two objects `M` and `N` is the class of the
object `M N`, which is the composite `N ≫ M` of 1-morphisms. -/
theorem K0.of_mul_of (M N : obj k Q ⟶ obj k Q) :
    K0.of k Q M * K0.of k Q N = K0.of k Q (N ≫ M) :=
  SplitGrothendieck.classOf_comp N M

/-- Isomorphic objects of `B` have the same class in `B_i^{≤1}`. -/
theorem K0.of_eq_of_iso {M N : obj k Q ⟶ obj k Q} (i : M ≅ N) : K0.of k Q M = K0.of k Q N :=
  SplitGrothendieck.classOf_eq_of_iso i

/-- In `B_i^{≤1}` the square of the class of `E_s` is twice the class of the second divided
power: `[E_s]^2 = [E_s^{(2)}] + [E_s^{(2)}]`. -/
theorem K0.of_E_mul_self (s : I) :
    K0.of k Q (E k Q s) * K0.of k Q (E k Q s) = divClass k Q s 2 + divClass k Q s 2 := by
  rw [K0.of_mul_of]
  have he : ((E k Q s ◁ dot k Q s) ≫ cross k Q s s) ≫ (E k Q s ◁ dot k Q s) ≫ cross k Q s s =
      (E k Q s ◁ dot k Q s) ≫ cross k Q s s := by
    have h := divIdem_comp_divIdem k Q s 2
    have h2 : divIdem k Q s 2 = (E k Q s ◁ dot k Q s) ≫ cross k Q s s := halfDivCell_two s
    rw [h2] at h
    exact h
  have hd : divClass k Q s 2 = SplitGrothendieck.classOfIdem (E k Q s ≫ E k Q s)
      ((E k Q s ◁ dot k Q s) ≫ cross k Q s s) he :=
    SplitGrothendieck.classOfIdem_congr _ (halfDivCell_two s) _ _
  rw [hd]
  exact classOf_eq_add_of_factor he he (cross k Q s s)
    (-((E k Q s ◁ dot k Q s) ≫ cross k Q s s ≫ (dot k Q s ▷ E k Q s)))
    (halfCross_comp_split (Q := Q) (fun _ _ => subset_rfl) s)
    (halfSplit_comp_cross (Q := Q) (fun _ _ => subset_rfl) s)

/-- In the graded category `B`, the object `E_s E_s` with a grading shift `t` has the class of
the image of `b_2` with the shift `t` plus the class of the image of `b_2` with the shift
`t + 2 d_s`. -/
theorem gradedK0.of_E_comp_self (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (t : ℤ) :
    letI := grading k Q C hQ
    gradedK0.of k Q C hQ (E k Q s ≫ E k Q s) t =
      SplitGrothendieck.classOfShiftedIdem (power k Q s 2) t (divIdem k Q s 2)
          (divIdem_comp_divIdem k Q s 2) (divIdem_mem_grading k Q C hQ s 2) +
        SplitGrothendieck.classOfShiftedIdem (power k Q s 2) (t + 2 * (C.d s : ℤ))
          (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2)
          (divIdem_mem_grading k Q C hQ s 2) := by
  let _ := grading k Q C hQ
  have h2 : divIdem k Q s 2 = (E k Q s ◁ dot k Q s) ≫ cross k Q s s := halfDivCell_two s
  have hx : dot k Q s ∈ Grading.deg (E k Q s) (E k Q s) (2 * (C.d s : ℤ)) :=
    PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (PresentedBicategory.mem_homogeneousPart_of_eq
        (halfDot_mem_homogeneousPart C.pairing [] s [])
        (by rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]))
  have hτ : cross k Q s s ∈ Grading.deg (E k Q s ≫ E k Q s) (E k Q s ≫ E k Q s)
      (-((C.d s : ℤ) * C.cartan s s)) :=
    PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (halfCross_mem_homogeneousPart C.pairing [] s s [])
  have hη : cross k Q s s ∈ Grading.deg (power k Q s 2) (power k Q s 2)
      (t - (t + 2 * (C.d s : ℤ))) :=
    Grading.mem_of_eq (by rw [C.cartan_diag]; ring) hτ
  have hx1 : E k Q s ◁ dot k Q s ∈ Grading.deg (E k Q s ≫ E k Q s) (E k Q s ≫ E k Q s)
      (2 * (C.d s : ℤ)) := Grading.whiskerLeft_mem (E k Q s) hx
  have hx2 : dot k Q s ▷ E k Q s ∈ Grading.deg (E k Q s ≫ E k Q s) (E k Q s ≫ E k Q s)
      (2 * (C.d s : ℤ)) := Grading.whiskerRight_mem (E k Q s) hx
  have hθ : -((E k Q s ◁ dot k Q s) ≫ cross k Q s s ≫ (dot k Q s ▷ E k Q s)) ∈
      Grading.deg (power k Q s 2) (power k Q s 2) (t + 2 * (C.d s : ℤ) - t) :=
    Grading.mem_of_eq (by rw [C.cartan_diag]; ring)
      (neg_mem (Grading.comp_mem hx1 (Grading.comp_mem hτ hx2)))
  have h₁ : cross k Q s s ≫
      (-((E k Q s ◁ dot k Q s) ≫ cross k Q s s ≫ (dot k Q s ▷ E k Q s))) =
      𝟙 (power k Q s 2) - divIdem k Q s 2 := by
    rw [h2]
    exact halfCross_comp_split (Q := Q) (fun _ _ => subset_rfl) s
  have h₂ : (-((E k Q s ◁ dot k Q s) ≫ cross k Q s s ≫ (dot k Q s ▷ E k Q s))) ≫ cross k Q s s =
      divIdem k Q s 2 := by
    rw [h2]
    exact halfSplit_comp_cross (Q := Q) (fun _ _ => subset_rfl) s
  exact classOfShiftedIdem_eq_add_of_factor (f := power k Q s 2) (g := power k Q s 2) t
    (t + 2 * (C.d s : ℤ)) _ _ _ _ _ _ hη hθ h₁ h₂

/-- The unit of `B_{•i}^{≤1}` is the class of the unit object without shift. -/
theorem gradedK0.one_eq (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    (1 : gradedK0 k Q C hQ) = gradedK0.of k Q C hQ (𝟙 (obj k Q)) 0 := by
  let _ := grading k Q C hQ
  exact (SplitGrothendieck.classOf_id (Shifted.mk (obj k Q))).symm

/-- In `B_{•i}^{≤1}` the product of the classes of two objects `M` and `N` with grading shifts
is the class of the object `M N`, the composite `N ≫ M` of 1-morphisms, with the sum of the
shifts. -/
theorem gradedK0.of_mul_of (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (M N : obj k Q ⟶ obj k Q) (s t : ℤ) :
    gradedK0.of k Q C hQ M s * gradedK0.of k Q C hQ N t =
      gradedK0.of k Q C hQ (N ≫ M) (t + s) := by
  let _ := grading k Q C hQ
  have h := SplitGrothendieck.classOf_comp (B := Shifted (B k Q)) (a := Shifted.mk (obj k Q))
    (b := Shifted.mk (obj k Q)) (c := Shifted.mk (obj k Q))
    (Shifted.Hom.mk N t : Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q)))
    (Shifted.Hom.mk M s : Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q)))
  exact h

/-- In `B_{•i}^{≤1}` the monomial `T ^ n` acts by the grading shift by `n`. -/
theorem gradedK0.T_smul_of (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (M : obj k Q ⟶ obj k Q) (t n : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • gradedK0.of k Q C hQ M t =
      gradedK0.of k Q C hQ M (t + n) := by
  let _ := grading k Q C hQ
  exact SplitGrothendieck.T_smul_classOfShiftedIdem M t n (𝟙 M) (Category.id_comp _)
    (Grading.id_mem _)

/-- The class of the graded divided power `E_s^{(1)}` is the class of `E_s` without shift. -/
theorem gradedDivClass_one_eq (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    gradedDivClass k Q C hQ s 1 = gradedK0.of k Q C hQ (E k Q s) 0 := by
  let _ := grading k Q C hQ
  exact classOfShiftedIdem_congr (E k Q s) (by simp [divShift]) (halfDivCell_one s) _ _ _ _

/-- In `B_{•i}^{≤1}` the class of `E_s E_s` is `(T^{d_s} + T^{-d_s}) [E_s^{(2)}]`: the two
summands `E_s^{(2)}` of `E_s E_s` carry the grading shifts `d_s` and `-d_s`. -/
theorem gradedDivClass_two_smul (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    (LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ)) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 2 =
      gradedK0.of k Q C hQ (E k Q s ≫ E k Q s) 0 := by
  let _ := grading k Q C hQ
  have h1 := SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q s 2) (divShift C s 2)
    (C.d s : ℤ) (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2)
    (divIdem_mem_grading k Q C hQ s 2)
  have h2 := SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q s 2) (divShift C s 2)
    (-(C.d s : ℤ)) (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2)
    (divIdem_mem_grading k Q C hQ s 2)
  have h3 := gradedK0.of_E_comp_self k Q C hQ s 0
  refine (add_smul _ _ _).trans (Eq.trans ?_ h3.symm)
  refine (congrArg₂ (· + ·) h1 h2).trans ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · exact classOfShiftedIdem_congr _ (by simp [divShift]) rfl _ _ _ _
  · exact classOfShiftedIdem_congr _ (by simp [divShift]; ring) rfl _ _ _ _

/-- On `E_s^n` in the category `B`, the crossing of all the strands followed by the staircase of
dots, which is `b_n` turned upside down, is an idempotent. -/
theorem long_stair_comp_self (s : I) (n : ℕ) :
    (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n)
        (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) :
      power k Q s n ⟶ power k Q s n) ≫
        cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
          (halfLong k s n * halfStair k s n)
          (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) =
      cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n)
        (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) :=
  halfLong_mul_halfStair_comp_self (Q := Q) (fun _ _ => subset_rfl) s n

/-- On `E_s^n`, the crossing of all the strands followed by the staircase of dots has degree
zero in the grading of `B`. -/
theorem long_stair_mem_grading (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) :
    (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n)
        (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) :
      power k Q s n ⟶ power k Q s n) ∈
      (grading k Q C hQ).deg (power k Q s n) (power k Q s n) 0 :=
  PresentedBicategory.mk_mem_grading_deg _ _ _
    (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (halfLong_mem_homogeneousPart C.pairing s n)
        (halfStair_mem_homogeneousPart C.pairing s n)) (neg_add_cancel _))

/-- In `B_{•i}^{≤1}`, the image of `b_n` on `E_s^n` with the grading shift `t + n (n - 1) d_s`
has the class of the image of `b_n` turned upside down with the grading shift `t`: the staircase
of dots, of degree `n (n - 1) d_s`, and the crossing of all the strands, of the opposite degree,
are inverse isomorphisms between the two images. -/
theorem classOfShiftedIdem_divIdem_eq_long_stair (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) (n : ℕ) (t : ℤ) :
    letI := grading k Q C hQ
    SplitGrothendieck.classOfShiftedIdem (power k Q s n) (t + 2 * divShift C s n)
        (divIdem k Q s n) (divIdem_comp_divIdem k Q s n) (divIdem_mem_grading k Q C hQ s n) =
      SplitGrothendieck.classOfShiftedIdem (power k Q s n) t
        (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
          (halfLong k s n * halfStair k s n)
          (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)))
        (long_stair_comp_self k Q s n) (long_stair_mem_grading k Q C hQ s n) := by
  let _ := grading k Q C hQ
  have hp : C.pairing s s = 2 * (C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  have hS : (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfStair k s n) (halfStair_mem_cells s n) : power k Q s n ⟶ power k Q s n) ∈
      Grading.deg (power k Q s n) (power k Q s n) (t + 2 * divShift C s n - t) :=
    Grading.mem_of_eq (by rw [hp, divShift]; ring)
      (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
        (halfStair_mem_homogeneousPart C.pairing s n))
  have hL : (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n) (halfLong_mem_cells s n) : power k Q s n ⟶ power k Q s n) ∈
      Grading.deg (power k Q s n) (power k Q s n) (t - (t + 2 * divShift C s n)) :=
    Grading.mem_of_eq (by rw [hp, divShift]; ring)
      (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
        (halfLong_mem_homogeneousPart C.pairing s n))
  exact SplitGrothendieck.classOfIdem_eq_of_factor _ _
    (⟨_, hS⟩ : (Shifted.Hom.mk (power k Q s n) (t + 2 * divShift C s n) :
        Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q))) ⟶
      Shifted.Hom.mk (power k Q s n) t)
    (⟨_, hL⟩ : (Shifted.Hom.mk (power k Q s n) t :
        Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q))) ⟶
      Shifted.Hom.mk (power k Q s n) (t + 2 * divShift C s n)) rfl rfl

section Traces

variable {k : Type w} [CommRing k]

/-- For one colour there is an additive map on `B_i^{≤1}` that sends the class of the image of
an idempotent to its two-strand trace. -/
theorem exists_twoTrace (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    ∃ χ : K0 k Q →+ k, ∀ (X : obj k Q ⟶ obj k Q) (η : X ⟶ X) (he : η ≫ η = η),
      χ (SplitGrothendieck.classOfIdem X η he) = twoTrace Q X η :=
  SplitGrothendieck.exists_trace (twoTrace Q) (fun f g => twoTrace_comm Q f g)

/-- For one colour over a nontrivial ring, the class of the second divided power is not the
class of `E E`. -/
theorem divClass_two_ne_of_comp [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    divClass k Q () 2 ≠ K0.of k Q (E k Q () ≫ E k Q ()) := by
  obtain ⟨χ, hχ⟩ := exists_twoTrace Q
  intro h
  have h1 : χ (K0.of k Q (E k Q () ≫ E k Q ())) = 2 := by
    refine (hχ _ (𝟙 _) (Category.id_comp _)).trans ?_
    refine (twoTrace_cell Q (X := E k Q () ≫ E k Q ()) rfl (one_mem_cells _ _)).trans ?_
    rw [map_one, Matrix.trace_one]
    simp
  have h3 : χ (divClass k Q () 2) = 1 := by
    refine (hχ _ _ _).trans ?_
    refine (twoTrace_cell Q (X := power k Q () 2) rfl
      (mul_mem_cells (halfStair_mem_cells () 2) (halfLong_mem_cells () 2))).trans ?_
    simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, twoX, twoT,
      List.range_succ, Matrix.trace, Fin.sum_univ_two]
  rw [h, h1] at h3
  exact one_ne_zero (α := k) (by linear_combination h3)

/-- For one colour there is an additive map on `B_i^{≤1}` with the value `1` on the class of the
second divided power and the value `0` on the class of the first. -/
theorem exists_addMonoidHom_divClass_two (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    ∃ χ : K0 k Q →+ k, χ (divClass k Q () 2) = 1 ∧ χ (divClass k Q () 1) = 0 := by
  obtain ⟨χ, hχ⟩ := exists_twoTrace Q
  refine ⟨χ, ?_, ?_⟩
  · refine (hχ _ _ _).trans ?_
    refine (twoTrace_cell Q (X := power k Q () 2) rfl
      (mul_mem_cells (halfStair_mem_cells () 2) (halfLong_mem_cells () 2))).trans ?_
    simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, twoX, twoT,
      List.range_succ, Matrix.trace, Fin.sum_univ_two]
  · have key : ∀ (X : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
        fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) (_ : X.1.length ≠ 2)
        (η : X ⟶ X), twoTrace Q X η = 0 := fun X h η => by
      rw [twoTrace, dif_neg h]
      rfl
    exact (hχ _ _ _).trans
      (key (power k Q () 1) (show ([()] : List Unit).length ≠ 2 by decide) _)

/-- For one colour over a nontrivial ring, the class of the second divided power is not zero. -/
theorem divClass_two_ne_zero_of_nontrivial [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) : divClass k Q () 2 ≠ 0 := by
  obtain ⟨χ, h2, -⟩ := exists_addMonoidHom_divClass_two Q
  intro h
  rw [h, map_zero] at h2
  exact zero_ne_one h2

/-- For one colour over a nontrivial ring, the classes of the second and of the first divided
power are different. -/
theorem divClass_two_ne_divClass_one_of_nontrivial [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) : divClass k Q () 2 ≠ divClass k Q () 1 := by
  obtain ⟨χ, h2, h1⟩ := exists_addMonoidHom_divClass_two Q
  intro h
  rw [h, h1] at h2
  exact zero_ne_one h2

/-- For two colours over a nontrivial ring, if `Q 0 1` has no constant term, the product of the
classes of `E_0` and `E_1` is not the class of `E_1 E_0`. -/
theorem K0.of_mul_of_ne [Nontrivial k] (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)
    (hQ : (Q 0 1).coeff 0 = 0) :
    K0.of k Q (E k Q 0) * K0.of k Q (E k Q 1) ≠ K0.of k Q (word k Q [1, 0]) := by
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (wordTrace [0, 1] fun m hm => constForm_eq_zero_of_mem_ideal_zero_one Q hQ hm)
    (fun f g => wordTrace_comm _ f g)
  intro h
  have h1 : χ (K0.of k Q (E k Q 0) * K0.of k Q (E k Q 1)) = 1 := by
    refine (congrArg χ (SplitGrothendieck.classOf_comp (E k Q 1) (E k Q 0))).trans ?_
    refine (hχ _ (𝟙 _) (Category.id_comp _)).trans ?_
    refine (wordTrace_cell _ (X := E k Q 1 ≫ E k Q 0) rfl (one_mem_cells _ _)).trans ?_
    exact map_one _
  have h2 : χ (K0.of k Q (word k Q [1, 0])) = 0 := by
    refine (hχ _ (𝟙 _) (Category.id_comp _)).trans ?_
    exact wordTrace_of_ne _ (X := word k Q [1, 0])
      (show ([1, 0] : List (Fin 2)) ≠ [0, 1] by decide) _
  rw [h, h2] at h1
  exact zero_ne_one h1

/-- For two colours over a nontrivial ring, if `Q 0 1` has no constant term, the product in
`B_{•i}^{≤1}` of the classes of `E_0` and `E_1` with any grading shifts is not the class of
`E_1 E_0` with any grading shift. -/
theorem gradedK0.of_mul_of_ne [Nontrivial k] (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)
    (C : QuantumGroup.CartanDatum (Fin 2))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (hQ0 : (Q 0 1).coeff 0 = 0) (s t u : ℤ) :
    gradedK0.of k Q C hQ (E k Q 0) s * gradedK0.of k Q C hQ (E k Q 1) t ≠
      gradedK0.of k Q C hQ (word k Q [1, 0]) u := by
  rw [gradedK0.of_mul_of]
  exact classOfShiftedIdem_ne_of_word_ne (halfDeg C.pairing) _
    (fun m hm => constForm_eq_zero_of_mem_ideal_zero_one Q hQ0 hm)
    (X := E k Q 1 ≫ E k Q 0) rfl (Y := word k Q [1, 0])
    (show ([1, 0] : List (Fin 2)) ≠ [0, 1] by decide) _ _

/-- Over a nontrivial ring, the classes in `B_{•i}^{≤1}` of the unit object with two different
grading shifts are different. -/
theorem gradedK0.of_one_ne [Nontrivial k] {I : Type u}
    (Q : I → I → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) {s t : ℤ} (hst : s ≠ t) :
    gradedK0.of k Q C hQ (𝟙 (obj k Q)) s ≠ gradedK0.of k Q C hQ (𝟙 (obj k Q)) t := by
  let _ := grading k Q C hQ
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace (B := Shifted (B k Q))
    (a := Shifted.mk (obj k Q)) (b := Shifted.mk (obj k Q))
    (shiftTrace (halfDeg C.pairing) (fun _ x y _ hρ _ => halfRel_homogeneous C.pairing C.symm
      (isHomogeneous_of_isWeightedHomogeneous C hQ) x y hρ)
      (fun m hm => constForm_eq_zero_of_mem_ideal_nil Q hm) s)
    (fun f g => shiftTrace_comm _ _ _ s f g)
  intro h
  have h1 := (hχ (Shifted.Hom.mk (𝟙 (obj k Q)) s :
      Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q)))
    (𝟙 _) (Category.id_comp _)).trans (shiftTrace_id _ _ _ s)
  have h2 := (hχ (Shifted.Hom.mk (𝟙 (obj k Q)) t :
      Shifted.Hom (Shifted.mk (obj k Q)) (Shifted.mk (obj k Q)))
    (𝟙 _) (Category.id_comp _)).trans (shiftTrace_of_ne _ _ _ (Ne.symm hst) _)
  have h3 := congrArg χ h
  exact one_ne_zero (α := k) (h1.symm.trans (h3.trans h2))

/-- For one colour over a nontrivial ring, with symmetrizer `d`: if
`(T^d + T^{-d}) T^t [E^{(2)}] = [E] [E]` in `B_{•i}^{≤1}`, then `t = 0`. The grading shift of the
second divided power is the only one for which the relation holds. -/
theorem gradedDivClass_two_shift_eq_zero [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum Unit)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) {t : ℤ}
    (h : (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
        LaurentPolynomial ℤ) • ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
          gradedDivClass k Q C hQ () 2) =
      gradedK0.of k Q C hQ (E k Q ()) 0 * gradedK0.of k Q C hQ (E k Q ()) 0) : t = 0 := by
  let _ := grading k Q C hQ
  have h0 := SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q () 2) (divShift C () 2) t
    (divIdem k Q () 2) (divIdem_comp_divIdem k Q () 2) (divIdem_mem_grading k Q C hQ () 2)
  have h1 := SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q () 2) (divShift C () 2 + t)
    (C.d () : ℤ) (divIdem k Q () 2) (divIdem_comp_divIdem k Q () 2)
    (divIdem_mem_grading k Q C hQ () 2)
  have h2 := SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q () 2) (divShift C () 2 + t)
    (-(C.d () : ℤ)) (divIdem k Q () 2) (divIdem_comp_divIdem k Q () 2)
    (divIdem_mem_grading k Q C hQ () 2)
  have h3 := gradedK0.of_mul_of k Q C hQ (E k Q ()) (E k Q ()) 0 0
  have h4 := (((h3.symm.trans h.symm).trans (congrArg (fun y =>
    (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
      LaurentPolynomial ℤ) • y) h0)).trans (add_smul _ _ _)).trans (congrArg₂ (· + ·) h1 h2)
  have hd : (0 : ℤ) < C.d () := by exact_mod_cast C.d_pos ()
  have hp : C.pairing () () = 2 * (C.d () : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  have hs : divShift C () 2 = C.d () := by simp [divShift]
  have h5 := classOfShiftedIdem_two_eq_add Q C.pairing _ (by rw [hp]; omega)
    (divShift C () 2 + t + (C.d () : ℤ)) (divShift C () 2 + t + -(C.d () : ℤ)) (0 + 0) _ _ h4
  rw [hp, hs] at h5
  rcases h5 with ⟨h6, h7⟩ | ⟨h6, -⟩ <;> omega

end Traces

end B

end KacMoody
