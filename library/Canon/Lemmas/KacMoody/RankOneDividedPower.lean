/-
The grading shift of the second divided power in rank one.
-/
import Canon.Lemmas.KTheory.SplitK0
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Canon.Lemmas.KacMoody.RankOneThreeU

/-!
# The grading shift of the second divided power in rank one

In a graded 2-category presented with the generators of the Kac–Moody 2-categories, whose
relations contain the common ones and are homogeneous, the class of `E_i E_i 1_λ` shifted by `t`
is `T ^ d_i + T ^ (-d_i)` times the class of the image of the idempotent `e_{+i,2}` shifted by
`t - d_i` (`KacMoody.classOfShiftedIdem_divHom_up_two`), the case `n = 2` of
`KacMoody.exists_classOfShiftedIdem_divHom_single`.

In rank one the classes of the shifts of `E E 1_{-2}` and of `E 1_{-2}` are pairwise different,
by the graded dimensions of the three-dimensional representation of `sl₂`
(`Canon.Lemmas.KacMoody.RankOneThree`, `Canon.Lemmas.KacMoody.RankOneThreeU`). So the relations
of the quantum divided powers force the grading shifts, in the 2-category `U` of Khovanov and
Lauda and in Rouquier's 2-category `A` of `sl₂` over a nontrivial commutative ring:

* `KacMoody.RankOne.U_smul_classOfShiftedIdem_two_eq_iff`:
  `(T ^ d + T ^ (-d)) [E E 1_{-2}{s}, e_{+,2}] = [E E 1_{-2}{a}]` exactly when `s + d = a`.
* `KacMoody.RankOne.A_smul_classOfShiftedIdem_two_eq_iff`: for the idempotent `b_2` of
  Rouquier's second divided power, a dot followed by the crossing,
  `(T ^ d + T ^ (-d)) [E E 1_{-2}{s}, b_2] = [E E 1_{-2}{a}]` exactly when `s - d = a`.
* `KacMoody.RankOne.U_add_eq_of_classOfShiftedIdem_comp_eq`,
  `KacMoody.RankOne.A_add_eq_of_classOfShiftedIdem_comp_eq`: the relation
  `[E{b}] [E{a}] = (T ^ d + T ^ (-d)) [E E{s}, e]` forces `s + d = a + b` for `e = e_{+,2}`
  in `U`, and `s - d = a + b` for `e = b_2` in `A`.
* `KacMoody.RankOne.U_add_eq_of_nonempty_iso_biprod`: an isomorphism of `E E 1_{-2}{a}` with the
  direct sum of the images of `e_{+,2}` on `E E 1_{-2}{s + d}` and `E E 1_{-2}{s - d}` forces
  `s + d = a`.
* `KacMoody.RankOne.U_eq_zero_of_classOfShiftedIdem_eq_classOf`,
  `KacMoody.RankOne.A_eq_zero_of_classOfShiftedIdem_eq_classOf`,
  `KacMoody.RankOne.U_eq_zero_of_nonempty_iso`: the class, and the object, of `E 1_{-2}{a}` is
  that of `E 1_{-2}` only for `a = 0`.

The statements take the idempotents and the proofs of their properties as they come, so that
they apply to any definition of the classes of the divided powers by a grading shift of the
image of the idempotent `e_{+,a}` in `U`, or of the idempotent `b_a` in `A`.
-/

namespace KacMoody

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory SplitGrothendieck

section Two

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (i : I) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, the class of
`E_i E_i 1_λ` shifted by `t` is `T ^ d_i + T ^ (-d_i)` times the class of the image of the
idempotent `e_{+i,2}` shifted by `t - d_i`. -/
theorem classOfShiftedIdem_divHom_up_two (t : ℤ) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    classOfShiftedIdem (divHom [(1, i, 2)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) t (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
          LaurentPolynomial ℤ) •
        classOfShiftedIdem (divHom [(1, i, 2)] lam mu hw) (t - (C.d i : ℤ))
          (KacMoody.divIdem [(1, i, 2)] lam mu hw)
          (divIdem_comp_self Q hR hQ0 [(1, i, 2)] lam mu hw)
          (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, 2)] lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single (regEx := regEx)
    (domEx := domEx) (codEx := codEx) i 2 lam mu hw Q hR hQ0 C exDeg hα hRh
  have hq := sum_T_eq_prod_quantum (C.d i : ℤ) 2 e (hc _ _)
  have hT : (∏ j ∈ Finset.range 2, ∑ s ∈ Finset.range (j + 1),
      (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) =
      LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) := by
    simp [Finset.prod_range_succ, Finset.sum_range_succ, add_comm]
  rw [← hT, ← hq, Finset.sum_smul]
  refine (hcl t).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine ((T_smul_classOfShiftedIdem _ _ _ _ _ _).trans
    (classOfShiftedIdem_congr _ ?_ rfl _ _ _ _)).symm
  simp
  ring

end Two

namespace RankOne

section Shift

/-- If the classes `[f{x}, e]` and `[f{y}, e]` agree, then so do `[f{x - y}, e]` and
`[f{0}, e]`. -/
theorem classOfShiftedIdem_sub_of_eq {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} (f : a ⟶ b) {x y : ℤ} (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0)
    (hxy : classOfShiftedIdem f x e he hdeg = classOfShiftedIdem f y e he hdeg) :
    classOfShiftedIdem f (x - y) e he hdeg = classOfShiftedIdem f 0 e he hdeg := by
  have h1 := congrArg (fun z => (LaurentPolynomial.T (-y) : LaurentPolynomial ℤ) • z) hxy
  simp only [T_smul_classOfShiftedIdem] at h1
  exact (classOfShiftedIdem_congr f (by ring) rfl _ _ _ _).trans
    (h1.trans (classOfShiftedIdem_congr f (by ring) rfl _ _ _ _))

open Idempotents Limits in
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- If, in the category of shifted 1-morphisms from `a` to `b` completed by formal finite direct
sums and images of idempotents, the image of `e` on `f{t}` is isomorphic to the direct sum of
the images of `e'` on `f'{t'}` and of `e''` on `f''{t''}`, then
`[f{t}, e] = [f'{t'}, e'] + [f''{t''}, e'']`. -/
theorem classOfShiftedIdem_eq_add_of_karOfIdem_iso {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} {f f' f'' : a ⟶ b} (t t' t'' : ℤ)
    {e : f ⟶ f} {e' : f' ⟶ f'} {e'' : f'' ⟶ f''} (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e') (hdeg' : e' ∈ Grading.deg f' f' 0)
    (he'' : e'' ≫ e'' = e'') (hdeg'' : e'' ∈ Grading.deg f'' f'' 0)
    (i : karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f t) ⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he) ≅
        karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f' t') ⟨e', Grading.mem_of_eq (sub_self t').symm hdeg'⟩
            (Subtype.ext he') ⊞
          karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f'' t'') ⟨e'', Grading.mem_of_eq (sub_self t'').symm hdeg''⟩
            (Subtype.ext he'')) :
    classOfShiftedIdem f t e he hdeg =
      classOfShiftedIdem f' t' e' he' hdeg' + classOfShiftedIdem f'' t'' e'' he'' hdeg'' :=
  KTheory.SplitK0.of_eq_add_of_iso i

variable (k : Type*) [CommRing k] [Nontrivial k] (C : QuantumGroup.CartanDatum Unit)
  (hα : ∀ i j, coroot i (root j) = C.cartan i j)
  (Q : Unit → Unit → MvPolynomial (Fin 2) k) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
    ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j)))

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`, the grading shift of the image of the idempotent `e_{+,2}` on
`E E 1_{-2}` is forced by the class of `E E 1_{-2}`:
`(T ^ d + T ^ (-d)) [E E 1_{-2}{s}, e_{+,2}] = [E E 1_{-2}{a}]` holds exactly when
`s + d = a`. -/
theorem U_smul_classOfShiftedIdem_two_eq_iff (s a : ℤ)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = 2)
    (he : U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw ≫
        U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw =
      U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw)
    (hdeg : U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw ∈
      (U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ).deg _ _ 0) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
          LaurentPolynomial ℤ) •
        classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw) s
          (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw) he hdeg =
      classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl ≫
          U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) a (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) ↔ s + (C.d () : ℤ) = a := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  have key : classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw)
        (s + (C.d () : ℤ)) (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
          LaurentPolynomial ℤ) •
        classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw)
          (s + (C.d () : ℤ) - (C.d () : ℤ))
          (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw) he hdeg :=
    classOfShiftedIdem_divHom_up_two (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) () (-2 : ℤ) 2 hw Q (fun _ _ _ => Set.subset_union_left) hQ0 C
      (leftDeg C coroot) hα
      (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C coroot) hα
        (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
        (extendedRel_homogeneous hα (fun _ _ => 1) lam x y)) (s + (C.d () : ℤ))
  have h1 : (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
        LaurentPolynomial ℤ) •
      classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw) s
        (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw) he hdeg =
      classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl ≫
          U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) (s + (C.d () : ℤ)) (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) := by
    refine Eq.trans ?_ key.symm
    congr 1
    exact classOfShiftedIdem_congr _ (by ring) rfl _ _ _ _
  rw [h1]
  constructor
  · intro h2
    have h3 := U_classOfShiftedIdem_E_E_shift_injective k C hα Q hQ0 hQ _
      (classOfShiftedIdem_sub_of_eq _ _ _ _ h2)
    omega
  · rintro rfl
    rfl

omit [Nontrivial k] in
/-- In the 2-category of Khovanov and Lauda of `sl₂`, the idempotent of the one-letter sequence
`(+, 1)` is the identity of `E`. -/
theorem U_divIdem_one {lam mu : ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu) :
    U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] lam mu hw = 𝟙 _ :=
  cell_congr (by simp [seqIdem, blockIdem, longCross, stairDots, List.range_succ])

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`: if the product of the classes `[E 1_{-2}{a}]` and `[E 1_0{b}]`,
written with the one-letter sequences and their idempotents, is `T ^ d + T ^ (-d)` times the
class `[E E 1_{-2}{s}, e_{+,2}]`, then `s + d = a + b`. So the relation `E E = [2] E^{(2)}`
forces the shift `-d` of the second divided power of the unshifted `E`. -/
theorem U_add_eq_of_classOfShiftedIdem_comp_eq (s a b : ℤ) {mu₁ mu₂ : ℤ}
    (hw1 : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu₁)
    (hw2 : mu₁ + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu₂)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = mu₂) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    ∀ he1 hd1 he2 hd2 he hd,
      classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu₁ hw1) a
            (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu₁ hw1) he1 hd1 ≫
          classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] mu₁ mu₂ hw2) b
            (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] mu₁ mu₂ hw2) he2 hd2 =
        (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
            LaurentPolynomial ℤ) •
          classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu₂ hw) s
            (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu₂ hw) he hd →
      s + (C.d () : ℤ) = a + b := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  intro he1 hd1 he2 hd2 he hd H
  obtain rfl : mu₁ = 0 := by rw [← hw1]; simp [QuantumGroup.Udot.wtDiv, root]
  obtain rfl : mu₂ = 2 := by rw [← hw2]; simp [QuantumGroup.Udot.wtDiv, root]
  have h1 : classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) 0 hw1) a
        (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) 0 hw1) he1 hd1 =
      classOf (Shifted.Hom.mk (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl) a :
        Shifted.Hom (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
          (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) 0))) :=
    classOfShiftedIdem_congr _ rfl (U_divIdem_one k Q hw1) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  have h2 : classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] 0 2 hw2) b
        (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] 0 2 hw2) he2 hd2 =
      classOf (Shifted.Hom.mk (U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) b :
        Shifted.Hom (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) 0))
          (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) 2))) :=
    classOfShiftedIdem_congr _ rfl (U_divIdem_one k Q hw2) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  rw [h1, h2, classOf_comp] at H
  exact (U_smul_classOfShiftedIdem_two_eq_iff k C hα Q hQ0 hQ s (a + b) hw he hd).1
    (H.symm.trans rfl)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`: if the class `[E 1_{-2}{a}]`, written with the one-letter sequence
and its idempotent, is the class of the 1-morphism `E 1_{-2}` without shift, then `a = 0`. -/
theorem U_eq_zero_of_classOfShiftedIdem_eq_classOf (a : ℤ) {mu : ℤ}
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu)
    (hmu : (-2 : ℤ) + root () = mu) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    ∀ he hd,
      classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu hw) a
          (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu hw) he hd =
        classOf (Shifted.Hom.mk (U.E k root coroot Q (fun _ _ => 1) () (-2) mu hmu) 0 :
          Shifted.Hom (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
            (Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))) →
      a = 0 := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  intro he hd H
  obtain rfl : mu = 0 := by rw [← hmu]; rfl
  have h1 : classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) 0 hw) a
        (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) 0 hw) he hd =
      classOfShiftedIdem (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl) a (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) :=
    classOfShiftedIdem_congr _ rfl (U_divIdem_one k Q hw) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  exact U_classOfShiftedIdem_E_shift_injective k C hα Q hQ0 hQ a ((h1.symm.trans H).trans rfl)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`: if the class `[E E 1_{-2}{a}]`, written with the sequence of two
letters `(+, 1)` and its idempotent, is the sum of the classes `[E E 1_{-2}{s + d}, e_{+,2}]`
and `[E E 1_{-2}{s - d}, e_{+,2}]`, then `s + d = a`. -/
theorem U_add_eq_of_classOfShiftedIdem_eq_add (s a : ℤ) {mu : ℤ}
    (hw' : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1), (1, (), 1)] = mu)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = mu) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    ∀ he' hd' he hd,
      classOfShiftedIdem
          (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) mu hw') a
          (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) mu hw')
          he' hd' =
        classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw)
            (s + (C.d () : ℤ))
            (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw) he hd +
          classOfShiftedIdem (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw)
            (s + -(C.d () : ℤ))
            (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw) he hd →
      s + (C.d () : ℤ) = a := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  intro he' hd' he hd H
  obtain rfl : mu = 2 := by rw [← hw]; simp [QuantumGroup.Udot.wtDiv, root]
  have hi : U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) 2 hw' =
      𝟙 _ := cell_congr (by simp [seqIdem, blockIdem, longCross, stairDots, List.range_succ])
  have h2 : classOfShiftedIdem
        (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) 2 hw') a
        (U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) 2 hw')
        he' hd' =
      classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl ≫
          U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) a (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) :=
    classOfShiftedIdem_congr _ rfl hi _ _ (Category.id_comp _) (Grading.id_mem _)
  refine (U_smul_classOfShiftedIdem_two_eq_iff k C hα Q hQ0 hQ s a hw he hd).1 ?_
  rw [add_smul, T_smul_classOfShiftedIdem, T_smul_classOfShiftedIdem]
  exact H.symm.trans h2

open Idempotents Limits in
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`: if, in the category of shifted 1-morphisms from `-2` to `2`
completed by formal finite direct sums and images of idempotents, the object `E E 1_{-2}{a}`
of the sequence of two letters `(+, 1)` is isomorphic to the direct sum of the images of
`e_{+,2}` on `E E 1_{-2}{s + d}` and on `E E 1_{-2}{s - d}`, then `s + d = a`. So the
decomposition `E E ≅ E^{(2)}{d} ⊕ E^{(2)}{-d}` forces the shift `-d` of the second divided
power of the unshifted `E E`. -/
theorem U_add_eq_of_nonempty_iso_biprod (s a : ℤ) {mu : ℤ}
    (hw' : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1), (1, (), 1)] = mu)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = mu) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    ∀ hd' he' hd₁ he₁ hd₂ he₂,
      Nonempty (karOfIdem (B := Shifted (U k root coroot Q (fun _ _ => 1)))
            (a := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
            (b := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))
            (Shifted.Hom.mk
              (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) mu hw') a)
            ⟨U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1), (1, (), 1)] (-2) mu hw', hd'⟩
            he' ≅
          karOfIdem (B := Shifted (U k root coroot Q (fun _ _ => 1)))
            (a := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
            (b := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))
            (Shifted.Hom.mk (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw)
              (s + (C.d () : ℤ)))
            ⟨U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw, hd₁⟩ he₁ ⊞
          karOfIdem (B := Shifted (U k root coroot Q (fun _ _ => 1)))
            (a := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
            (b := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))
            (Shifted.Hom.mk (U.word k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw)
              (s + -(C.d () : ℤ)))
            ⟨U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 2)] (-2) mu hw, hd₂⟩ he₂) →
      s + (C.d () : ℤ) = a := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  intro hd' he' hd₁ he₁ hd₂ he₂ H
  obtain ⟨iso⟩ := H
  exact U_add_eq_of_classOfShiftedIdem_eq_add k C hα Q hQ0 hQ s a hw' hw _ _ _ _
    (classOfShiftedIdem_eq_add_of_karOfIdem_iso _ _ _ (congrArg Subtype.val he')
      (Grading.mem_of_eq (sub_self _) hd') (congrArg Subtype.val he₁)
      (Grading.mem_of_eq (sub_self _) hd₁) (congrArg Subtype.val he₂)
      (Grading.mem_of_eq (sub_self _) hd₂) iso)

open Idempotents in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
all bubble parameters `1`: if, in the completed category of shifted 1-morphisms from `-2` to
`0`, the object `E 1_{-2}{a}` of the one-letter sequence with its idempotent is isomorphic to
`E 1_{-2}` without shift, then `a = 0`. -/
theorem U_eq_zero_of_nonempty_iso (a : ℤ) {mu : ℤ}
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    ∀ hd he,
      Nonempty (karOfIdem (B := Shifted (U k root coroot Q (fun _ _ => 1)))
            (a := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
            (b := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))
            (Shifted.Hom.mk (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu hw) a)
            ⟨U.divIdem k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu hw, hd⟩ he ≅
        karOfIdem (B := Shifted (U k root coroot Q (fun _ _ => 1)))
          (a := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) (-2)))
          (b := Shifted.mk (U.obj k root coroot Q (fun _ _ => 1) mu))
          (Shifted.Hom.mk (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) mu hw) 0)
          (𝟙 _) (Category.id_comp _)) →
      a = 0 := by
  let _ := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
  intro hd he ⟨iso⟩
  obtain rfl : mu = 0 := by rw [← hw]; simp [QuantumGroup.Udot.wtDiv, root]
  have h1 := KTheory.SplitK0.of_iso iso
  refine U_classOfShiftedIdem_E_shift_injective k C hα Q hQ0 hQ a (Eq.trans ?_ (h1.trans rfl))
  exact classOfShiftedIdem_congr
    (U.word k root coroot Q (fun _ _ => 1) [(1, (), 1)] (-2) 0 hw) rfl (U_divIdem_one k Q hw).symm
    (Category.id_comp _) (Grading.id_mem _) (congrArg Subtype.val he)
    (Grading.mem_of_eq (sub_self _) hd)

end Shift

section ShiftRouquier

variable (k : Type*) [CommRing k] [Nontrivial k] (C : QuantumGroup.CartanDatum Unit)
  (hα : ∀ i j, coroot i (root j) = C.cartan i j)
  (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
    ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))

/-- In Rouquier's 2-category of `sl₂` over a nontrivial commutative ring, with `Q = 0`, the
grading shift of the image of the idempotent `b_2` of the second divided power on `E E 1_{-2}`
is forced by the class of `E E 1_{-2}`:
`(T ^ d + T ^ (-d)) [E E 1_{-2}{s}, b_2] = [E E 1_{-2}{a}]` holds exactly when `s - d = a`. -/
theorem A_smul_classOfShiftedIdem_two_eq_iff (s a : ℤ)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = 2)
    (he : A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw ≫
        A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw =
      A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw)
    (hdeg : A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw ∈
      (A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ).deg _ _ 0) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
          LaurentPolynomial ℤ) •
        classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) s
          (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) he hdeg =
      classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
          A.E k root coroot (fun _ _ => 0) () 0 2 rfl) a (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) ↔ s - (C.d () : ℤ) = a := by
  let _ := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
  have hb : classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) s
        (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) he hdeg =
      classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw)
        (s - 2 * (C.d () : ℤ)) (KacMoody.divIdem [(1, (), 2)] (-2) 2 hw)
        (divIdem_comp_self (fun _ _ => 0) (fun _ _ _ => Set.subset_union_left) (fun _ => rfl)
          [(1, (), 2)] (-2) 2 hw)
        (by exact divIdem_mem_grading_deg C (invDeg C coroot) hα _ [(1, (), 2)] (-2) 2 hw) :=
    classOfShiftedIdem_divPowIdem (regEx := invReg coroot) (domEx := invDom coroot)
      (codEx := invCod coroot) (fun _ _ => 0) (fun _ _ _ => Set.subset_union_left)
      (fun _ => rfl) C (invDeg C coroot) hα
      (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C coroot) hα
        (isHomogeneous_of_isWeightedHomogeneous C hQ) (fun _ => rfl) lam x y)
        (invRel_homogeneous hα lam x y)) [((1 : ℤˣ), (), 2)] (-2 : ℤ) 2 hw
      (s - 2 * (C.d () : ℤ)) s (by simp) he hdeg
  have key : classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw)
        (s - (C.d () : ℤ)) (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
          LaurentPolynomial ℤ) •
        classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw)
          (s - (C.d () : ℤ) - (C.d () : ℤ)) (KacMoody.divIdem [(1, (), 2)] (-2) 2 hw)
          (divIdem_comp_self (fun _ _ => 0) (fun _ _ _ => Set.subset_union_left) (fun _ => rfl)
            [(1, (), 2)] (-2) 2 hw)
          (by exact divIdem_mem_grading_deg C (invDeg C coroot) hα _ [(1, (), 2)] (-2) 2 hw) :=
    classOfShiftedIdem_divHom_up_two (regEx := invReg coroot) (domEx := invDom coroot)
      (codEx := invCod coroot) () (-2 : ℤ) 2 hw (fun _ _ => 0)
      (fun _ _ _ => Set.subset_union_left) (fun _ => rfl) C (invDeg C coroot) hα
      (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C coroot) hα
        (isHomogeneous_of_isWeightedHomogeneous C hQ) (fun _ => rfl) lam x y)
        (invRel_homogeneous hα lam x y)) (s - (C.d () : ℤ))
  have h1 : (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
        LaurentPolynomial ℤ) •
      classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) s
        (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) 2 hw) he hdeg =
      classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
          A.E k root coroot (fun _ _ => 0) () 0 2 rfl) (s - (C.d () : ℤ)) (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) := by
    rw [hb]
    refine Eq.trans ?_ key.symm
    congr 1
    exact classOfShiftedIdem_congr _ (by ring) rfl _ _ _ _
  rw [h1]
  constructor
  · intro h2
    have h3 := classOfShiftedIdem_E_E_shift_injective k C hα hQ _
      (classOfShiftedIdem_sub_of_eq _ _ _ _ h2)
    omega
  · rintro rfl
    rfl

omit [Nontrivial k] in
/-- In Rouquier's 2-category of `sl₂`, the idempotent of the one-letter sequence `(+, 1)` is
the identity of `E`. -/
theorem A_divIdem_one {lam mu : ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu) :
    A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] lam mu hw = 𝟙 _ :=
  cell_congr (by simp [divPowSeq, divPowBlock, longCross, stairDots, List.range_succ])

/-- In Rouquier's 2-category of `sl₂` over a nontrivial commutative ring, with `Q = 0`: if the
product of the classes `[E 1_{-2}{a}]` and `[E 1_0{b}]`, written with the one-letter sequences
and their idempotents, is `T ^ d + T ^ (-d)` times the class `[E E 1_{-2}{s}, b_2]` of the
idempotent of the second divided power, then `s - d = a + b`. So the relation
`E E = [2] E^{(2)}` forces the shift `d` of the image of `b_2` on the unshifted `E E`. -/
theorem A_add_eq_of_classOfShiftedIdem_comp_eq (s a b : ℤ) {mu₁ mu₂ : ℤ}
    (hw1 : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu₁)
    (hw2 : mu₁ + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu₂)
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = mu₂) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    ∀ he1 hd1 he2 hd2 he hd,
      classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) mu₁ hw1) a
            (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) mu₁ hw1) he1 hd1 ≫
          classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] mu₁ mu₂ hw2) b
            (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] mu₁ mu₂ hw2) he2 hd2 =
        (LaurentPolynomial.T (C.d () : ℤ) + LaurentPolynomial.T (-(C.d () : ℤ)) :
            LaurentPolynomial ℤ) •
          classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) mu₂ hw) s
            (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 2)] (-2) mu₂ hw) he hd →
      s - (C.d () : ℤ) = a + b := by
  let _ := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
  intro he1 hd1 he2 hd2 he hd H
  obtain rfl : mu₁ = 0 := by rw [← hw1]; simp [QuantumGroup.Udot.wtDiv, root]
  obtain rfl : mu₂ = 2 := by rw [← hw2]; simp [QuantumGroup.Udot.wtDiv, root]
  have h1 : classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) 0 hw1) a
        (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) 0 hw1) he1 hd1 =
      classOf (Shifted.Hom.mk (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl) a :
        Shifted.Hom (Shifted.mk (A.obj k root coroot (fun _ _ => 0) (-2)))
          (Shifted.mk (A.obj k root coroot (fun _ _ => 0) 0))) :=
    classOfShiftedIdem_congr _ rfl (A_divIdem_one k hw1) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  have h2 : classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] 0 2 hw2) b
        (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] 0 2 hw2) he2 hd2 =
      classOf (Shifted.Hom.mk (A.E k root coroot (fun _ _ => 0) () 0 2 rfl) b :
        Shifted.Hom (Shifted.mk (A.obj k root coroot (fun _ _ => 0) 0))
          (Shifted.mk (A.obj k root coroot (fun _ _ => 0) 2))) :=
    classOfShiftedIdem_congr _ rfl (A_divIdem_one k hw2) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  rw [h1, h2, classOf_comp] at H
  exact (A_smul_classOfShiftedIdem_two_eq_iff k C hα hQ s (a + b) hw he hd).1
    (H.symm.trans rfl)

/-- In Rouquier's 2-category of `sl₂` over a nontrivial commutative ring, with `Q = 0`: if the
class `[E 1_{-2}{a}]`, written with the one-letter sequence and its idempotent, is the class of
the 1-morphism `E 1_{-2}` without shift, then `a = 0`. -/
theorem A_eq_zero_of_classOfShiftedIdem_eq_classOf (a : ℤ) {mu : ℤ}
    (hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = mu)
    (hmu : (-2 : ℤ) + root () = mu) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    ∀ he hd,
      classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) mu hw) a
          (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) mu hw) he hd =
        classOf (Shifted.Hom.mk (A.E k root coroot (fun _ _ => 0) () (-2) mu hmu) 0 :
          Shifted.Hom (Shifted.mk (A.obj k root coroot (fun _ _ => 0) (-2)))
            (Shifted.mk (A.obj k root coroot (fun _ _ => 0) mu))) →
      a = 0 := by
  let _ := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
  intro he hd H
  obtain rfl : mu = 0 := by rw [← hmu]; rfl
  have h1 : classOfShiftedIdem (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) 0 hw) a
        (A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-2) 0 hw) he hd =
      classOfShiftedIdem (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl) a (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) :=
    classOfShiftedIdem_congr _ rfl (A_divIdem_one k hw) _ _ (Category.id_comp _)
      (Grading.id_mem _)
  exact A_classOfShiftedIdem_E_shift_injective k C hα hQ a ((h1.symm.trans H).trans rfl)

end ShiftRouquier

end RankOne

end KacMoody
