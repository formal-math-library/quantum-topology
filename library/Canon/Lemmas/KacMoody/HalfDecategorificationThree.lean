/-
The split Grothendieck rings of Rouquier's category of quiver Hecke algebras on three strands:
`[E_s]^3 = 6 [E_s^{(3)}]` and its graded form.
-/
import Canon.Lemmas.Bicategory.NilHecke
import Canon.Lemmas.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.HalfThreeStrands

/-!
# The class of `E_s^3` in the split Grothendieck rings of the category `B`

The identity of `E_s^3` is the sum of six orthogonal idempotents that factor through `b_3`
(`Canon.Lemmas.KacMoody.HalfThreeStrands`), by 2-morphisms that are homogeneous
(`KacMoody.B.threeProj_threeIncl_mem_grading`). Hence

* `KacMoody.B.K0.of_power_three`: `[E_s^3] = 6 [E_s^{(3)}]` in `B_i^{≤1}`;
* `KacMoody.B.gradedDivClass_three_smul`: in `B_{•i}^{≤1}`,
  `[E_s^3] = (T^{d_s} + T^{-d_s}) (T^{2 d_s} + 1 + T^{-2 d_s}) [E_s^{(3)}]`, the six summands
  carrying the grading shifts `3 d_s`, `d_s`, `d_s`, `-d_s`, `-d_s`, `-3 d_s`.

The statements on split Grothendieck categories behind them are
`KacMoody.classOf_eq_sum_of_factor` and `KacMoody.classOfShiftedIdem_eq_sum_of_factor`: a
1-morphism whose identity is a sum `∑ i, η i ≫ θ i` with `θ i ≫ η j = δ_ij e₀` has the class of
the sum of copies of the image of the idempotent `e₀`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

section Factor

variable {C : Type*} [Category C] [Preadditive C]

/-- In a preadditive category, let morphisms `η i : f ⟶ g` and `θ i : g ⟶ f`, for `i` in a
finite type, satisfy `θ i ≫ η i = e₀`, `θ i ≫ η j = 0` for `i ≠ j` and `∑ i, η i ≫ θ i = 𝟙 f`.
Then the endomorphisms `η i ≫ θ i` of `f` are pairwise orthogonal idempotents. -/
theorem comp_comp_of_factor {f g : C} {ι : Type*} [Fintype ι] [DecidableEq ι] {e₀ : g ⟶ g}
    (η : ι → (f ⟶ g)) (θ : ι → (g ⟶ f)) (h₁ : ∀ i j, θ i ≫ η j = if i = j then e₀ else 0)
    (h₂ : ∑ i, η i ≫ θ i = 𝟙 f) (i j : ι) :
    (η i ≫ θ i) ≫ η j ≫ θ j = if i = j then η i ≫ θ i else 0 := by
  have hηe : η i ≫ e₀ = η i := by
    have h := congrArg (· ≫ η i) h₂
    simp only [Preadditive.sum_comp, Category.assoc, Category.id_comp, h₁] at h
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [if_neg hl, Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at h
    exact h
  rw [Category.assoc, ← Category.assoc (θ i), h₁]
  split_ifs with hij
  · subst hij
    rw [← Category.assoc, hηe]
  · rw [Limits.zero_comp, Limits.comp_zero]

end Factor

section Split

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- The class of a finite sum of pairwise orthogonal idempotents of a 1-morphism is the sum of
their classes. -/
theorem classOfIdem_sum {a b : B} (f : a ⟶ b) {ι : Type*} (e : ι → (f ⟶ f))
    (he : ∀ i, e i ≫ e i = e i) (horth : ∀ i j, i ≠ j → e i ≫ e j = 0) (S : Finset ι)
    (hS : (∑ i ∈ S, e i) ≫ ∑ i ∈ S, e i = ∑ i ∈ S, e i) :
    SplitGrothendieck.classOfIdem f (∑ i ∈ S, e i) hS =
      ∑ i ∈ S, SplitGrothendieck.classOfIdem f (e i) (he i) := by
  classical
  have hidem : ∀ S : Finset ι, (∑ i ∈ S, e i) ≫ ∑ i ∈ S, e i = ∑ i ∈ S, e i := fun S => by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => horth i j (Ne.symm hj))
      (fun h => absurd hi h), he]
  induction S using Finset.induction_on with
  | empty =>
    have h0 := SplitGrothendieck.classOfIdem_add f (0 : f ⟶ f) 0 Limits.zero_comp
      Limits.zero_comp Limits.zero_comp Limits.zero_comp
    rw [SplitGrothendieck.classOfIdem_congr f (add_zero (0 : f ⟶ f)) _ Limits.zero_comp] at h0
    exact (SplitGrothendieck.classOfIdem_congr f Finset.sum_empty _ _).trans
      ((left_eq_add.1 h0).trans Finset.sum_empty.symm)
  | insert i S hi ih =>
    have h1 : e i ≫ ∑ j ∈ S, e j = 0 := by
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => horth i j fun h => hi (h ▸ hj)
    have h2 : (∑ j ∈ S, e j) ≫ e i = 0 := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj => horth j i fun h => hi (h ▸ hj)
    refine ((SplitGrothendieck.classOfIdem_congr f (Finset.sum_insert hi) _ _).trans
      (SplitGrothendieck.classOfIdem_add f (e i) (∑ j ∈ S, e j) (he i) (hidem S) h1 h2)).trans ?_
    rw [ih (hidem S)]
    exact (Finset.sum_insert (f := fun i => SplitGrothendieck.classOfIdem f (e i) (he i))
      hi).symm

/-- If 2-morphisms `η i : f ⟶ g` and `θ i : g ⟶ f`, for `i` in a finite type, satisfy
`θ i ≫ η i = e₀`, `θ i ≫ η j = 0` for `i ≠ j` and `∑ i, η i ≫ θ i = 𝟙 f`, then `f` is the sum
of copies of the image of the idempotent `e₀` of `g`, one for each `i`: the class of `f` is the
sum over `i` of the class of the image of `e₀`. -/
theorem classOf_eq_sum_of_factor {a b : B} {f g : a ⟶ b} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {e₀ : g ⟶ g} (he₀ : e₀ ≫ e₀ = e₀) (η : ι → (f ⟶ g)) (θ : ι → (g ⟶ f))
    (h₁ : ∀ i j, θ i ≫ η j = if i = j then e₀ else 0) (h₂ : ∑ i, η i ≫ θ i = 𝟙 f) :
    SplitGrothendieck.classOf f = ∑ _i : ι, SplitGrothendieck.classOfIdem g e₀ he₀ := by
  have he : ∀ i, (η i ≫ θ i) ≫ η i ≫ θ i = η i ≫ θ i := fun i =>
    (comp_comp_of_factor η θ h₁ h₂ i i).trans (if_pos rfl)
  have hs : (∑ i, η i ≫ θ i) ≫ ∑ i, η i ≫ θ i = ∑ i, η i ≫ θ i := by
    rw [h₂, Category.id_comp]
  refine ((SplitGrothendieck.classOfIdem_congr f h₂ hs (Category.id_comp _)).symm.trans
    (classOfIdem_sum f (fun i => η i ≫ θ i) he
      (fun i j hij => (comp_comp_of_factor η θ h₁ h₂ i j).trans (if_neg hij)) Finset.univ
      hs)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    SplitGrothendieck.classOfIdem_eq_of_factor _ _ (η i) (θ i) rfl ((h₁ i i).trans (if_pos rfl))

end Split

section GradedSplit

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The class of a finite sum of pairwise orthogonal idempotents of degree zero of a shifted
1-morphism is the sum of their classes. -/
theorem classOfShiftedIdem_sum {a b : B} (f : a ⟶ b) (t : ℤ) {ι : Type*} (e : ι → (f ⟶ f))
    (he : ∀ i, e i ≫ e i = e i) (hdeg : ∀ i, e i ∈ Grading.deg f f 0)
    (horth : ∀ i j, i ≠ j → e i ≫ e j = 0) (S : Finset ι)
    (hS : (∑ i ∈ S, e i) ≫ ∑ i ∈ S, e i = ∑ i ∈ S, e i)
    (hSdeg : ∑ i ∈ S, e i ∈ Grading.deg f f 0) :
    SplitGrothendieck.classOfShiftedIdem f t (∑ i ∈ S, e i) hS hSdeg =
      ∑ i ∈ S, SplitGrothendieck.classOfShiftedIdem f t (e i) (he i) (hdeg i) := by
  classical
  have hidem : ∀ S : Finset ι, (∑ i ∈ S, e i) ≫ ∑ i ∈ S, e i = ∑ i ∈ S, e i := fun S => by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => horth i j (Ne.symm hj))
      (fun h => absurd hi h), he]
  have hmem : ∀ S : Finset ι, ∑ i ∈ S, e i ∈ Grading.deg f f 0 := fun S =>
    AddSubgroup.sum_mem _ fun i _ => hdeg i
  induction S using Finset.induction_on with
  | empty =>
    have h0 := SplitGrothendieck.classOfShiftedIdem_add f t (0 : f ⟶ f) 0
      Limits.zero_comp (AddSubgroup.zero_mem _) Limits.zero_comp (AddSubgroup.zero_mem _)
      Limits.zero_comp Limits.zero_comp (by rw [add_zero, Limits.zero_comp])
      (by rw [add_zero]; exact AddSubgroup.zero_mem _)
    rw [classOfShiftedIdem_congr f rfl (add_zero (0 : f ⟶ f)) _ _ Limits.zero_comp
      (AddSubgroup.zero_mem _)] at h0
    exact (classOfShiftedIdem_congr f rfl Finset.sum_empty _ _ _ _).trans
      ((left_eq_add.1 h0).trans Finset.sum_empty.symm)
  | insert i S hi ih =>
    have h1 : e i ≫ ∑ j ∈ S, e j = 0 := by
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => horth i j fun h => hi (h ▸ hj)
    have h2 : (∑ j ∈ S, e j) ≫ e i = 0 := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj => horth j i fun h => hi (h ▸ hj)
    refine ((classOfShiftedIdem_congr f rfl (Finset.sum_insert hi) _ _ _ _).trans
      (SplitGrothendieck.classOfShiftedIdem_add f t (e i) (∑ j ∈ S, e j) (he i) (hdeg i)
        (hidem S) (hmem S) h1 h2 (by rw [← Finset.sum_insert hi]; exact hidem _)
        (by rw [← Finset.sum_insert hi]; exact hmem _))).trans ?_
    rw [ih (hidem S) (hmem S)]
    exact (Finset.sum_insert (f := fun i =>
      SplitGrothendieck.classOfShiftedIdem f t (e i) (he i) (hdeg i)) hi).symm

/-- If 2-morphisms `η i : f ⟶ g` of degrees `n i` and `θ i : g ⟶ f` of degrees `-n i`, for `i`
in a finite type, satisfy `θ i ≫ η i = e₀`, `θ i ≫ η j = 0` for `i ≠ j` and
`∑ i, η i ≫ θ i = 𝟙 f`, then `f` is the sum of copies of the image of `e₀` on `g`: the class of
`f` shifted by `t` is the sum of the classes of the image of `e₀` on `g` shifted by `t - n i`. -/
theorem classOfShiftedIdem_eq_sum_of_factor {a b : B} {f g : a ⟶ b} (t : ℤ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℤ) {e₀ : g ⟶ g} (he₀ : e₀ ≫ e₀ = e₀)
    (hdeg₀ : e₀ ∈ Grading.deg g g 0) (η : ι → (f ⟶ g)) (θ : ι → (g ⟶ f))
    (hη : ∀ i, η i ∈ Grading.deg f g (n i)) (hθ : ∀ i, θ i ∈ Grading.deg g f (-n i))
    (h₁ : ∀ i j, θ i ≫ η j = if i = j then e₀ else 0) (h₂ : ∑ i, η i ≫ θ i = 𝟙 f) :
    SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem _) =
      ∑ i, SplitGrothendieck.classOfShiftedIdem g (t - n i) e₀ he₀ hdeg₀ := by
  have he : ∀ i, (η i ≫ θ i) ≫ η i ≫ θ i = η i ≫ θ i := fun i =>
    (comp_comp_of_factor η θ h₁ h₂ i i).trans (if_pos rfl)
  have hdeg : ∀ i, η i ≫ θ i ∈ Grading.deg f f 0 := fun i =>
    Grading.mem_of_eq (add_neg_cancel (n i)) (Grading.comp_mem (hη i) (hθ i))
  have hs1 : (∑ i, η i ≫ θ i) ≫ ∑ i, η i ≫ θ i = ∑ i, η i ≫ θ i := by
    rw [h₂, Category.id_comp]
  have hs2 : ∑ i, η i ≫ θ i ∈ Grading.deg f f 0 := by
    rw [h₂]
    exact Grading.id_mem f
  refine ((classOfShiftedIdem_congr f rfl h₂ hs1 hs2 (Category.id_comp _)
    (Grading.id_mem f)).symm.trans (classOfShiftedIdem_sum f t (fun i => η i ≫ θ i) he hdeg
      (fun i j hij => (comp_comp_of_factor η θ h₁ h₂ i j).trans (if_neg hij)) Finset.univ
      hs1 hs2)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact SplitGrothendieck.classOfIdem_eq_of_factor _ _
    (⟨η i, Grading.mem_of_eq (by ring) (hη i)⟩ :
      (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk g (t - n i))
    (⟨θ i, Grading.mem_of_eq (by ring) (hθ i)⟩ :
      (Shifted.Hom.mk g (t - n i) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk f t) rfl (Subtype.ext ((h₁ i i).trans (if_pos rfl)))

end GradedSplit

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `B_i^{≤1}` the class of `E_s^3` is six times the class of the third divided power:
`[E_s^3] = 6 [E_s^{(3)}]`. -/
theorem K0.of_power_three (s : I) : K0.of k Q (power k Q s 3) = 6 • divClass k Q s 3 := by
  have h := classOf_eq_sum_of_factor (divIdem_comp_divIdem k Q s 3) (threeProj k Q s)
    (threeIncl k Q s) (threeIncl_comp_threeProj k Q s) (sum_threeProj_comp_threeIncl k Q s)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

variable (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))) (s : I)

/-- In the grading of `B`, with `c` the degree of a dot `x_s`, the projection of `E_s^3` to its
`i`-th summand `E_s^{(3)}` has degree `(e_i - 3) c` and the inclusion of the summand has the
opposite degree, where `e = (0, 1, 1, 2, 2, 3)` are the degrees of the Schubert polynomials. -/
theorem threeProj_threeIncl_mem_grading (i : Fin 6) :
    threeProj k Q s i ∈ (grading k Q C hQ).deg (power k Q s 3) (power k Q s 3)
        ((![0, 1, 1, 2, 2, 3] i - 3) * C.pairing s s) ∧
      threeIncl k Q s i ∈ (grading k Q C hQ).deg (power k Q s 3) (power k Q s 3)
        (-((![0, 1, 1, 2, 2, 3] i - 3) * C.pairing s s)) := by
  let _ := grading k Q C hQ
  have hmul : ∀ {a b : (End (power k Q s 3))ᵐᵒᵖ} {m n : ℤ},
      a.unop ∈ Grading.deg (power k Q s 3) (power k Q s 3) m →
      b.unop ∈ Grading.deg (power k Q s 3) (power k Q s 3) n →
      (a * b).unop ∈ Grading.deg (power k Q s 3) (power k Q s 3) (m + n) :=
    fun ha hb => Grading.comp_mem ha hb
  have hX : ∀ a, a < 3 →
      ((threeDot k Q s) a).unop ∈ Grading.deg (power k Q s 3) (power k Q s 3) (C.pairing s s) := by
    intro a ha
    rw [threeDot, cls_of_mem (oneDot_mem_cells s (by omega))]
    exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (halfDot_mem_homogeneousPart C.pairing _ s _)
  have h0 := hX 0 (by norm_num)
  have h1 := hX 1 (by norm_num)
  have h2 := hX 2 (by norm_num)
  have hL : (KLRAlgebra.nilLong (threeCross k Q s) 3).unop ∈
      Grading.deg (power k Q s 3) (power k Q s 3) (-(3 * C.pairing s s)) := by
    rw [nilLong_threeCross, cls_of_mem (halfLong_mem_cells s 3)]
    exact Grading.mem_of_eq (by simp [Nat.choose])
      (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
        (halfLong_mem_homogeneousPart C.pairing s 3))
  have hS : (KLRAlgebra.nilStair (threeDot k Q s) 3).unop ∈
      Grading.deg (power k Q s 3) (power k Q s 3) (3 * C.pairing s s) := by
    rw [nilStair_threeDot, cls_of_mem (halfStair_mem_cells s 3)]
    exact Grading.mem_of_eq (by simp [Nat.choose])
      (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
        (halfStair_mem_homogeneousPart C.pairing s 3))
  have hu : (KLRAlgebra.schubert (threeDot k Q s) i).unop ∈
      Grading.deg (power k Q s 3) (power k Q s 3) (![0, 1, 1, 2, 2, 3] i * C.pairing s s) := by
    fin_cases i
    · exact Grading.mem_of_eq (by simp) (Grading.id_mem _)
    · exact Grading.mem_of_eq (by simp) h0
    · exact Grading.mem_of_eq (by simp) (AddSubgroup.add_mem _ h0 h1)
    · exact Grading.mem_of_eq (by simp; ring) (hmul h0 h0)
    · exact Grading.mem_of_eq (by simp; ring) (hmul h0 h1)
    · exact Grading.mem_of_eq (by simp; ring) (hmul (hmul h0 h0) h1)
  have hv : (KLRAlgebra.schubertDual (threeDot k Q s) i).unop ∈
      Grading.deg (power k Q s 3) (power k Q s 3)
        ((3 - ![0, 1, 1, 2, 2, 3] i) * C.pairing s s) := by
    fin_cases i
    · exact Grading.mem_of_eq (by simp; ring) (AddSubgroup.neg_mem _ (hmul (hmul h1 h2) h2))
    · exact Grading.mem_of_eq (by simp; ring) (hmul h2 h2)
    · exact Grading.mem_of_eq (by simp; ring) (hmul h1 h2)
    · exact Grading.mem_of_eq (by simp) (AddSubgroup.neg_mem _ h2)
    · exact Grading.mem_of_eq (by simp) (AddSubgroup.neg_mem _ (AddSubgroup.add_mem _ h1 h2))
    · exact Grading.mem_of_eq (by simp) (Grading.id_mem _)
  exact ⟨Grading.mem_of_eq (by ring) (hmul hu hL),
    Grading.mem_of_eq (by ring) (hmul (hmul hS hL) hv)⟩

/-- In `B_{•i}^{≤1}` the class of `E_s^3` is
`(T^{d_s} + T^{-d_s}) (T^{2 d_s} + 1 + T^{-2 d_s}) [E_s^{(3)}]`: the six summands `E_s^{(3)}`
of `E_s^3` carry the grading shifts `3 d_s`, `d_s`, `d_s`, `-d_s`, `-d_s`, `-3 d_s`. -/
theorem gradedDivClass_three_smul :
    ((LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) *
        (LaurentPolynomial.T (2 * (C.d s : ℤ)) + 1 + LaurentPolynomial.T (-(2 * (C.d s : ℤ)))) :
        LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 3 =
      gradedK0.of k Q C hQ (power k Q s 3) 0 := by
  let _ := grading k Q C hQ
  have hp : C.pairing s s = 2 * (C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  have h3 : divShift C s 3 = 3 * (C.d s : ℤ) := by
    simp [divShift, Nat.choose]
    ring
  have hT : ∀ m t : ℤ, 3 * (C.d s : ℤ) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) • gradedDivClass k Q C hQ s 3 =
        SplitGrothendieck.classOfShiftedIdem (power k Q s 3) t (divIdem k Q s 3)
          (divIdem_comp_divIdem k Q s 3) (divIdem_mem_grading k Q C hQ s 3) := fun m t hm =>
    (SplitGrothendieck.T_smul_classOfShiftedIdem (power k Q s 3) (divShift C s 3) m
      (divIdem k Q s 3) (divIdem_comp_divIdem k Q s 3) (divIdem_mem_grading k Q C hQ s 3)).trans
      (classOfShiftedIdem_congr _ (by rw [h3, hm]) rfl _ _ _ _)
  have hpoly : ((LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ))) *
      (LaurentPolynomial.T (2 * (C.d s : ℤ)) + 1 + LaurentPolynomial.T (-(2 * (C.d s : ℤ)))) :
      LaurentPolynomial ℤ) =
      LaurentPolynomial.T (3 * (C.d s : ℤ)) + LaurentPolynomial.T (C.d s : ℤ) +
        LaurentPolynomial.T (C.d s : ℤ) + LaurentPolynomial.T (-(C.d s : ℤ)) +
        LaurentPolynomial.T (-(C.d s : ℤ)) + LaurentPolynomial.T (-(3 * (C.d s : ℤ))) := by
    simp only [add_mul, mul_add, mul_one, ← LaurentPolynomial.T_add]
    rw [show (C.d s : ℤ) + 2 * (C.d s : ℤ) = 3 * (C.d s : ℤ) by ring,
      show (C.d s : ℤ) + -(2 * (C.d s : ℤ)) = -(C.d s : ℤ) by ring,
      show -(C.d s : ℤ) + 2 * (C.d s : ℤ) = (C.d s : ℤ) by ring,
      show -(C.d s : ℤ) + -(2 * (C.d s : ℤ)) = -(3 * (C.d s : ℤ)) by ring]
    abel
  rw [hpoly, add_smul, add_smul, add_smul, add_smul, add_smul]
  refine Eq.trans ?_ (classOfShiftedIdem_eq_sum_of_factor 0
    (fun i : Fin 6 => (![0, 1, 1, 2, 2, 3] i - 3) * C.pairing s s)
    (divIdem_comp_divIdem k Q s 3) (divIdem_mem_grading k Q C hQ s 3) (threeProj k Q s)
    (threeIncl k Q s) (fun i => (threeProj_threeIncl_mem_grading k Q C hQ s i).1)
    (fun i => (threeProj_threeIncl_mem_grading k Q C hQ s i).2)
    (threeIncl_comp_threeProj k Q s) (sum_threeProj_comp_threeIncl k Q s)).symm
  rw [Fin.sum_univ_six]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hT _ _ ?_) (hT _ _ ?_)) (hT _ _ ?_)) (hT _ _ ?_)) (hT _ _ ?_))
    (hT _ _ ?_) <;> simp [hp] <;> ring

end B

end KacMoody
