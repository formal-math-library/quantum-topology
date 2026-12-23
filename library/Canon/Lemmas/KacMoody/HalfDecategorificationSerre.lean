/-
The Serre relation for `a_st = -1` in the split Grothendieck rings of Rouquier's category of
quiver Hecke algebras.
-/
import Canon.Lemmas.KacMoody.HalfDecategorificationThree
import Canon.Lemmas.KacMoody.HalfSerre

/-!
# The class of `E_s E_t E_s` in the split Grothendieck rings of the category `B`

Let `s ≠ t` be two colours such that the monomials of `Q s t` are `u`, with an invertible
coefficient, and powers of `v`, and `Q_ts(u, v) = Q_st(v, u)`, as for a Cartan matrix with
`a_st = -1`. Then `E_s E_t E_s` is the sum of `E_t E_s^{(2)}` and `E_s^{(2)} E_t`
(`Canon.Lemmas.KacMoody.HalfSerre`), by 2-morphisms that are homogeneous
(`KacMoody.B.stsProj_incl_mem_grading`). Hence

* `KacMoody.B.K0.of_E_mul_of_E_mul_of_E`: in `B_i^{≤1}`,
  `[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]`;
* `KacMoody.B.gradedK0.of_E_mul_of_E_mul_of_E`: the same relation in `B_{•i}^{≤1}`, without
  grading shifts, for a symmetrizable Cartan matrix with `a_st = -1`.

This is the Serre relation `e_s^{(2)} e_t - e_s e_t e_s + e_t e_s^{(2)} = 0`. The statements on
split Grothendieck categories behind them are `KacMoody.classOf_eq_add_of_two_factors` and
`KacMoody.classOfShiftedIdem_eq_add_of_two_factors`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

section Split

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- If the identity of a 1-morphism `f` is the sum `η₁ ≫ θ₁ + η₂ ≫ θ₂` of two composites
through 1-morphisms `g₁` and `g₂`, with `θ₁ ≫ η₂ = 0`, `θ₂ ≫ η₁ = 0` and `θ₁ ≫ η₁ = e₁`,
`θ₂ ≫ η₂ = e₂` idempotents, then `f` is the sum of the images of `e₁` and `e₂`: its class is
the sum of their classes. -/
theorem classOf_eq_add_of_two_factors {a b : B} {f g₁ g₂ : a ⟶ b} {e₁ : g₁ ⟶ g₁}
    {e₂ : g₂ ⟶ g₂} (he₁ : e₁ ≫ e₁ = e₁) (he₂ : e₂ ≫ e₂ = e₂) (η₁ : f ⟶ g₁) (θ₁ : g₁ ⟶ f)
    (η₂ : f ⟶ g₂) (θ₂ : g₂ ⟶ f) (h₁ : θ₁ ≫ η₁ = e₁) (h₂ : θ₂ ≫ η₂ = e₂)
    (h₁₂ : θ₁ ≫ η₂ = 0) (h₂₁ : θ₂ ≫ η₁ = 0) (hs : η₁ ≫ θ₁ + η₂ ≫ θ₂ = 𝟙 f) :
    SplitGrothendieck.classOf f =
      SplitGrothendieck.classOfIdem g₁ e₁ he₁ + SplitGrothendieck.classOfIdem g₂ e₂ he₂ := by
  have h12 : (η₁ ≫ θ₁) ≫ η₂ ≫ θ₂ = 0 := by
    rw [Category.assoc, ← Category.assoc θ₁, h₁₂, Limits.zero_comp, Limits.comp_zero]
  have h21 : (η₂ ≫ θ₂) ≫ η₁ ≫ θ₁ = 0 := by
    rw [Category.assoc, ← Category.assoc θ₂, h₂₁, Limits.zero_comp, Limits.comp_zero]
  have hp1 : (η₁ ≫ θ₁) ≫ η₁ ≫ θ₁ = η₁ ≫ θ₁ := by
    have h := congrArg ((η₁ ≫ θ₁) ≫ ·) hs
    simp only [Preadditive.comp_add, h12, add_zero, Category.comp_id] at h
    exact h
  have hp2 : (η₂ ≫ θ₂) ≫ η₂ ≫ θ₂ = η₂ ≫ θ₂ := by
    have h := congrArg ((η₂ ≫ θ₂) ≫ ·) hs
    simp only [Preadditive.comp_add, h21, zero_add, Category.comp_id] at h
    exact h
  have hadd := SplitGrothendieck.classOfIdem_add f (η₁ ≫ θ₁) (η₂ ≫ θ₂) hp1 hp2 h12 h21
  rw [SplitGrothendieck.classOfIdem_eq_of_factor hp1 he₁ η₁ θ₁ rfl h₁,
    SplitGrothendieck.classOfIdem_eq_of_factor hp2 he₂ η₂ θ₂ rfl h₂] at hadd
  exact (SplitGrothendieck.classOfIdem_congr f hs.symm (Category.id_comp _) _).trans hadd

end Split

section GradedSplit

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- In a graded bicategory, let the identity of a 1-morphism `f` be the sum
`η₁ ≫ θ₁ + η₂ ≫ θ₂` of two composites through 1-morphisms `g₁` and `g₂`, with `θ₁ ≫ η₂ = 0`,
`θ₂ ≫ η₁ = 0` and `θ₁ ≫ η₁ = e₁`, `θ₂ ≫ η₂ = e₂` idempotents of degree zero, where `ηᵢ` has
degree `t - tᵢ` and `θᵢ` has degree `tᵢ - t`. Then the class of `f` shifted by `t` is the sum
of the classes of the image of `e₁` shifted by `t₁` and of the image of `e₂` shifted by
`t₂`. -/
theorem classOfShiftedIdem_eq_add_of_two_factors {a b : B} {f g₁ g₂ : a ⟶ b} (t t₁ t₂ : ℤ)
    {e₁ : g₁ ⟶ g₁} {e₂ : g₂ ⟶ g₂} (he₁ : e₁ ≫ e₁ = e₁) (hdeg₁ : e₁ ∈ Grading.deg g₁ g₁ 0)
    (he₂ : e₂ ≫ e₂ = e₂) (hdeg₂ : e₂ ∈ Grading.deg g₂ g₂ 0) (η₁ : f ⟶ g₁) (θ₁ : g₁ ⟶ f)
    (η₂ : f ⟶ g₂) (θ₂ : g₂ ⟶ f) (hη₁ : η₁ ∈ Grading.deg f g₁ (t - t₁))
    (hθ₁ : θ₁ ∈ Grading.deg g₁ f (t₁ - t)) (hη₂ : η₂ ∈ Grading.deg f g₂ (t - t₂))
    (hθ₂ : θ₂ ∈ Grading.deg g₂ f (t₂ - t)) (h₁ : θ₁ ≫ η₁ = e₁) (h₂ : θ₂ ≫ η₂ = e₂)
    (h₁₂ : θ₁ ≫ η₂ = 0) (h₂₁ : θ₂ ≫ η₁ = 0) (hs : η₁ ≫ θ₁ + η₂ ≫ θ₂ = 𝟙 f) :
    SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem g₁ t₁ e₁ he₁ hdeg₁ +
        SplitGrothendieck.classOfShiftedIdem g₂ t₂ e₂ he₂ hdeg₂ :=
  classOf_eq_add_of_two_factors (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
    (f := (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (g₁ := (Shifted.Hom.mk g₁ t₁ : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (g₂ := (Shifted.Hom.mk g₂ t₂ : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (e₁ := ⟨e₁, Grading.mem_of_eq (sub_self t₁).symm hdeg₁⟩)
    (e₂ := ⟨e₂, Grading.mem_of_eq (sub_self t₂).symm hdeg₂⟩) (Subtype.ext he₁) (Subtype.ext he₂)
    ⟨η₁, hη₁⟩ ⟨θ₁, hθ₁⟩ ⟨η₂, hη₂⟩ ⟨θ₂, hθ₂⟩ (Subtype.ext h₁) (Subtype.ext h₂) (Subtype.ext h₁₂)
    (Subtype.ext h₂₁) (Subtype.ext hs)

end GradedSplit

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- On `E_t E_s E_s` the endomorphism `b_2` of the two strands of colour `s` is an
idempotent. -/
theorem tssDot_comp_tssCross_comp_self (s t : I) :
    (tssDot k Q s t ≫ tssCross k Q s t) ≫ tssDot k Q s t ≫ tssCross k Q s t =
      tssDot k Q s t ≫ tssCross k Q s t := by
  rw [Category.assoc, tssCross_comp_tssDot_comp_tssCross]

/-- On `E_s E_s E_t` the endomorphism `b_2` of the two strands of colour `s` is an
idempotent. -/
theorem sstDot_comp_sstCross_comp_self (s t : I) :
    (sstDot k Q s t ≫ sstCross k Q s t) ≫ sstDot k Q s t ≫ sstCross k Q s t =
      sstDot k Q s t ≫ sstCross k Q s t := by
  rw [Category.assoc, sstCross_comp_sstDot_comp_sstCross]

/-- In `B_i^{≤1}` the product `[E_t] [E_s^{(2)}]` is the class of the image of `b_2` on the two
strands of colour `s` of `E_t E_s E_s`. -/
theorem K0.of_E_mul_divClass_two (s t : I) :
    K0.of k Q (E k Q t) * divClass k Q s 2 =
      SplitGrothendieck.classOfIdem (word k Q [t, s, s]) (tssDot k Q s t ≫ tssCross k Q s t)
        (tssDot_comp_tssCross_comp_self k Q s t) := by
  refine (SplitGrothendieck.classOfIdem_comp (power k Q s 2) (divIdem k Q s 2)
    (divIdem_comp_divIdem k Q s 2) (E k Q t) (𝟙 _) (Category.id_comp _)).trans ?_
  exact SplitGrothendieck.classOfIdem_congr (word k Q [t, s, s])
    (by rw [whiskerLeft_id, Category.comp_id]; exact divIdem_two_whiskerRight k Q s t) _ _

/-- In `B_i^{≤1}` the product `[E_s^{(2)}] [E_t]` is the class of the image of `b_2` on the two
strands of colour `s` of `E_s E_s E_t`. -/
theorem K0.divClass_two_mul_of_E (s t : I) :
    divClass k Q s 2 * K0.of k Q (E k Q t) =
      SplitGrothendieck.classOfIdem (word k Q [s, s, t]) (sstDot k Q s t ≫ sstCross k Q s t)
        (sstDot_comp_sstCross_comp_self k Q s t) := by
  refine (SplitGrothendieck.classOfIdem_comp (E k Q t) (𝟙 _) (Category.id_comp _)
    (power k Q s 2) (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2)).trans ?_
  exact SplitGrothendieck.classOfIdem_congr (word k Q [s, s, t])
    (by rw [id_whiskerRight, Category.id_comp]; exact whiskerLeft_divIdem_two k Q s t) _ _

/-- The Serre relation for `a_st = -1` in `B_i^{≤1}`: if `s ≠ t`, the monomials of `Q s t` are
`u`, with an invertible coefficient, and powers of `v`, and `Q_ts(u, v) = Q_st(v, u)`, then
`[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]`. -/
theorem K0.of_E_mul_of_E_mul_of_E {s t : I} (hst : s ≠ t)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) :
    K0.of k Q (E k Q s) * K0.of k Q (E k Q t) * K0.of k Q (E k Q s) =
      K0.of k Q (E k Q t) * divClass k Q s 2 + divClass k Q s 2 * K0.of k Q (E k Q t) := by
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  rw [K0.of_mul_of, K0.of_mul_of, K0.of_E_mul_divClass_two, K0.divClass_two_mul_of_E]
  have h1 := tssInclSts_comp_stsProjTss k Q hst hm hQs r
  have h2 := sstInclSts_comp_stsProjSst k Q hst hm r
  have h3 := stsProj_comp_incl_add k Q hst hm r
  rw [hr, one_smul] at h1 h2 h3
  exact classOf_eq_add_of_two_factors _ _ (stsProjTss k Q s t) (tssInclSts k Q s t r)
    (stsProjSst k Q s t) (sstInclSts k Q s t r) h1 h2 (tssInclSts_comp_stsProjSst k Q hst r)
    (sstInclSts_comp_stsProjTss k Q hst r) h3

section Graded

variable (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- On `E_t E_s E_s` the endomorphism `b_2` of the two strands of colour `s` has degree
zero. -/
theorem tssDot_comp_tssCross_mem_grading (s t : I) :
    tssDot k Q s t ≫ tssCross k Q s t ∈
      (grading k Q C hQ).deg (word k Q [t, s, s]) (word k Q [t, s, s]) 0 :=
  PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (halfDot_mem_homogeneousPart C.pairing [t] s [s])
      (halfCross_mem_homogeneousPart C.pairing [t] s s [])) (add_neg_cancel _))

/-- On `E_s E_s E_t` the endomorphism `b_2` of the two strands of colour `s` has degree
zero. -/
theorem sstDot_comp_sstCross_mem_grading (s t : I) :
    sstDot k Q s t ≫ sstCross k Q s t ∈
      (grading k Q C hQ).deg (word k Q [s, s, t]) (word k Q [s, s, t]) 0 :=
  PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (halfDot_mem_homogeneousPart C.pairing [] s [s, t])
      (halfCross_mem_homogeneousPart C.pairing [] s s [t])) (add_neg_cancel _))

/-- In the grading of `B` for a Cartan matrix with `a_st = -1`, the projections of
`E_s E_t E_s` to its summands `E_t E_s^{(2)}` and `E_s^{(2)} E_t` have degree `-d_s` and the
inclusions of the summands have degree `d_s`. -/
theorem stsProj_incl_mem_grading {s t : I} (h1 : C.cartan s t = -1) (r : k) :
    (stsProjTss k Q s t ∈ (grading k Q C hQ).deg (word k Q [s, t, s]) (word k Q [t, s, s])
        (0 - (C.d s : ℤ)) ∧
      tssInclSts k Q s t r ∈ (grading k Q C hQ).deg (word k Q [t, s, s]) (word k Q [s, t, s])
        ((C.d s : ℤ) - 0)) ∧
    stsProjSst k Q s t ∈ (grading k Q C hQ).deg (word k Q [s, t, s]) (word k Q [s, s, t])
        (0 - (C.d s : ℤ)) ∧
      sstInclSts k Q s t r ∈ (grading k Q C hQ).deg (word k Q [s, s, t]) (word k Q [s, t, s])
        ((C.d s : ℤ) - 0) := by
  have hst : C.pairing s t = -(C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, h1, mul_neg_one]
  have hts : C.pairing t s = -(C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, ← C.symm s t, h1, mul_neg_one]
  have hss : C.pairing s s = 2 * (C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart C.pairing [] s t [s])
        (halfCross_mem_homogeneousPart C.pairing [t] s s [])) (by rw [hst, hss]; ring))
  · exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (Submodule.smul_mem _ r (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfDot_mem_homogeneousPart C.pairing [t] s [s]) (mul_mem_homogeneousPart
          (halfCross_mem_homogeneousPart C.pairing [t] s s [])
          (halfCross_mem_homogeneousPart C.pairing [] t s [s]))) (by rw [hts, hss]; ring)))
  · exact neg_mem (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart C.pairing [s] t s [])
        (halfCross_mem_homogeneousPart C.pairing [] s s [t])) (by rw [hts, hss]; ring)))
  · exact PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
      (Submodule.smul_mem _ r (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfDot_mem_homogeneousPart C.pairing [] s [s, t]) (mul_mem_homogeneousPart
          (halfCross_mem_homogeneousPart C.pairing [] s s [t])
          (halfCross_mem_homogeneousPart C.pairing [s] s t []))) (by rw [hst, hss]; ring)))

/-- In `B_{•i}^{≤1}` the product `[E_t] [E_s^{(2)}]` is the class of the image of `b_2` on the
two strands of colour `s` of `E_t E_s E_s`, with the grading shift `d_s`. -/
theorem gradedK0.of_E_mul_gradedDivClass_two (s t : I) :
    letI := grading k Q C hQ
    gradedK0.of k Q C hQ (E k Q t) 0 * gradedDivClass k Q C hQ s 2 =
      SplitGrothendieck.classOfShiftedIdem (word k Q [t, s, s]) (C.d s : ℤ)
        (tssDot k Q s t ≫ tssCross k Q s t) (tssDot_comp_tssCross_comp_self k Q s t)
        (tssDot_comp_tssCross_mem_grading k Q C hQ s t) := by
  let _ := grading k Q C hQ
  have e : divIdem k Q s 2 ▷ E k Q t ≫ power k Q s 2 ◁ 𝟙 (E k Q t) =
      tssDot k Q s t ≫ tssCross k Q s t := by
    rw [whiskerLeft_id, Category.comp_id]
    exact divIdem_two_whiskerRight k Q s t
  have he : (divIdem k Q s 2 ▷ E k Q t ≫ power k Q s 2 ◁ 𝟙 (E k Q t)) ≫
      divIdem k Q s 2 ▷ E k Q t ≫ power k Q s 2 ◁ 𝟙 (E k Q t) =
      divIdem k Q s 2 ▷ E k Q t ≫ power k Q s 2 ◁ 𝟙 (E k Q t) := by
    rw [e]
    exact tssDot_comp_tssCross_comp_self k Q s t
  have h : SplitGrothendieck.classOfShiftedIdem (power k Q s 2) (divShift C s 2)
        (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2) (divIdem_mem_grading k Q C hQ s 2) ≫
      SplitGrothendieck.classOfShiftedIdem (E k Q t) 0 (𝟙 _) (Category.id_comp _)
        (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem (power k Q s 2 ≫ E k Q t) (divShift C s 2 + 0)
        (divIdem k Q s 2 ▷ E k Q t ≫ power k Q s 2 ◁ 𝟙 (E k Q t)) he
        (Grading.mem_of_eq (add_zero 0) (Grading.comp_mem
          (Grading.whiskerRight_mem (E k Q t) (divIdem_mem_grading k Q C hQ s 2))
          (Grading.whiskerLeft_mem (power k Q s 2) (Grading.id_mem (E k Q t))))) :=
    SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _
  exact h.trans (classOfShiftedIdem_congr (word k Q [t, s, s]) (by simp [divShift]) e _ _ _ _)

/-- In `B_{•i}^{≤1}` the product `[E_s^{(2)}] [E_t]` is the class of the image of `b_2` on the
two strands of colour `s` of `E_s E_s E_t`, with the grading shift `d_s`. -/
theorem gradedK0.gradedDivClass_two_mul_of_E (s t : I) :
    letI := grading k Q C hQ
    gradedDivClass k Q C hQ s 2 * gradedK0.of k Q C hQ (E k Q t) 0 =
      SplitGrothendieck.classOfShiftedIdem (word k Q [s, s, t]) (C.d s : ℤ)
        (sstDot k Q s t ≫ sstCross k Q s t) (sstDot_comp_sstCross_comp_self k Q s t)
        (sstDot_comp_sstCross_mem_grading k Q C hQ s t) := by
  let _ := grading k Q C hQ
  have e : 𝟙 (E k Q t) ▷ power k Q s 2 ≫ E k Q t ◁ divIdem k Q s 2 =
      sstDot k Q s t ≫ sstCross k Q s t := by
    rw [id_whiskerRight, Category.id_comp]
    exact whiskerLeft_divIdem_two k Q s t
  have he : (𝟙 (E k Q t) ▷ power k Q s 2 ≫ E k Q t ◁ divIdem k Q s 2) ≫
      𝟙 (E k Q t) ▷ power k Q s 2 ≫ E k Q t ◁ divIdem k Q s 2 =
      𝟙 (E k Q t) ▷ power k Q s 2 ≫ E k Q t ◁ divIdem k Q s 2 := by
    rw [e]
    exact sstDot_comp_sstCross_comp_self k Q s t
  have h : SplitGrothendieck.classOfShiftedIdem (E k Q t) 0 (𝟙 _) (Category.id_comp _)
        (Grading.id_mem _) ≫
      SplitGrothendieck.classOfShiftedIdem (power k Q s 2) (divShift C s 2)
        (divIdem k Q s 2) (divIdem_comp_divIdem k Q s 2) (divIdem_mem_grading k Q C hQ s 2) =
      SplitGrothendieck.classOfShiftedIdem (E k Q t ≫ power k Q s 2) (0 + divShift C s 2)
        (𝟙 (E k Q t) ▷ power k Q s 2 ≫ E k Q t ◁ divIdem k Q s 2) he
        (Grading.mem_of_eq (add_zero 0) (Grading.comp_mem
          (Grading.whiskerRight_mem (power k Q s 2) (Grading.id_mem (E k Q t)))
          (Grading.whiskerLeft_mem (E k Q t) (divIdem_mem_grading k Q C hQ s 2)))) :=
    SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _
  exact h.trans (classOfShiftedIdem_congr (word k Q [s, s, t]) (by simp [divShift]) e _ _ _ _)

/-- The Serre relation for `a_st = -1` in `B_{•i}^{≤1}`: if `s ≠ t`, `a_st = -1`, the monomials
of `Q s t` are `u`, with an invertible coefficient, and powers of `v`, and
`Q_ts(u, v) = Q_st(v, u)`, then `[E_s] [E_t] [E_s] = [E_t] [E_s^{(2)}] + [E_s^{(2)}] [E_t]`,
without grading shifts. -/
theorem gradedK0.of_E_mul_of_E_mul_of_E {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) :
    gradedK0.of k Q C hQ (E k Q s) 0 * gradedK0.of k Q C hQ (E k Q t) 0 *
        gradedK0.of k Q C hQ (E k Q s) 0 =
      gradedK0.of k Q C hQ (E k Q t) 0 * gradedDivClass k Q C hQ s 2 +
        gradedDivClass k Q C hQ s 2 * gradedK0.of k Q C hQ (E k Q t) 0 := by
  let _ := grading k Q C hQ
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  rw [gradedK0.of_mul_of, gradedK0.of_mul_of, gradedK0.of_E_mul_gradedDivClass_two,
    gradedK0.gradedDivClass_two_mul_of_E]
  have h1' := tssInclSts_comp_stsProjTss k Q hst hm hQs r
  have h2 := sstInclSts_comp_stsProjSst k Q hst hm r
  have h3 := stsProj_comp_incl_add k Q hst hm r
  rw [hr, one_smul] at h1' h2 h3
  have hd := stsProj_incl_mem_grading k Q C hQ h1 r
  exact classOfShiftedIdem_eq_add_of_two_factors (f := word k Q [s, t, s]) 0 (C.d s : ℤ)
    (C.d s : ℤ) _ _ _ _ (stsProjTss k Q s t) (tssInclSts k Q s t r) (stsProjSst k Q s t)
    (sstInclSts k Q s t r) hd.1.1 hd.1.2 hd.2.1 hd.2.2 h1' h2
    (tssInclSts_comp_stsProjSst k Q hst r) (sstInclSts_comp_stsProjTss k Q hst r) h3

end Graded

end B

end KacMoody
