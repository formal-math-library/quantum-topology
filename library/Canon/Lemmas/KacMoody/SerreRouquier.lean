/-
The Serre relation for `a_st = -1` among the classes of the divided powers of the 2-categories
with weights.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.HalfDecategorificationSerre
import Canon.Lemmas.KacMoody.HalfLift

/-!
# The Serre relation for `a_st = -1` in the 2-categories with weights

Let `s ≠ t` be two colours such that the monomials of `Q s t` are `u`, with an invertible
coefficient, and powers of `v`, and let `Q_ts(u, v) = Q_st(v, u)` and `Q i i = 0`. In Rouquier's
category `B` of quiver Hecke algebras, `E_s E_t E_s` is the sum of `E_t E_s^{(2)}` and
`E_s^{(2)} E_t` (`Canon.Lemmas.KacMoody.HalfSerre`). The 2-morphisms of this decomposition are
diagrams of dots and crossings, and drawn on upward strands over a weight `λ`
(`KacMoody.B.up`) they decompose `E_s E_t E_s 1_λ` in every 2-category presented with the
generators `KacMoody.Gen` whose relations contain the common relations `KacMoody.coreRel`.

* `KacMoody.classOf_divHom_eq_add`: the class of `E_s E_t E_s 1_λ` is the sum of the classes of
  the images of the idempotents `KacMoody.divIdem` of `E_t E_s^{(2)} 1_λ` and
  `E_s^{(2)} E_t 1_λ`.
* `KacMoody.classOfShiftedIdem_divHom_eq_add`: the same with the grading by the degrees of the
  generators, for `a_st = -1`, the images being shifted by `KacMoody.divShift`.
* `KacMoody.A.divClass_serre`, `KacMoody.A.gradedDivClass_serre`: the Serre relation
  `[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0` among the classes of
  Rouquier's 2-category `A`, without and with the grading.
* `KacMoody.U.divClass_serre`: the same relation among the classes of the divided-power
  1-morphisms of the 2-category `U` of Khovanov and Lauda.

The idempotent of `B` on `E_s E_s` is a dot followed by the crossing, with the grading shift
`d_s`, and `KacMoody.divIdem` is the crossing followed by a dot, with the grading shift `-d_s`:
the two images are isomorphic by the dot, of degree `2 d_s`, and the crossing, of degree
`-2 d_s`.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Diagrams

variable (k α Ex) in
/-- The diagram of the idempotent of `E_t E_s^{(2)}`: the crossing of the two strands of colour
`s` followed by a dot on the first of them. -/
theorem seqIdem_one_two (lam : X) (s t : I) :
    (seqIdem k α lam [(1, t, 1), (1, s, 2)] [] : PreCell k (Letter I) (Gen I X Ex)) =
      gen k α lam [(1, t)] (Gen.cross s s) [] * gen k α lam [(1, t)] (Gen.dot s) [(1, s)] := by
  simp [seqIdem, blockIdem, longCross, stairDots, strandDot, strandCross, plainWord,
    List.range_succ]

variable (k α Ex) in
/-- The diagram of the idempotent of `E_s^{(2)} E_t`: the crossing of the two strands of colour
`s` followed by a dot on the first of them. -/
theorem seqIdem_two_one (lam : X) (s t : I) :
    (seqIdem k α lam [(1, s, 2), (1, t, 1)] [] : PreCell k (Letter I) (Gen I X Ex)) =
      gen k α lam [] (Gen.cross s s) [(1, t)] * gen k α lam [] (Gen.dot s) [(1, s), (1, t)] := by
  simp [seqIdem, blockIdem, longCross, stairDots, strandDot, strandCross, plainWord,
    List.range_succ]

end Diagrams

section Ungraded

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hQs in
/-- In a 2-category with weights whose relations contain the common relations, for a matrix `Q`
with zero diagonal, `Q_ts(u, v) = Q_st(v, u)`, and two colours `s ≠ t` such that the monomials
of `Q s t` are `u`, with an invertible coefficient, and powers of `v`: the 1-morphism
`E_s E_t E_s 1_λ` is the sum of the images of the idempotents of `E_t E_s^{(2)} 1_λ` and
`E_s^{(2)} E_t 1_λ`. -/
theorem classOf_divHom_eq_add {s t : I} (hst : s ≠ t)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu) :
    SplitGrothendieck.classOf (divHom [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₁ :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) =
      SplitGrothendieck.classOfIdem (divHom [(1, t, 1), (1, s, 2)] lam mu h₂)
          (divIdem [(1, t, 1), (1, s, 2)] lam mu h₂)
          (divIdem_comp_self Q hR hQ0 [(1, t, 1), (1, s, 2)] lam mu h₂) +
        SplitGrothendieck.classOfIdem (divHom [(1, s, 2), (1, t, 1)] lam mu h₃)
          (divIdem [(1, s, 2), (1, t, 1)] lam mu h₃)
          (divIdem_comp_self Q hR hQ0 [(1, s, 2), (1, t, 1)] lam mu h₃) := by
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  have e1 := B.tssInclSts_comp_stsProjTss k Q hst hm (hQs s t) r
  have e2 := B.sstInclSts_comp_stsProjSst k Q hst hm r
  have e3 := B.stsProj_comp_incl_add k Q hst hm r
  have e12 := B.tssInclSts_comp_stsProjSst k Q hst r
  have e21 := B.sstInclSts_comp_stsProjTss k Q hst r
  rw [hr, one_smul] at e1 e2 e3
  have hf : wordAct (act α) (upWord (B.word k Q [s, t, s]).1) lam = mu :=
    (wordAct_plainWord α [(1, s, 1), (1, t, 1), (1, s, 1)] lam).trans h₁
  have hg₁ : wordAct (act α) (upWord (B.word k Q [t, s, s]).1) lam = mu :=
    (wordAct_plainWord α [(1, t, 1), (1, s, 2)] lam).trans h₂
  have hg₂ : wordAct (act α) (upWord (B.word k Q [s, s, t]).1) lam = mu :=
    (wordAct_plainWord α [(1, s, 2), (1, t, 1)] lam).trans h₃
  have key := classOf_eq_add_of_two_factors
    (B := PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R)
    (B.up_comp_self hQ0 hQs hR (B.tssDot_comp_tssCross_comp_self k Q s t) lam mu hg₁)
    (B.up_comp_self hQ0 hQs hR (B.sstDot_comp_sstCross_comp_self k Q s t) lam mu hg₂)
    (B.up hQ0 hQs hR lam mu hf hg₁ (B.stsProjTss k Q s t))
    (B.up hQ0 hQs hR lam mu hg₁ hf (B.tssInclSts k Q s t r))
    (B.up hQ0 hQs hR lam mu hf hg₂ (B.stsProjSst k Q s t))
    (B.up hQ0 hQs hR lam mu hg₂ hf (B.sstInclSts k Q s t r))
    (by rw [← B.up_comp, e1]) (by rw [← B.up_comp, e2])
    (by rw [← B.up_comp, e12, map_zero]) (by rw [← B.up_comp, e21, map_zero])
    (by rw [← B.up_comp, ← B.up_comp, ← map_add, e3, B.up_id])
  refine key.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine SplitGrothendieck.classOfIdem_eq_of_factor _ _
      (B.up hQ0 hQs hR lam mu hg₁ hg₁ (B.tssDot k Q s t))
      (B.up hQ0 hQs hR lam mu hg₁ hg₁ (B.tssCross k Q s t)) (B.up_comp _ _ _ _ _ _ _ _ _ _).symm ?_
    exact cell_congr (m := halfUp k α lam (halfCross k [t] s s []) *
      halfUp k α lam (halfDot k [t] s [s]))
      (by rw [halfUp_halfCross, halfUp_halfDot, seqIdem_one_two]; rfl)
  · refine SplitGrothendieck.classOfIdem_eq_of_factor _ _
      (B.up hQ0 hQs hR lam mu hg₂ hg₂ (B.sstDot k Q s t))
      (B.up hQ0 hQs hR lam mu hg₂ hg₂ (B.sstCross k Q s t)) (B.up_comp _ _ _ _ _ _ _ _ _ _).symm ?_
    exact cell_congr (m := halfUp k α lam (halfCross k [] s s [t]) *
      halfUp k α lam (halfDot k [] s [s, t]))
      (by rw [halfUp_halfCross, halfUp_halfDot, seqIdem_two_one]; rfl)

end Ungraded

section Graded

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {h : I → X →+ ℤ} (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hQs hQ in
/-- In a 2-category with weights whose relations contain the common relations, with the
grading by the degrees of the generators for a symmetrizable Cartan matrix, for `Q` with zero
diagonal, `Q_ts(u, v) = Q_st(v, u)`, and two colours `s ≠ t` with `a_st = -1` such that the
monomials of `Q s t` are `u`, with an invertible coefficient, and powers of `v`: the class of
`E_s E_t E_s 1_λ` is the sum of the classes of `E_t E_s^{(2)} 1_λ` and `E_s^{(2)} E_t 1_λ`
with their grading shifts, and no further shift. -/
theorem classOfShiftedIdem_divHom_eq_add {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    SplitGrothendieck.classOfShiftedIdem
        (divHom [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₁ :
          (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)
        0 (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem (divHom [(1, t, 1), (1, s, 2)] lam mu h₂)
          (divShift C [(1, t, 1), (1, s, 2)]) (divIdem [(1, t, 1), (1, s, 2)] lam mu h₂)
          (divIdem_comp_self Q hR hQ0 [(1, t, 1), (1, s, 2)] lam mu h₂)
          (divIdem_mem_grading_deg C exDeg hα hRh [(1, t, 1), (1, s, 2)] lam mu h₂) +
        SplitGrothendieck.classOfShiftedIdem (divHom [(1, s, 2), (1, t, 1)] lam mu h₃)
          (divShift C [(1, s, 2), (1, t, 1)]) (divIdem [(1, s, 2), (1, t, 1)] lam mu h₃)
          (divIdem_comp_self Q hR hQ0 [(1, s, 2), (1, t, 1)] lam mu h₃)
          (divIdem_mem_grading_deg C exDeg hα hRh [(1, s, 2), (1, t, 1)] lam mu h₃) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  have e1 := B.tssInclSts_comp_stsProjTss k Q hst hm (hQs s t) r
  have e2 := B.sstInclSts_comp_stsProjSst k Q hst hm r
  have e3 := B.stsProj_comp_incl_add k Q hst hm r
  have e12 := B.tssInclSts_comp_stsProjSst k Q hst r
  have e21 := B.sstInclSts_comp_stsProjTss k Q hst r
  rw [hr, one_smul] at e1 e2 e3
  have hd := B.stsProj_incl_mem_grading k Q C hQ h1 r
  have hf : wordAct (act α) (upWord (B.word k Q [s, t, s]).1) lam = mu :=
    (wordAct_plainWord α [(1, s, 1), (1, t, 1), (1, s, 1)] lam).trans h₁
  have hg₁ : wordAct (act α) (upWord (B.word k Q [t, s, s]).1) lam = mu :=
    (wordAct_plainWord α [(1, t, 1), (1, s, 2)] lam).trans h₂
  have hg₂ : wordAct (act α) (upWord (B.word k Q [s, s, t]).1) lam = mu :=
    (wordAct_plainWord α [(1, s, 2), (1, t, 1)] lam).trans h₃
  have key := classOfShiftedIdem_eq_add_of_two_factors
    (B := PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R)
    (f := B.upHom R (B.word k Q [s, t, s]) lam mu hf) 0 (C.d s : ℤ) (C.d s : ℤ)
    (B.up_comp_self hQ0 hQs hR (B.tssDot_comp_tssCross_comp_self k Q s t) lam mu hg₁)
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₁ hg₁
      (B.tssDot_comp_tssCross_mem_grading k Q C hQ s t))
    (B.up_comp_self hQ0 hQs hR (B.sstDot_comp_sstCross_comp_self k Q s t) lam mu hg₂)
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₂ hg₂
      (B.sstDot_comp_sstCross_mem_grading k Q C hQ s t))
    (B.up hQ0 hQs hR lam mu hf hg₁ (B.stsProjTss k Q s t))
    (B.up hQ0 hQs hR lam mu hg₁ hf (B.tssInclSts k Q s t r))
    (B.up hQ0 hQs hR lam mu hf hg₂ (B.stsProjSst k Q s t))
    (B.up hQ0 hQs hR lam mu hg₂ hf (B.sstInclSts k Q s t r))
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hf hg₁ hd.1.1)
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₁ hf hd.1.2)
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hf hg₂ hd.2.1)
    (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₂ hf hd.2.2)
    (by rw [← B.up_comp, e1]) (by rw [← B.up_comp, e2])
    (by rw [← B.up_comp, e12, map_zero]) (by rw [← B.up_comp, e21, map_zero])
    (by rw [← B.up_comp, ← B.up_comp, ← map_add, e3, B.up_id])
  have hss : C.pairing s s = 2 * (C.d s : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  have hs₁ : C.pairing s s = (C.d s : ℤ) - divShift C [(1, t, 1), (1, s, 2)] := by
    have e : divShift C [((1 : ℤˣ), t, 1), (1, s, 2)] = -(C.d s : ℤ) := by simp [divShift]
    rw [hss, e]
    ring
  have hs₂ : C.pairing s s = (C.d s : ℤ) - divShift C [(1, s, 2), (1, t, 1)] := by
    have e : divShift C [((1 : ℤˣ), s, 2), (1, t, 1)] = -(C.d s : ℤ) := by simp [divShift]
    rw [hss, e]
    ring
  refine key.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine classOfShiftedIdem_eq_of_comp_eq (C.d s : ℤ) (divShift C [(1, t, 1), (1, s, 2)])
      _ _ _ _ (B.up hQ0 hQs hR lam mu hg₁ hg₁ (B.tssDot k Q s t))
      (B.up hQ0 hQs hR lam mu hg₁ hg₁ (B.tssCross k Q s t))
      (Grading.mem_of_eq hs₁ (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₁ hg₁
        (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
          (halfDot_mem_homogeneousPart C.pairing [t] s [s]))))
      (Grading.mem_of_eq (by rw [hs₁]; ring)
        (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₁ hg₁
          (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
            (halfCross_mem_homogeneousPart C.pairing [t] s s []))))
      (B.up_comp _ _ _ _ _ _ _ _ _ _).symm ?_
    exact cell_congr (m := halfUp k α lam (halfCross k [t] s s []) *
      halfUp k α lam (halfDot k [t] s [s]))
      (by rw [halfUp_halfCross, halfUp_halfDot, seqIdem_one_two]; rfl)
  · refine classOfShiftedIdem_eq_of_comp_eq (C.d s : ℤ) (divShift C [(1, s, 2), (1, t, 1)])
      _ _ _ _ (B.up hQ0 hQs hR lam mu hg₂ hg₂ (B.sstDot k Q s t))
      (B.up hQ0 hQs hR lam mu hg₂ hg₂ (B.sstCross k Q s t))
      (Grading.mem_of_eq hs₂ (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₂ hg₂
        (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
          (halfDot_mem_homogeneousPart C.pairing [] s [s, t]))))
      (Grading.mem_of_eq (by rw [hs₂]; ring)
        (B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu hg₂ hg₂
          (PresentedBicategory.mk_mem_grading_deg (halfDeg C.pairing) _ _
            (halfCross_mem_homogeneousPart C.pairing [] s s [t]))))
      (B.up_comp _ _ _ _ _ _ _ _ _ _).symm ?_
    exact cell_congr (m := halfUp k α lam (halfCross k [] s s [t]) *
      halfUp k α lam (halfDot k [] s [s, t]))
      (by rw [halfUp_halfCross, halfUp_halfDot, seqIdem_two_one]; rfl)

end Graded

namespace A

variable (k) (α) (h : I → X →+ ℤ) (Q)

/-- The Serre relation `e_s^{(2)} e_t - e_s e_t e_s + e_t e_s^{(2)} = 0` of the enveloping
algebra for `a_st = -1` holds for the classes of the divided powers of Rouquier's 2-category
`A`, at every weight: if the diagonal of `Q` is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t`, and
the monomials of `Q s t` are `u`, with an invertible coefficient, and powers of `v`, then
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0`. -/
theorem divClass_serre (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t) (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    divClass k α h Q hQ0 [(1, s, 2), (1, t, 1)] lam mu h₁ -
        divClass k α h Q hQ0 [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      divClass k α h Q hQ0 [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 := by
  have e : divClass k α h Q hQ0 [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ =
      SplitGrothendieck.classOf (word k α h Q [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) :=
    (divClass_eq_classOfIdem k α h Q hQ0 _ lam mu h₂).trans
      (SplitGrothendieck.classOfIdem_congr _
        (divIdem_eq_id_of_le_one [(1, s, 1), (1, t, 1), (1, s, 1)] (by simp) lam mu h₂) _
        (Category.id_comp _))
  have key : SplitGrothendieck.classOf
        (word k α h Q [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) =
      divClass k α h Q hQ0 [(1, t, 1), (1, s, 2)] lam mu h₃ +
        divClass k α h Q hQ0 [(1, s, 2), (1, t, 1)] lam mu h₁ := by
    rw [divClass_eq_classOfIdem, divClass_eq_classOfIdem]
    exact classOf_divHom_eq_add hQ0 hQs (fun _ _ _ => Set.subset_union_left) hst hu hm lam mu h₂
      h₃ h₁
  rw [e, key]
  abel

/-- The quantum Serre relation `θ_s^{(2)} θ_t - θ_s θ_t θ_s + θ_t θ_s^{(2)} = 0` for
`a_st = -1` holds for the classes of the graded divided powers of Rouquier's 2-category `A`, at
every weight and with no power of the variable: if the diagonal of `Q` is zero,
`Q_ts(u, v) = Q_st(v, u)`, `s ≠ t`, `a_st = -1`, and the monomials of `Q s t` are `u`, with an
invertible coefficient, and powers of `v`, then
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0` in the split Grothendieck
category of the shifted 1-morphisms of `A`. -/
theorem gradedDivClass_serre (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ -
        gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      gradedDivClass k α h Q C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 := by
  let _ := grading k α h Q C hα hQ0 hQ
  have e : gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ =
      SplitGrothendieck.classOfShiftedIdem
        (word k α h Q [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) := by
    rw [gradedDivClass_eq_classOfShiftedIdem]
    exact SplitGrothendieck.classOfShiftedIdem_congr _
      (divShift_eq_zero_of_le_one C [(1, s, 1), (1, t, 1), (1, s, 1)] (by simp))
      (by exact divIdem_eq_id_of_le_one [(1, s, 1), (1, t, 1), (1, s, 1)] (by simp) lam mu h₂)
      _ _ (Category.id_comp _) (Grading.id_mem _)
  have key : SplitGrothendieck.classOfShiftedIdem
        (word k α h Q [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      gradedDivClass k α h Q C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ +
        gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ := by
    rw [gradedDivClass_eq_classOfShiftedIdem, gradedDivClass_eq_classOfShiftedIdem]
    exact classOfShiftedIdem_divHom_eq_add hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
      (invDeg C h) hα _ hst h1 hu hm lam mu h₂ h₃ h₁
  rw [e, key]
  abel

end A

namespace U

variable (k) (α) (h : I → X →+ ℤ) (Q) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The quantum Serre relation `θ_s^{(2)} θ_t - θ_s θ_t θ_s + θ_t θ_s^{(2)} = 0` for
`a_st = -1` holds for the classes of the divided-power 1-morphisms of the 2-category `U` of
Khovanov and Lauda, at every weight and with no power of the variable: if the diagonal of `Q`
is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t`, `a_st = -1`, and the monomials of `Q s t` are `u`,
with an invertible coefficient, and powers of `v`, then
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0`. -/
theorem divClass_serre (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    divClass k α h Q c C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ -
        divClass k α h Q c C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      divClass k α h Q c C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hid : divIdem k α h Q c [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ = 𝟙 _ :=
    divIdem_eq_id_of_le_one [(1, s, 1), (1, t, 1), (1, s, 1)] (by simp) lam mu h₂
  have e : divClass k α h Q c C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ =
      SplitGrothendieck.classOfShiftedIdem
        (word k α h Q c [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) :=
    SplitGrothendieck.classOfShiftedIdem_congr _
      (divShift_eq_zero_of_le_one C [(1, s, 1), (1, t, 1), (1, s, 1)] (by simp)) hid _ _
      (Category.id_comp _) (Grading.id_mem _)
  have key : SplitGrothendieck.classOfShiftedIdem
        (word k α h Q c [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      divClass k α h Q c C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ +
        divClass k α h Q c C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ :=
    classOfShiftedIdem_divHom_eq_add hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
      (leftDeg C h) hα _ hst h1 hu hm lam mu h₂ h₃ h₁
  rw [e, key]
  abel

end U

end KacMoody
