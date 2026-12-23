/-
The graded dimensions of Hom spaces of `U` modulo bubbles are Lusztig's form.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.Canonical.Form.HomPairingLaws
import Canon.Lemmas.KacMoody.Canonical.Form.Sesquilinear
import Canon.Lemmas.KacMoody.Canonical.SortRetracts
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# Hom spaces of `U` modulo bubbles and Lusztig's form

Let `γ'` send `AU̇` to the split Grothendieck category of the shifted 1-morphisms of `U`,
linearly over `ℤ[T, T⁻¹]`, products to composites and divided-power words to their classes. Pulled
back along `γ'`, the pairing by graded dimensions of 2-morphisms modulo bubbles has the shifts
and adjunctions of Lusztig's form. So, when it has the values of the form on the words in the
`F_i`, it is the form twisted by the bar involution in the first place: over a field of
characteristic zero the coefficients of `(ψ x, y)` are the dimensions of what idempotents with
the classes `γ' x`, `γ' y` cut out.

## Main results

* `KacMoody.U.coeff_form_eq_finrank`: the coefficients of the form.
* `KacMoody.U.exists_powerSeries_form_eq`: a bar invariant element with the class of a shifted
  idempotent has square length in `1 + q ℤ[[q]]`, given that the idempotent cuts out nothing in
  negative degrees and its multiples in degree zero.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory
open scoped RatFunc

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

/-- The coefficients of a Laurent series over `ℚ` in a field of characteristic zero. -/
noncomputable def laurentBaseChange (k : Type w) [Field k] [CharZero k] :
    LaurentSeries ℚ →+* LaurentSeries k where
  toFun x := x.map (Rat.castHom k)
  map_one' := HahnSeries.map_one (Rat.castHom k).toMonoidWithZeroHom
  map_mul' x y := HahnSeries.map_mul (Rat.castHom k).toNonUnitalRingHom
  map_zero' := HahnSeries.ext (funext fun n => by simp)
  map_add' x y := HahnSeries.ext (funext fun n => by simp)

theorem coeff_laurentBaseChange [CharZero k] (x : LaurentSeries ℚ) (n : ℤ) :
    (laurentBaseChange k x).coeff n = ((x.coeff n : ℚ) : k) :=
  rfl

theorem laurentBaseChange_single [CharZero k] (n : ℤ) :
    laurentBaseChange k (HahnSeries.single n 1) = HahnSeries.single n 1 := by
  refine HahnSeries.ext (funext fun m => ?_)
  rw [coeff_laurentBaseChange, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split <;> simp

/-- A Laurent series with natural coefficients, none in negative degrees and `1` in degree zero,
lies in `1 + q ℤ[[q]]`. -/
theorem exists_powerSeries_eq_one_add (x : LaurentSeries ℚ) (d : ℤ → ℕ)
    (hx : ∀ n, x.coeff n = (d n : ℚ)) (h0 : d 0 = 1) (hneg : ∀ n < 0, d n = 0) :
    ∃ p : PowerSeries ℤ, x = 1 + HahnSeries.ofPowerSeries ℤ ℚ
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  refine ⟨PowerSeries.mk fun m => (d (m + 1) : ℤ), HahnSeries.ext (funext fun n => ?_)⟩
  rw [hx, HahnSeries.coeff_add]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [hneg n hn, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    · simp [HahnSeries.coeff_one, hn.ne]
    · rintro ⟨m, hm⟩
      have : ((m : ℕ) : ℤ) = n := hm
      omega
  · rw [h0, ← Nat.cast_zero (R := ℤ), HahnSeries.ofPowerSeries_apply_coeff]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_succ_X_mul]
    simp [HahnSeries.coeff_one]
    omega

/-- A Laurent series without coefficients in degrees at most zero lies in `q ℚ[[q]]`. -/
theorem exists_powerSeries_eq_X_mul (x : LaurentSeries ℚ) (hx : ∀ n ≤ 0, x.coeff n = 0) :
    ∃ p : PowerSeries ℚ, x = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * p) := by
  refine ⟨PowerSeries.mk fun m => x.coeff (m + 1), HahnSeries.ext (funext fun n => ?_)⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [hx n hn.le, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    have : ((m : ℕ) : ℤ) = n := hm
    omega
  · rw [hx 0 le_rfl, ← Nat.cast_zero (R := ℤ), HahnSeries.ofPowerSeries_apply_coeff]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp

include hQsymm ht in
/-- In `U` the 2-morphisms of a degree modulo bubbles form finite-dimensional spaces. -/
theorem finiteDimensional_hBar {a b : U k α h Q c} (f g : a ⟶ b) (n : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    FiniteDimensional k (Grading.HBar (k := k) (smul_mem_grading_deg C hα hQ0 hQ) f g n) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  obtain ⟨S, hS⟩ := (hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0 hQ
    (endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (star c C hα hQ0 hQ hQsymm ht) a br x hw)).2 f g n
  exact Grading.finiteDimensional_hBar (smul_mem_grading_deg C hα hQ0 hQ) S hS

include hQsymm ht in
/-- In `U` the degrees of the 2-morphisms between two 1-morphisms are bounded below. -/
theorem exists_forall_deg_eq_bot {a b : U k α h Q c} (f g : a ⟶ b) :
    ∃ N : ℤ, ∀ n < N, (grading k α h Q c C hα hQ0 hQ).deg f g n = ⊥ :=
  (hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0 hQ
    (endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (star c C hα hQ0 hQ hQsymm ht) a br x hw)).1 f g

variable (γ' : ∀ lam mu : X,
  letI := grading k α h Q c C hα hQ0 hQ
  QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
    ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
      SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))))

/-- The pairing by graded dimensions modulo bubbles, pulled back along `γ'`. -/
noncomputable def pullbackPairing (lam mu : X) :
    QuantumGroup.AUdot.Hom C α h lam mu →+ QuantumGroup.AUdot.Hom C α h lam mu →+
      LaurentSeries k :=
  letI := grading k α h Q c C hα hQ0 hQ
  ((Grading.homPairing (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
      (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
      (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht)
      (a := Shifted.mk (obj k α h Q c lam)) (b := Shifted.mk (obj k α h Q c mu))).comp
    (γ' lam mu).toAddMonoidHom).compl₂ (γ' lam mu).toAddMonoidHom

theorem pullbackPairing_apply {lam mu : X} (x y : QuantumGroup.AUdot.Hom C α h lam mu) :
    pullbackPairing C hα hQ0 hQ hQsymm ht γ' lam mu x y =
      letI := grading k α h Q c C hα hQ0 hQ
      Grading.homPairing (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
        (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
        (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht)
        (a := Shifted.mk (obj k α h Q c lam)) (b := Shifted.mk (obj k α h Q c mu))
        (γ' lam mu x) (γ' lam mu y) :=
  rfl

variable
  (hcomp : letI := grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
      (y : QuantumGroup.AUdot.Hom C α h lam mu),
      γ' lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) = γ' lam mu y ≫ γ' mu nu x)
  (hdiv : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu),
    γ' lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
      divClass k α h Q c C hα hQ0 hQ w lam mu hw)
  (hhalf : letI := grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu : X) (w w' : List I)
      (hw : lam + QuantumGroup.Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
      (hw' : lam + QuantumGroup.Udot.wtDiv α (w'.map fun i => ((-1 : ℤˣ), i, 1)) = mu) (n : ℤ),
      (Module.finrank k (Grading.HBar (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
          (word k α h Q c (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw)
          (word k α h Q c (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw') n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (QuantumGroup.LusztigFree.form C
          (QuantumGroup.LusztigFree.word w) (QuantumGroup.LusztigFree.word w'))).coeff n)

include hcomp hdiv in
/-- The pulled back pairing has the adjunctions of Lusztig's form. -/
theorem pullbackPairing_adjoint (e : ℤˣ) (i : I) {lam mu mu' : X}
    (hs : mu + QuantumGroup.Udot.wtDiv α [(e, i, 1)] = mu')
    (hs' : mu' + QuantumGroup.Udot.wtDiv α [(-e, i, 1)] = mu)
    (x : QuantumGroup.AUdot.Hom C α h lam mu) (y : QuantumGroup.AUdot.Hom C α h lam mu') :
    pullbackPairing C hα hQ0 hQ hQsymm ht γ' lam mu'
        (QuantumGroup.AUdot.comp C α h lam mu mu'
          (QuantumGroup.AUdot.divWord C α h [(e, i, 1)] mu mu' hs) x) y =
      HahnSeries.single (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) 1 *
        pullbackPairing C hα hQ0 hQ hQsymm ht γ' lam mu x
          (QuantumGroup.AUdot.comp C α h lam mu' mu
            (QuantumGroup.AUdot.divWord C α h [(-e, i, 1)] mu' mu hs') y) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  simp only [pullbackPairing_apply, hcomp, hdiv]
  have h1 : (word k α h Q c [(-e, i, 1)] mu' mu hs').1 = [(-e, i)] := rfl
  have h2 : (word k α h Q c [(e, i, 1)] mu mu' hs).1 = [(-(-e), i)] := by rw [neg_neg]; rfl
  have h3 := exists_adjunction_letter_deg_source C hα hQ0 hQ (-e) i
    (word k α h Q c [(-e, i, 1)] mu' mu hs') (word k α h Q c [(e, i, 1)] mu mu' hs) h1 h2
  obtain ⟨adj, hu, hc⟩ := h3
  have hd : -((C.d i : ℤ) * (1 - ((-e : ℤˣ) : ℤ) * h i mu)) =
      -(C.d i : ℤ) * (1 + (e : ℤ) * h i mu) := by
    push_cast
    ring
  have e1 := divClass_eq_classOf k α h Q c C hα hQ0 hQ [(e, i, 1)] (by simp) mu mu' hs
  have e2 := divClass_eq_classOf k α h Q c C hα hQ0 hQ [(-e, i, 1)] (by simp) mu' mu hs'
  have key := Grading.homPairing_comp_adjoint (a := obj k α h Q c lam) (b := obj k α h Q c mu)
    (c := obj k α h Q c mu') (smul_mem_grading_deg C hα hQ0 hQ)
    (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
    (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht) (fun r x g => smul_whiskerRight r x g)
    adj hu hc (γ' lam mu x) (γ' lam mu' y)
  exact ((congrArg (fun z => Grading.homPairing (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
      (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
      (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht)
      (a := Shifted.mk (obj k α h Q c lam)) (b := Shifted.mk (obj k α h Q c mu'))
      (γ' lam mu x ≫ z) (γ' lam mu' y)) e1).trans key).trans
    (congrArg₂ (fun d z => HahnSeries.single d (1 : k) *
      Grading.homPairing (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
        (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
        (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht)
        (a := Shifted.mk (obj k α h Q c lam)) (b := Shifted.mk (obj k α h Q c mu))
        (γ' lam mu x) (γ' lam mu' y ≫ z)) hd e2.symm)

include hcomp hdiv hhalf in
/-- The pulled back pairing has the properties of Lusztig's form twisted by the bar
involution. -/
theorem isHomPairing_pullbackPairing [CharZero k] :
    QuantumGroup.AUdot.IsHomPairing C α h (laurentBaseChange k)
      (pullbackPairing C hα hQ0 hQ hQsymm ht γ') := by
  let _ := grading k α h Q c C hα hQ0 hQ
  refine ⟨fun lam mu n x y => ?_, fun lam mu n x y => ?_,
    fun e i lam mu mu' hs hs' x y => ?_, fun lam mu w w' hw hw' => ?_⟩
  · rw [laurentBaseChange_single]
    simp only [pullbackPairing_apply, map_smul]
    exact Grading.homPairing_T_smul_left _ _ _ n _ _
  · rw [laurentBaseChange_single]
    simp only [pullbackPairing_apply, map_smul]
    exact Grading.homPairing_T_smul_right _ _ _ n _ _
  · rw [laurentBaseChange_single]
    exact pullbackPairing_adjoint C hα hQ0 hQ hQsymm ht γ' hcomp hdiv e i hs hs' x y
  · refine HahnSeries.ext (funext fun n => ?_)
    simp only [pullbackPairing_apply, coeff_laurentBaseChange]
    simp only [← hhalf lam mu w w' hw hw' n, Rat.cast_natCast, hdiv,
      divClass_eq_classOf k α h Q c C hα hQ0 hQ (w.map fun i => ((-1 : ℤˣ), i, 1)) (by simp)
        lam mu hw,
      divClass_eq_classOf k α h Q c C hα hQ0 hQ (w'.map fun i => ((-1 : ℤˣ), i, 1)) (by simp)
        lam mu hw']
    exact Grading.coeff_homPairing_classOf (smul_mem_grading_deg C hα hQ0 hQ)
      (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
      (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht) _ _ n

include hQsymm ht hcomp hdiv hhalf in
/-- The coefficients of `(β, β')`, for a bar invariant `β`, are the dimensions of what shifted
idempotents with the classes `γ' β`, `γ' β'` cut out of the 2-morphisms modulo bubbles. -/
theorem coeff_form_eq_finrank [CharZero k] {lam mu : X}
    {β β' : QuantumGroup.AUdot.Hom C α h lam mu}
    (hbar : QuantumGroup.Udot.bar C α h lam mu β.1 = β.1)
      {f g : obj k α h Q c lam ⟶ obj k α h Q c mu}
    {e : f ⟶ f} {e' : g ⟶ g} (s t : ℤ) (hi : e ≫ e = e) (hi' : e' ≫ e' = e')
    (he : e ∈ (grading k α h Q c C hα hQ0 hQ).deg f f 0)
    (he' : e' ∈ (grading k α h Q c C hα hQ0 hQ).deg g g 0)
    (hβ : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β = SplitGrothendieck.classOfShiftedIdem f s e hi he)
    (hβ' : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β' = SplitGrothendieck.classOfShiftedIdem g t e' hi' he') (n : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (QuantumGroup.Udot.form C α h lam mu β.1 β'.1)).coeff n =
      (Module.finrank k (LinearMap.range
        (Grading.sandwich (k := k) (smul_mem_grading_deg C hα hQ0 hQ) e e' (n + s - t)
          (n + s - t) he he' (by ring))) : ℚ) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have h1 := congrArg (fun z : LaurentSeries k => z.coeff n)
    ((isHomPairing_pullbackPairing C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf).eq_form_of_bar_eq
      hα lam mu hbar β')
  simp only [pullbackPairing_apply, hβ, hβ', coeff_laurentBaseChange] at h1
  have h2 := Grading.coeff_homPairing_classOfShiftedIdem (k := k)
    (smul_mem_grading_deg C hα hQ0 hQ) (finiteDimensional_hBar C hα hQ0 hQ hQsymm ht)
    (exists_forall_deg_eq_bot C hα hQ0 hQ hQsymm ht) (a := Shifted.mk (obj k α h Q c lam))
    (b := Shifted.mk (obj k α h Q c mu)) s t hi he hi' he' n
  refine Rat.cast_injective (α := k) ?_
  rw [Rat.cast_natCast]
  exact h1.symm.trans h2

include hQsymm ht hcomp hdiv hhalf in
/-- A bar invariant element with the class of a shifted idempotent that cuts out, modulo bubbles,
nothing in negative degrees and only its multiples in degree zero has square length in
`1 + q ℤ[[q]]`. -/
theorem exists_powerSeries_form_eq [CharZero k] {lam mu : X}
    {β : QuantumGroup.AUdot.Hom C α h lam mu}
    (hbar : QuantumGroup.Udot.bar C α h lam mu β.1 = β.1) {f : obj k α h Q c lam ⟶ obj k α h Q c mu}
    {e : f ⟶ f} (s : ℤ) (hi : e ≫ e = e) (he : e ∈ (grading k α h Q c C hα hQ0 hQ).deg f f 0)
    (hβ : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β = SplitGrothendieck.classOfShiftedIdem f s e hi he)
    (hneg : letI := grading k α h Q c C hα hQ0 hQ
      ∀ m < 0, ∀ x ∈ Grading.deg f f m, e ≫ x ≫ e ∈ Grading.divisible f f 1 m)
    (hzero : letI := grading k α h Q c C hα hQ0 hQ
      ∀ x ∈ Grading.deg f f 0, ∃ r : k, e ≫ x ≫ e - r • e ∈ Grading.divisible f f 1 0)
    (he0 : letI := grading k α h Q c C hα hQ0 hQ; e ∉ Grading.divisible f f 1 0) :
    ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (QuantumGroup.Udot.form C α h lam mu β.1 β.1) =
        1 + HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  let R (n : ℤ) := LinearMap.range (Grading.sandwich (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
    e e (n + s - s) (n + s - s) he he (by ring))
  have hcoeff := coeff_form_eq_finrank C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf hbar s s hi hi he
    he hβ hβ
  have hlow : ∀ n < 0, Module.finrank k (R n) = 0 := fun n hn =>
    Grading.finrank_range_sandwich_eq_zero _ he he (add_sub_cancel_right n s) (hneg n hn)
  have hone : Module.finrank k (R 0) = 1 :=
    Grading.finrank_range_sandwich_eq_one _ he hi (add_sub_cancel_right 0 s) hzero he0
  exact exists_powerSeries_eq_one_add _ (fun n => Module.finrank k (R n)) hcoeff hone hlow

end KacMoody.U
