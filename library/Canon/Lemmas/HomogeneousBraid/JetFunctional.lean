/-
The functional that reads one power of `Q - 1` from the classical model with parameters.
-/
import Canon.Lemmas.HomogeneousBraid.FlowTerm
import Canon.Lemmas.HomogeneousBraid.LocalRatio

/-!
# Jets of the classical model with parameters

The parameters of the classical model are truncated at order `2 * n + 1`.  On the truncated ring
the coefficient of `(Q - 1) ^ n` of `MelvinMorton.stateEval` is a linear functional; on the
monomials with integer exponents it is the polynomial continuation of the ratios of the weights,
so it sends the classical weight of a state of the inverted sum to the coefficient of
`(Q - 1) ^ n` of its weight.

* `HomogeneousBraid.jetMap`: the truncated parameters over `ℚ⟦t⟧` in those over `ℚ((t))`.
* `HomogeneousBraid.exists_jetFunctional`: the functional and its values at the states.
* `HomogeneousBraid.exists_jet_bound`: it has bounded denominators on the image of `jetMap`.

Lemma-level file: no notion of the library is defined here.
-/

open MvPolynomial MelvinMorton

namespace HomogeneousBraid

section Nilpotent

variable {E : Type*} [CommRing E] [Algebra ℚ E] {σ : Type*}

omit [Algebra ℚ E] in
/-- Finite products of polynomial functions. -/
theorem IsPolyFun.prod {α : Type*} (s : Finset α) {f : α → (σ → ℤ) → E}
    (hf : ∀ a ∈ s, IsPolyFun (f a)) : IsPolyFun fun m => ∏ a ∈ s, f a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const (K := E) (σ := σ) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- The integer powers of a unit that differs from `1` by a nilpotent element are polynomial in
the exponent. -/
theorem isPolyFun_zpow_of_isNilpotent (u : Eˣ) (hu : IsNilpotent ((u : E) - 1)) :
    IsPolyFun (σ := Fin 1) fun x => ((u ^ x 0 : Eˣ) : E) := by
  obtain ⟨N, hN⟩ := hu
  set Y := (u : E) - 1 with hY
  let F : ℤ → E := fun z => ∑ j ∈ Finset.range (N + 1), ((Ring.choose z j : ℤ) : E) * Y ^ j
  have hstep : ∀ z, F (z + 1) = (u : E) * F z := by
    intro z
    have hu1 : (u : E) = 1 + Y := by rw [hY]; ring
    simp only [F]
    rw [hu1, add_mul, one_mul, Finset.mul_sum, Finset.sum_range_succ' (fun j =>
      ((Ring.choose (z + 1) j : ℤ) : E) * Y ^ j), Finset.sum_range_succ' (fun j =>
      ((Ring.choose z j : ℤ) : E) * Y ^ j), Finset.sum_range_succ (fun j =>
      Y * (((Ring.choose z j : ℤ) : E) * Y ^ j))]
    simp only [Ring.choose_succ_succ, Ring.choose_zero_right, Int.cast_add, add_mul,
      Finset.sum_add_distrib, hN, mul_zero, add_zero, pow_succ']
    simp only [← mul_assoc, mul_comm Y]
    ring
  have hF : ∀ z : ℤ, ((u ^ z : Eˣ) : E) = F z := by
    intro z
    induction z with
    | zero => simp [F, Finset.sum_range_succ']
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, hstep, mul_comm]
    | pred i ih =>
      refine u.isUnit.mul_left_cancel ?_
      rw [← hstep, sub_add_cancel, ← ih, ← Units.val_mul, mul_comm u, ← zpow_add_one,
        sub_add_cancel]
  have hchoose : ∀ j, IsPolyFun (σ := Fin 1) fun x => ((Ring.choose (x 0) j : ℤ) : E) := by
    intro j
    refine ⟨C (algebraMap ℚ E (j.factorial : ℚ)⁻¹) *
      Polynomial.aeval (X 0) (descPochhammer ℤ j), fun x => ?_⟩
    have h1 : eval (fun v => ((x v : ℤ) : E)) (Polynomial.aeval (X 0) (descPochhammer ℤ j)) =
        (((descPochhammer ℤ j).eval (x 0) : ℤ) : E) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_X,
        RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom E), ← eq_intCast (Int.castRingHom E),
        Polynomial.eval₂_at_apply]
      rfl
    rw [map_mul, eval_C, h1, Polynomial.eval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ← map_natCast (algebraMap ℚ E), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast j.factorial_ne_zero), map_one, one_mul]
  simp only [hF, F]
  exact IsPolyFun.sum _ fun j _ => (hchoose j).mul (isPolyFun_const _)

omit [Algebra ℚ E] in
/-- A linear image of a polynomial function is polynomial. -/
theorem IsPolyFun.map_linear {K : Type*} [CommRing K] [Algebra K E] {f : (σ → ℤ) → E}
    (hf : IsPolyFun f) (L : E →ₗ[K] K) : IsPolyFun fun m => L (f m) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨∑ d ∈ P.support, monomial d (L (coeff d P)), fun m => ?_⟩
  have h : f m = ∑ d ∈ P.support, (d.prod fun v k => ((m v : K)) ^ k) • coeff d P := by
    rw [hP, eval_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.smul_def, Finsupp.prod, map_prod, mul_comm]
    simp
  simp [h, map_sum, eval_monomial, mul_comm]

end Nilpotent

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (w : List (Crossing ι)) (n : ℕ)

/-- The parameters of a crossing of the word count the crossings from the end of the word. -/
def varParam : Var w → MelvinMorton.Param ι
  | Sum.inl (u, k) => Sum.inl ((u.rev : ℕ), k)
  | Sum.inr j => Sum.inr j

omit [DecidableEq ι] [Fintype ι] in
/-- Different parameters of the word are different parameters. -/
theorem varParam_injective : Function.Injective (varParam w) := by
  rintro (⟨u, k⟩ | j) (⟨u', k'⟩ | j') h <;> simp [varParam] at h ⊢
  · exact ⟨Fin.rev_injective (Fin.ext (by simpa using h.1)), h.2⟩
  · exact h

/-- The ideal at which the parameters over `ℚ⟦t⟧` are truncated. -/
noncomputable abbrev intJetIdeal : Ideal (MvPolynomial (Var w) (PowerSeries ℚ)) :=
  Ideal.span (Set.range (X : Var w → MvPolynomial (Var w) (PowerSeries ℚ))) ^ (2 * n + 1)

/-- The truncated parameters over `ℚ⟦t⟧`. -/
def IntJetRing : Type _ := MvPolynomial (Var w) (PowerSeries ℚ) ⧸ intJetIdeal w n

noncomputable instance : CommRing (IntJetRing w n) :=
  inferInstanceAs <| CommRing (MvPolynomial (Var w) (PowerSeries ℚ) ⧸ intJetIdeal w n)

/-- The class of a polynomial in the truncated parameters over `ℚ⟦t⟧`. -/
noncomputable def intJetMk : MvPolynomial (Var w) (PowerSeries ℚ) →+* IntJetRing w n :=
  Ideal.Quotient.mk _

/-- The truncated parameters over `ℚ((t))`. -/
abbrev JetRing : Type _ :=
  MvPolynomial (MelvinMorton.Param ι) (LaurentSeries ℚ) ⧸
    pIdeal tUnit w ^ (2 * n + 1)

/-- The variable over `ℚ⟦t⟧` as the deviation of a parameter from its classical value. -/
noncomputable def jetSubst :
    MvPolynomial (Var w) (PowerSeries ℚ) →+*
      MvPolynomial (MelvinMorton.Param ι) (LaurentSeries ℚ) :=
  eval₂Hom (C.comp (HahnSeries.ofPowerSeries ℤ ℚ)) fun v =>
    C (twist tUnit w (varParam w v))⁻¹ *
      (X (varParam w v) - C (twist tUnit w (varParam w v)))

/-- The truncated parameters over `ℚ⟦t⟧` in those over `ℚ((t))`. -/
noncomputable def jetMap : IntJetRing w n →+* JetRing w n :=
  Ideal.quotientMap (I := intJetIdeal w n) _ (jetSubst w) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ _
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [jetSubst, eval₂Hom_X']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))

omit [Fintype ι] in
/-- The value of `jetMap` on the class of a polynomial. -/
theorem jetMap_intJetMk (P : MvPolynomial (Var w) (PowerSeries ℚ)) :
    jetMap w n (intJetMk w n P) = Ideal.Quotient.mk _ (jetSubst w P) :=
  Ideal.quotientMap_mk

omit [DecidableEq ι] [Fintype ι] in
/-- A variable is nilpotent in the truncated ring. -/
theorem isNilpotent_mk_X (v : Var w) :
    IsNilpotent (intJetMk w n (X v)) :=
  ⟨2 * n + 1, by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := intJetIdeal w n)).mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self v)) _)⟩

/-- A parameter `1 + X v` of the truncated ring. -/
noncomputable def jetParam (v : Var w) : (IntJetRing w n)ˣ :=
  IsUnit.unit (isNilpotent_mk_X w n v).isUnit_one_add

omit [DecidableEq ι] [Fintype ι] in
/-- The classical values of the parameters are not zero. -/
theorem twist_ne_zero [DecidableEq ι] (v : MelvinMorton.Param ι) : twist tUnit w v ≠ 0 := by
  induction w with
  | nil => simp [twist]
  | cons c w ih =>
    rw [twist]
    refine mul_ne_zero ?_ ih
    split_ifs
    · have ht : ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) ≠ 1 := fun h => by
        simpa [tUnit] using congrArg (fun f : LaurentSeries ℚ => f.coeff 1) h
      unfold Crossing.tau
      split_ifs
      · exact sub_ne_zero.mpr (Ne.symm ht)
      · refine sub_ne_zero.mpr fun h => ht ?_
        rw [Units.val_inv_eq_inv_val, eq_comm, inv_eq_one] at h
        exact h
    · exact one_ne_zero

omit [Fintype ι] in
/-- The value of a parameter over `ℚ((t))`. -/
theorem jetMap_jetParam (v : Var w) :
    jetMap w n (jetParam w n v : IntJetRing w n) =
      Ideal.Quotient.mk _ (C (twist tUnit w (varParam w v))⁻¹ * X (varParam w v)) := by
  rw [jetParam, IsUnit.unit_spec, ← map_one (intJetMk w n), ← map_add, jetMap_intJetMk]
  congr 1
  rw [map_add, map_one, jetSubst, eval₂Hom_X', mul_sub, ← C_mul,
    inv_mul_cancel₀ (twist_ne_zero w _), C_1]
  ring

omit [Fintype ι] in
/-- The classical characters are the products of the classical values. -/
theorem twistChar_eq_prod (t : (LaurentSeries ℚ)ˣ) (m : MelvinMorton.Param ι →₀ ℕ) :
    twistChar t w m = m.prod fun v k => twist t w v ^ k := by
  induction m using Finsupp.induction with
  | zero => induction w with
    | nil => simp [twistChar]
    | cons c w ih => simp [twistChar, ih]
  | single_add v k m hv hk ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v k => twist t w v ^ k) (pow_zero _), ← ih, add_comm]
    clear hk ih
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finsupp.single_add, ← add_assoc, twistChar_add_single, ih, pow_succ]
      ring

omit [DecidableEq ι] in
/-- `MelvinMorton.slopeG` as a product over the crossings. -/
theorem slopeG_eq_prod {A : Type*} [CommRing A] [Algebra ℚ A] (γ : Crossing ι → PowerSeries A)
    (s : MelvinMorton.Param ι → ℕ) :
    slopeG γ w s = (1 + PowerSeries.X) ^ (∑ j, s (Sum.inr j)) *
      ∏ u : Fin w.length, weightRatio (1 + PowerSeries.X) ((w.get u).qa (qSer A))
        ((w.get u).qb (qSer A)) 1 (γ (w.get u)) (s (Sum.inl ((u.rev : ℕ), 0)))
        (s (Sum.inl ((u.rev : ℕ), 1))) (s (Sum.inl ((u.rev : ℕ), 2))) := by
  induction w with
  | nil => simp [slopeG]
  | cons c w ih =>
    rw [slopeG, ih]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.rev_zero, Fin.val_last,
      List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Fin.rev_succ,
      Fin.val_castSucc]
    ring

/-- **The functional.**  It vanishes on the truncation, is the coefficient of `(Q - 1) ^ n` of
`MelvinMorton.stateEval` and sends the classical weight of a state of the inverted sum to the
coefficient of `(Q - 1) ^ n` of its weight. -/
theorem exists_jetFunctional (inv : ι → Bool) (o : ι) :
    ∃ Λ : JetRing w n →ₗ[LaurentSeries ℚ] LaurentSeries ℚ,
      (∀ P, Λ (Ideal.Quotient.mk _ P) = PowerSeries.coeff n (stateEval tUnit w P)) ∧
      ∀ x : Fin (w.length + 1) → ι → ℕ,
        Λ (jetMap w n (intJetMk w n (C (stateWeight (1 : ℚˣ) inv w o x)) *
            ((∏ v, jetParam w n v ^ exponent inv w x v : (IntJetRing w n)ˣ) :
              IntJetRing w n))) =
          HahnSeries.ofPowerSeries ℤ ℚ
            (PowerSeries.coeff n (swapVars (stateWeight (qSer ℚ) inv w o x))) := by
  classical
  set K := LaurentSeries ℚ
  set coe : PowerSeries ℚ →+* K := HahnSeries.ofPowerSeries ℤ ℚ with hcoe
  set I := pIdeal (tUnit) w ^ (2 * n + 1) with hI
  have hne : ((tUnit : Kˣ) : K) ≠ 1 := fun h => by
    simpa [tUnit] using congrArg (fun f : LaurentSeries ℚ => f.coeff 1) h
  let Φ : MvPolynomial (MelvinMorton.Param ι) K →ₗ[K] K :=
    (PowerSeries.coeff n).comp (stateEval tUnit w)
  have hΦ : I.restrictScalars K ≤ LinearMap.ker Φ := fun P hP =>
    coeff_stateEval_eq_zero (RingHom.id K) Function.injective_id tUnit hne w le_rfl hP
  let Λ : JetRing w n →ₗ[K] K := (Submodule.liftQ (I.restrictScalars K) Φ hΦ).comp
    (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hΛ : ∀ P, Λ (Ideal.Quotient.mk _ P) = PowerSeries.coeff n (stateEval tUnit w P) :=
    fun P => rfl
  refine ⟨Λ, hΛ, ?_⟩
  -- the continuation of the ratios
  choose Pl hPl hPn hPw using fun u : Fin w.length => exists_isPolySeries_ratio (w.get u)
  have : CharZero (PowerSeries ℚ) := charZero_of_injective_ringHom PowerSeries.C_injective
  let F : (Var w → ℤ) → PowerSeries (PowerSeries ℚ) := fun e =>
    ((qSer (PowerSeries ℚ) ^ (∑ j, e (Sum.inr j)) : (PowerSeries (PowerSeries ℚ))ˣ) :
        PowerSeries (PowerSeries ℚ)) *
      ∏ u, Pl u ![e (Sum.inl (u, 0)), e (Sum.inl (u, 1)), e (Sum.inl (u, 2))]
  have hQ1 : PowerSeries.constantCoeff (qSer (PowerSeries ℚ) : PowerSeries (PowerSeries ℚ)) = 1 :=
    by simp [val_qSer]
  have hF : IsPolySeries F := by
    refine ((isPolySeries_zpow hQ1).comp (l := fun e : Var w → ℤ => fun _ : Fin 1 =>
      ∑ j, e (Sum.inr j)) fun _ => ?_).mul (IsPolySeries.prod _ fun u _ =>
      (hPl u).comp (l := fun e : Var w → ℤ =>
        ![e (Sum.inl (u, 0)), e (Sum.inl (u, 1)), e (Sum.inl (u, 2))]) fun i => ?_)
    · simp only [Int.cast_sum]
      exact IsPolyFun.sum _ fun j _ => isPolyFun_apply _
    · fin_cases i <;> simpa using isPolyFun_apply _
  let mon : (Var w → ℤ) → IntJetRing w n := fun e =>
    ((∏ v, jetParam w n v ^ e v : (IntJetRing w n)ˣ) : IntJetRing w n)
  have hval : (fun e => Λ (jetMap w n (mon e))) = fun e => coe (PowerSeries.coeff n (F e)) := by
    refine @IsPolyFun.eq_of_forall_natCast _ _ _ _ (charZero_of_injective_ringHom
      (algebraMap ℚ K).injective) _ _ ?_ ?_ fun s => ?_
    · refine IsPolyFun.map_linear ?_ Λ
      simp only [mon, Units.coe_prod, map_prod]
      refine IsPolyFun.prod _ fun v _ => ?_
      have h := (isPolyFun_zpow_of_isNilpotent (Units.map (jetMap w n).toMonoidHom (jetParam w n v))
        (by
          obtain ⟨N, hN⟩ := isNilpotent_mk_X w n v
          refine ⟨N, ?_⟩
          rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
            ← map_one (jetMap w n), ← map_sub, ← map_pow, jetParam, IsUnit.unit_spec,
            add_sub_cancel_left, hN, map_zero])).comp
          (l := fun e : Var w → ℤ => fun _ : Fin 1 => e v) fun _ => isPolyFun_apply v
      simpa [← map_zpow] using h
    · exact (hF.map coe n).comp (l := fun e => e) (fun i => isPolyFun_apply i) |> fun h => by
        simpa [PowerSeries.coeff_map] using h
    · set m : MelvinMorton.Param ι →₀ ℕ :=
        (Finsupp.equivFunOnFinite.symm s).mapDomain (varParam w) with hm
      have hms : ∀ v, m (varParam w v) = s v := fun v => by
        rw [hm, Finsupp.mapDomain_apply (varParam_injective w)]
        rfl
      have hmon : jetMap w n (mon fun v => (s v : ℤ)) = Ideal.Quotient.mk _
          (C (twistChar tUnit w m)⁻¹ * monomial m 1) := by
        rw [twistChar_eq_prod, hm, Finsupp.prod_mapDomain_index_inj (varParam_injective w),
          Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_inv_distrib, map_prod,
          monomial_eq, C_1, one_mul, Finsupp.prod_mapDomain_index_inj (varParam_injective w),
          Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_mul_distrib, map_prod]
        simp only [mon, zpow_natCast, Units.coe_prod, map_prod, Units.val_pow_eq_pow_val, map_pow,
          jetMap_jetParam, ← inv_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← map_pow, mul_pow]
      have htc : twistChar tUnit w m ≠ 0 := by
        rw [twistChar_eq_prod]
        exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (twist_ne_zero w v)
      have hγ : ∀ c : Crossing ι, (1 - PowerSeries.C (c.tau (tUnit : Kˣ))) *
          PowerSeries.C (coe (gamma c)) = PowerSeries.C (c.tau (tUnit : Kˣ)) := by
        intro c
        rw [← map_one PowerSeries.C, ← map_sub, ← map_mul]
        congr 1
        have hXt : coe PowerSeries.X = ((tUnit : Kˣ) : K) := by
          rw [hcoe, HahnSeries.ofPowerSeries_X]
          rfl
        have hf : coe ((factor (1 : ℚˣ) c 0 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            coe ((factor (1 : ℚˣ) c 0)⁻¹ : (PowerSeries ℚ)ˣ) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        simp only [gamma, Crossing.tau, map_mul]
        cases hp : c.pos <;>
          simp only [factor, IsUnit.unit_spec, hp, Bool.false_eq_true, if_false, if_true, zpow_zero,
            Units.val_one, map_one, one_mul, map_sub, hXt] at hf ⊢
        · rw [show (1 : K) - ((tUnit⁻¹ : Kˣ) : K) = ((tUnit⁻¹ : Kˣ) : K) * ((tUnit : Kˣ) - 1) by
            rw [mul_sub, Units.inv_mul, mul_one]]
          linear_combination ((tUnit⁻¹ : Kˣ) : K) * hf
        · linear_combination ((tUnit : Kˣ) : K) * hf
      rw [hmon, hΛ, ← smul_eq_C_mul, map_smul, map_smul, stateEval,
        DifferenceDegree.labelEval_monomial, one_smul,
        pow_mul_labelG_eq tUnit (fun c => PowerSeries.C (coe (gamma c))) hγ,
        PowerSeries.coeff_C_mul, smul_eq_mul, inv_mul_cancel_left₀ htc, slopeG_eq_prod,
        ← PowerSeries.coeff_map]
      congr 1
      simp only [F, map_mul, map_prod, hPn, map_weightRatio, map_one, map_add, PowerSeries.map_X,
        Crossing.map_qa, Crossing.map_qb, map_qSer, PowerSeries.map_C, ← Nat.cast_sum,
        zpow_natCast, Units.val_pow_eq_pow_val, map_pow, val_qSer]
      simp only [← hms, varParam]
      congr!
  intro x
  by_cases hx : IsState inv w o x
  · have h1 : swapVars (stateWeight (qSer ℚ) inv w o x) =
        PowerSeries.C (stateWeight (1 : ℚˣ) inv w o x) * F (exponent inv w x) := by
      simp only [stateWeight, if_pos hx, one_zpow, Units.val_one, map_one, one_mul, map_mul,
        swapVars_C, map_C_qSer_zpow, map_prod, F, exponent]
      rw [Finset.prod_congr rfl fun u _ => hPw u inv _ _ (hx.2.2 u), Finset.prod_mul_distrib]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h2 := congrFun hval (exponent inv w x)
    simp only [mon] at h2
    rw [h1, PowerSeries.coeff_C_mul, map_mul coe, ← h2, map_mul (jetMap w n), jetMap_intJetMk,
      jetSubst, eval₂Hom_C, RingHom.comp_apply]
    refine (congrArg Λ ?_).trans ((map_smul Λ _ _).trans (smul_eq_mul _ _))
    exact (Algebra.smul_def (coe _) (jetMap w n _)).symm
  · simp [stateWeight, hx]

/-- The functional has bounded denominators on the image of `jetMap`. -/
theorem exists_jet_bound (Λ : JetRing w n →ₗ[LaurentSeries ℚ] LaurentSeries ℚ)
    (U : JetRing w n) :
    ∃ b : ℕ, ∀ y : IntJetRing w n, ∃ g : PowerSeries ℚ,
      Λ (jetMap w n y * U) * ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) ^ b =
        HahnSeries.ofPowerSeries ℤ ℚ g := by
  classical
  set t : LaurentSeries ℚ := ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) with ht
  have hint : ∀ c : LaurentSeries ℚ, ∀ e, (-c.order).toNat ≤ e →
      ∃ g : PowerSeries ℚ, c * t ^ e = HahnSeries.ofPowerSeries ℤ ℚ g := by
    intro c e he
    refine ⟨PowerSeries.X ^ (c.order + e).toNat * c.powerSeriesPart, ?_⟩
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart c]
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ht, tUnit, Units.val_mk0, HahnSeries.single_pow,
      one_pow, mul_comm _ (HahnSeries.single (e • (1 : ℤ)) (1 : ℚ)), ← mul_assoc,
      HahnSeries.single_mul_single, one_mul]
    congr 3
    simp only [nsmul_eq_mul, mul_one]
    omega
  set S := (Finsupp.finite_of_degree_lt (σ := Var w) (2 * n + 1)).toFinset
  refine ⟨S.sup fun d => (-(Λ (jetMap w n (intJetMk w n (monomial d 1)) * U)).order).toNat,
    fun y => ?_⟩
  obtain ⟨P, rfl⟩ : ∃ P, intJetMk w n P = y := Ideal.Quotient.mk_surjective y
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g₁, h₁⟩ := hp
    obtain ⟨g₂, h₂⟩ := hq
    exact ⟨g₁ + g₂, by rw [map_add, map_add, add_mul, map_add, add_mul, h₁, h₂, map_add]⟩
  | monomial d a =>
    by_cases hd : d ∈ S
    · obtain ⟨g, hg⟩ := hint (Λ (jetMap w n (intJetMk w n (monomial d 1)) * U)) _
        (Finset.le_sup (f := fun d =>
          (-(Λ (jetMap w n (intJetMk w n (monomial d 1)) * U)).order).toNat) hd)
      refine ⟨a * g, ?_⟩
      have : jetMap w n (intJetMk w n (monomial d a)) * U =
          HahnSeries.ofPowerSeries ℤ ℚ a •
            (jetMap w n (intJetMk w n (monomial d 1)) * U) := by
        rw [← mul_one a, ← C_mul_monomial, map_mul, map_mul, mul_one, mul_assoc, jetMap_intJetMk,
          jetSubst, eval₂Hom_C]
        exact (Algebra.smul_def (HahnSeries.ofPowerSeries ℤ ℚ a) (_ : JetRing w n)).symm
      rw [this, map_smul, smul_eq_mul, mul_assoc, hg, map_mul]
    · refine ⟨0, ?_⟩
      have : intJetMk w n (monomial d a) = 0 := by
        refine (Ideal.Quotient.eq_zero_iff_mem (I := intJetIdeal w n)).mpr ?_
        simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hd
        refine Ideal.pow_le_pow_right hd ?_
        rw [monomial_eq, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
        refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun v _ => ?_)
        exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self v)) _
      simp [this]

end HomogeneousBraid
