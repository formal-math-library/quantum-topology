import Canon.Bridge.Proofs.Export.Knot.ConwayPotential
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Links3.Proofs.Alexander.SymmetrisedLink
import Canon.Published3.Knot.ConwayFunction

/-!
# The Alexander–Conway function of a link

The Alexander–Conway function of a link of period one is defined through the symmetrised
multivariable Alexander polynomial, its sign being read off closed braids.  Officially it is the
potential function of a numbered diagram.  The two are the same function of the logarithms of the
variables, at every point, and so are their versions up to sign.

## Main results

* `Published3.Links.ConwayFunction.isUnsignedAlexanderConwayFunction_iff`
* `Published3.Links.ConwayFunction.isAlexanderConwayFunction_iff`
-/

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace Published3.Links.ConwayFunction

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : (Fin n → ℂ) → ℂ}

/-- The value of a polynomial whose exponents are halved, at the squares of the variables. -/
theorem alexanderConwayValue_half (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) (w : Fin n → ℂ) :
    Canon.alexanderConwayValue
        (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D) w =
      valueAtExp D w / if n = 1 then ∏ i, (exp (w i) - exp (-w i)) else 1 := by
  rw [Canon.alexanderConwayValue, valueAtExp, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  congr 1
  refine Finsupp.sum_congr fun s _ => ?_
  rw [Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The sum of the coefficients is not changed by halving the exponents. -/
theorem sum_coeff_half (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    (((AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D).coeff.sum
      fun _ c => c : ℤ) : ℂ) = valueAtExp D 0 := by
  rw [valueAtExp, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by simp), Finsupp.sum, Finsupp.sum]
  simp

/-- A symmetrised polynomial is a polynomial in the square roots of the variables. -/
theorem exists_half {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : K.IsSymmetrizedAlexanderPolynomial p) :
    ∃ D : AddMonoidAlgebra ℤ (Fin n → ℤ),
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D = p := by
  obtain ⟨Δ, a, -, rfl⟩ := h.exists_int
  refine ⟨AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.mapDomain (fun u => 2 • u) Δ, ?_⟩
  rw [Knot.Link.mapDomain_half_mul, AddMonoidAlgebra.mapDomain_single,
    Knot.Link.mapDomain_half_mapDomain_two_smul]

/-- **Alexander–Conway functions up to sign.** -/
theorem isUnsignedAlexanderConwayFunction_iff :
    L.toPeriodOne.IsUnsignedAlexanderConwayFunction F ↔ IsConwayFunctionUpToSign L.toSphere F := by
  constructor
  · rintro ⟨hn, (p : AddMonoidAlgebra ℤ (Fin n → ℚ)), hp, h1, rfl⟩
    have hD := (SymmetrisedAlexander.isSymmetrisedAlexanderPolynomial_iff L p).1 hp
    obtain ⟨D, rfl⟩ := exists_half hD
    refine ⟨D, hD, ?_⟩
    by_cases h : n = 1
    · refine .inr ⟨h, ?_, fun u => ?_⟩
      · exact (sum_coeff_half D).symm.trans ((congrArg Int.cast (h1 h)).trans Int.cast_one)
      · exact (alexanderConwayValue_half D u).trans (by rw [if_pos h])
    · refine .inl ⟨by have : n ≠ 0 := hn; omega, fun u => ?_⟩
      exact (alexanderConwayValue_half D u).trans (by rw [if_neg h, div_one])
  · rintro ⟨D, hD, h⟩
    refine ⟨show n ≠ 0 by omega, _,
      (SymmetrisedAlexander.isSymmetrisedAlexanderPolynomial_iff L _).2 hD, fun h1 => ?_, ?_⟩
    · rcases h with ⟨h2, -⟩ | ⟨-, h0, -⟩
      · exact absurd (show n = 1 from h1) (by omega)
      · rw [← sum_coeff_half] at h0
        exact_mod_cast h0
    · funext u
      refine Eq.trans ?_ (alexanderConwayValue_half D u).symm
      rcases h with ⟨h2, h⟩ | ⟨h1, -, h⟩
      · rw [h, if_neg (by omega), div_one]
      · rw [h, if_pos h1]

section Potential

open Diagram Lescop LinkPoly

/-- The Laurent polynomials in several variables at given units of a ring. -/
def unitsHom {ι R : Type*} [Fintype ι] [CommRing R] (x : ι → Rˣ) :
    AddMonoidAlgebra ℤ (ι → ℤ) →ₐ[ℤ] R :=
  AddMonoidAlgebra.lift ℤ R (ι → ℤ)
    { toFun := fun v => ((∏ a, x a ^ v.toAdd a : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun v v' => by
        rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        simp only [toAdd_mul, Pi.add_apply, zpow_add] }

variable {P : PD} {o : P.Orientation}

/-- A potential polynomial is a common factor of the state sums at all units of a ring. -/
theorem hasFactor_unitsHom {R : Type*} [CommRing R] {Q : AddMonoidAlgebra ℤ (P.Component → ℤ)}
    (hQ : IsPotentialPolynomial P o Q) (x : P.Component → Rˣ) :
    HasFactor P o x (unitsHom x Q) := by
  intro b
  have hvar : ∀ a, Units.map (unitsHom x).toRingHom.toMonoidHom (componentVariable P a) = x a :=
    fun a => Units.ext (by
      simp [componentVariable, unitsHom, Pi.single_apply, apply_ite Units.val])
  have h := congrArg (unitsHom x).toRingHom (hQ b)
  rw [map_potentialSum_hom, map_mul, map_sub] at h
  have hval : ∀ y : (AddMonoidAlgebra ℤ (P.Component → ℤ))ˣ,
      (unitsHom x).toRingHom (y : AddMonoidAlgebra ℤ (P.Component → ℤ)) =
        (Units.map (unitsHom x).toRingHom.toMonoidHom y : Rˣ) := fun y => rfl
  rw [hval, hval, map_inv] at h
  simp only [hvar] at h
  exact h

/-- Setting `T = 1` in the variable `t T` gives `t`. -/
theorem map_scaledVariable (t : ℂˣ) : Units.map (LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (1 : ℂˣ)).toMonoidHom (scaledVariable t) = t :=
  Units.ext (by simp [scaledVariable])

/-- A common factor along the line through a point gives one at the point. -/
theorem hasFactor_eval {x : P.Component → ℂˣ} {Q : LaurentPolynomial ℂ}
    (hQ : HasFactor P o (fun a => scaledVariable (x a)) Q) :
    HasFactor P o x (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 Q) := by
  intro b
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) (hQ b)
  rw [map_potentialSum_hom, map_mul] at h
  simp only [map_scaledVariable] at h
  refine h.trans (congrArg _ ?_)
  simp [scaledVariable]

/-- The value of a polynomial at the exponentials of a point. -/
theorem valueHom_apply {ι : Type*} [Fintype ι] (u : ι → ℂ) (Q : AddMonoidAlgebra ℤ (ι → ℤ)) :
    valueHom u Q = Q.coeff.sum fun s a => (a : ℂ) * exp (∑ i, (s i : ℂ) * u i) := by
  simp [valueHom, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]

/-- Where the potential function is not `0`, it is a common factor of the state sums. -/
theorem hasFactor_conwayPotential {x : P.Component → ℂˣ} (h : conwayPotential P o x ≠ 0) :
    HasFactor P o x (conwayPotential P o x) := by
  unfold conwayPotential at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact h1.choose_spec.1
  · exact hasFactor_eval h2.choose_spec.1
  · exact absurd rfl h

/-- A common factor along the line through a point where all variables are `1` or `-1` gives the
value of the potential function there. -/
theorem conwayPotential_eq_eval (b : P.Dart ⊕ Fin P.loops) {x : P.Component → ℂˣ}
    (hx : ∀ a, (x a : ℂ) - ((x a)⁻¹ : ℂˣ) = 0) {Q : LaurentPolynomial ℂ}
    (hQ : HasFactor P o (fun a => scaledVariable (x a)) Q) :
    conwayPotential P o x = LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 Q := by
  have h1 : ¬ ∃! v : ℂ, HasFactor P o x v := by
    rintro ⟨v, hv, huniq⟩
    refine absurd (huniq (v + 1) fun b => ?_) (by simp)
    rw [hv b, hx, mul_zero, mul_zero]
  have h2 : ∃! Q : LaurentPolynomial ℂ, HasFactor P o (fun a => scaledVariable (x a)) Q := by
    refine ⟨Q, hQ, fun Q' hQ' => mul_right_cancel₀ ?_ ((hQ' b).symm.trans (hQ b))⟩
    intro h
    have h3 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h
    simp [scaledVariable, ← LaurentPolynomial.single_eq_C_mul_T] at h3
  unfold conwayPotential
  exact (dif_neg h1).trans ((dif_pos h2).trans (congrArg _ (h2.choose_spec.2 Q hQ).symm))

/-- The potential function of a diagram with a potential polynomial, where all variables are `1` or
`-1`. -/
theorem conwayPotential_eq_valueHom {Q : AddMonoidAlgebra ℤ (P.Component → ℤ)}
    (hQ : IsPotentialPolynomial P o Q) (b : P.Dart ⊕ Fin P.loops) {u : P.Component → ℂ}
    (hu : ∀ a, exp (u a) = exp (-u a)) :
    conwayPotential P o (fun a => Units.mk0 (exp (u a)) (exp_ne_zero _)) = valueHom u Q := by
  set x : P.Component → ℂˣ := fun a => Units.mk0 (exp (u a)) (exp_ne_zero _)
  have h0 (a) : (x a : ℂ) - ((x a)⁻¹ : ℂˣ) = 0 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, hu, sub_self]
  have hfac : HasFactor P o (fun a => scaledVariable (x a)) _ :=
    hasFactor_unitsHom hQ fun a => scaledVariable (x a)
  rw [conwayPotential_eq_eval b h0 hfac]
  have key : (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)).toIntAlgHom.comp
      (unitsHom fun a => scaledVariable (x a)) = valueHom u := by
    refine AddMonoidAlgebra.algHom_ext (fun s => ?_) (Subsingleton.elim _ _)
    have h1 : (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)).toIntAlgHom.comp
        (unitsHom fun a => scaledVariable (x a)) (AddMonoidAlgebra.single s 1) =
          (Units.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)).toMonoidHom
            (∏ a, scaledVariable (x a) ^ s a) : ℂˣ) := by
      exact congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ))
        ((AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _))
    rw [h1, map_prod]
    simp only [map_zpow, map_scaledVariable]
    simp [valueHom, exp_sum, exp_int_mul, x]
  exact DFunLike.congr_fun key Q

/-- The state sums at the exponentials of a number are continuous in this number. -/
theorem continuous_potentialSum (b : P.Dart ⊕ Fin P.loops) :
    Continuous fun z : ℂ => potentialSum P o (fun _ => Units.mk0 (exp z) (exp_ne_zero _)) b := by
  have h (z : ℂ) : potentialSum P o (fun _ => Units.mk0 (exp z) (exp_ne_zero _)) b =
      valueHom (fun _ => z)
        (potentialSum P o (fun d => componentVariable P (P.componentOf d)) b) := by
    refine Eq.trans ?_ (map_potentialSum_hom (valueHom fun _ => z).toRingHom P o _ b).symm
    congr 1
    funext d
    exact Units.ext (by simp [componentVariable, valueHom, Pi.single_apply])
  simp only [h, valueHom_apply, Finsupp.sum]
  fun_prop

/-- The value of a symmetrised Alexander polynomial of a knot where the variable is `1` or `-1`. -/
theorem valueAtExp_ne_zero {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (hD : K.IsSymmetrizedAlexanderPolynomialInRoots D)
    (h0 : valueAtExp D 0 = 1) {v : Fin 1 → ℂ} (hv : exp (v 0) = exp (-v 0)) :
    valueAtExp D v ≠ 0 := by
  obtain ⟨Δ, a, -, rfl, -⟩ :=
    (Knot.Link.isSymmetrizedAlexanderPolynomial_mapDomain_half_iff D).1 hD
  have key (u : Fin 1 → ℂ) (hu : exp (2 * u 0) = 1) :
      valueAtExp (AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.mapDomain (fun s => 2 • s) Δ) u =
        exp (a 0 * u 0) * Δ.coeff.sum fun _ c => (c : ℂ) := by
    rw [valueAtExp, ← valueHom_apply, map_mul]
    congr 1
    · rw [valueHom_apply, AddMonoidAlgebra.coeff_single]
      simp
    · rw [valueHom_apply, AddMonoidAlgebra.coeff_mapDomain,
        Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
      refine Finsupp.sum_congr fun s _ => ?_
      have h1 : exp (s 0 * (2 * u 0)) = 1 := by rw [exp_int_mul, hu, one_zpow]
      have h2 : ((2 • s) 0 : ℂ) * u 0 = s 0 * (2 * u 0) := by
        simp
        ring
      rw [Fin.sum_univ_one, h2, h1, mul_one]
  rw [key 0 (by simp)] at h0
  have hv2 : exp (2 * v 0) = 1 := by
    rw [two_mul, exp_add]
    nth_rw 2 [hv]
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [key v hv2]
  refine mul_ne_zero (exp_ne_zero _) fun h => ?_
  rw [h, mul_zero] at h0
  exact zero_ne_one h0

/-- The potential function of a diagram of a knot is `0` where the variable is `1` or `-1`. -/
theorem conwayPotential_eq_zero {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : (Fin 1 → ℂ) → ℂ} (hF : L.toPeriodOne.IsAlexanderConwayFunction F) {e : P.Component ≃ Fin 1}
    (hP : P.IsNumberedDiagramOfSphere o L.toSphere e) {v : Fin 1 → ℂ}
    (hv : exp (v 0) = exp (-v 0)) :
    conwayPotential P o (fun a => Units.mk0 (exp (v (e a))) (exp_ne_zero _)) = 0 := by
  obtain ⟨D, hD, ⟨h, -⟩ | ⟨-, h0, hval⟩⟩ := isUnsignedAlexanderConwayFunction_iff.1 hF.1
  · omega
  obtain ⟨b, -⟩ := Export.exists_baseArc P (e.symm 0)
  have hd : HasDerivAt (fun z => exp z - exp (-z)) (exp (v 0) + exp (-v 0)) (v 0) :=
    ((hasDerivAt_exp (v 0)).fun_sub (hasDerivAt_neg (v 0)).cexp).congr_deriv (by ring)
  have hne : ∀ᶠ z in nhdsWithin (v 0) {v 0}ᶜ, exp z ≠ exp (-z) := by
    have h1 := hd.eventually_ne (c := 0) (by
      rw [← hv, ← two_mul]
      exact mul_ne_zero two_ne_zero (exp_ne_zero _))
    exact h1.mono fun z hz h => hz (sub_eq_zero.2 h)
  have hc : Continuous fun z : ℂ => valueAtExp D fun _ => z := by
    simp only [valueAtExp, Finsupp.sum]
    fun_prop
  have hvc : (fun _ => v 0) = v := funext fun i => by rw [Subsingleton.elim i 0]
  have hD0 : valueAtExp D (fun _ => v 0) ≠ 0 := by
    rw [hvc]
    exact valueAtExp_ne_zero hD h0 hv
  have hev : ∀ᶠ z in nhdsWithin (v 0) {v 0}ᶜ,
      potentialSum P o (fun _ => Units.mk0 (exp z) (exp_ne_zero _)) b =
        valueAtExp D fun _ => z := by
    filter_upwards [hne, (hc.continuousAt.eventually_ne hD0).filter_mono nhdsWithin_le_nhds]
      with z hz hDz
    have h1 := Export.conwayPotential_eq_of_isAlexanderConwayFunction hP (.refl _) hF
      (v := fun _ => z) (i := 0) hz
    have hz' : exp z - exp (-z) ≠ 0 := sub_ne_zero.2 hz
    have h2 := hval fun _ => z
    rw [Fin.prod_univ_one] at h2
    have h3 := hasFactor_conwayPotential (h1.trans_ne (h2.trans_ne (div_ne_zero hDz hz'))) b
    rw [h1, h2, Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, div_mul_cancel₀ _ hz'] at h3
    exact h3
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    ((continuous_potentialSum b).continuousAt.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.mono_left nhdsWithin_le_nhds) hev
  have hx : (fun a => Units.mk0 (exp (v (e a))) (exp_ne_zero _) : P.Component → ℂˣ) =
      fun _ => Units.mk0 (exp (v 0)) (exp_ne_zero _) :=
    funext fun a => by rw [Subsingleton.elim (e a) 0]
  rw [hx]
  refine of_not_not fun h => hD0 (hlim.symm.trans ((hasFactor_conwayPotential h b).trans ?_))
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, sub_eq_zero.2 hv, mul_zero]

/-- **The potential function of a numbered diagram is the Alexander–Conway function** of the link,
at every point. -/
theorem conwayPotential_eq (hF : L.toPeriodOne.IsAlexanderConwayFunction F)
    {e : P.Component ≃ Fin n} (hP : P.IsNumberedDiagramOfSphere o L.toSphere e) (v : Fin n → ℂ) :
    conwayPotential P o (fun a => Units.mk0 (exp (v (e a))) (exp_ne_zero _)) = F v := by
  by_cases hv : ∃ i, exp (v i) ≠ exp (-v i)
  · obtain ⟨i, hi⟩ := hv
    exact Export.conwayPotential_eq_of_isAlexanderConwayFunction hP (.refl _) hF hi
  push Not at hv
  have hn : n ≠ 0 := hF.1.1
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · rw [conwayPotential_eq_zero hF hP (hv 0)]
    obtain ⟨D, hD, ⟨h, -⟩ | ⟨-, -, h⟩⟩ := isUnsignedAlexanderConwayFunction_iff.1 hF.1
    · omega
    · rw [h, Fin.prod_univ_one, hv 0, sub_self, div_zero]
  · obtain ⟨L', D, comp, par, hL, hD, hm, he⟩ := hP
    obtain ⟨Q, hQ, hval⟩ := Export.exists_isPotentialPolynomial_value h2 hm
      (hD.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere hL.symm)) he hF
    obtain ⟨b, -⟩ := Export.exists_baseArc P (e.symm ⟨0, by omega⟩)
    rw [conwayPotential_eq_valueHom hQ b fun a => hv (e a), hval, valueHom_apply]

end Potential

/-- **Alexander–Conway functions.** A function is the Alexander–Conway function of a link of period
one exactly when it is officially that of its image in the 3-sphere. -/
theorem isAlexanderConwayFunction_iff :
    L.toPeriodOne.IsAlexanderConwayFunction F ↔ IsConwayFunction L.toSphere F := by
  constructor
  · intro h
    obtain ⟨P, o, e, hP⟩ := Diagram.PD.exists_numbered_marking L.toSphere
    exact ⟨h.1.1, P, o, e, hP, fun u => (conwayPotential_eq h hP u).symm⟩
  · rintro ⟨hn, P, o, e, hP, h⟩
    obtain ⟨F', hF'⟩ := L.toPeriodOne.exists_isAlexanderConwayFunction hn
    exact (show F = F' from funext fun u => (h u).trans (conwayPotential_eq hF' hP u)) ▸ hF'

end Published3.Links.ConwayFunction
