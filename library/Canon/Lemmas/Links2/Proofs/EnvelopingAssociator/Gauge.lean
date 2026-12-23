import Canon.Lemmas.Links2.Proofs.EnvelopingAssociator.HexagonPair
import Canon.Lemmas.Links2.TwistHexagons
import Canon.Published2.EnvelopingTwist

/-!
# R-matrices of twisted coproducts

An invertible series `J` in `U(g)^{⊗2}[[ℏ]]` twists the coproduct `Δ` of `U(g)[[ℏ]]` to `J⁻¹ Δ J`.
Officially `R` makes `U(g)[[ℏ]]` with this coproduct a quasitriangular Hopf algebra.  The proofs use
the twist `F = J⁻¹`; for them `R` is an R-matrix of the twisted coproduct if what `F` carries back
to `Δ` is invariant and `R` satisfies the two coproduct rules.  They also ask that the counits send
`R` to one, which follows from the coproduct rules.

## Main results

* `Published2.Links.EnvelopingAssociator.gaugedRMatrix_eq`: the R-matrices that `F` carries back are
  the official twisted R-matrices.
* `Published2.Links.EnvelopingAssociator.isTrivialisedHopf_iff`: the two notions agree.
-/

namespace Published2.Links.EnvelopingAssociator

open Canon.FiniteType
open UniversalEnvelopingAlgebra hiding IsQuasitriangularTwist
open Published.Quantization (twistedComul twistedRMatrix)
open Published2.EnvelopingTwist

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The formula for the official twisted coproduct. -/
theorem twistedComul_apply (J : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedComul k g J a = J⁻¹.val * PowerSeries.map (comul k g).toRingHom a * J.val :=
  rfl

/-- **The R-matrix carried back along a twist** is the official twisted R-matrix. -/
theorem gaugedRMatrix_eq (F R : (PowerSeries (EnvelopingPower k g 2))ˣ) :
    (gaugedRMatrix F R).val = twistedRMatrix k g F R.val := by
  rw [twistedRMatrix, map_legs_eq (f := ![some 1, some 0]) _ (by decide), gaugedRMatrix, ← map_inv]
  rfl

variable {J R : (PowerSeries (EnvelopingPower k g 2))ˣ}

/-- The official counits as maps of legs. -/
theorem map_counitAt_eq (i : Fin 2) {f : Fin 1 → Option (Fin 2)}
    (hf : ∀ a, some (i.succAbove a) = f a) (u : PowerSeries (EnvelopingPower k g 2)) :
    PowerSeries.map (counitAt k g i).toRingHom u = legMapSeries f u := by
  rw [legMapSeries_eq, counitAt, funext hf]

/-- A series over the tensor square is invariant exactly when it commutes with all coproducts. -/
theorem forall_commute_map_comul_iff {u : PowerSeries (EnvelopingPower k g 2)} :
    (∀ a, Commute (PowerSeries.map (comul k g).toRingHom a) u) ↔ IsInvariantSeries u := by
  constructor
  · intro h n
    refine TopologicallyFree.isInvariant_iff.2 ?_
    rw [invariants, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    have hx := h (PowerSeries.C (ι k x))
    rw [map_comul_C] at hx
    exact PowerSeries.commute_C_iff_forall_coeff.1 hx n
  · intro h a
    exact (commute_map_comul_of_mem_invariants k g
      (fun n => TopologicallyFree.isInvariant_iff.1 (h n)) a).symm

/-- The twisted coproduct is coassociative exactly when the associator carried back is invariant. -/
theorem coassoc_iff :
    (∀ a, PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 0).toRingHom (twistedComul k g J a) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J.val =
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 1).toRingHom (twistedComul k g J a) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J.val) ↔
      IsInvariantSeries (gaugedAssociator J⁻¹).val := by
  refine Iff.trans (forall_congr' fun a => ?_) ((forall_commute_comul_iff _).trans
    (forall_congr' fun n => TopologicallyFree.isInvariant_iff.symm))
  let p := legUnit ![some 0, some 0, some 1] J * legUnit ![some 0, some 1, none] J
  let q := legUnit ![some 0, some 1, some 1] J * legUnit ![none, some 0, some 1] J
  have e : gaugedAssociator J⁻¹ = q * p⁻¹ := by
    simp only [gaugedAssociator, map_inv, inv_inv, p, q, mul_inv_rev, mul_assoc]
  rw [e, Units.val_mul, ← conj_eq_conj_iff p.mul_inv p.inv_mul q.mul_inv q.inv_mul]
  simp only [p, q, mul_inv_rev, ← map_inv, Units.val_mul, coe_legUnit, twistedComul_apply, map_mul,
    mul_assoc, map_comulAt_map_comul]
  rw [map_legs_eq (f := ![some 0, some 1, none]) _ (by decide),
    map_legs_eq (f := ![some 0, some 1, none]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide),
    map_comulAt_eq (f := ![some 0, some 0, some 1]) 0 (by decide) J.val,
    map_comulAt_eq (f := ![some 0, some 0, some 1]) 0 (by decide) J⁻¹.val,
    map_comulAt_eq (f := ![some 0, some 1, some 1]) 1 (by decide) J.val,
    map_comulAt_eq (f := ![some 0, some 1, some 1]) 1 (by decide) J⁻¹.val]

/-- The series `R` exchanges the two factors of the twisted coproduct exactly when the R-matrix
carried back is invariant. -/
theorem comul_op_iff :
    (∀ a, R.val * twistedComul k g J a =
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (twistedComul k g J a) * R.val) ↔
      IsInvariantSeries (gaugedRMatrix J⁻¹ R).val := by
  refine (forall_congr' fun a => ?_).trans forall_commute_map_comul_iff
  let p := legUnit ![some 1, some 0] J
  have e : gaugedRMatrix J⁻¹ R = p * (R * J⁻¹) := by
    simp only [gaugedRMatrix, map_inv, inv_inv, p, mul_assoc]
  rw [e, Units.val_mul, ← conj_eq_conj_iff (R * J⁻¹).inv_mul (R * J⁻¹).mul_inv p.mul_inv p.inv_mul,
    mul_inv_rev, inv_inv, Units.val_mul J, ← mul_assoc _ J.val, Units.mul_inv_eq_iff_eq_mul,
    Units.val_mul, mul_assoc R.val, mul_assoc R.val, twistedComul_apply, map_mul, map_mul,
    map_swap_map_comul, map_legs_eq (f := ![some 1, some 0]) _ (by decide),
    map_legs_eq (f := ![some 1, some 0]) _ (by decide), ← map_inv]
  rfl

/-- The coproduct rule `(Δ^J ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem comul_first_iff :
    legUnit ![some 0, some 1, none] J⁻¹ * legUnit ![some 0, some 0, some 1] R *
          (legUnit ![some 0, some 1, none] J⁻¹)⁻¹ =
        legUnit ![some 0, none, some 1] R * legUnit ![none, some 0, some 1] R ↔
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 0).toRingHom R.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J.val =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R.val := by
  rw [map_comulAt_eq (f := ![some 0, some 0, some 1]) _ (by decide),
    map_legs_eq (f := ![some 0, some 1, none]) _ (by decide),
    map_legs_eq (f := ![some 0, some 1, none]) _ (by decide),
    map_legs_eq (f := ![some 0, none, some 1]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide), ← map_inv, inv_inv]
  exact Units.ext_iff

/-- The coproduct rule `(id ⊗ Δ^J)(R) = R₁₃ R₁₂`. -/
theorem comul_second_iff :
    legUnit ![none, some 0, some 1] J⁻¹ * legUnit ![some 0, some 1, some 1] R *
          (legUnit ![none, some 0, some 1] J⁻¹)⁻¹ =
        legUnit ![some 0, none, some 1] R * legUnit ![some 0, some 1, none] R ↔
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 1).toRingHom R.val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J.val =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R.val := by
  rw [map_comulAt_eq (f := ![some 0, some 1, some 1]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide),
    map_legs_eq (f := ![some 0, none, some 1]) _ (by decide),
    map_legs_eq (f := ![some 0, some 1, none]) _ (by decide), ← map_inv, inv_inv]
  exact Units.ext_iff

/-- The coproduct rules give the counits of `R`. -/
theorem counit_rMatrix {F : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (hl : legUnit ![some (1 : Fin 2)] F = 1) (hr : legUnit ![some (0 : Fin 2)] F = 1)
    (h₁ : legUnit ![some 0, some 1, none] F * legUnit ![some 0, some 0, some 1] R *
        (legUnit ![some 0, some 1, none] F)⁻¹ =
      legUnit ![some 0, none, some 1] R * legUnit ![none, some 0, some 1] R)
    (h₂ : legUnit ![none, some 0, some 1] F * legUnit ![some 0, some 1, some 1] R *
        (legUnit ![none, some 0, some 1] F)⁻¹ =
      legUnit ![some 0, none, some 1] R * legUnit ![some 0, some 1, none] R) :
    legUnit ![some (1 : Fin 2)] R = 1 ∧ legUnit ![some (0 : Fin 2)] R = 1 := by
  have e₁ : legUnit ![none, some (1 : Fin 2)] R = 1 := by
    have key := congrArg (legUnit ![some 1, some 2]) h₁
    rw [map_mul, map_mul, map_mul, map_inv, legUnit_legUnit (f' := ![some 1, none]) (by decide),
      legUnit_legUnit (f' := ![some 0, some 1]) (by decide),
      legUnit_legUnit (f' := ![none, some 1]) (by decide),
      legUnit_legUnit (f' := ![some 0, some 1]) (by decide),
      ← legUnit_legUnit (f := ![some 1]) (h := ![some 0, none]) (by decide), hl, map_one, one_mul,
      inv_one, mul_one] at key
    exact mul_eq_right.1 key.symm
  have e₂ : legUnit ![some (0 : Fin 2), none] R = 1 := by
    have key := congrArg (legUnit ![some 0, some 1]) h₂
    rw [map_mul, map_mul, map_mul, map_inv, legUnit_legUnit (f' := ![none, some 0]) (by decide),
      legUnit_legUnit (f' := ![some 0, some 1]) (by decide),
      legUnit_legUnit (f' := ![some 0, none]) (by decide),
      legUnit_legUnit (f' := ![some 0, some 1]) (by decide),
      ← legUnit_legUnit (f := ![some 0]) (h := ![none, some 0]) (by decide), hr, map_one, one_mul,
      inv_one, mul_one] at key
    exact mul_eq_right.1 key.symm
  constructor
  · rw [← legUnit_legUnit (f := ![none, some 1]) (h := ![some 1]) (by decide), e₁, map_one]
  · rw [← legUnit_legUnit (f := ![some 0, none]) (h := ![some 0]) (by decide), e₂, map_one]

/-- **Quasitriangular Hopf algebras with a twisted coproduct.**  The two notions agree for all
invertible series, where the proofs use the inverse `J⁻¹` of the official twist `J`. -/
theorem isTrivialisedHopf_iff : IsTrivialisedHopf J⁻¹ R ↔ IsQuasitriangularTwist k g J R := by
  constructor
  · intro h
    have h0 := coeff_zero_units_inv_eq_one h.coeff_zero
    rw [inv_inv] at h0
    exact
      { coeff_zero := h0
        coeff_zero_rMatrix := h.coeff_zero_rMatrix
        counit := fun i => by
          fin_cases i
          · exact (map_counitAt_eq (f := ![some 1]) 0 (by decide) _).trans
              (congrArg Units.val (inv_eq_one.1 ((map_inv _ _).symm.trans h.counit_left)))
          · exact (map_counitAt_eq (f := ![some 0]) 1 (by decide) _).trans
              (congrArg Units.val (inv_eq_one.1 ((map_inv _ _).symm.trans h.counit_right)))
        coassoc := coassoc_iff.2 h.invariant_associator
        comul_op := comul_op_iff.2 h.invariant_rMatrix
        comul_fst := comul_first_iff.1 h.comul_first
        comul_snd := comul_second_iff.1 h.comul_second }
  · intro h
    have hl : legUnit ![some (1 : Fin 2)] J⁻¹ = 1 := (map_inv _ _).trans (inv_eq_one.2
      (Units.ext ((map_counitAt_eq (f := ![some 1]) 0 (by decide) _).symm.trans (h.counit 0))))
    have hr : legUnit ![some (0 : Fin 2)] J⁻¹ = 1 := (map_inv _ _).trans (inv_eq_one.2
      (Units.ext ((map_counitAt_eq (f := ![some 0]) 1 (by decide) _).symm.trans (h.counit 1))))
    have h₁ := comul_first_iff.2 h.comul_fst
    have h₂ := comul_second_iff.2 h.comul_snd
    exact
      { invariant_associator := coassoc_iff.1 h.coassoc
        invariant_rMatrix := comul_op_iff.1 h.comul_op
        comul_first := h₁
        comul_second := h₂
        coeff_zero := coeff_zero_units_inv_eq_one h.coeff_zero
        coeff_zero_rMatrix := h.coeff_zero_rMatrix
        counit_left := hl
        counit_right := hr
        counit_left_rMatrix := (counit_rMatrix hl hr h₁ h₂).1
        counit_right_rMatrix := (counit_rMatrix hl hr h₁ h₂).2 }

end Published2.Links.EnvelopingAssociator
