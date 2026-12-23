/-
The simple modules and traces of the small quantum group of sl₂ in the proofs are the official ones.
-/
import Canon.Bridge.Proofs.HenningsSmall.SmallValues

/-!
# Simple modules and traces of the small quantum group of `sl₂`

The proofs use the small quantum group as a quotient of `U_q(sl₂)`; the map
`QuantumGroup.SmallSlTwo.equivQuotient` is an isomorphism of bialgebras from the official algebra
to this quotient.

* The simple modules `V_n` of the proofs are the official ones.
* `HenningsSmall.traceForm` is the quantum character at `K⁻¹`.
* The form `HenningsSmall.omegaValue` of the proofs reads the entry of an element at the highest
  weight vector of `V_{2i}` where the official quantum trace in `ω = ∑ [2i + 1] V_{2i}` takes a
  trace. The two agree at the elements that act by scalars, so on the centre, which is where the
  proofs use the form. They agree on the whole algebra only if `ℓ ≤ 3`.

## Main statements

* `Published2.Links.SmallSlTwo.smallSimple_equivQuotient`
* `Published2.Links.SmallSlTwo.traceForm_eq`
* `Published2.Links.SmallSlTwo.omegaValue_eq_omegaTrace`,
  `Published2.Links.SmallSlTwo.omegaValue_eq_omegaTrace_iff`
-/

open HenningsSmall QuantumGroup
open UqSl2 (toSmall gen Gen SmallU)

namespace Published2.Links.SmallSlTwo

section Trace

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : SmallU q ℓ →ₐ[k] Module.End k V)

/-- On a module of finite dimension the trace weighted by `K⁻¹` is the quantum character with the
group-like element `K⁻¹`. -/
theorem traceForm_eq [Module.Finite k V] :
    traceForm ρ = Hopf.quantumCharacter ρ (toSmall q ℓ (gen Gen.Kinv)) :=
  rfl

/-- On a module of infinite dimension, which has no quantum character, the trace of the proofs is
zero. -/
theorem traceForm_eq_zero (hV : ¬ Module.Finite k V) : traceForm ρ = 0 := by
  have : LinearMap.trace k V = 0 := by
    rw [LinearMap.trace, dif_neg]
    rintro ⟨s, ⟨b⟩⟩
    exact hV (Module.Finite.of_basis b)
  rw [traceForm, this, LinearMap.zero_comp]

end Trace

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [NeZero ℓ] [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] SmallSlTwo.isSmallRoot

omit [NeZero ℓ] in
/-- The module `V_n` of the proofs is the official one. -/
theorem smallSimple_equivQuotient (n : ℕ) (hn : n < ℓ) (x : SmallSlTwo ζ ℓ) :
    smallSimple ζ ℓ n hn (SmallSlTwo.equivQuotient ζ ℓ x) = SmallSlTwo.simpleRep ζ ℓ n hn x :=
  congrArg (SmallSlTwo.simpleRep ζ ℓ n hn) ((SmallSlTwo.algEquivQuotient ζ ℓ).symm_apply_apply x)

/-- The coefficient of `π_n` in `z` is the diagonal entry of `z` at the highest weight vector
of `V_n`. -/
theorem smallSimple_single_zero (n : ℕ) (hn : n < ℓ) (z : SmallU ζ ℓ) :
    smallSimple ζ ℓ n hn z (Pi.single 0 1) 0 = weightCoeff hζ.out 0 (n : ZMod ℓ) 0 z := by
  have hF : ∀ v : Fin (n + 1) → k, smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.F)) v 0 = 0 := by
    intro v
    have e : smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.F)) =
        Matrix.toLin' (SmallSlTwo.fMatrix n) := by
      rw [smallSimple, AlgHom.comp_apply, SmallSlTwo.ofQuotient_gen]
      simp [SmallSlTwo.quotientGen, SmallSlTwo.simpleRep]
      rfl
    rw [e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by simp [SmallSlTwo.fMatrix]
  have hz := congrArg (fun x => smallSimple ζ ℓ n hn x (Pi.single 0 1) 0)
    (sum_weightCoeff_smul hζ.out z)
  rw [← hz]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨0, NeZero.pos ℓ⟩, (n : ZMod ℓ), ⟨0, NeZero.pos ℓ⟩)]
  · simp [weightMon, smallSimple_weightIdem_single]
  · rintro ⟨⟨a, ha⟩, h, ⟨c, hc⟩⟩ - hne
    refine mul_eq_zero_of_right _ ?_
    rcases a with - | a
    · obtain ⟨d, hd, he⟩ := exists_smallSimple_E_pow_single ζ ℓ n hn c 0
      rw [weightMon, map_mul, Module.End.mul_apply, he, map_smul, pow_zero, one_mul]
      by_cases hd0 : d = 0
      · simp [hd0]
      · obtain rfl : c = 0 := Nat.le_zero.1 (hd hd0)
        have hh : ¬ (n : ZMod ℓ) = h := fun e => hne (by simp [e])
        simp [smallSimple_weightIdem_single, hh]
    · rw [weightMon, pow_succ', mul_assoc, mul_assoc, map_mul, Module.End.mul_apply, hF]
  · simp

/-- The form `ω` of the proofs: the sum of the diagonal entries at the highest weight vectors of
the modules `V_{2i}`, each multiplied by `[2i + 1]²`. -/
theorem omegaValue_equivQuotient (x : SmallSlTwo ζ ℓ) :
    omegaValue ζ ℓ hζ.out (SmallSlTwo.equivQuotient ζ ℓ x) =
      ∑ i : Fin ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 *
        SmallSlTwo.simpleRep ζ ℓ (2 * (i : ℕ)) (by have := i.isLt; omega) x (Pi.single 0 1) 0 := by
  rw [omegaValue_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hℓ : 3 ≤ ℓ := by have := i.isLt; omega
  rw [← smallSimple_equivQuotient, smallSimple_single_zero, cartanCoeff,
    show (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
    SmallSlTwo.balancedInt_eq_quantumNumber hℓ]

/-- The form `ω` of the proofs is the official quantum trace in `ω` at every element that acts on
the modules `V_{2i}` by scalars. -/
theorem omegaValue_eq_omegaTrace {x : SmallSlTwo ζ ℓ}
    (hx : ∀ i : Fin ((ℓ - 1) / 2), ∃ c : k,
      SmallSlTwo.simpleRep ζ ℓ (2 * (i : ℕ)) (by have := i.isLt; omega) x = c • 1) :
    omegaValue ζ ℓ hζ.out (SmallSlTwo.equivQuotient ζ ℓ x) = SmallSlTwo.omegaTrace ζ ℓ x := by
  rw [omegaValue_equivQuotient, SmallSlTwo.omegaTrace_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c, hc⟩ := hx i
  rw [map_mul, hc, mul_smul_comm, mul_one, map_smul, SmallSlTwo.trace_simpleRep_K]
  simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul]
  ring

/-- In particular the two forms agree on the centre, where the proofs use them. -/
theorem omegaValue_eq_omegaTrace_of_central {x : SmallSlTwo ζ ℓ} (hx : ∀ y, x * y = y * x) :
    omegaValue ζ ℓ hζ.out (SmallSlTwo.equivQuotient ζ ℓ x) = SmallSlTwo.omegaTrace ζ ℓ x := by
  rcases Nat.lt_or_ge ℓ 3 with hℓ | hℓ
  · exact omegaValue_eq_omegaTrace ζ ℓ fun i => absurd i.isLt (by omega)
  · refine (SmallSlTwo.omegaTrace_ofQuotient hℓ fun y => ?_).symm.trans
      (congrArg _ ((SmallSlTwo.algEquivQuotient ζ ℓ).symm_apply_apply x))
    obtain ⟨y, rfl⟩ := (SmallSlTwo.equivQuotient ζ ℓ).surjective y
    exact (Commute.map (hx y) (SmallSlTwo.equivQuotient ζ ℓ) :)

omit [NeZero ℓ] hodd in
/-- The weight `3` occurs in `V_{2i}`, for `2i ≤ ℓ - 3`, only as the lowest weight `3 - ℓ`
of `V_{ℓ - 3}`. -/
theorem weight_eq_three_iff {i j : ℕ} (hi : 2 * i + 3 ≤ ℓ) (hj : j ≤ 2 * i) :
    ((2 * i : ℕ) : ZMod ℓ) - 2 * (j : ZMod ℓ) = 3 ↔ 2 * i + 3 = ℓ ∧ j = 2 * i := by
  rw [← sub_eq_zero, show ((2 * i : ℕ) : ZMod ℓ) - 2 * (j : ZMod ℓ) - 3 =
    ((2 * i - 2 * j - 3 : ℤ) : ZMod ℓ) by push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : c < 1 := by by_contra hc1; nlinarith
    have h2 : -2 < c := by by_contra hc1; nlinarith
    obtain rfl | rfl : c = 0 ∨ c = -1 := by omega
    all_goals omega
  · rintro ⟨h1, rfl⟩
    exact ⟨-1, by push_cast; omega⟩

/-- For `ℓ > 3` the projection on the weight `3` separates the two forms. -/
theorem omegaValue_ne_omegaTrace (hℓ : 3 < ℓ) :
    omegaValue ζ ℓ hζ.out (weightIdem ζ 3) ≠
      SmallSlTwo.omegaTrace ζ ℓ ((SmallSlTwo.equivQuotient ζ ℓ).symm (weightIdem ζ 3)) := by
  set x := (SmallSlTwo.equivQuotient ζ ℓ).symm (weightIdem ζ 3)
  have hx : SmallSlTwo.equivQuotient ζ ℓ x = weightIdem ζ 3 :=
    (SmallSlTwo.algEquivQuotient ζ ℓ).apply_symm_apply _
  have hT (i : ℕ) (hi : 2 * i < ℓ) (hi3 : 2 * i + 3 ≤ ℓ) :
      LinearMap.trace k (Fin (2 * i + 1) → k)
        (SmallSlTwo.simpleRep ζ ℓ (2 * i) hi (SmallSlTwo.K ζ ℓ * x)) =
      if 2 * i + 3 = ℓ then rootExp ζ (3 : ZMod ℓ) else 0 := by
    have hj (j : Fin (2 * i + 1)) :
        smallSimple ζ ℓ (2 * i) hi (weightIdem ζ 3) (Pi.single j 1) j =
          if 2 * i + 3 = ℓ ∧ j = Fin.last (2 * i) then 1 else 0 := by
      simp only [smallSimple_weightIdem_single, weight_eq_three_iff ℓ hi3 (Fin.is_le j),
        Fin.ext_iff, Fin.val_last]
      split_ifs <;> simp
    rw [← smallSimple_equivQuotient, map_mul, hx, SmallSlTwo.equivQuotient_apply,
      SmallSlTwo.algEquivQuotient_K, K_mul_weightIdem hζ.out.pow_eq_one, map_smul, map_smul,
      trace_eq_sum_single]
    simp only [hj, smul_eq_mul, ite_and]
    split_ifs <;> simp
  have hodd' := hodd.out
  have h0 : omegaValue ζ ℓ hζ.out (weightIdem ζ 3) = 0 := by
    rw [omegaValue_apply]
    refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
    have hi' := Finset.mem_range.1 hi
    have h3 : ¬ (3 : ZMod ℓ) = (2 * i : ℕ) := fun h => by
      have := (weight_eq_three_iff ℓ (i := i) (j := 0) (by omega) (by omega)).1 (by simp [h])
      omega
    rw [cartanCoeff, show weightIdem ζ (3 : ZMod ℓ) = weightMon ζ 0 3 0 by simp [weightMon],
      weightCoeff_weightMon _ (by omega) (by omega), if_neg fun h => h3 h.2.1]
  rw [h0, SmallSlTwo.omegaTrace_apply, Finset.sum_eq_single ⟨(ℓ - 3) / 2, by grind⟩
    (fun i _ hi => by
      rw [hT i _ (by omega), if_neg fun h => hi (Fin.ext (by dsimp only; omega)), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), hT _ _ (by dsimp only; omega),
    if_pos (by dsimp only; grind)]
  refine (mul_ne_zero ?_ (rootExp_ne_zero _)).symm
  exact_mod_cast SmallSlTwo.balancedInt_ne_zero ζ ℓ (m := 2 * ((ℓ - 3) / 2) + 1) (by omega)
    (by omega)

/-- On the whole algebra the two forms agree for `ℓ ≤ 3` only. -/
theorem omegaValue_eq_omegaTrace_iff :
    (∀ x, omegaValue ζ ℓ hζ.out (SmallSlTwo.equivQuotient ζ ℓ x) = SmallSlTwo.omegaTrace ζ ℓ x) ↔
      ℓ ≤ 3 := by
  refine ⟨fun h => not_lt.1 fun hℓ => omegaValue_ne_omegaTrace ζ ℓ hℓ ?_, fun hℓ x =>
    omegaValue_eq_omegaTrace ζ ℓ ?_⟩
  · rw [← h]
    exact congrArg _ ((SmallSlTwo.algEquivQuotient ζ ℓ).apply_symm_apply _).symm
  · rintro ⟨i, hi⟩
    obtain rfl : i = 0 := by omega
    have : Subsingleton (Fin (2 * 0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨SmallSlTwo.simpleRep ζ ℓ (2 * 0) (by omega) x (Pi.single 0 1) 0,
      LinearMap.pi_ext fun j y => funext fun l => ?_⟩
    rw [Subsingleton.elim j 0, Subsingleton.elim l 0, show (Pi.single 0 y : Fin (2 * 0 + 1) → k) =
      y • Pi.single 0 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    simp [mul_comm]

end Published2.Links.SmallSlTwo
