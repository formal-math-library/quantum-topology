import Canon.Lemmas.GarsideBaxter.Baxter.EvalModule
import Canon.Lemmas.GarsideBaxter.Baxter.Monomial
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.QuantumGroup.CartanSlTwo

/-!
# The module `V_a` of quantum affine `sl₂` over the Borel algebra

The evaluation module at `a` restricts to a module of highest ℓ-weight
`q (1 - a q⁻² z) / (1 - a z)`, and a simple type 1 module whose restriction has this highest
ℓ-weight has q-character `Y_{a/q} + Y_{a q}⁻¹`.

## Main statements

* `GarsideBaxter.Baxter.exists_twoDimensional_slTwo`
* `GarsideBaxter.Baxter.qCharacter_twoDimensional_slTwo`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Baxter

variable {q : ℂˣ}

/-- The only node of `sl₂` has `q_i = q`. -/
theorem qPow_slTwo_zero : qPow CartanDatum.slTwo q 0 = q :=
  pow_one q

/-- `[2]_q ≠ 0` for `q` not a root of unity. -/
theorem qInt_two_slTwo_ne_zero (hq : ¬ IsOfFinOrder q) :
    qInt (qPow CartanDatum.slTwo q 0) 2 ≠ 0 := by
  rw [qInt_two, qPow_slTwo_zero, Units.val_inv_eq_inv_val]
  intro h
  refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext ?_⟩)
  field_simp at h
  push_cast
  linear_combination ((q : ℂ) ^ 2 - 1) * h

/-- The highest ℓ-weight `q (1 - a q⁻² z) / (1 - a z)` of `V_a` is that of `Y_{a/q}`. -/
theorem topLWeight_slTwo (a : ℂˣ) :
    constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1) =
      monomialLWeight CartanDatum.slTwo q (Finsupp.single (0, a * q⁻¹) 1) := by
  have h1 : (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by funext i; simp [Fin.eq_zero i]
  rw [monomialLWeight_single, qPow_slTwo_zero, h1, inv_mul_cancel_right,
    show a * q⁻¹ * q⁻¹ = a * (q ^ 2)⁻¹ by rw [pow_two, mul_inv_rev, mul_assoc]]

/-- The coefficients of the highest ℓ-weight of `V_a` are those of the series of `Y_{a/q}`. -/
theorem coeff_topLWeight_slTwo (a : ℂˣ) (n : ℕ) :
    PowerSeries.coeff n ((constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1) :
          Fin 1 → PowerSeries ℂ) 0) =
      PowerSeries.coeff n (_root_.QuantumAffine.variableSeries (qPow CartanDatum.slTwo q 0)
        (a * (qPow CartanDatum.slTwo q 0)⁻¹) : PowerSeries ℂ) := by
  rw [topLWeight_slTwo]
  simp [monomialLWeight, _root_.QuantumAffine.monomialSeries_single, qPow_slTwo_zero]

/-- **The module `V_a` exists.** -/
theorem exists_twoDimensional_slTwo (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    ∃ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V ∧ finrank ℂ V = 2 ∧
        IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
          (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
            prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1)) := by
  set C := CartanDatum.slTwo
  set V := evalModule C hq a
  set ι := evalCoord C hq a
  refine ⟨V, isSimpleModule_evalModule hq a, by rw [← ι.finrank_eq, Module.finrank_fin_fun],
    Borel.isHighestLWeight_of_generator (v := toRestrict V (ι (Pi.single 0 1))) (by simp) ?_
      (fun i => ?_) fun i m => ?_⟩
  · set W : Submodule (borel C q) (restrict C q V) :=
      Submodule.span _ {toRestrict V (ι (Pi.single 0 1))}
    have hsmul : ∀ (c : ℂ) (p : restrict C q V), p ∈ W → c • p ∈ W := fun c p hp => by
      rw [← algebraMap_smul (borel C q) c p]
      exact W.smul_mem _ hp
    have h0 : eZero C q [] 0 • ι (Pi.single 0 1) =
        ι (((a : ℂ) * (q : ℂ)⁻¹) • (Pi.single 1 1 : Fin 2 → ℂ)) := by
      rw [eZero_slTwo, smul_evalCoord]
      congr 1
      funext l
      fin_cases l <;> simp [evalRep, x, QuantumAffine.k, freeX, freeK, evalGen, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, qPow_slTwo_zero]
    have hmem : toLoop C q (eZero C q [] 0) ∈ borel C q :=
      Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))
    have h1 : toRestrict V (ι (Pi.single 1 1)) ∈ W := by
      have h := hsmul ((a : ℂ) * (q : ℂ)⁻¹)⁻¹ _
        (W.smul_mem (⟨_, hmem⟩ : borel C q) (Submodule.mem_span_singleton_self _))
      rwa [smul_toRestrict, h0, ← map_smul, ← map_smul, inv_smul_smul₀ (by simp)] at h
    refine Submodule.eq_top_iff'.2 fun p => ?_
    obtain ⟨w, rfl⟩ := (ι.trans (toRestrict V)).surjective p
    rw [show w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 by
      funext l; fin_cases l <;> simp, map_add, map_smul, map_smul]
    exact W.add_mem (hsmul _ _ (Submodule.mem_span_singleton_self _)) (hsmul _ _ h1)
  · rw [show Borel.e C q i • toRestrict V (ι (Pi.single 0 1)) =
      toRestrict V (x C q 1 i 0 • ι (Pi.single 0 1)) from smul_toRestrict V _ _ _,
      x_smul_evalCoord_zero, map_zero]
  · refine ⟨phi_mem_borel (sub_inv_ne_zero hq) (qInt_two_slTwo_ne_zero hq) i m, ?_⟩
    obtain rfl := Fin.eq_zero i
    rw [smul_toRestrict, coeff_topLWeight_slTwo, ← map_smul (toRestrict V)]
    refine congrArg (toRestrict V) ?_
    simpa [loopAction, phiMode, _root_.QuantumAffine.monomialEigen, evalMonomials, qPow,
      _root_.QuantumAffine.monomialSeries_single] using!
      cartan_evalCoord (C := C) hq a 0 (.inl (0, m))

/-- **The q-character of `V_a`.** -/
theorem qCharacter_twoDimensional_slTwo (hq : ¬ IsOfFinOrder q) (a : ℂˣ)
    (V : TypeOneModule CartanDatum.slTwo q)
    [IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V]
    (hV : IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
      (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1))) :
    QuantumAffine.qCharacter CartanDatum.slTwo q V =
      AddMonoidAlgebra.single (Finsupp.single (0, a * q⁻¹) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single (0, a * q) (-1)) 1 := by
  have := IsSimpleModule.nontrivial (QuantumAffine CartanDatum.slTwo q) V
  have := (toRestrict V).toEquiv.symm.nontrivial
  obtain ⟨p, hp, -, he, hphi⟩ := Borel.exists_generator hV
  obtain ⟨v, rfl⟩ := (toRestrict V).surjective p
  rw [qCharacter_eq_of_highest_eval hq a V (fun h => hp (by rw [h, map_zero]))
    ((toRestrict V).map_eq_zero_iff.1 ((smul_toRestrict V _ _ v).symm.trans (he 0)))
    fun n => ?_, qPow_slTwo_zero]
  obtain ⟨h, hn⟩ := hphi 0 n
  rw [smul_toRestrict, coeff_topLWeight_slTwo, ← map_smul] at hn
  exact (toRestrict V).injective hn

end GarsideBaxter.Baxter
