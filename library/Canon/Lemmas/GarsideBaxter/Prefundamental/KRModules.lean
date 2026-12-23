import Canon.Lemmas.GarsideBaxter.Baxter.Monomial
import Canon.Lemmas.GarsideBaxter.Prefundamental.Offsets
import Canon.Lemmas.GarsideBaxter.Prefundamental.Restriction
import Canon.Lemmas.QuantumAffine.CharacterPushforward

/-!
# Kirillov–Reshetikhin modules as modules over the Borel algebra

The restriction of `W^{(i)}_{k,a}` is `L(Ψ)` with `Ψ` the constant `kω_i` times
`Ψ_{i,a/q_i} / Ψ_{i,B/q_i}`, `B = a q_i^{2k}` the right end.  At a given depth its weight space is
spanned by ℓ-weight vectors whose ℓ-weights are `Ψ` times finitely many fixed series in `B z`,
independent of `k` and `a`.

## Main statements

* `GarsideBaxter.Prefundamental.monomialLWeight_stringExponent`.
* `GarsideBaxter.Prefundamental.isSimpleOfLWeight_kirillovReshetikhin`.
* `GarsideBaxter.Prefundamental.finrank_weightSpace_restrict`.
* `GarsideBaxter.Prefundamental.exists_finset_lWeight_kirillovReshetikhin`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- Weights of the weight lattice multiply as their exponents add. -/
theorem weightCharacter_add_eq_mul (y z : I → ℤ) :
    QuantumAffine.Borel.weightCharacter C q (y + z) =
      QuantumAffine.Borel.weightCharacter C q y * QuantumAffine.Borel.weightCharacter C q z := by
  funext j
  simp [QuantumAffine.Borel.weightCharacter, zpow_add]

/-- Constant ℓ-weights multiply as their weights add. -/
theorem constantLWeight_weightCharacter_add (y z : I → ℤ) :
    QuantumAffine.Borel.constantLWeight (QuantumAffine.Borel.weightCharacter C q (y + z)) =
      QuantumAffine.Borel.constantLWeight (QuantumAffine.Borel.weightCharacter C q y) *
        QuantumAffine.Borel.constantLWeight (QuantumAffine.Borel.weightCharacter C q z) := by
  funext j
  simp [QuantumAffine.Borel.constantLWeight, weightCharacter_add_eq_mul]

variable [DecidableEq I]

/-- The constant term of the series of a monomial is its weight. -/
theorem constantCoeff_monomialLWeight (m : I × ℂˣ →₀ ℤ) (j : I) :
    PowerSeries.constantCoeff (Baxter.monomialLWeight C q m j) =
      (QuantumAffine.Borel.weightCharacter C q (monomialWeight m) j : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Baxter.coeff_monomialLWeight,
    monomialEigen_zero_mode]
  rfl

/-- The series of a translated monomial is rescaled. -/
theorem monomialLWeight_translatePoints (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) (j : I) :
    Baxter.monomialLWeight C q (translatePoints t m) j =
      PowerSeries.rescale (t : ℂ) (Baxter.monomialLWeight C q m j) := by
  simp [Baxter.monomialLWeight, monomialSeries_translatePoints]

/-- The series of a string: the weight `kω_i` times `Ψ_{i,a/q_i} / Ψ_{i,a q_i^{2k-1}}`. -/
theorem monomialLWeight_stringExponent (i : I) (k : ℕ) (a : ℂˣ) :
    Baxter.monomialLWeight C q (stringExponent (qPow C q i) i k a) =
      QuantumAffine.Borel.constantLWeight
          (QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ))) *
        QuantumAffine.Borel.prefundamentalLWeight i (a * (qPow C q i)⁻¹) 1 *
          QuantumAffine.Borel.prefundamentalLWeight i
            (a * qPow C q i ^ (2 * k) * (qPow C q i)⁻¹) (-1) := by
  induction k with
  | zero =>
    rw [stringExponent_zero, Baxter.monomialLWeight_zero, mul_assoc, Nat.mul_zero, pow_zero,
      mul_one, Baxter.prefundamentalLWeight_mul_neg]
    funext j
    simp [QuantumAffine.Borel.constantLWeight, QuantumAffine.Borel.weightCharacter]
  | succ k ih =>
    rw [stringExponent_succ, Baxter.monomialLWeight_add, ih, Baxter.monomialLWeight_single,
      Nat.cast_succ, Pi.single_add, constantLWeight_weightCharacter_add]
    set r := qPow C q i
    have he : a * r ^ (2 * (k + 1)) * r⁻¹ = a * r ^ (2 * k) * r := by
      rw [mul_add, pow_add, pow_two, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
    have h1 := Baxter.prefundamentalLWeight_mul_neg (I := I) i (a * r ^ (2 * k) * r⁻¹)
    rw [mul_comm] at h1
    rw [he]
    generalize QuantumAffine.Borel.prefundamentalLWeight i (a * r ^ (2 * k) * r⁻¹) (-1) = M at h1 ⊢
    generalize QuantumAffine.Borel.prefundamentalLWeight i (a * r ^ (2 * k) * r⁻¹) 1 = N at h1 ⊢
    calc _ = _ * _ * (_ * _) * (M * N) := by ac_rfl
      _ = _ := by rw [h1, mul_one]; ac_rfl

variable [Fintype I]

/-- The series of a string times inverse root monomials at offsets from its right end `B` is that
of the string times the series of the offsets rescaled by `B`. -/
theorem monomialLWeight_sub_aProduct (S : I × ℂˣ →₀ ℤ) (β : I × ℂˣ →₀ ℕ) (B : ℂˣ) (j : I) :
    Baxter.monomialLWeight C q (S - aProduct C q (β.mapDomain fun x => (x.1, x.2 * B))) j =
      Baxter.monomialLWeight C q S j *
        PowerSeries.rescale (B : ℂ) (Baxter.monomialLWeight C q (-aProduct C q β) j) := by
  rw [sub_eq_add_neg, Baxter.monomialLWeight_add, Pi.mul_apply, ← monomialLWeight_translatePoints,
    map_neg, translatePoints_aProduct]

/-- **The restriction of a Kirillov–Reshetikhin module is `L(Ψ)`.** -/
theorem isSimpleOfLWeight_kirillovReshetikhin (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {i : I} {k : ℕ} {a : ℂˣ} {V : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V i k a) :
    QuantumAffine.Borel.IsSimpleOfLWeight C q (QuantumAffine.Borel.restrict C q V)
      (Baxter.monomialLWeight C q (stringExponent (qPow C q i) i k a)) := by
  have := hV.2.2.1
  obtain ⟨m, v, -, hv0, hv, hvp, hm⟩ := exists_highest_hasTopMonomial hC hq V
  have htop := hasTopMonomial_of_isKirillovReshetikhin hC hq hV
  rw [htop.eq_of_coeff_ne_zero hC hq hm (by rw [hm.1]; exact one_ne_zero)
    (by rw [htop.1]; exact one_ne_zero)]
  exact isSimpleOfLWeight_restrict hC hind hq V hv0 hv hvp

section

variable (V : TypeOneModule C q)

/-- The dimensions of the weight spaces of a restriction. -/
theorem finrank_weightSpace_restrict (y : I → ℤ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V)
        (QuantumAffine.Borel.weightCharacter C q y)) =
      finrank ℂ (QuantumAffine.weightSpace C q V y) := by
  rw [Baxter.weightSpace_restrict, LinearEquiv.finrank_map_eq]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A weight space of a restriction lies in the sum of the ℓ-weight spaces of the monomials of
that weight. -/
theorem weightSpace_restrict_le_iSup_lWeightSpace (y : I → ℤ) :
    QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V)
        (QuantumAffine.Borel.weightCharacter C q y) ≤
      ⨆ m ∈ {m : I × ℂˣ →₀ ℤ | monomialWeight m = y ∧ (QuantumAffine.qCharacter C q V).coeff m ≠ 0},
        Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V)
          (Baxter.monomialLWeight C q m) := by
  simp only [Baxter.lWeightSpace_restrict V (fun i n => Borel.phi_mem_borel hC hind hq i n),
    Baxter.weightSpace_restrict, ← Submodule.map_iSup]
  refine Submodule.map_mono fun v hv => ?_
  set S := {m : I × ℂˣ →₀ ℤ | monomialWeight m = y ∧ (QuantumAffine.qCharacter C q V).coeff m ≠ 0}
  set P := fun m => Baxter.plusSpace C q V (Baxter.monomialLWeight C q m)
  let G : (I → ℤ) → Submodule ℂ V := fun z =>
    ⨅ j, (phiMode C q V 1 j 0).maxGenEigenspace (QuantumAffine.Borel.weightCharacter C q z j : ℂ)
  have hG : iSupIndep G := (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
      (fun j => phiMode C q V 1 j 0) fun j l _ =>
        End.mapsTo_maxGenEigenspace_of_comm (commute_phiMode V.typeOne.1 _ _ _ _ _ _) _).comp
      (f := fun z j => (QuantumAffine.Borel.weightCharacter C q z j : ℂ)) fun _ _ h =>
      funext fun j =>
        injective_zpow_iff_not_isOfFinOrder.2 (Borel.not_isOfFinOrder_qPow hq j)
          (Units.ext (congrFun h j))
  have hPG : ∀ m, P m ≤ G (monomialWeight m) := fun m => le_iInf fun j =>
    (iInf_le _ (j, 0)).trans_eq (by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_monomialLWeight])
  have hvG : v ∈ G y := (Submodule.mem_iInf _).2 fun j =>
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (by
      change phi C q 1 j ((1 : ℤˣ) * (0 : ℕ)) • v = _
      rw [Nat.cast_zero, mul_zero, phi_zero]
      exact hv j))
  have hsplit : ⊤ ≤ (⨆ m ∈ S, P m) ⊔ ⨆ (z) (_ : z ≠ y), G z := by
    rw [← (loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)).iSup_lSpace]
    refine iSup_le fun p => ?_
    rcases eq_or_ne ((loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)).lSpace p) ⊥ with
        h0 | h0
    · rw [h0]
      exact bot_le
    obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings V.typeOne hq h0
    refine (Baxter.lSpace_le_plusSpace V.typeOne hq m).trans ?_
    by_cases hm : monomialWeight m = y
    · exact (le_biSup P (show m ∈ S from
        ⟨hm, (coeff_qCharacter_ne_zero_iff V.typeOne hq m).2 h0⟩)).trans le_sup_left
    · exact ((hPG m).trans (le_biSup G hm)).trans le_sup_right
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsplit (Submodule.mem_top (x := v)))
  have huG : u ∈ G y := (iSup₂_le fun m hm => hm.1 ▸ hPG m : _ ≤ G y) hu
  rw [Submodule.disjoint_def.1 (hG y) w ((Submodule.add_mem_iff_right _ huG).1 hvG) hw, add_zero]
  exact hu

end

/-- **The ℓ-weights at a given depth**: for a node and a depth there are finitely many families of
series such that in all Kirillov–Reshetikhin modules of the node that weight space is spanned by
vectors of the highest ℓ-weight times one of the families, rescaled by the right end. -/
theorem exists_finset_lWeight_kirillovReshetikhin (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) (i : I) (n : I → ℕ) :
    ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ (k : ℕ) (a : ℂˣ) (V : TypeOneModule C q),
      IsKirillovReshetikhin C q V i k a →
        QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V)
            (QuantumAffine.Borel.weightCharacter C q
              (Pi.single i (k : ℤ) - C.toWeight fun l => (n l : ℤ))) ≤
          ⨆ β ∈ F, Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V) fun j =>
            Baxter.monomialLWeight C q (stringExponent (qPow C q i) i k a) j *
              PowerSeries.rescale ((a * qPow C q i ^ (2 * k) : ℂˣ) : ℂ)
                (Baxter.monomialLWeight C q (-aProduct C q β) j) := by
  obtain ⟨F, hF⟩ := exists_finset_offsets hC hind hq i n
  refine ⟨F, fun k a V hV => (weightSpace_restrict_le_iSup_lWeightSpace V hC hind hq _).trans
    (iSup₂_le fun m hm => ?_)⟩
  have hw : (monomialWeight m + fun j => ∑ l, C.cartan j l * (n l : ℤ)) =
      monomialWeight (stringExponent (qPow C q i) i k a) := by
    rw [hm.1, stringExponent, map_sum]
    simp only [monomialWeight_single]
    funext j
    simp [C.toWeight_apply, Pi.single_apply, mul_comm]
  obtain ⟨β, hβ, rfl⟩ := hF k a V hV m hm.2 hw
  refine le_of_eq_of_le ?_ (le_biSup _ hβ)
  congr 1
  funext j
  exact monomialLWeight_sub_aProduct _ β _ j

end GarsideBaxter.Prefundamental
