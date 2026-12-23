/-
Existence and uniqueness of the families of the free energy and of the BPS functions.
-/
import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.QuiverSeries.PlethysticExp

/-!
# The families of the free energy and of the BPS functions

## Main results

* `LMOV.existsUnique_isFreeEnergyFamily`: a family with value `1` at the empty tuple has exactly
  one family of functions of its free energy.
* `LMOV.existsUnique_isBPSFamily`: every family has exactly one family of BPS functions.
-/

noncomputable section

open Finset Homfly SymmetricFunction

namespace LMOV

variable {k : ℕ}

/-- The degrees of the empty monomial. -/
theorem familyDegree_zero : familyDegree (0 : Fin k × ℕ →₀ ℕ) = fun _ => 0 := by
  funext i
  rw [familyDegree, show (0 : Fin k × ℕ →₀ ℕ).curry i = 0 from
    Finsupp.ext fun m => by simp [Finsupp.curry_apply], map_zero]

/-- The empty tuple is the only one without cells. -/
theorem tuplesOfSize_zero : tuplesOfSize (fun _ : Fin k => 0) = {fun _ => ⊥} := by
  ext A
  rw [mem_tuplesOfSize, mem_singleton, funext_iff]
  exact forall_congr' fun i => card_eq_zero_iff

/-- The coefficient of the empty monomial in the empty product. -/
theorem tupleCoeff_bot_zero : tupleCoeff (fun _ : Fin k => (⊥ : YoungDiagram)) 0 = 1 := by
  refine prod_eq_one fun i _ => ?_
  rw [show (0 : Fin k × ℕ →₀ ℕ).curry i = 0 from
    Finsupp.ext fun m => by simp [Finsupp.curry_apply], schurCoeff, powerSumExpansion,
    show schur ℚ (⊥ : YoungDiagram) = 1 from ?_, map_one]
  · simp
  · have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) :=
      ⟨fun i => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)⟩
    exact Matrix.det_isEmpty

/-- The constant term of the generating series. -/
theorem constantCoeff_partitionFunction (W : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries.constantCoeff (partitionFunction W) = W fun _ => ⊥ := by
  change partitionFunction W 0 = _
  rw [partitionFunction_apply, familyDegree_zero, tuplesOfSize_zero, sum_singleton,
    tupleCoeff_bot_zero, map_one, mul_one]

/-- The plethystic sum has no constant term. -/
theorem constantCoeff_plethysticSum {f : (Fin k → YoungDiagram) → AQField}
    (hf : f (fun _ => ⊥) = 0) : MvPowerSeries.constantCoeff (plethysticSum f) = 0 := by
  change plethysticSum f 0 = _
  rw [plethysticSum_apply hf, familyDegree_zero, tuplesOfSize_zero, sum_singleton, hf, zero_mul,
    zero_add, plethysticRest, familyDegree_zero]
  simp

/-- The number of cells of a tuple. -/
def totalSize (A : Fin k → YoungDiagram) : ℕ := ∑ i, (A i).card

/-- The terms from the higher powers only involve smaller tuples. -/
theorem plethysticRest_congr {f f' : (Fin k → YoungDiagram) → AQField} {n : Fin k × ℕ →₀ ℕ}
    (h : ∀ B, totalSize B < ∑ i, familyDegree n i → f B = f' B) :
    plethysticRest f n = plethysticRest f' n := by
  refine sum_congr rfl fun d hd => sum_congr rfl fun A hA => ?_
  rw [mem_tuplesOfSize] at hA
  rw [mem_Icc] at hd
  rw [h]
  have h1 : d * totalSize A ≤ ∑ i, familyDegree n i := by
    rw [totalSize, mul_sum]
    exact sum_le_sum fun i _ => by rw [hA i]; exact Nat.mul_div_le _ _
  rcases Nat.eq_zero_or_pos (totalSize A) with h0 | h0
  · omega
  · have := Nat.mul_lt_mul_of_pos_right hd.1 h0
    omega

/-- A plethystic sum determines its family. -/
theorem plethysticSum_injective {f f' : (Fin k → YoungDiagram) → AQField}
    (hf : f (fun _ => ⊥) = 0) (hf' : f' (fun _ => ⊥) = 0)
    (h : plethysticSum f = plethysticSum f') : f = f' := by
  classical
  funext A
  generalize hm : totalSize A = m
  induction m using Nat.strong_induction_on generalizing A with
  | _ m ih =>
  have key : ∀ n ∈ monomialsOfSize (fun i => (A i).card),
      ∑ B ∈ tuplesOfSize (fun i => (A i).card), f B * algebraMap ℚ AQField (tupleCoeff B n) =
      ∑ B ∈ tuplesOfSize (fun i => (A i).card),
        f' B * algebraMap ℚ AQField (tupleCoeff B n) := fun n hn => by
    rw [mem_monomialsOfSize] at hn
    have e : plethysticSum f n = plethysticSum f' n := congrFun h n
    rw [plethysticSum_apply hf, plethysticSum_apply hf', hn,
      plethysticRest_congr (f := f) (f' := f') fun B hB => ih _ (by
        rw [← hm]
        simpa [totalSize, hn] using hB) B rfl] at e
    exact add_right_cancel e
  have hsum : ∀ g : (Fin k → YoungDiagram) → AQField,
      g A = ∑ n ∈ monomialsOfSize (fun i => (A i).card),
        algebraMap ℚ AQField (tupleExpansion n A) * ∑ B ∈ tuplesOfSize (fun i => (A i).card),
          g B * algebraMap ℚ AQField (tupleCoeff B n) := fun g => by
    simp only [mul_sum]
    rw [sum_comm, sum_eq_single A]
    · rw [sum_congr rfl fun n _ => show _ = g A *
        algebraMap ℚ AQField (tupleCoeff A n * tupleExpansion n A) by rw [map_mul]; ring,
        ← mul_sum, ← map_sum, sum_schurCoeff_mul_expansion, if_pos rfl, map_one, mul_one]
    · intro B hB hne
      rw [mem_tuplesOfSize] at hB
      rw [sum_congr rfl fun n _ => show _ = g B *
        algebraMap ℚ AQField (tupleCoeff B n * tupleExpansion n A) by rw [map_mul]; ring,
        ← mul_sum, ← map_sum, ← funext hB, sum_schurCoeff_mul_expansion, if_neg hne, map_zero,
        mul_zero]
    · simp
  rw [hsum f, hsum f']
  exact sum_congr rfl fun n hn => by rw [key n hn]

/-- Every series without constant term is a plethystic sum. -/
theorem exists_plethysticSum_eq {G : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : MvPowerSeries.constantCoeff G = 0) :
    ∃ f : (Fin k → YoungDiagram) → AQField, f (fun _ => ⊥) = 0 ∧ plethysticSum f = G := by
  classical
  let f : (Fin k → YoungDiagram) → AQField :=
    (InvImage.wf totalSize wellFounded_lt).fix fun A rec =>
      if A = (fun _ => ⊥) then 0 else
        ∑ n ∈ monomialsOfSize (fun i => (A i).card), algebraMap ℚ AQField (tupleExpansion n A) *
          (G n - plethysticRest (fun B => if h : totalSize B < totalSize A then rec B h else 0) n)
  have hf : ∀ A, f A = if A = (fun _ => ⊥) then 0 else
      ∑ n ∈ monomialsOfSize (fun i => (A i).card), algebraMap ℚ AQField (tupleExpansion n A) *
        (G n - plethysticRest f n) := by
    intro A
    conv_lhs => rw [show f = WellFounded.fix _ _ from rfl, WellFounded.fix_eq]
    split_ifs
    · rfl
    refine sum_congr rfl fun n hn => ?_
    rw [mem_monomialsOfSize] at hn
    rw [plethysticRest_congr fun B hB => ?_]
    have hB' : totalSize B < totalSize A := by simpa [totalSize, hn] using hB
    simp only [dif_pos hB']
    rfl
  have hf0 : f (fun _ => ⊥) = 0 := by rw [hf, if_pos rfl]
  refine ⟨f, hf0, funext fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact (constantCoeff_plethysticSum hf0).trans hG.symm
  rw [plethysticSum_apply hf0]
  have hne : ∀ A ∈ tuplesOfSize (familyDegree n), A ≠ fun _ => ⊥ := by
    rintro A hA rfl
    rw [mem_tuplesOfSize] at hA
    apply hn
    rw [← n.uncurry_curry]
    suffices ∀ i, n.curry i = 0 by
      ext ⟨i, m⟩
      simpa [Finsupp.curry_apply] using DFunLike.congr_fun (this i) m
    intro i
    have h0 : Finsupp.weight partWeight (n.curry i) = 0 := (hA i).symm
    rw [Finsupp.weight_apply, Finsupp.sum, sum_eq_zero_iff] at h0
    ext m
    by_contra hm
    have := h0 m (Finsupp.mem_support_iff.2 hm)
    simp [partWeight] at this
    exact hm (by simpa using this)
  have hterm : ∀ A ∈ tuplesOfSize (familyDegree n),
      f A * algebraMap ℚ AQField (tupleCoeff A n) = ∑ m ∈ monomialsOfSize (familyDegree n),
        (G m - plethysticRest f m) * algebraMap ℚ AQField (tupleExpansion m A * tupleCoeff A n) :=
    fun A hA => by
      rw [hf, if_neg (hne A hA), funext (mem_tuplesOfSize.1 hA), sum_mul]
      exact sum_congr rfl fun m _ => by rw [map_mul]; ring
  rw [sum_congr rfl hterm, sum_comm, sum_congr rfl fun m hm => show _ =
    (G m - plethysticRest f m) * (if m = n then 1 else 0) by
      rw [← mul_sum, ← map_sum, ← mem_monomialsOfSize.1 hm, sum_expansion_mul_schurCoeff]
      split_ifs <;> simp]
  rw [sum_eq_single n]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h
    exact absurd (mem_monomialsOfSize.2 rfl) h

/-- A family `W` has functions of the free energy exactly when its value at the empty tuple is
`1`, and then only one family of them. -/
theorem existsUnique_isFreeEnergyFamily {W : (Fin k → YoungDiagram) → AQField}
    (hW : W (fun _ => ⊥) = 1) : ∃! f, IsFreeEnergyFamily W f := by
  obtain ⟨G, hG, hGW⟩ := QuiverSeries.exists_exp_subst_eq
    (show MvPowerSeries.constantCoeff (partitionFunction W) = 1 by
      rw [constantCoeff_partitionFunction, hW])
  obtain ⟨f, hf0, hf⟩ := exists_plethysticSum_eq hG
  refine ⟨f, ⟨hf0, by rw [hf, hGW]⟩, fun g hg => plethysticSum_injective hg.1 hf0 ?_⟩
  exact QuiverSeries.exp_subst_injective (constantCoeff_plethysticSum hg.1)
    (constantCoeff_plethysticSum hf0) (by rw [← hg.2, hf, hGW])

/-- The diagonal entries in the basis of power sums. -/
def cycleFactor (μ : ℕ →₀ ℕ) : AQField :=
  algebraMap ℚ AQField (cycleTypeCentralizer μ) *
    μ.prod fun m e => (((AQField.q ^ (m + 1))⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ (m + 1)) ^ e

/-- The coefficient `M_(AB)` is the diagonal matrix in the basis of power sums. -/
theorem transitionCoefficient_eq (A B : YoungDiagram) :
    transitionCoefficient A B = ∑ μ ∈ typesOfSize A.card,
      algebraMap ℚ AQField (schurCoeff A μ * schurCoeff B μ) * cycleFactor μ := by
  classical
  have hz : ∀ μ : ℕ →₀ ℕ, (cycleTypeCentralizer μ : ℚ) ≠ 0 := fun μ =>
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ =>
      mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero m)) (Nat.factorial_ne_zero _))
  rw [transitionCoefficient, sum_subset (s₂ := typesOfSize A.card) (fun μ hμ =>
    mem_typesOfSize.2 (weight_eq_card_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hμ)))]
  · refine sum_congr rfl fun μ _ => ?_
    rw [cycleFactor, symmetricCharacter, symmetricCharacter, ← schurCoeff, ← schurCoeff,
      ← mul_assoc (algebraMap ℚ AQField _) (algebraMap ℚ AQField _), ← map_mul]
    congr 2
    field_simp [hz μ]
  · intro μ _ hμ
    rw [symmetricCharacter, MvPolynomial.notMem_support_iff.1 hμ]
    simp

/-- The differences `q⁻ⁿ - qⁿ` are not zero. -/
theorem cycleFactor_ne_zero (μ : ℕ →₀ ℕ) : cycleFactor μ ≠ 0 := by
  refine mul_ne_zero ((map_ne_zero _).2 (Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ =>
    mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero m)) (Nat.factorial_ne_zero _))))
    (prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ fun h => ?_)
  rw [sub_eq_zero] at h
  have h' : (AQField.q : AQField) ^ (2 * (m + 1)) = 1 := by
    rw [two_mul, pow_add]
    nth_rewrite 1 [← h]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : Polynomial.aeval (AQField.q : AQField)
      ((Polynomial.X : Polynomial ℚ) ^ (2 * (m + 1))) =
        Polynomial.aeval (AQField.q : AQField) (1 : Polynomial ℚ) := by simpa using h'
  simpa using congrArg Polynomial.natDegree (AQField.aeval_q_injective h2)

/-- The entries of the inverse of `M`. -/
def inverseTransition (A B : YoungDiagram) : AQField :=
  ∑ μ ∈ typesOfSize A.card,
    algebraMap ℚ AQField (expansionCoeff μ A * expansionCoeff μ B) * (cycleFactor μ)⁻¹

/-- The matrix `M` is inverted by `inverseTransition` on each size. -/
theorem sum_transition_mul_inverse {A : YoungDiagram} {m : ℕ} (hA : A.card = m) (C : YoungDiagram)
    [Decidable (A = C)] :
    ∑ B ∈ diagramsOfSize m, transitionCoefficient A B * inverseTransition B C =
      if A = C then 1 else 0 := by
  classical
  have hterm : ∀ B ∈ diagramsOfSize m, transitionCoefficient A B * inverseTransition B C =
      ∑ μ ∈ typesOfSize m, ∑ ν ∈ typesOfSize m,
        algebraMap ℚ AQField (schurCoeff A μ * expansionCoeff ν C *
          (expansionCoeff ν B * schurCoeff B μ)) * (cycleFactor μ * (cycleFactor ν)⁻¹) := by
    intro B hB
    rw [transitionCoefficient_eq, inverseTransition, hA, mem_diagramsOfSize.1 hB, sum_mul_sum]
    refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
    simp only [map_mul]
    ring
  rw [sum_congr rfl hterm, sum_comm, sum_congr rfl fun μ hμ => show _ =
    algebraMap ℚ AQField (schurCoeff A μ * expansionCoeff μ C) by
      rw [sum_comm, sum_eq_single μ]
      · rw [← sum_mul, ← map_sum, ← mul_sum,
          sum_expansionCoeff_mul_schurCoeff (mem_typesOfSize.1 hμ), if_pos rfl, mul_one,
          mul_inv_cancel₀ (cycleFactor_ne_zero μ), mul_one]
      · intro ν hν hne
        rw [← sum_mul, ← map_sum, ← mul_sum,
          sum_expansionCoeff_mul_schurCoeff (mem_typesOfSize.1 hν), if_neg hne, mul_zero,
          map_zero, zero_mul]
      · exact fun h => absurd hμ h]
  rw [← map_sum, sum_schurCoeff_mul_expansionCoeff hA]
  split_ifs <;> simp

/-- The matrix `M` is symmetric. -/
theorem transitionCoefficient_comm {A B : YoungDiagram} (h : A.card = B.card) :
    transitionCoefficient A B = transitionCoefficient B A := by
  rw [transitionCoefficient_eq, transitionCoefficient_eq, h]
  simp only [mul_comm (schurCoeff A _)]

/-- The inverse of `M` is symmetric. -/
theorem inverseTransition_comm {A B : YoungDiagram} (h : A.card = B.card) :
    inverseTransition A B = inverseTransition B A := by
  rw [inverseTransition, inverseTransition, h]
  simp only [mul_comm (expansionCoeff _ A)]

/-- `M` relates only diagrams of one size. -/
theorem transitionCoefficient_eq_zero {A B : YoungDiagram} (h : A.card ≠ B.card) :
    transitionCoefficient A B = 0 := by
  rw [transitionCoefficient_eq]
  refine sum_eq_zero fun μ hμ => ?_
  rw [show schurCoeff B μ = 0 from by_contra fun hne => h ?_, mul_zero, map_zero, zero_mul]
  rw [← mem_typesOfSize.1 hμ, weight_eq_card_of_coeff_ne_zero hne]

/-- The equations of the BPS functions as finite sums. -/
theorem finsum_transition (P : (Fin k → YoungDiagram) → AQField) (A : Fin k → YoungDiagram) :
    ∑ᶠ B : Fin k → YoungDiagram, P B * ∏ i, transitionCoefficient (A i) (B i) =
      ∑ B ∈ tuplesOfSize (fun i => (A i).card),
        P B * ∏ i, transitionCoefficient (A i) (B i) := by
  refine finsum_eq_sum_of_support_subset _ fun B hB => ?_
  simp only [Finset.mem_coe, mem_tuplesOfSize]
  intro i
  by_contra hne
  exact hB (by
    dsimp only
    rw [prod_eq_zero (mem_univ i) (transitionCoefficient_eq_zero (Ne.symm hne)),
    mul_zero])

/-- Every family `f` has exactly one family of BPS functions. -/
theorem existsUnique_isBPSFamily (f : (Fin k → YoungDiagram) → AQField) :
    ∃! P, IsBPSFamily f P := by
  classical
  have hinv : ∀ (A C : Fin k → YoungDiagram), ∑ B ∈ tuplesOfSize (fun i => (A i).card),
      (∏ i, transitionCoefficient (A i) (B i)) * ∏ i, inverseTransition (B i) (C i) =
        if A = C then 1 else 0 := fun A C => by
    simp only [← prod_mul_distrib, tuplesOfSize]
    rw [← prod_univ_sum (fun i => diagramsOfSize (A i).card)
        (fun i B => transitionCoefficient (A i) B * inverseTransition B (C i)),
      prod_congr rfl fun i _ => sum_transition_mul_inverse rfl (C i)]
    split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ : ∃ i, A i ≠ C i := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (by rw [if_neg hi])
  let P : (Fin k → YoungDiagram) → AQField := fun B => if B = (fun _ => ⊥) then 0 else
    ∑ C ∈ tuplesOfSize (fun i => (B i).card), f C * ∏ i, inverseTransition (B i) (C i)
  have hne : ∀ {A B : Fin k → YoungDiagram}, A ≠ (fun _ => ⊥) →
      B ∈ tuplesOfSize (fun i => (A i).card) → B ≠ fun _ => ⊥ := fun {A B} hA hB e => hA
    (funext fun i => card_eq_zero_iff.1 (by
      rw [← mem_tuplesOfSize.1 hB i, e]
      exact card_eq_zero_iff.2 rfl))
  refine ⟨P, ⟨if_pos rfl, fun A hA => ?_⟩, fun Q hQ => funext fun B => ?_⟩
  · rw [finsum_transition, sum_congr rfl fun B hB => show _ =
      ∑ C ∈ tuplesOfSize (fun i => (A i).card), f C * ((∏ i, transitionCoefficient (A i) (B i)) *
        ∏ i, inverseTransition (B i) (C i)) by
      simp only [P, if_neg (hne hA hB), funext (mem_tuplesOfSize.1 hB), sum_mul]
      exact sum_congr rfl fun C _ => by ring]
    rw [sum_comm, sum_congr rfl fun C _ => show _ = f C * (if A = C then 1 else 0) by
      rw [← mul_sum, hinv]]
    rw [sum_eq_single A (fun C _ hC => by simp [Ne.symm hC]) (by simp)]
    simp
  · by_cases hB : B = fun _ => ⊥
    · simp [P, hB, hQ.1]
    have hC : ∀ C ∈ tuplesOfSize (fun i => (B i).card),
        f C * ∏ i, inverseTransition (B i) (C i) = ∑ D ∈ tuplesOfSize (fun i => (B i).card),
          Q D * ((∏ i, transitionCoefficient (D i) (C i)) *
            ∏ i, inverseTransition (C i) (B i)) := fun C hC => by
      rw [hQ.2 C (hne hB hC), finsum_transition, funext (mem_tuplesOfSize.1 hC), sum_mul]
      refine sum_congr rfl fun D hD => ?_
      rw [mem_tuplesOfSize] at hC hD
      rw [prod_congr rfl fun i _ => inverseTransition_comm (hC i).symm,
        prod_congr rfl fun i _ => transitionCoefficient_comm ((hC i).trans (hD i).symm)]
      ring
    simp only [P, if_neg hB]
    rw [sum_congr rfl hC, sum_comm, sum_congr rfl fun D hD => show _ =
      Q D * (if D = B then 1 else 0) by
        rw [← mul_sum, ← funext (mem_tuplesOfSize.1 hD), hinv]]
    rw [sum_eq_single B (fun D _ hD => by simp [hD]) (by simp)]
    simp

end LMOV
