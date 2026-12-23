/-
Two evaluation modules of the Borel algebra of sl(2) whose tensor product is not simple.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Examples.BorelSlTwo
import Canon.Lemmas.GarsideBaxter.Examples.CharacterSums
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.QChar.TensorWeight

/-!
# The evaluation modules `V_a` and `V_{a q⁻²}` of the Borel algebra of `sl(2)`

* `GarsideBaxter.SlTwoModels.evalModule_isSimpleOfLWeight`: `V_a` is simple, of highest ℓ-weight
  the series `q (1 - a q⁻² z) / (1 - a z)`.
* `GarsideBaxter.SlTwoModels.multiplicity_one_eval_pair`: the trivial module is a composition
  factor of `V_a ⊗ V_{a q⁻²}`.
-/

namespace GarsideBaxter

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat TensorProduct

variable {q : ℂˣ}

/-- The series of `φ^+` on the highest vector of the evaluation module at `a`. -/
noncomputable def evalTopSeries (q a : ℂˣ) : Fin 1 → PowerSeries ℂ :=
  fun _ => PowerSeries.mk (evalCoeff q a 0)

/-- The constant term of `evalTopSeries` is `q`. -/
theorem evalTopSeries_constantCoeff (a : ℂˣ) (i : Fin 1) :
    PowerSeries.constantCoeff (evalTopSeries q a i) = (q : ℂ) := by
  simp [evalTopSeries, evalCoeff]

variable (hq : ¬ IsOfFinOrder q)

/-- The evaluation module at `a` of the Borel algebra. -/
noncomputable abbrev evalBorelModule (a : ℂˣ) : ModuleCat.{0} (borel CartanDatum.slTwo q) :=
  RepModule.cat (evalHom (SlTwo.qPow_sub_inv_ne_zero hq) a)

/-- A vector of the evaluation module. -/
noncomputable abbrev evalVector (a : ℂˣ) : (Fin 2 → ℂ) ≃ₗ[ℂ] evalBorelModule hq a :=
  RepModule.toCat (evalHom (SlTwo.qPow_sub_inv_ne_zero hq) a)

/-- The action of `k` on the evaluation module. -/
theorem evalVector_k (a : ℂˣ) (s : ℤˣ) (w : Fin 2 → ℂ) :
    Borel.k CartanDatum.slTwo q s 0 • evalVector hq a w =
      evalVector hq a ![((q ^ (s : ℤ) : ℂˣ) : ℂ) * w 0, ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ) * w 1] := by
  rw [RepModule.smul_toCat]
  refine congrArg _ ?_
  refine ((LinearMap.congr_fun (restrictHom_apply _ (evalEnd_cHalf _ a) _ _) w).trans
    (evalEnd_apply ..)).trans ?_
  funext p
  fin_cases p <;>
    simp [evalRep, QuantumAffine.k, freeK, evalGen, qPow_slTwo, Matrix.mulVec_diagonal]

/-- The action of `e` on the evaluation module. -/
theorem evalVector_e (a : ℂˣ) (w : Fin 2 → ℂ) :
    Borel.e CartanDatum.slTwo q 0 • evalVector hq a w = evalVector hq a ![w 1, 0] := by
  rw [RepModule.smul_toCat]
  refine congrArg _ ?_
  refine ((LinearMap.congr_fun (restrictHom_apply _ (evalEnd_cHalf _ a) _ _) w).trans
    (evalEnd_apply ..)).trans ?_
  funext p
  fin_cases p <;>
    simp [evalRep, QuantumAffine.x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of `e_0` on the evaluation module. -/
theorem evalVector_eZero (a : ℂˣ) (w : Fin 2 → ℂ)
    (h : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈
      borel CartanDatum.slTwo q) :
    (⟨_, h⟩ : borel CartanDatum.slTwo q) • evalVector hq a w =
      evalVector hq a ![0, ((a * q⁻¹ : ℂˣ) : ℂ) * w 0] := by
  rw [RepModule.smul_toCat]
  refine congrArg _ ?_
  rw [evalHom, restrictHom_apply, eZero_slTwo, evalEnd_apply]
  funext p
  fin_cases p <;>
    simp [evalRep, QuantumAffine.x, QuantumAffine.k, freeX, freeK, evalGen, qPow_slTwo,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]

/-- The evaluation module is simple, of highest ℓ-weight `evalTopSeries`. -/
theorem evalModule_isSimpleOfLWeight (a : ℂˣ) :
    IsSimpleOfLWeight CartanDatum.slTwo q (evalBorelModule hq a) (evalTopSeries q a) := by
  have h0 : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈
      borel CartanDatum.slTwo q :=
    Algebra.subset_adjoin (Or.inr (Or.inr
      ⟨[], 0, isHighestRootPath_nil, rfl⟩))
  set ι := evalVector hq a
  have htop : ∀ W : Submodule (borel CartanDatum.slTwo q) (evalBorelModule hq a),
      ι ![1, 0] ∈ W → W = ⊤ := by
    intro W hW
    have h1 : ι ![0, 1] ∈ W := by
      have := W.smul_of_tower_mem ((a * q⁻¹ : ℂˣ) : ℂ)⁻¹ (W.smul_mem ⟨_, h0⟩ hW)
      rw [evalVector_eZero, ← map_smul] at this
      convert this using 2
      funext p
      fin_cases p <;> simp; field_simp [a.ne_zero, q.ne_zero]
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨w, rfl⟩ := ι.surjective x
    rw [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by funext p; fin_cases p <;> simp, map_add,
      map_smul, map_smul]
    exact W.add_mem (W.smul_of_tower_mem _ hW) (W.smul_of_tower_mem _ h1)
  have hne : ι ![1, 0] ≠ 0 := ι.map_eq_zero_iff.not.2 fun h => by simpa using congrFun h 0
  have : Nontrivial (evalBorelModule hq a) := ⟨_, _, hne⟩
  refine ⟨(isSimpleModule_iff _ _).2 ⟨fun W => ?_⟩,
    GarsideBaxter.Borel.isHighestLWeight_of_generator hne
      (htop _ (Submodule.mem_span_singleton_self _)) (fun i => ?_) fun i m => ⟨?_, ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun hW => htop W ?_
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 hW
    obtain ⟨w, rfl⟩ := ι.surjective x
    rcases eq_or_ne (w 1) 0 with hw | hw
    · have hw0 : w 0 ≠ 0 := fun h => hx0 (by
        rw [show w = 0 by funext p; fin_cases p <;> assumption, map_zero])
      have := W.smul_of_tower_mem (w 0)⁻¹ hx
      rw [← map_smul] at this
      convert this using 2
      funext p; fin_cases p <;> simp [hw, hw0]
    · have := W.smul_of_tower_mem (w 1)⁻¹ (W.smul_mem (Borel.e CartanDatum.slTwo q 0) hx)
      rw [evalVector_e, ← map_smul] at this
      simpa [hw] using this
  · rw [Fin.eq_zero i, evalVector_e, ← map_zero ι]
    exact congrArg _ (by simp)
  · exact QuantumAffine.phi_mem_borel (SlTwo.qPow_sub_inv_ne_zero hq)
      (SlTwo.qInt_qPow_ne_zero hq two_ne_zero) i m
  · rw [RepModule.smul_toCat, evalHom_phi, ← map_smul]
    refine congrArg _ (funext fun p => ?_)
    fin_cases p <;> simp [evalTopSeries]

/-- The vector `δ_0 ⊗ δ_1 - q δ_1 ⊗ δ_0`, the factors swapped. -/
noncomputable def singlet (a : ℂˣ) :
    evalBorelModule hq (a * q⁻¹ * q⁻¹) ⊗[ℂ] evalBorelModule hq a :=
  evalVector hq _ ![0, 1] ⊗ₜ evalVector hq a ![1, 0] -
    (q : ℂ) • (evalVector hq _ ![1, 0] ⊗ₜ evalVector hq a ![0, 1])

/-- The singlet is not zero. -/
theorem singlet_ne_zero (a : ℂˣ) : singlet hq a ≠ 0 := fun h => by
  have := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj 1 ∘ₗ (evalVector hq (a * q⁻¹ * q⁻¹)).symm.toLinearMap)
      (LinearMap.proj 0 ∘ₗ (evalVector hq a).symm.toLinearMap)) h
  simp [singlet] at this

include hq in
/-- The trivial module is a composition factor of `V_a ⊗ V_{a q⁻²}`. -/
theorem multiplicity_one_eval_pair (a : ℂˣ) {T : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hT : QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q
      ![evalBorelModule hq a, evalBorelModule hq (a * q⁻¹ * q⁻¹)] T) :
    1 ≤ compositionMultiplicity CartanDatum.slTwo q T 1 := by
  obtain ⟨φ, ρ, hρ, hk, he, h0⟩ := QChar.exists_tensorAction hT
  set w : T := φ (singlet hq a)
  have hk0 : ∀ (c : ℂˣ) (s : ℤˣ), Borel.k CartanDatum.slTwo q s 0 • evalVector hq c ![1, 0] =
      ((q ^ (s : ℤ) : ℂˣ) : ℂ) • evalVector hq c ![1, 0] := fun c s => by
    rw [evalVector_k, ← map_smul]; simp
  have hk1 : ∀ (c : ℂˣ) (s : ℤˣ), Borel.k CartanDatum.slTwo q s 0 • evalVector hq c ![0, 1] =
      ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ) • evalVector hq c ![0, 1] := fun c s => by
    rw [evalVector_k, ← map_smul]; simp
  have he0 : ∀ c : ℂˣ, Borel.e CartanDatum.slTwo q 0 • evalVector hq c ![1, 0] = 0 := fun c => by
    rw [evalVector_e, ← map_zero (evalVector hq c)]; simp
  have he1 : ∀ c : ℂˣ, Borel.e CartanDatum.slTwo q 0 • evalVector hq c ![0, 1] =
      evalVector hq c ![1, 0] := fun c => by
    rw [evalVector_e]; simp
  have hp := isHighestRootPath_nil
  have hn0 : ∀ c : ℂˣ,
      GarsideBaxter.Borel.eNought CartanDatum.slTwo q ⟨([], 0), hp⟩ • evalVector hq c ![1, 0] =
      ((c * q⁻¹ : ℂˣ) : ℂ) • evalVector hq c ![0, 1] := fun c => by
    refine (evalVector_eZero hq c _ _).trans ?_; rw [← map_smul]; simp
  have hn1 : ∀ c : ℂˣ,
      GarsideBaxter.Borel.eNought CartanDatum.slTwo q ⟨([], 0), hp⟩ • evalVector hq c ![0, 1] = 0 :=
    fun c => by
    refine (evalVector_eZero hq c _ _).trans ?_; rw [← map_zero (evalVector hq c)]; simp
  have hkw : ∀ s, Borel.k CartanDatum.slTwo q s 0 • w = w := fun s => by
    rw [← hρ, hk]
    refine congrArg φ ?_
    simp only [singlet, map_sub, map_smul, TensorProduct.map_tmul, Algebra.lsmul_coe, hk0, hk1,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← Units.val_mul,
      ← zpow_add]
    simp
  have hew : Borel.e CartanDatum.slTwo q 0 • w = 0 := by
    rw [← hρ, he, ← map_zero φ]
    refine congrArg φ ?_
    simp [singlet, TensorProduct.map_tmul, hk0, hk1, he0, he1, TensorProduct.tmul_smul]
  have h0w : ∀ hm : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈
      borel CartanDatum.slTwo q, (⟨_, hm⟩ : borel CartanDatum.slTwo q) • w = 0 := fun hm => by
    change GarsideBaxter.Borel.eNought CartanDatum.slTwo q ⟨([], 0), hp⟩ • w = 0
    rw [← hρ, h0 [] 0 hp, ← map_zero φ]
    refine congrArg φ ?_
    simp [singlet, TensorProduct.map_tmul, kZero_slTwo, hk0, hk1, hn0, hn1,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_assoc]
    rw [neg_add_eq_zero]
    congr 1
    field_simp
  have hq' := SlTwo.qPow_sub_inv_ne_zero hq
  let L := RepModule.cat (diagHom hq' fun _ : Fin 1 => (1 : ℂˣ))
  let f : L →ₗ[ℂ] T := (LinearMap.toSpanSingleton ℂ T w ∘ₗ Finsupp.lapply 0) ∘ₗ
    (RepModule.toCat (diagHom hq' fun _ : Fin 1 => (1 : ℂˣ))).symm.toLinearMap
  have hf : ∀ (b : borel CartanDatum.slTwo q) (c : ℂ), b • w = c • w →
      borelCharacter hq' 1 b = c → ∀ x, f (b • x) = b • f x := fun b c hb hc x => by
    obtain ⟨g, rfl⟩ := (RepModule.toCat (diagHom hq' fun _ : Fin 1 => (1 : ℂˣ))).surjective x
    change f (RepModule.toCat _ (diagHom hq' _ b g)) = b • f (RepModule.toCat _ g)
    simp [f, diagHom_apply, hc, smul_comm b, hb, smul_smul, mul_comm]
  let F : L →ₗ[borel CartanDatum.slTwo q] T := { f with
    map_smul' := Baxter.map_smul_of_generators f
      (fun s i => hf _ 1 (by rw [Fin.eq_zero i, hkw, one_smul]) (by simp [borelCharacter_k]))
      (fun i => hf _ 0 (by rw [Fin.eq_zero i, hew, zero_smul]) (borelCharacter_e hq' 1 i))
      fun l j h => by
        obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
        exact hf _ 0 ((h0w _).trans (zero_smul ℂ w).symm) (borelCharacter_eZero hq' 1 _) }
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun x hx => by
    obtain ⟨g, rfl⟩ := (RepModule.toCat (diagHom hq' fun _ : Fin 1 => (1 : ℂˣ))).surjective x
    have hw : w ≠ 0 := φ.map_eq_zero_iff.not.2 (singlet_ne_zero hq a)
    have hg : g 0 = 0 := by simpa [F, f, hw] using hx
    rw [show g = 0 from Finsupp.ext fun p => by rw [Fin.eq_zero p, hg]; rfl, map_zero]
  set e := RepModule.toCat (diagHom hq' fun _ : Fin 1 => (1 : ℂˣ))
  have hL : IsSimpleOfLWeight CartanDatum.slTwo q L (constantLWeight fun _ => (1 : ℂˣ)) :=
    Baxter.isSimpleOfLWeight_of_finrank_eq_one (C := CartanDatum.slTwo)
      (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq
      (by rw [← e.finrank_eq]; simp) ((Submodule.ne_bot_iff _).2
        ⟨_, single_mem_weightSpace hq' (fun _ : Fin 1 => (1 : ℂˣ)) 0 1,
          e.map_eq_zero_iff.not.2 (by simp)⟩)
  have h1 : (constantLWeight fun _ : Fin 1 => (1 : ℂˣ)) = 1 :=
    funext fun i => by simp [constantLWeight]
  refine Multiplicity.one_le_of_step T 1 (N := ⊥) (P := LinearMap.range F)
    (bot_lt_iff_ne_bot.2 fun h => ?_) ?_
  · have := hL.1
    have : Nontrivial L := IsSimpleModule.nontrivial (borel CartanDatum.slTwo q) L
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    exact hx (hF (by rw [LinearMap.range_eq_bot.1 h, LinearMap.zero_apply, map_zero]))
  · exact Multiplicity.isSimpleOfLWeight_congr ((LinearEquiv.ofInjective F hF).trans
      (Multiplicity.stepEquiv T ⊥ _ rfl).symm) (h1 ▸ hL)

include hq in
/-- The multiplicities in a tensor product of `V_a` and `V_b` are at most four. -/
theorem multiplicity_le_four (a b : ℂˣ) {M N T : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hM : IsSimpleOfLWeight CartanDatum.slTwo q M (evalTopSeries q a))
    (hN : IsSimpleOfLWeight CartanDatum.slTwo q N (evalTopSeries q b))
    (hT : QuantumAffine.Borel.IsTensorProduct CartanDatum.slTwo q ![M, N] T)
    (Φ : Fin 1 → PowerSeries ℂ) :
    compositionMultiplicity CartanDatum.slTwo q T Φ ≤ 4 := by
  obtain ⟨φ, -⟩ := QChar.exists_tensorAction hT
  obtain ⟨θ⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv (C := CartanDatum.slTwo)
    (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq
    (evalModule_isSimpleOfLWeight hq a) hM
  obtain ⟨η⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv (C := CartanDatum.slTwo)
    (CartanDatum.isFiniteType_typeA 1) SlTwo.slTwo_isIndecomposable hq
    (evalModule_isSimpleOfLWeight hq b) hN
  set ι := (evalVector hq a).trans (θ.restrictScalars ℂ)
  set κ := (evalVector hq b).trans (η.restrictScalars ℂ)
  have : Module.Finite ℂ M := Module.Finite.equiv ι
  have : Module.Finite ℂ N := Module.Finite.equiv κ
  have : Module.Finite ℂ T := Module.Finite.equiv φ
  refine (Multiplicity.le_finrank T Φ).trans_eq ?_
  rw [← φ.finrank_eq, Module.finrank_tensorProduct, ← ι.finrank_eq, ← κ.finrank_eq]
  simp

end SlTwoModels

end GarsideBaxter
