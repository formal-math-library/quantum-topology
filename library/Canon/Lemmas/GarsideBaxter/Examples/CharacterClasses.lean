/-
The composition factors of sums of characters of the Borel algebra of sl(2).
-/
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Examples.CharacterSums
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo

/-!
# Composition factors of sums of characters

For `sl(2)` and `q` not a root of unity, `GarsideBaxter.SlTwoModels.charSum μ` is the sum of the
`[μ p]`. When the `μ p` are distinct each `L(μ p)` occurs in it once and no other `L(Φ)` does; it
lies in category `O` when moreover they are below one weight.
-/

namespace GarsideBaxter

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {ι : Type} (μ : ι → ℂˣ)

/-- The sum of the modules `[μ p]`. -/
noncomputable abbrev charSum : ModuleCat.{0} (borel CartanDatum.slTwo q) :=
  RepModule.cat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)

/-- `δ_p` in the sum. -/
noncomputable abbrev basisVector (p : ι) : charSum hq μ :=
  RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ) (Finsupp.single p 1)

include hq in
/-- Every `φ^+_m` lies in the Borel algebra. -/
theorem phi_mem (i : Fin 1) (m : ℕ) : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈
    borel CartanDatum.slTwo q :=
  QuantumAffine.phi_mem_borel (SlTwo.qPow_sub_inv_ne_zero hq)
    (SlTwo.qInt_qPow_ne_zero hq two_ne_zero) i m

/-- The scalar `φ^+_m` on `δ_p`. -/
theorem phi_basisVector (p : ι) (i : Fin 1) (m : ℕ) :
    (⟨_, phi_mem hq i m⟩ : borel CartanDatum.slTwo q) • basisVector hq μ p =
      PowerSeries.coeff m (constantLWeight (fun _ : Fin 1 => μ p) i) • basisVector hq μ p := by
  rw [smul_single, borelCharacter_phi]
  congr 1
  simp [constantLWeight, PowerSeries.coeff_C]

/-- A step with quotient `L(Φ)` contains a `δ_p` with `Φ = μ p`, `μ` injective. -/
theorem exists_witness (hμ : Function.Injective μ) {N P : Submodule (borel CartanDatum.slTwo q)
    (charSum hq μ)}
    {Φ : Fin 1 → PowerSeries ℂ}
    (h : IsSimpleOfLWeight CartanDatum.slTwo q (↥P ⧸ N.submoduleOf P) Φ) :
    ∃ p, Φ = constantLWeight (fun _ => μ p) ∧ basisVector hq μ p ∈ P ∧
      basisVector hq μ p ∉ N := by
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight h
  obtain ⟨v, hv, -, -, hphi⟩ := GarsideBaxter.Borel.exists_generator h.2
  obtain ⟨⟨x, hxP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)).surjective x
  have hsub : ∀ (W : Submodule (borel CartanDatum.slTwo q) (charSum hq μ)) p (c : ℂ), c ≠ 0 →
      RepModule.toCat _ (Finsupp.single p c) ∈ W → basisVector hq μ p ∈ W := by
    intro W p c hc hW
    have := W.smul_of_tower_mem c⁻¹ hW
    rwa [← map_smul, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hc] at this
  obtain ⟨p, hp, hpN⟩ : ∃ p, f p ≠ 0 ∧ basisVector hq μ p ∉ N := by
    by_contra hall
    push Not at hall
    refine hv ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    change RepModule.toCat _ f ∈ N
    rw [← f.sum_single, map_finsuppSum]
    refine N.sum_mem fun p hp => ?_
    have := N.smul_of_tower_mem (f p) (hall p (Finsupp.mem_support_iff.1 hp))
    rwa [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this
  refine ⟨p, funext fun i => PowerSeries.ext fun m => ?_,
    hsub P p _ hp (single_mem_of_mem _ μ hμ P hxP p), hpN⟩
  obtain ⟨hm, e⟩ := hphi i m
  rw [← Submodule.Quotient.mk_smul, ← algebraMap_smul (borel CartanDatum.slTwo q),
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at e
  have e' : (⟨_, hm⟩ : borel CartanDatum.slTwo q) • RepModule.toCat _ f -
      algebraMap ℂ (borel CartanDatum.slTwo q) (PowerSeries.coeff m (Φ i)) •
        RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ) f ∈ N := e
  rw [algebraMap_smul, RepModule.smul_toCat, ← map_smul, ← map_sub] at e'
  by_contra hne
  refine hpN (hsub N p _ ?_ (single_mem_of_mem _ μ hμ N e' p))
  rw [Finsupp.sub_apply, Finsupp.smul_apply, diagHom_apply, borelCharacter_phi, smul_eq_mul,
    ← sub_mul]
  refine mul_ne_zero (sub_ne_zero.2 fun h' => hne ?_) hp
  rw [← h']
  simp [constantLWeight, PowerSeries.coeff_C]

/-- The submodule of `δ_p` is a step with quotient `L(μ p)`. -/
theorem lineStep (p : ι) :
    ⊥ < Submodule.span (borel CartanDatum.slTwo q) {basisVector hq μ p} ∧
      IsSimpleOfLWeight CartanDatum.slTwo q (↥(Submodule.span (borel CartanDatum.slTwo q)
          {basisVector hq μ p}) ⧸
        (⊥ : Submodule (borel CartanDatum.slTwo q) (charSum hq μ)).submoduleOf
          (Submodule.span (borel CartanDatum.slTwo q) {basisVector hq μ p}))
        (constantLWeight fun _ => μ p) := by
  set W := Submodule.span (borel CartanDatum.slTwo q) {basisVector hq μ p}
  have hne : basisVector hq μ p ≠ 0 :=
    (RepModule.toCat _).map_eq_zero_iff.not.2 (by simp)
  refine ⟨bot_lt_iff_ne_bot.2 fun h => hne ?_, Multiplicity.isSimpleOfLWeight_congr
    (Multiplicity.stepEquiv _ ⊥ W rfl).symm ?_⟩
  · exact (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_span_singleton_self _)
  set v : W := ⟨_, Submodule.mem_span_singleton_self _⟩
  have hv : v ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hline : ∀ w : W, ∃ c : ℂ, c • v = w := by
    rintro ⟨w, hw⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨borelCharacter (SlTwo.qPow_sub_inv_ne_zero hq) (μ p) b,
      Subtype.ext (smul_single _ μ b p 1).symm⟩
  refine ⟨Baxter.isSimpleModule_of_finrank_eq_one (finrank_eq_one v hv hline),
    GarsideBaxter.Borel.isHighestLWeight_of_generator hv (Submodule.eq_top_iff'.2 fun w => ?_)
      (fun i => Subtype.ext ?_)
      fun i m => ⟨phi_mem hq i m, Subtype.ext (phi_basisVector hq μ p i m)⟩⟩
  · obtain ⟨c, rfl⟩ := hline w
    rw [← algebraMap_smul (borel CartanDatum.slTwo q) c v]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · change Borel.e CartanDatum.slTwo q i • basisVector hq μ p = 0
    rw [smul_single, borelCharacter_e, zero_smul]

/-- With distinct `μ p` the multiplicity of each `L(μ p)` in the sum is one. -/
theorem multiplicity_charSum (hμ : Function.Injective μ) (p : ι) :
    compositionMultiplicity CartanDatum.slTwo q (charSum hq μ)
      (constantLWeight fun _ => μ p) = 1 :=
  le_antisymm (Multiplicity.le_one_of_witness _ _ (basisVector hq μ p) fun N P _ hs => by
    obtain ⟨r, hr, hrP⟩ := exists_witness hq μ hμ hs
    obtain rfl : p = r := hμ <| Units.ext <| by
      simpa [constantLWeight] using congrArg PowerSeries.constantCoeff (congrFun hr 0)
    exact hrP)
    (Multiplicity.one_le_of_step _ _ (lineStep hq μ p).1 (lineStep hq μ p).2)

/-- With distinct `μ p` no other `L(Φ)` occurs in the sum. -/
theorem multiplicity_charSum_eq_zero (hμ : Function.Injective μ) {Φ : Fin 1 → PowerSeries ℂ}
    (h : ¬ ∃ p, Φ = constantLWeight fun _ => μ p) :
    compositionMultiplicity CartanDatum.slTwo q (charSum hq μ) Φ = 0 :=
  Multiplicity.eq_zero_of_no_step _ _ fun _ _ _ hs => h
    ((exists_witness hq μ hμ hs).imp fun _ hp => hp.1)

/-- The upper step of two copies of `[ν]` over the first line has quotient `L(ν)`. -/
theorem upperStep (ν : ℂˣ) :
    let W := Submodule.span (borel CartanDatum.slTwo q) {basisVector hq (fun _ : Fin 2 => ν) 0}
    W < ⊤ ∧ IsSimpleOfLWeight CartanDatum.slTwo q
      (↥(⊤ : Submodule (borel CartanDatum.slTwo q) (charSum hq fun _ : Fin 2 => ν)) ⧸ W.submoduleOf
          ⊤)
      (constantLWeight fun _ => ν) := by
  intro W
  have hW : ∀ f, RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) fun _ : Fin 2 => ν) f ∈
      W ↔ f 1 = 0 := by
    intro f
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      rw [smul_single, ← map_smul, (RepModule.toCat _).injective.eq_iff] at hb
      simp [← hb]
    · intro hf
      refine ⟨algebraMap ℂ _ (f 0), ?_⟩
      rw [algebraMap_smul, ← map_smul]
      refine congrArg _ (Finsupp.ext fun p => ?_)
      fin_cases p <;> simp [hf]
  have htop : W < ⊤ := lt_top_iff_ne_top.2 fun e => by
    simpa using (hW (Finsupp.single 1 1)).1 (e ▸ Submodule.mem_top)
  refine ⟨htop, ?_⟩
  set v : ↥(⊤ : Submodule (borel CartanDatum.slTwo q) (charSum hq fun _ : Fin 2 => ν)) ⧸
      W.submoduleOf ⊤ :=
    Submodule.Quotient.mk ⟨basisVector hq (fun _ : Fin 2 => ν) 1, Submodule.mem_top⟩
  have hv : v ≠ 0 := fun h => by
    have h' : basisVector hq (fun _ : Fin 2 => ν) 1 ∈ W :=
      (Submodule.Quotient.mk_eq_zero (W.submoduleOf ⊤)).1 h
    simpa using (hW _).1 h'
  have hline : ∀ w, ∃ c : ℂ, c • v = w := by
    intro w
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨f, rfl⟩ := (RepModule.toCat _).surjective w
    refine ⟨f 1, ?_⟩
    rw [← algebraMap_smul (borel CartanDatum.slTwo q) (f 1) v, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq]
    change algebraMap ℂ (borel CartanDatum.slTwo q) (f 1) • basisVector hq (fun _ : Fin 2 => ν) 1 -
      RepModule.toCat _ f ∈ W
    rw [algebraMap_smul, ← map_smul, ← map_sub, hW]
    simp
  refine ⟨Baxter.isSimpleModule_of_finrank_eq_one (finrank_eq_one v hv hline),
    GarsideBaxter.Borel.isHighestLWeight_of_generator hv (Submodule.eq_top_iff'.2 fun w => ?_)
      (fun i => ?_) fun i m => ⟨phi_mem hq i m, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hline w
    rw [← algebraMap_smul (borel CartanDatum.slTwo q) c v]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change Borel.e CartanDatum.slTwo q i • basisVector hq (fun _ : Fin 2 => ν) 1 ∈ W
    rw [smul_single, borelCharacter_e, zero_smul]
    exact W.zero_mem
  · rw [← Submodule.Quotient.mk_smul, ← algebraMap_smul (borel CartanDatum.slTwo q),
      ← Submodule.Quotient.mk_smul]
    refine congrArg _ (Subtype.ext ?_)
    change (⟨_, phi_mem hq i m⟩ : borel CartanDatum.slTwo q) •
        basisVector hq (fun _ : Fin 2 => ν) 1 =
      algebraMap ℂ (borel CartanDatum.slTwo q) _ • basisVector hq (fun _ : Fin 2 => ν) 1
    rw [algebraMap_smul, phi_basisVector]

/-- Two copies of `[ν]` contain `L(ν)` twice. -/
theorem multiplicity_charSum_double (ν : ℂˣ) :
    compositionMultiplicity CartanDatum.slTwo q (charSum hq fun _ : Fin 2 => ν)
      (constantLWeight fun _ => ν) = 2 := by
  have e := RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) fun _ : Fin 2 => ν)
  have : Module.Finite ℂ (charSum hq fun _ : Fin 2 => ν) := Module.Finite.equiv e
  have hfr : Module.finrank ℂ (charSum hq fun _ : Fin 2 => ν) = 2 := by
    rw [← e.finrank_eq]
    simp
  exact le_antisymm ((Multiplicity.le_finrank _ _).trans (by rw [hfr]; norm_num))
    (Multiplicity.two_le_of_steps _ _ (lineStep hq _ 0).1 (upperStep hq ν).1
      (lineStep hq _ 0).2 (upperStep hq ν).2)

/-- A sum of `[μ_p]` with distinct weights below one weight is in category `O`. -/
theorem charSum_isCategoryO (hμ : Function.Injective μ) (top : ℂˣ)
    (hbound : ∀ p, ∃ n : ℕ, μ p = top * qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ))) :
    IsCategoryO CartanDatum.slTwo q (charSum hq μ) := by
  set of := RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)
  have hval : ∀ (ω : Fin 1 → ℂˣ) f, of f ∈ Borel.weightSpace CartanDatum.slTwo q (charSum hq μ) ω →
      ∀ p, f p ≠ 0 → μ p = ω 0 := by
    intro ω f hf p hp
    have h := QChar.mem_weightSpace.1 hf 0
    rw [RepModule.smul_toCat, ← map_smul, of.injective.eq_iff] at h
    have h' := DFunLike.congr_fun h p
    exact Units.ext (by simpa [diagHom_apply, borelCharacter_k, hp] using h')
  refine ⟨Submodule.eq_top_iff'.2 fun w => ?_, fun ω => ?_, {fun _ => top}, fun ω hω => ?_⟩
  · obtain ⟨f, rfl⟩ := of.surjective w
    rw [← f.sum_single, map_finsuppSum]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.mem_iSup_of_mem _ (single_mem_weightSpace _ μ p _)
  · by_cases h : ∃ p, μ p = ω 0
    · obtain ⟨p, hp⟩ := h
      refine Submodule.finiteDimensional_of_le
        (S₂ := Submodule.span ℂ {basisVector hq μ p}) fun w hw => ?_
      obtain ⟨f, rfl⟩ := of.surjective w
      refine Submodule.mem_span_singleton.2 ⟨f p, ?_⟩
      rw [← map_smul]
      refine congrArg _ (Finsupp.ext fun r => ?_)
      rcases eq_or_ne r p with rfl | hr
      · simp
      · have : f r = 0 := by
          by_contra hf
          exact hr (hμ ((hval ω f hw r hf).trans hp.symm))
        simp [Finsupp.single_eq_of_ne hr, this]
    · refine Submodule.finiteDimensional_of_le (S₂ := ⊥) fun w hw => ?_
      obtain ⟨f, rfl⟩ := of.surjective w
      rw [show f = 0 from Finsupp.ext fun r => by_contra fun hr => h ⟨r, hval ω f hw r hr⟩,
        map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨f, rfl⟩ := of.surjective w
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hne (by rw [e, map_zero])
    obtain ⟨n, hn⟩ := hbound p
    refine ⟨fun _ => top, Finset.mem_singleton_self _, fun _ => n, funext fun i => ?_⟩
    rw [Fin.eq_zero i, ← hval ω f hw p hp, hn]
    simp only [Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
      Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_mul]

end SlTwoModels

end GarsideBaxter
