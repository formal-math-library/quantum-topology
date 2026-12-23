/-
Jets on punctured strips under changes of variable that keep the weights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.StripMap

/-!
# Jets under a change of weighted strips

A holomorphic injection of the open strip that keeps two weights up to bounded factors carries the
stored jets of the one punctured strip to those of the other by the chain rule, boundedly in every
`L^p`.  The turn and its inverse are two such changes and undo each other.

## Main definitions

* `FloerTheory.RectangleSigns.IsWeightChange`: the changes.
* `FloerTheory.RectangleSigns.changeJets`: their action on jets.

## Main results

* `FloerTheory.RectangleSigns.changeJets_changeJets`: the chain rule.
* `FloerTheory.RectangleSigns.changeJets_eq_self`: the identity.
* `FloerTheory.RectangleSigns.isWeightChange_turnStrip`,
  `FloerTheory.RectangleSigns.isWeightChange_turnBack`: the turn and its inverse.
-/

open Complex Set MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured (scale unscale scale_spec measurable_scale ae_mem_interior)
open scoped Real ENNReal NNReal Topology

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A change of variable of the open strip that keeps the weights of `C` and `C'` up to bounded factors. -/
structure IsWeightChange (C C' : Finset ℝ) (T T' : ℂ → ℂ) : Prop where
  hasDerivAt : ∀ w ∈ complexStrip, HasDerivAt T (T' w) w
  mapsTo : MapsTo T complexStrip complexStrip
  injOn : InjOn T complexStrip
  measurable : Measurable T
  measurable_deriv : Measurable T'
  le_density : ∃ M : ℝ≥0, ∀ x ∈ interior strip,
    puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2 ≤
      M * puncturedDensity C x
  density_le : ∃ M : ℝ≥0, ∀ x ∈ interior strip, puncturedDensity C x ≤
    M * (puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2)

/-- The factor of the derivatives stored with their scales. -/
def changeFactor (C C' : Finset ℝ) (T T' : ℂ → ℂ) (x : ℝ × ℝ) : ℂ :=
  T' (equivRealProdCLM.symm x) * (scale C x * unscale C' (holoMap T x) : ℝ)

variable {C C' C'' : Finset ℝ} {T T' U U' Q Q' : ℂ → ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The change of variable of pairs is measurable. -/
theorem IsWeightChange.measurable_holoMap (h : IsWeightChange C C' T T') :
    Measurable (holoMap T) :=
  equivRealProdCLM.continuous.measurable.comp
    (h.measurable.comp equivRealProdCLM.symm.continuous.measurable)

/-- The factor is bounded. -/
theorem IsWeightChange.exists_norm_changeFactor_le (h : IsWeightChange C C' T T') :
    ∃ K : ℝ≥0, ∀ x ∈ interior strip, ‖changeFactor C C' T T' x‖ ≤ K := by
  obtain ⟨M, hM⟩ := h.le_density
  refine ⟨NNReal.sqrt M, fun x hx => ?_⟩
  have h0 : ∀ (D : Finset ℝ) (y : ℝ × ℝ), 0 < puncturedDensity D y := fun D y =>
    zero_lt_one.trans_le (one_le_puncturedDensity D y)
  rw [changeFactor, norm_mul, norm_real, norm_mul, Real.norm_of_nonneg (scale_spec C x).1.le,
    Real.norm_of_nonneg (show 0 ≤ unscale C' _ from Real.sqrt_nonneg _), scale, unscale, unscale,
    ← div_eq_inv_mul, mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.2 (h0 C x)), Real.coe_sqrt,
    ← Real.sqrt_mul M.coe_nonneg]
  nth_rewrite 1 [← Real.sqrt_sq (norm_nonneg (T' (equivRealProdCLM.symm x)))]
  rw [← Real.sqrt_mul (sq_nonneg _), mul_comm (‖_‖ ^ 2)]
  exact Real.sqrt_le_sqrt (hM x hx)

/-- The change carries one measure to at most a multiple of the other. -/
theorem IsWeightChange.exists_map_le (h : IsWeightChange C C' T T') :
    ∃ M : ℝ≥0, Measure.map (holoMap T) ((puncturedMeasure C).restrict (interior strip)) ≤
      (M : ℝ≥0∞) • puncturedMeasure C' :=
  h.density_le.imp fun _ hM => map_holoMap_le h.hasDerivAt h.mapsTo h.injOn hM

/-- The action on jets is a substitution. -/
theorem IsWeightChange.exists_isSubstitution (h : IsWeightChange C C' T T') :
    ∃ c B : ℝ≥0, IsSubstitution (puncturedMeasure C) (puncturedMeasure C') (interior strip)
      (holoMap T) (fun x => jetPull (V := V) 1 0 (changeFactor C C' T T' x)) c B := by
  obtain ⟨c, hc⟩ := h.exists_map_le
  obtain ⟨K, hK⟩ := h.exists_norm_changeFactor_le
  refine ⟨c, 1 + 2 * K, isOpen_interior.measurableSet, h.measurable_holoMap.aemeasurable, hc,
    (stronglyMeasurable_jetPull measurable_const (fun v => measurable_const)
      ((h.measurable_deriv.comp equivRealProdCLM.symm.continuous.measurable).mul
        (measurable_ofReal.comp ((measurable_scale C).1.mul
          ((measurable_scale C').2.comp h.measurable_holoMap))))).aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [← norm_toNNReal, Real.toNNReal_le_iff_le_coe]
  refine (norm_jetPull_le _ _ _).trans ?_
  have := hK x hx
  simp only [abs_one, one_mul, norm_zero, add_zero]
  push_cast
  linarith

/-- The jets of `C'` carried by the change to those of `C`. -/
def changeJets (h : IsWeightChange C C' T T') :
    Lp (V × V × V) p (puncturedMeasure C') →L[ℝ] Lp (V × V × V) p (puncturedMeasure C) :=
  substitution h.exists_isSubstitution.choose_spec.choose_spec

/-- Its values. -/
theorem coeFn_changeJets (h : IsWeightChange C C' T T')
    (η : Lp (V × V × V) p (puncturedMeasure C')) :
    changeJets h η =ᵐ[puncturedMeasure C]
      fun x => jetPull 1 0 (changeFactor C C' T T' x) (η (holoMap T x)) := by
  filter_upwards [coeFn_substitution h.exists_isSubstitution.choose_spec.choose_spec η, ae_mem_interior C] with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- An equality almost everywhere may be read at the changed points. -/
theorem IsWeightChange.ae_comp (h : IsWeightChange C C' T T') {β : Type*} {f g : ℝ × ℝ → β}
    (hfg : f =ᵐ[puncturedMeasure C'] g) :
    ∀ᵐ x ∂puncturedMeasure C, f (holoMap T x) = g (holoMap T x) := by
  obtain ⟨M, hM⟩ := h.exists_map_le
  have h1 : f =ᵐ[Measure.map (holoMap T) ((puncturedMeasure C).restrict (interior strip))] g :=
    (Measure.absolutelyContinuous_of_le_smul hM).ae_le hfg
  filter_upwards [ae_mem_interior C, (ae_restrict_iff' isOpen_interior.measurableSet).1
    (ae_eq_comp h.measurable_holoMap.aemeasurable h1)] with x hx h2
  exact h2 hx

/-- **The chain rule.** -/
theorem changeJets_changeJets (hT : IsWeightChange C C' T T') (hU : IsWeightChange C' C'' U U')
    (hQ : IsWeightChange C C'' Q Q') (he : EqOn Q (U ∘ T) complexStrip)
    (η : Lp (V × V × V) p (puncturedMeasure C'')) :
    changeJets hT (changeJets hU η) = changeJets hQ η := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeJets hT (changeJets hU η), coeFn_changeJets hQ η,
    hT.ae_comp (coeFn_changeJets hU η), ae_mem_interior C] with x h₁ h₂ h₃ hx
  have hz := mem_interior_strip_iff.1 hx
  have hp : holoMap Q x = holoMap U (holoMap T x) := by
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [he hz, Function.comp_apply]
  have hd : Q' (equivRealProdCLM.symm x) =
      U' (T (equivRealProdCLM.symm x)) * T' (equivRealProdCLM.symm x) :=
    (hQ.hasDerivAt _ hz).unique (((hU.hasDerivAt _ (hT.mapsTo hz)).comp _
      (hT.hasDerivAt _ hz)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) he))
  rw [h₁, h₂, h₃, ← ContinuousLinearMap.comp_apply, jetPull_comp, hp]
  rw [one_mul, smul_zero, ContinuousLinearMap.zero_comp, smul_zero, add_zero]
  congr 2
  simp only [changeFactor, holoMap, ContinuousLinearEquiv.symm_apply_apply, hd, he hz,
    Function.comp_apply]
  set y := equivRealProdCLM (T (equivRealProdCLM.symm x))
  have hσ : (scale C' y : ℂ) * unscale C' y = 1 := by exact_mod_cast (scale_spec C' y).2.2
  push_cast
  linear_combination (T' (equivRealProdCLM.symm x) * U' (T (equivRealProdCLM.symm x)) *
    (scale C x : ℂ) * (unscale C'' (equivRealProdCLM (U (T (equivRealProdCLM.symm x)))) : ℂ)) * hσ

/-- A change that is the identity on the open strip acts by the identity. -/
theorem changeJets_eq_self (hQ : IsWeightChange C C Q Q') (he : EqOn Q id complexStrip)
    (η : Lp (V × V × V) p (puncturedMeasure C)) : changeJets hQ η = η := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeJets hQ η, ae_mem_interior C] with x h₁ hx
  have hz := mem_interior_strip_iff.1 hx
  have hd : Q' (equivRealProdCLM.symm x) = 1 := (hQ.hasDerivAt _ hz).unique
    ((hasDerivAt_id _).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) he))
  have hp : holoMap Q x = x := by
    rw [holoMap, he hz, id, ContinuousLinearEquiv.apply_symm_apply]
  rw [h₁, hp, changeFactor, hp, hd, (scale_spec C x).2.2]
  simp

/-- The identity keeps every weight. -/
theorem isWeightChange_id (C : Finset ℝ) : IsWeightChange C C id fun _ => 1 where
  hasDerivAt w _ := hasDerivAt_id w
  mapsTo := mapsTo_id _
  injOn := injOn_id _
  measurable := measurable_id
  measurable_deriv := measurable_const
  le_density := ⟨1, fun x _ => by simp [holoMap]⟩
  density_le := ⟨1, fun x _ => by simp [holoMap]⟩

/-- Changes compose. -/
theorem IsWeightChange.comp (hT : IsWeightChange C C' T T') (hU : IsWeightChange C' C'' U U') :
    IsWeightChange C C'' (U ∘ T) fun z => U' (T z) * T' z where
  hasDerivAt w hw := (hU.hasDerivAt _ (hT.mapsTo hw)).comp w (hT.hasDerivAt w hw)
  mapsTo := hU.mapsTo.comp hT.mapsTo
  injOn := hU.injOn.comp hT.injOn hT.mapsTo
  measurable := hU.measurable.comp hT.measurable
  measurable_deriv := (hU.measurable_deriv.comp hT.measurable).mul hT.measurable_deriv
  le_density := by
    obtain ⟨M, hM⟩ := hT.le_density
    obtain ⟨N, hN⟩ := hU.le_density
    refine ⟨N * M, fun x hx => ?_⟩
    have hx' : holoMap T x ∈ interior strip := by
      rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact hT.mapsTo (mem_interior_strip_iff.1 hx)
    have h₁ := mul_le_mul_of_nonneg_right (hN _ hx')
      (sq_nonneg ‖T' (equivRealProdCLM.symm x)‖)
    have h₂ := mul_le_mul_of_nonneg_left (hM x hx) N.coe_nonneg
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply, norm_mul,
      mul_pow, NNReal.coe_mul] at h₁ h₂ ⊢
    linarith
  density_le := by
    obtain ⟨M, hM⟩ := hT.density_le
    obtain ⟨N, hN⟩ := hU.density_le
    refine ⟨M * N, fun x hx => ?_⟩
    have hx' : holoMap T x ∈ interior strip := by
      rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact hT.mapsTo (mem_interior_strip_iff.1 hx)
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hN _ hx')
      (sq_nonneg ‖T' (equivRealProdCLM.symm x)‖)) M.coe_nonneg
    have h₂ := hM x hx
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply, norm_mul,
      mul_pow, NNReal.coe_mul] at h₁ h₂ ⊢
    linarith

/-- The inverse coordinate at a puncture and the coordinate are measurable. -/
theorem measurable_cornerInv_cornerMap (c : ℝ) :
    Measurable (cornerInv c) ∧ Measurable (cornerMap c) ∧ Measurable (cornerDeriv c) := by
  have he : Measurable (cornerExp c) :=
    (show Continuous (cornerExp c) by unfold cornerExp; fun_prop).measurable
  exact ⟨measurable_const.add ((measurable_log.comp (measurable_const.sub
      (show Continuous fun w : ℂ => cexp (-(π * I * w)) by fun_prop).measurable)).div_const _),
    measurable_const.add (measurable_const.mul (measurable_log.comp (he.sub measurable_const))),
    he.div (measurable_const.sub he)⟩

variable {k : ℝ}

/-- **The turn keeps the weights.** -/
theorem isWeightChange_turnStrip (hk : 0 < k) :
    IsWeightChange ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) where
  hasDerivAt _ := hasDerivAt_turnStrip
  mapsTo := mapsTo_turnStrip
  injOn := turnBack_turnStrip.injOn
  measurable := (measurable_cornerInv_cornerMap 0).1.comp
    (show Continuous fun z : ℂ => z - k * I by fun_prop).measurable
  measurable_deriv := (measurable_const.add (measurable_cornerInv_cornerMap k).2.2).neg
  le_density := ⟨5, fun _ hx => by simpa using (density_turn_le hk hx).1⟩
  density_le := ⟨5, fun _ hx => by simpa using (density_turn_le hk hx).2⟩

/-- **So does its inverse.** -/
theorem isWeightChange_turnBack (hk : 0 < k) :
    IsWeightChange ({0, dualHeight k} : Finset ℝ) {0, k} (turnBack k) (cornerDeriv 0) where
  hasDerivAt _ := hasDerivAt_turnBack
  mapsTo := mapsTo_turnBack
  injOn := turnStrip_turnBack.injOn
  measurable := (measurable_cornerInv_cornerMap 0).2.1.add_const _
  measurable_deriv := (measurable_cornerInv_cornerMap 0).2.2
  le_density := ⟨5, fun _ hy => by simpa using (density_turnBack_le hk hy).1⟩
  density_le := ⟨5, fun _ hy => by simpa using (density_turnBack_le hk hy).2⟩

end FloerTheory.RectangleSigns

end
