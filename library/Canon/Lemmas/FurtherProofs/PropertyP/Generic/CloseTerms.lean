/-
Perturbations which differ by small terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms

/-!
# Perturbations which are close to each other

The distance of two perturbations is measured at each point, in `L²`, and by their derivatives as
operators on `L²`.  Small multiples of terms on sets of finite volume do not change it much.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.IsClose P P₀ c`

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsClose.eventually_addTerms`: further terms.
* `FurtherProofs.PropertyP.Perturbation.norm_perturbationDeriv_le_of_forall`,
  `FurtherProofs.PropertyP.Perturbation.IsClose.norm_perturbationDeriv_sub_le`: the derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The perturbations `P` and `P₀` differ by at most `c` at each point, in `L²`, and in their
derivatives as operators on `L²`. -/
structure IsClose (P P₀ : Perturbation (I := I) e q) (c : ℝ≥0) : Prop where
  enorm_le {A : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A →
    ‖selfDualForm (P.toFun A - P₀.toFun A) x‖ₑ ≤ c
  eLpNorm_le {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A →
    eLpNorm (selfDualForm (P.toFun A - P₀.toFun A)) 2 (frameVolume e) ≤ c
  eLpNorm_deriv_le {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace} : IsConnection I q A →
    IsConnection I q (components w) →
      eLpNorm (selfDualForm (P.deriv A (components w) - P₀.deriv A (components w))) 2
        (frameVolume e) ≤ c * eLpNorm w 2 (frameVolume e)

variable {P P₀ R : Perturbation (I := I) e q} {c c' K : ℝ≥0}

theorem IsClose.refl (P : Perturbation (I := I) e q) : P.IsClose P 0 where
  enorm_le x _ := by rw [sub_self, selfDualForm_zero, enorm_zero, ENNReal.coe_zero]
  eLpNorm_le _ := by
    rw [sub_self, show selfDualForm (0 : Fin 3 → M → ℍ[ℝ]) = 0 from funext selfDualForm_zero,
      eLpNorm_zero, ENNReal.coe_zero]
  eLpNorm_deriv_le _ _ := by
    rw [sub_self, show selfDualForm (0 : Fin 3 → M → ℍ[ℝ]) = 0 from funext selfDualForm_zero,
      eLpNorm_zero]
    exact zero_le

theorem IsClose.mono (h : P.IsClose P₀ c) (hc : c ≤ c') : P.IsClose P₀ c' where
  enorm_le x hA := (h.enorm_le x hA).trans (ENNReal.coe_le_coe.2 hc)
  eLpNorm_le hA := (h.eLpNorm_le hA).trans (ENNReal.coe_le_coe.2 hc)
  eLpNorm_deriv_le hA hw := (h.eLpNorm_deriv_le hA hw).trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 hc) _)

/-- The size of a term on a set of finite volume. -/
theorem exists_isClose_zero (hR : frameVolume e R.support ≠ ⊤) : ∃ K, R.IsClose 0 K := by
  set S := toMeasurable (frameVolume e) R.support
  have h1 : MemLp (S.indicator fun _ => (R.bound : ℝ)) 2 (frameVolume e) :=
    memLp_indicator_const 2 (measurableSet_toMeasurable _ _) _
      (Or.inr (by rwa [measure_toMeasurable]))
  have h2 : ∀ {A : Fin 4 → M → ℍ[ℝ]} (x : M), IsConnection I q A →
      ‖selfDualForm (R.toFun A - (0 : Perturbation (I := I) e q).toFun A) x‖ₑ ≤ R.bound :=
    fun {A} x hA => by
      rw [zero_toFun, sub_zero]
      exact (enorm_selfDualForm_le (R.toFun A) x).trans (R.formSize_le x hA)
  refine ⟨R.bound + (eLpNorm (S.indicator fun _ => (R.bound : ℝ)) 2 (frameVolume e)).toNNReal +
    4 * R.majorant.bound, ⟨fun x hA => (h2 x hA).trans ?_, fun {A} hA => ?_, fun {A w} hA hw => ?_⟩⟩
  · exact ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)
  · refine (eLpNorm_mono_enorm fun x => ?_).trans (?_ : eLpNorm (S.indicator fun _ =>
      (R.bound : ℝ)) 2 (frameVolume e) ≤ _)
    · by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact (h2 x hA).trans_eq (by simp)
      · have h3 : ∀ i, R.toFun A i x = 0 := fun i =>
          R.eq_zero i fun h => hx (subset_toMeasurable _ _ h)
        have h4 : selfDualForm (R.toFun A) x = 0 := by
          ext i : 1
          exact Fin.cases rfl h3 i
        rw [zero_toFun, sub_zero, h4, enorm_zero]
        exact zero_le
    · rw [← ENNReal.coe_toNNReal h1.2.ne]
      exact ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)
  · have h3 : R.deriv A (components w) - (0 : Perturbation (I := I) e q).deriv A (components w) =
      R.deriv A (components w) := sub_zero _
    have h4 : Measurable (formSize (components w)) :=
      (continuous_finsetSum _ fun i _ => (hw i).1.continuous.enorm).measurable
    rw [h3]
    calc eLpNorm (selfDualForm (R.deriv A (components w))) 2 (frameVolume e)
        ≤ eLpNorm (R.majorant.toFun (formSize (components w))) 2 (frameVolume e) :=
          eLpNorm_mono_enorm fun x => (enorm_selfDualForm_le _ x).trans
            ((R.formSize_deriv_le x hA hw).trans_eq (enorm_eq_self _).symm)
      _ ≤ R.majorant.bound * (4 * eLpNorm w 2 (frameVolume e)) :=
          (R.majorant.eLpNorm_le h4 one_le_two).trans
            (mul_le_mul_right (eLpNorm_formSize_le w 2 _) _)
      _ ≤ _ := by
          rw [← mul_assoc, mul_comm (R.majorant.bound : ℝ≥0∞)]
          refine mul_le_mul_left ?_ _
          push_cast
          exact le_add_self

/-- A multiple of a further term. -/
theorem IsClose.smul_add (h : P.IsClose P₀ c) (hR : R.IsClose 0 K) (b : ℝ) :
    (b • R + P).IsClose P₀ (‖b‖₊ * K + c) := by
  have h1 : ∀ (f g k : Fin 3 → M → ℍ[ℝ]), selfDualForm (b • f + g - k) =
      b • selfDualForm (f - 0) + selfDualForm (g - k) := fun f g k => funext fun x => by
    rw [add_sub_assoc, selfDualForm_add, selfDualForm_smul, sub_zero]
    rfl
  have h2 : ∀ {f g : Fin 3 → M → ℍ[ℝ]}, (∀ i, Continuous (f i)) → (∀ i, Continuous (g i)) →
      AEStronglyMeasurable (selfDualForm (f - g)) (frameVolume e) := fun hf hg =>
    (continuous_selfDualForm fun i => (hf i).sub (hg i)).aestronglyMeasurable
  have h3 : ∀ (P : Perturbation (I := I) e q) {A} (hA : IsConnection I q A) i,
    Continuous (P.toFun A i) := fun P A hA i => (P.contMDiff i hA).continuous
  have h4 : ∀ (P : Perturbation (I := I) e q) {A a} (hA : IsConnection I q A)
    (ha : IsConnection I q a) i, Continuous (P.deriv A a i) :=
    fun P A a hA ha i => (P.contMDiff_deriv i hA ha).continuous
  refine ⟨fun {A} x hA => ?_, fun {A} hA => ?_, fun {A w} hA hw => ?_⟩
  · rw [add_toFun, smul_toFun, h1]
    refine (enorm_add_le _ _).trans ?_
    rw [Pi.smul_apply, enorm_smul]
    push_cast
    exact add_le_add (mul_le_mul_right (hR.enorm_le x hA) _) (h.enorm_le x hA)
  · rw [add_toFun, smul_toFun, h1]
    refine (eLpNorm_add_le ((h2 (h3 R hA) fun _ => continuous_const).const_smul b)
      (h2 (h3 P hA) (h3 P₀ hA)) one_le_two).trans ?_
    rw [eLpNorm_const_smul]
    push_cast
    exact add_le_add (mul_le_mul_right (hR.eLpNorm_le hA) _) (h.eLpNorm_le hA)
  · rw [add_deriv, smul_deriv, h1]
    refine (eLpNorm_add_le ((h2 (h4 R hA hw) fun _ => continuous_const).const_smul b)
      (h2 (h4 P hA hw) (h4 P₀ hA hw)) one_le_two).trans ?_
    rw [eLpNorm_const_smul]
    push_cast
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_right (hR.eLpNorm_deriv_le hA hw) _) (h.eLpNorm_deriv_le hA hw)

/-- **Small multiples of further terms.** -/
theorem IsClose.eventually_addTerms {κ : Type*} [Fintype κ] {R : κ → Perturbation (I := I) e q}
    (h : P.IsClose P₀ c) (hc : c < c') (hR : ∀ m, frameVolume e (R m).support ≠ ⊤) :
    ∀ᶠ b in 𝓝 (0 : κ → ℝ), (P.addTerms R b).IsClose P₀ c' := by
  choose K hK using fun m => exists_isClose_zero (hR m)
  have h1 : ∀ b : κ → ℝ, (P.addTerms R b).IsClose P₀ (∑ m, ‖b m‖₊ * K m + c) := fun b => by
    have h2 : ∀ l : List κ, (l.foldr (fun m P' => b m • R m + P') P).IsClose P₀
        ((l.map fun m => ‖b m‖₊ * K m).sum + c) := fun l => by
      induction l with
      | nil => simpa using h
      | cons m l ih =>
        rw [List.map_cons, List.sum_cons, add_assoc]
        exact ih.smul_add (hK m) (b m)
    rw [← Finset.sum_map_toList]
    exact h2 _
  have h2 : Tendsto (fun b : κ → ℝ => ∑ m, ‖b m‖₊ * K m + c) (𝓝 0) (𝓝 c) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h2.eventually_lt_const hc] with b hb
  exact (h1 b).mono hb.le

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

include hd in
/-- Bounds of operators on smooth forms. -/
private theorem norm_le_of_forall_smoothJet
    {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {g : (M → FormSpace) → M → FormSpace}
    (hT : ∀ w, (T (smoothJet _ _ he w)).1 =ᵐ[frameVolume e] g w.1)
    (hg : ∀ w, IsConnection I q (components w) →
      eLpNorm (g w) 2 (frameVolume e) ≤ c * eLpNorm w 2 (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖T J‖ ≤ c * ‖twistedValue (twistForm q) imaginaryForms he J‖ := by
  refine hd.induction_on (p := fun J => ‖T J‖ ≤ c * ‖twistedValue _ _ he J‖) J
    (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
  have hw := isSmoothJet_smoothJet w
  have h1 : (twistedValue _ _ he (smoothJet _ _ he w)).1 =ᵐ[frameVolume e] w.1 := by
    filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet _ _ he w).1, hw.ae_eq] with x h2 h3
    exact h2.trans (congrArg Prod.fst h3)
  set Y := twistedValue _ _ he (smoothJet _ _ he w)
  have h2 : eLpNorm (T (smoothJet _ _ he w)).1 2 (frameVolume e) ≤
      c * eLpNorm Y.1 2 (frameVolume e) := by
    rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae (hT w)]
    exact hg _ hw.isConnection
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h2
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, ← Lp.norm_def] at h3

include hA in
/-- The derivative of a perturbation at a smooth form. -/
private theorem coeFn_perturbationDeriv_smoothJet (P : Perturbation (I := I) e q)
    (w : smoothTwisted (twistForm q) imaginaryForms he) :
    (perturbationDeriv P hA hC ht hd 0 (smoothJet _ _ he w)).1 =ᵐ[frameVolume e]
      selfDualForm (P.deriv A (components w.1)) := by
  have h1 := coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) (isSmoothJet_smoothJet w)
  rwa [variationDeriv, show A + components (0 : M → FormSpace) = A from add_zero A] at h1

/-- **The derivative of a perturbation** as an operator on `L²`. -/
theorem norm_perturbationDeriv_le_of_forall
    (h : ∀ w, IsConnection I q (components w) → eLpNorm (selfDualForm (P.deriv A (components w))) 2
      (frameVolume e) ≤ c * eLpNorm w 2 (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd 0 J‖ ≤
      c * ‖twistedValue (twistForm q) imaginaryForms he J‖ :=
  norm_le_of_forall_smoothJet hd (g := fun w => selfDualForm (P.deriv A (components w)))
    (coeFn_perturbationDeriv_smoothJet hA hC ht hd P) h J

/-- **The derivatives of perturbations which are close to each other.** -/
theorem IsClose.norm_perturbationDeriv_sub_le (h : P.IsClose P₀ c)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd 0 J - perturbationDeriv P₀ hA hC ht hd 0 J‖ ≤
      c * ‖twistedValue (twistForm q) imaginaryForms he J‖ := by
  refine norm_le_of_forall_smoothJet hd
    (T := perturbationDeriv P hA hC ht hd 0 - perturbationDeriv P₀ hA hC ht hd 0)
    (g := fun w => selfDualForm (P.deriv A (components w) - P₀.deriv A (components w)))
    (fun w => ?_) (fun w hw => h.eLpNorm_deriv_le hA hw) J
  filter_upwards [coeFn_perturbationDeriv_smoothJet hA hC ht hd P w,
    coeFn_perturbationDeriv_smoothJet hA hC ht hd P₀ w,
    Lp.coeFn_sub (perturbationDeriv P hA hC ht hd 0 (smoothJet _ _ he w)).1
      (perturbationDeriv P₀ hA hC ht hd 0 (smoothJet _ _ he w)).1] with x h1 h2 h3
  exact h3.trans ((congrArg₂ (· - ·) h1 h2).trans (selfDualForm_sub _ _ x).symm)

end FurtherProofs.PropertyP.Perturbation
