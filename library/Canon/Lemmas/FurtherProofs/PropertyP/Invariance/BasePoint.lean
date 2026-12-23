/-
The linearised equation at a nearby connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathEquation

/-!
# Change of the connection

The deformation operator and the derivative of a perturbation at the connection `A + w`, with a
smooth form `w` of class `L²_1`, in terms of the maps at `A`.  So they depend continuously on `w`.

## Main results

* `FurtherProofs.PropertyP.deformationOperator_add`,
  `FurtherProofs.PropertyP.perturbationDeriv_add`,
  `FurtherProofs.PropertyP.perturbationForm_add`: the maps at `A + w`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w)

/-- A perturbation near the connection `A + w`. -/
theorem perturbationMap_add (P : Perturbation (I := I) e q)
    (K : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationMap P (hA.add hw.isConnection) hC ht hd K =
      perturbationMap P hA hC ht hd (J + K) - perturbationMap P hA hC ht hd J := by
  have hc := fun {A} (hA : IsConnection I q A) =>
    (contDiff_perturbationMap ht hA hC hd P).continuous
  refine congrFun (hd.equalizer (hc (hA.add hw.isConnection))
    (((hc hA).comp (continuous_const.add continuous_id)).sub continuous_const)
    (funext fun v => ?_)) K
  have hv := isSmoothJet_smoothJet v
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_perturbationMap (P := P) (hA.add hw.isConnection) hC ht hd hv,
    coeFn_perturbationMap (P := P) hA hC ht hd (hw.add hv),
    coeFn_perturbationMap (P := P) hA hC ht hd hw,
    Lp.coeFn_sub (perturbationMap P hA hC ht hd (J + smoothJet _ _ he v)).1
      (perturbationMap P hA hC ht hd J).1] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [Pi.sub_apply, h2, h3]
  simp only [variation, selfDualForm_sub, components_add, add_assoc]
  abel

/-- **The derivative of a perturbation at the connection `A + w`.** -/
theorem perturbationDeriv_add (P : Perturbation (I := I) e q) :
    perturbationDeriv P (hA.add hw.isConnection) hC ht hd 0 =
      perturbationDeriv P hA hC ht hd J := by
  refine (hasFDerivAt_perturbationMap (P := P) (hA.add hw.isConnection) hC ht hd 0).unique ?_
  rw [funext (perturbationMap_add ht hA hC hd hw P)]
  refine HasFDerivAt.sub_const _ ?_
  have h1 := (hasFDerivAt_perturbationMap (P := P) hA hC ht hd (J + 0)).comp 0
    ((hasFDerivAt_id (0 : TwistedJets (twistForm q) imaginaryForms he)).const_add J)
  rwa [add_zero, ContinuousLinearMap.comp_id] at h1

/-- The value of a perturbation at the connection `A + w`. -/
theorem perturbationForm_add {Q : Perturbation (I := I) e q} (hQ : frameVolume e Q.support ≠ ⊤) :
    perturbationForm (hA.add hw.isConnection) hQ =
      perturbationForm hA hQ + perturbationMap Q hA hC ht hd J := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [(memLp_perturbation (hA.add hw.isConnection) hQ).coeFn_toLp,
    (memLp_perturbation hA hQ).coeFn_toLp, coeFn_perturbationMap (P := Q) hA hC ht hd hw,
    Lp.coeFn_add (perturbationForm hA hQ).1 (perturbationMap Q hA hC ht hd J).1] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [Pi.add_apply, h3]
  refine Eq.trans ?_ (congrArg (· + variation Q A w x) h2.symm)
  rw [variation, selfDualForm_sub, add_sub_cancel]

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)

include hP in
/-- The derivatives of the perturbations of a path. -/
theorem perturbationDeriv_eq_add (t t' : Λ) (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv (P t') hA hC ht hd J = perturbationDeriv (P t) hA hC ht hd J +
      ∑ m, (c m t' - c m t) • perturbationDeriv (Q m) hA hC ht hd J := by
  refine (hasFDerivAt_perturbationMap (P := P t') hA hC ht hd J).unique ?_
  rw [funext (perturbationMap_eq_add ht hA hC hd (hP.toFun_eq t t'))]
  exact (hasFDerivAt_perturbationMap (P := P t) hA hC ht hd J).add (HasFDerivAt.fun_sum fun m _ =>
    (hasFDerivAt_perturbationMap (P := Q m) hA hC ht hd J).const_smul (c m t' - c m t))

variable [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- **The deformation operator at the connection `A + w`.** -/
theorem deformationOperator_add (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e)) :
    deformationOperator ht (hA.add hw.isConnection) hm' =
      deformationOperator ht hA hm + bracketMap hC ht J := by
  refine ContinuousLinearMap.ext fun K => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_deformationOperator ht (hA.add hw.isConnection) hm' K,
    coeFn_deformationOperator ht hA hm K, coeFn_bracketMap hC ht J K, hw.ae_eq,
    Lp.coeFn_add (deformationOperator ht hA hm K).1 (bracketMap hC ht J K).1] with x h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_ h5.symm)
  have h6 : (WithLp.toLp 2 fun i => (A + components w) i x : FormSpace) =
      (WithLp.toLp 2 fun i => A i x) + w x := rfl
  have h7 : deformationPotential he (A + components w) x =
      deformationPotential he A x + formBracket (w x) := by
    rw [deformationPotential_eq, deformationPotential_eq he A, h6, map_add, add_assoc]
  rw [Pi.add_apply, h2, h3, h4, h7, add_apply, add_assoc]

variable (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))

/-- The derivative of the equation with time at the connection `A + w` and the time `t + s`, in
terms of the jet of `w`. -/
def pathDerivNear (t : Λ) (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  (deformationOperator ht hA hm + bracketMap hC ht x.2 + (perturbationDeriv (P t) hA hC ht hd x.2 +
      ∑ m, (c m (t + x.1) - c m t) • perturbationDeriv (Q m) hA hC ht hd x.2)) ∘L .snd ℝ Λ _ +
    (∑ m, (fderiv ℝ (c m) (t + x.1)).smulRight (perturbationForm hA (hP.support_ne_top m) +
      perturbationMap (Q m) hA hC ht hd x.2)) ∘L .fst ℝ Λ _

/-- **The derivative at the connection `A + w`.** -/
theorem pathDeriv_add (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e))
    (t s : Λ) : pathDeriv hP ht (hA.add hw.isConnection) hC hd hm' (t + s) =
      pathDerivNear ht hA hC hd hP hm t (s, J) := by
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  rw [pathDeriv, pathDerivNear, sliceDeriv, map_zero, h0, add_zero, smul_zero, add_zero,
    deformationOperator_add ht hA hC hw hm hm', perturbationDeriv_add ht hA hC hd hw,
    perturbationDeriv_eq_add ht hA hC hd hP t]
  simp only [perturbationForm_add ht hA hC hd hw]

theorem continuous_pathDerivNear (t : Λ) : Continuous (pathDerivNear ht hA hC hd hP hm t) := by
  set X := TwistedJets (twistForm q) imaginaryForms he
  have hs : Continuous fun x : Λ × X => t + x.1 := continuous_const.add continuous_fst
  have h1 : Continuous fun x : Λ × X => bracketMap hC ht x.2 :=
    (bracketMap hC ht).continuous.comp continuous_snd
  have h2 : ∀ P, Continuous fun x : Λ × X => perturbationDeriv P hA hC ht hd x.2 := fun P =>
    (continuous_perturbationDeriv ht hA hC hd P).comp continuous_snd
  have h3 : ∀ m, Continuous fun x : Λ × X => (fderiv ℝ (c m) (t + x.1)).smulRight
      (perturbationForm hA (hP.support_ne_top m) + perturbationMap (Q m) hA hC ht hd x.2) :=
    fun m => ((ContinuousLinearMap.smulRightL ℝ Λ _).continuous.comp
      (((hP.contDiff m).continuous_fderiv one_ne_zero).comp hs)).clm_apply (continuous_const.add
        ((contDiff_perturbationMap ht hA hC hd (Q m)).continuous.comp continuous_snd))
  have h4 : Continuous fun x : Λ × X => deformationOperator ht hA hm + bracketMap hC ht x.2 +
      (perturbationDeriv (P t) hA hC ht hd x.2 +
        ∑ m, (c m (t + x.1) - c m t) • perturbationDeriv (Q m) hA hC ht hd x.2) :=
    (continuous_const.add h1).add ((h2 (P t)).add (continuous_finsetSum _ fun m _ =>
      (((hP.contDiff m).continuous.comp hs).sub continuous_const).smul (h2 (Q m))))
  exact (h4.clm_comp continuous_const).add
    ((continuous_finsetSum Finset.univ fun m _ => h3 m).clm_comp continuous_const)

end FurtherProofs.PropertyP
