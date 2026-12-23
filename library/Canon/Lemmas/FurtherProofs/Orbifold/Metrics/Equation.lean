/-
The equation of anti-self-duality for a family of metrics on an orbifold, on forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.BoundedMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureMap

/-!
# The equation for a family of metrics

Let the metrics of a smooth family on an orbifold be equal to the given one off a compact set.  Then
the equation of anti-self-duality for these metrics differs from that for the given one by a smooth
map of the parameter and of one-forms of class `L²_1` with values in `L²`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_contDiff_equation`: the map.
* `FurtherProofs.Orbifold.Family.exists_equationPart`: the same for a family of metrics and
  perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginary imaginaryPart toForm toForm_imaginaryPart)

/-- The coefficients of the self-dual part of a two-form in other frames. -/
private def coefficient (R : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 3) (k l : Fin 4) : ℝ :=
  R 0 k * R m.succ l + R (m + 1).succ k * R (m + 2).succ l

/-- One component of the values of the equation. -/
private def valueMap (m : Fin 3) : ℍ[ℝ] →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) m.succ

private theorem toForm_valueMap (m : Fin 3) {q : ℍ[ℝ]} (hq : q.re = 0) :
    toForm (valueMap m q) = WithLp.toLp 2 (Pi.single m.succ q) :=
  toForm_imaginaryPart fun i => by
    by_cases h : i = m.succ
    · subst h
      simpa using hq
    · simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X}

private theorem selfDualCurvature_eq_sum (m : Fin 3) : F.selfDualCurvature A m x =
    ∑ k, ∑ l, coefficient 1 m k l • F.curvature A k l x := by
  simp [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, coefficient, add_smul,
    Finset.sum_add_distrib, Matrix.one_apply]

variable [I.Boundaryless]

/-- The self-dual part of the curvature for another metric. -/
private theorem selfDualCurvature_stretch (G : T.Stretch) (hA : F.forms.IsSmoothAt A x)
    (m : Fin 3) : (F.stretch G).selfDualCurvature (G.components A) m x =
      ∑ k, ∑ l, coefficient (G.toFun x) m k l • F.curvature A k l x := by
  simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, F.curvature_stretch G hA,
    PropertyP.rotated, coefficient, add_smul, Finset.sum_add_distrib]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {G : Λ → T.Stretch}
  {K : Set X} {C : ℝ≥0}

/-- **The equation for the metrics of a family** on one-forms of class `L²_1`, less that for the
given metric, is a smooth map. -/
theorem MetricFrame.IsSmoothFamily.exists_contDiff_equation (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ m : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume, ContDiff ℝ ∞ m ∧
      ∀ (s : Λ) (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4),
        F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume, toForm (m (s, J) x) =
          F.theory.equation (G s) (A + fun y => toForm (w y)) x -
            PropertyP.selfDualForm (F.selfDualCurvature (A + fun y => toForm (w y))) x := by
  choose c hc hc' using F.exists_contDiff_curvature hA hC hK
  choose u hu hu' using hG.exists_contDiff_mul (μ := T.volume) hK h
  let ψ (i : Fin 3) (k l : Fin 4) (s : Λ) : Lp ℝ ∞ T.volume :=
    u 0 i.succ k l s + u (i + 1).succ (i + 2).succ k l s
  let M' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).holderL T.volume ∞ 2 2
  refine ⟨fun z => ∑ i, (valueMap i).compLpL 2 T.volume (∑ k, ∑ l, M' (ψ i k l z.1) (c k l z.2)),
    ?_, fun s J w hJ => ?_⟩
  · refine ContDiff.sum fun i _ => (ContinuousLinearMap.contDiff _).comp (ContDiff.sum fun k _ =>
      ContDiff.sum fun l _ => (M'.contDiff.comp (((hu _ _ _ _).add (hu _ _ _ _)).comp
        contDiff_fst)).clm_apply ((hc k l).comp contDiff_snd))
  · have hB : F.IsConnection (A + fun y => toForm (w y)) :=
      hA.add (QuaternionBundle.isConnection_toForm hJ.isSmooth)
    set B := A + fun y => toForm (w y)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
        (valueMap i).compLpL 2 T.volume (∑ k, ∑ l, M' (ψ i k l s) (c k l J)),
      eventually_all.2 fun i => (valueMap i).coeFn_compLpL (μ := T.volume) (p := 2)
        (∑ k, ∑ l, M' (ψ i k l s) (c k l J)),
      eventually_all.2 fun i => Lp.coeFn_finsetSum Finset.univ fun k =>
        ∑ l, M' (ψ i k l s) (c k l J),
      eventually_all.2 fun i => eventually_all.2 fun k => Lp.coeFn_finsetSum Finset.univ fun l =>
        M' (ψ i k l s) (c k l J),
      eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l =>
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).coeFn_holder (r := 2)
          (ψ i k l s) (c k l J),
      eventually_all.2 fun i : Fin 3 => eventually_all.2 fun k => eventually_all.2 fun l =>
        Lp.coeFn_add (u 0 i.succ k l s) (u (i + 1).succ (i + 2).succ k l s),
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
        eventually_all.2 fun l => hu' i j k l s,
      eventually_all.2 fun k => eventually_all.2 fun l => hc' k l J w hJ]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    have e1 (i k l) : M' (ψ i k l s) (c k l J) x =
        (coefficient ((G s).toFun x) i k l - coefficient 1 i k l) • F.curvature B k l x := by
      have e2 : ψ i k l s x = coefficient ((G s).toFun x) i k l - coefficient 1 i k l := by
        refine (h6 i k l).trans ?_
        rw [Pi.add_apply, h7, h7, coefficient, coefficient]
        ring
      refine (h5 i k l).trans ?_
      rw [ContinuousLinearMap.lsmul_apply, e2]
      by_cases hx : x ∈ K
      · exact congrArg _ (h8 k l hx)
      · rw [h s x hx, sub_self, zero_smul, zero_smul]
    set S : Fin 3 → ℍ[ℝ] := fun i => ∑ k, ∑ l,
      (coefficient ((G s).toFun x) i k l - coefficient 1 i k l) • F.curvature B k l x with hS
    have e3 (i) : (F.stretch (G s)).selfDualCurvature ((G s).components B) i x -
        F.selfDualCurvature B i x = S i := by
      rw [selfDualCurvature_stretch _ (hB.1.isSmoothAt x), selfDualCurvature_eq_sum]
      simp only [hS, sub_smul, Finset.sum_sub_distrib]
    have e4 (i) : S i ∈ imaginary := sum_mem fun k _ => sum_mem fun l _ =>
      imaginary.smul_mem _ (QuaternionBundle.re_curvature hB.2 (hB.1.isDiffAt x) k l)
    have e5 (i) : (∑ k, ∑ l, M' (ψ i k l s) (c k l J) : Lp ℍ[ℝ] 2 T.volume) x = S i := by
      rw [h3, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [h4, Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ => e1 i k l
    have e6 : toForm ((∑ i, (valueMap i).compLpL 2 T.volume (∑ k, ∑ l, M' (ψ i k l s) (c k l J)) :
        Lp (ImaginaryForm 4) 2 T.volume) x) = ∑ i, WithLp.toLp 2 (Pi.single i.succ (S i)) := by
      rw [h1, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => (congrArg toForm ((h2 i).trans
        (congrArg _ (e5 i)))).trans (toForm_valueMap i (e4 i))
    refine e6.trans (PiLp.ext fun j => ?_)
    rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · refine (Finset.sum_eq_zero fun i _ => ?_).trans (sub_self (0 : ℍ[ℝ])).symm
      show (Pi.single i.succ (S i) : Fin 4 → ℍ[ℝ]) 0 = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm (S i)
    · refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_).trans ?_
      · show (Pi.single i.succ (S i) : Fin 4 → ℍ[ℝ]) j.succ = 0
        rw [Pi.single_apply, if_neg fun h => hi (Fin.succ_injective _ h.symm)]
      · show (Pi.single j.succ (S j) : Fin 4 → ℍ[ℝ]) j.succ = _
        rw [Pi.single_eq_same]
        exact (e3 j).symm

/-- The equation for the metrics of a family of metrics and perturbations. -/
theorem Family.exists_equationPart (P : Family F Λ) (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ m : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume, ContDiff ℝ ∞ m ∧
      ∀ (l : Λ) (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4),
        F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume, toForm (m (l, J) x) =
          F.theory.equation (P.metric l) (A + fun y => toForm (w y)) x - WithLp.toLp 2
            (Fin.cons 0 fun i => F.selfDualCurvature (A + fun y => toForm (w y)) i x) :=
  P.isSmoothFamily_metric.exists_contDiff_equation P.isCompact_core (fun l _ => P.metric_eq_one l)
    hA hC

end FurtherProofs.Orbifold
