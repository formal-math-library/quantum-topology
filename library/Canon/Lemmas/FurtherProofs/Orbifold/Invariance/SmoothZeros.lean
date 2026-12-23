/-
Small zeros of the equation with gauge fixing are solutions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.RoughZero
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff

/-!
# Solutions from zeros over orbifolds

Near a bounded connection the equation of a family together with the gauge fixing is a map on the
parameters and the one-forms of class `L²_1`.  On an orbifold with cylindrical ends its small zeros
are smooth and bounded.  So they are solutions of the equation.

## Main results

* `FurtherProofs.Orbifold.Problem.IsSliceMap.exists_isSolution`: the solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm scalarPart toForm zeroRadius)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Problem.IsSliceMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ} {Ξ : κ → T.End I'}
  {F' : ∀ k, MetricBundle (Ξ k).frame ℍ[ℝ]} {l₀ l : Λ} {A : M → FormSpace}
  {S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ} {Q : Perturbation F}
  {K : Set M} {C D L C' : ℝ≥0}

/-- **Small zeros are solutions.** -/
theorem exists_isSolution [T2Space M] (hS : P.IsSliceMap (l₀, A) S) (hA : F.theory.IsField A)
    (hQ : Q.toFun = P.term (l₀ + l)) (hK : IsCompact K) (h₀ : ∀ x ∉ K, (P.metric l₀).toFun x = 1)
    (h₁ : ∀ x ∉ K, (P.metric (l₀ + l)).toFun x = 1) (hτ : IsEndSystem τ Ξ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Ξ k).map)
    (hY : MetricBundle.IsJetField F.forms (F.stretch (P.metric (l₀ + l))).forms
      ((P.metric (l₀ + l)).componentMap ℍ[ℝ]) D)
    (hZ : MetricBundle.IsJetField (F.stretch (P.metric (l₀ + l))).forms F.forms
      ((P.metric (l₀ + l)).inv.componentMap ℍ[ℝ]) D)
    (hC : (F.stretch (P.metric (l₀ + l))).IsSliceBound ((P.metric (l₀ + l)).components A) C)
    (hL : Q.IntertwinesUpTo L) (hLC : D * (L * (D * D)) ≤ C)
    (hPA : D * eLpNorm (P.equation (l₀ + l, A)) 2 T.volume ≤ zeroRadius C)
    (hC' : F.imaginaryForms.IsEmbedded C') {J : F.imaginaryForms.jets}
    (hJ : 4 * D ^ 2 * ‖J‖ ≤ zeroRadius C) (h0 : S (l, J) = 0) :
    ∃ w, F.imaginaryForms.IsJet J.1 w ∧ P.IsSolution (l₀ + l, A + fun x => toForm (w x)) ∧
      F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) = 0 := by
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  obtain ⟨w, hw⟩ := hC.exists_isJet_of_equation hK h₁ hY hZ hL hLC hχ hτ.isExhaustion hA.1
    (by rw [hQ]; exact hPA) h₀ hC' (R := fun J => (S (l, J)).1)
    (continuous_fst.comp (hS.continuous.comp (Continuous.prodMk_right l))).continuousAt
    (fun J w hw => by rw [hQ]; exact (hS.apply_eq l hw).1) (congrArg Prod.fst h0) hJ
  have ha := QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth
  have hB := hA.1.add ha
  set B := A + fun x => toForm (w x)
  obtain ⟨h1, h2⟩ := hS.apply_eq l hw
  have h3 : ∀ᵐ x ∂T.volume, P.equation (l₀ + l, B) x +
      F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) x = 0 := by
    filter_upwards [h1, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h h'
    have h0' := congrArg (fun p : Lp (ImaginaryForm 4) 2 T.volume × Φ => p.1 x) h0
    exact h.symm.trans ((congrArg toForm (h0'.trans h')).trans (map_zero _))
  have h4 (x : M) : P.equation (l₀ + l, B) x 0 = 0 := by
    show (0 : ℍ[ℝ]) + P.term (l₀ + l) B x 0 = 0
    rw [← hQ, Q.apply_zero x hB, add_zero]
  have hfix : F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) = 0 :=
    QuaternionBundle.fixing_eq_zero_of_ae hA.1 ha (h3.mono fun x hx => PiLp.ext fun i => by
      refine Fin.cases ?_ (fun i => rfl) i
      have h5 := congrArg (fun a : FormSpace => a 0) hx
      exact (zero_add _).symm.trans ((congrArg (· + _) (h4 x).symm).trans h5))
  have heq : P.equation (l₀ + l, B) = 0 := by
    have hB' := (F.isConnection_components (P.metric (l₀ + l))).2 hB
    have h5 : (F.stretch (P.metric (l₀ + l))).values.IsSmooth (P.equation (l₀ + l, B)) := by
      have h6 := MetricBundle.IsSmooth.add
        ((F.stretch (P.metric (l₀ + l))).isSmooth_selfDualCurvature hB'.1)
        ((Q.stretch hK h₁).isSmooth hB')
      rwa [Q.stretch_toFun, hQ] at h6
    have h6 := (h5.continuous_norm.ae_eq_iff_eq (g := fun _ => 0) T.volume continuous_const).1
      (h3.mono fun x hx => by
        rw [hfix] at hx
        exact norm_eq_zero.2 ((add_zero _).symm.trans hx))
    exact funext fun x => norm_eq_zero.1 (congrFun h6 x)
  have hbound : ∃ b, ∀ x, ‖toForm (w x)‖ ≤ b := by
    refine QuaternionBundle.exists_norm_le_of_equation (P := Q) hτ hF hK h₁ hA ?_ ha ?_
      fun x hx => ?_
    · refine ⟨∑ _ : Fin 4, (C : ℝ), fun x => (PropertyP.norm_le_sum_norm _).trans
        (Finset.sum_le_sum fun i _ => ?_)⟩
      exact Fin.cases (norm_zero.trans_le C.coe_nonneg) (fun i => hC.curvature_le i x) i
    · have h5 : eLpNorm (fun x => toForm (w x)) 4 T.volume =
          eLpNorm (F.imaginaryForms.jetValue J) 4 T.volume :=
        eLpNorm_congr_norm_ae (hw.fst_ae_eq.mono fun x hx =>
          (toForm.norm_map _).trans (congrArg norm hx).symm)
      exact ⟨ha.1.stronglyMeasurable.aestronglyMeasurable, h5.trans_lt ((hC' J).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))⟩
    · have h5 {G : T.Stretch} (hG : ∀ x ∉ K, G.toFun x = 1) :
          F.theory.fixing G A (fun x => toForm (w x)) x =
            scalarPart (F.deformation A (fun x => toForm (w x)) x) := by
        rw [QuaternionBundle.fixing_eq, QuaternionBundle.deformation_components
          hK.isClosed.isOpen_compl hG (ha.1.isSmoothAt x) hx]
      rw [h5 h₁, ← h5 h₀, hfix, hQ]
      exact (add_zero _).trans (congrFun heq x)
  obtain ⟨b, hb⟩ := hbound
  obtain ⟨b', hb'⟩ := hA.2
  refine ⟨w, hw, ⟨⟨hB, b' + b, fun x => norm_add_le_of_le (hb' x) (hb x)⟩, heq, ?_⟩, hfix⟩
  exact h2.symm.trans (congrArg Prod.snd h0)

end FurtherProofs.Orbifold.Problem.IsSliceMap
