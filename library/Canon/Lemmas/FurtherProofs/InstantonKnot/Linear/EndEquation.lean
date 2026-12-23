/-
The linearised equation of anti-self-duality on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian

/-!
# The linearised equation on cylindrical ends

Let a connection on a four-manifold with cylindrical ends be constant far out.  There the linearised
equation with gauge fixing has the form `d/dt + H`, where `H` is the perturbed Hessian of the
Chern-Simons function at the limit.  So it is Fredholm if the limits are non-degenerate.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.isLayered_valueDeriv`: the derivative of a perturbation
  commutes with the functions of the time.
* `FurtherProofs.InstantonKnot.IsEndSystem.isEndOperator_sliceDeriv`: the form on the ends.
* `FurtherProofs.InstantonKnot.IsEndSystem.isFredholm_sliceDeriv`: the operator is Fredholm.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsLayered coeFn_lpSmul formBracket lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The bracket with a one-form of the slice. -/
private theorem coe_imaginaryPair_imaginaryBracket {b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ i, (b i).re = 0) (a : ImaginaryForm 4) :
    (imaginaryPair (imaginaryBracket (imaginaryPart (liftForm b)) a)).1 =
      hessianBracket b (imaginaryPair a).1 := by
  have h : toForm (imaginaryBracket (imaginaryPart (liftForm b)) a) =
      formBracket (liftForm b) (toForm a) := by
    rw [toForm_imaginaryBracket, toForm_imaginaryPart fun i => Fin.cases rfl hb i]
  have h0 (p : ℍ[ℝ]) : ⁅(0 : ℍ[ℝ]), p⁆ = 0 := by rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · refine (congrArg (· 0) h).trans ((Fin.sum_univ_succ _).trans ?_)
    exact (congrArg (· + _) (h0 _)).trans (zero_add _)
  · refine (congrArg (· j.succ) h).trans ?_
    show ⁅(0 : ℍ[ℝ]), toForm a j.succ⁆ - ⁅b j, toForm a 0⁆ +
      (⁅b (j + 1), toForm a (j + 2).succ⁆ - ⁅b (j + 2), toForm a (j + 1).succ⁆) =
      ⁅b (j + 1), toForm a (j + 2).succ⁆ - ⁅b (j + 2), toForm a (j + 1).succ⁆ - ⁅b j, toForm a 0⁆
    rw [h0]
    abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J}
  {P : Perturbation F} {R : ℝ} {C : ℝ≥0}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The averages of a smooth form of class `L²` are finite almost everywhere. -/
theorem Perturbation.ae_majorant_toForm_ne_top (P : Perturbation F) {K : F.imaginaryForms.jets}
    {v : M → ImaginaryForm 4} (hK : F.imaginaryForms.IsJet K.1 v) :
    ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖toForm (v y)‖ₑ) x ≠ ⊤ := by
  refine Perturbation.ae_majorant_ne_top (QuaternionBundle.isConnection_toForm hK.isSmooth).1 ?_
  rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (v x)),
    ← eLpNorm_congr_ae hK.fst_ae_eq]
  exact Lp.eLpNorm_ne_top _

section End

variable {e : F.End J} {b : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hP : e.IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) (hA : F.IsConnection A)
  (hAb : ∀ t y, R < e.toEnd.sign * t → A (e.toEnd.map (t, y)) = liftForm (b y))
  (hC : F.imaginaryForms.IsEmbedded C) {K : F.imaginaryForms.jets} {u : M → ImaginaryForm 4}
  (hK : F.imaginaryForms.IsJet K.1 u)
include hP hR hAb hK

/-- The derivative of the perturbation on the slices. -/
private theorem coe_imaginaryPair_valueDeriv : ∀ᵐ p ∂e.toEnd.frame.cylinder.volume,
    R < e.toEnd.sign * p.1 →
      (imaginaryPair (e.toEnd.pull (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)) p)).1 =
        WithLp.toLp 2 (0, e.term.deriv b
          (fun z => (imaginaryPair (e.toEnd.pull u (p.1, z))).1.snd) p.2) := by
  have hi := e.toEnd.isIdentification
  filter_upwards [hi.ae_comp (P.toForm_valueDeriv hA hC hK),
    hi.ae_comp (P.ae_majorant_toForm_ne_top hK)] with p h1 h2 hp
  have h0 (z : e.toEnd.Slice) : (p.1, z) ∈ e.toEnd.map.source :=
    (e.toEnd.mem_source_map _).2 (hR.trans_lt hp)
  have h3 := hP.deriv_eq hR hA (QuaternionBundle.isConnection_toForm hK.isSmooth) hp (h2 (h0 p.2))
  have h4 : e.slice A p.1 = b := funext fun z => PiLp.ext fun i =>
    congrArg (fun a : FormSpace => a i.succ) (hAb p.1 z hp)
  have h5 : e.slice (fun y => toForm (u y)) p.1 =
      fun z => (imaginaryPair (e.toEnd.pull u (p.1, z))).1.snd := funext fun z => by
    rw [MetricFrame.End.pull_apply _ (h0 z)]
    rfl
  rw [h4, h5] at h3
  rw [MetricFrame.End.pull_apply _ (h0 p.2)]
  refine (congrArg (consForm 3 ℍ[ℝ]).symm ((h1 (h0 p.2)).trans h3)).trans ?_
  rfl

/-- The part of order zero of the linearised equation on the slices. -/
private theorem coe_imaginaryPair_zeroOrder
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume) :
    ∀ᵐ p ∂e.toEnd.frame.cylinder.volume, R < e.toEnd.sign * p.1 →
      (imaginaryPair (e.toEnd.pull ((fieldMulL T.volume _ hm + P.valueDeriv hA hC)
        (F.imaginaryForms.jetValue K)) p)).1 =
        hessianBracket (b p.2) (imaginaryPair (e.toEnd.pull u p)).1 + WithLp.toLp 2 (0,
          e.term.deriv b (fun z => (imaginaryPair (e.toEnd.pull u (p.1, z))).1.snd) p.2) := by
  have hi := e.toEnd.isIdentification
  filter_upwards [coe_imaginaryPair_valueDeriv hP hR hA hAb hC hK,
    hi.ae_comp (coeFn_fieldMulL hm (F.imaginaryForms.jetValue K)), hi.ae_comp hK.fst_ae_eq,
    hi.ae_comp (Lp.coeFn_add (fieldMulL T.volume _ hm (F.imaginaryForms.jetValue K))
      (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)))] with p h1 h2 h3 h4 hp
  have h0 : p ∈ e.toEnd.map.source := (e.toEnd.mem_source_map _).2 (hR.trans_lt hp)
  have h5 : ∀ i, (b p.2 i).re = 0 := fun i => by
    have h6 := hA.2 (e.toEnd.map (p.1, p.2)) i.succ
    rwa [hAb p.1 p.2 hp] at h6
  have h7 := h1 hp
  rw [MetricFrame.End.pull_apply _ h0] at h7 ⊢
  rw [_root_.add_apply, h4 h0, Pi.add_apply, map_add, Submodule.coe_add, h7, h2 h0,
    ← coe_imaginaryPair_imaginaryBracket h5, ← hAb p.1 p.2 hp, MetricFrame.End.pull_apply _ h0,
    ← show F.imaginaryForms.jetValue K (e.toEnd.map p) = u (e.toEnd.map p) from h3 h0]

end End

namespace IsEndSystem

variable (h : IsEndSystem τ fun k => (Φ k).toEnd) (hR : 0 < R)
  (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A)
  (hC : F.imaginaryForms.IsEmbedded C)
include h hR hP

/-- **The derivative of a perturbation commutes far out with the functions of the time.** -/
theorem isLayered_valueDeriv : IsLayered τ (P.valueDeriv hA hC) := by
  obtain ⟨R', hR'⟩ := h.exists_deriv_smul hR.le hP
  refine ⟨R', fun ψ hψ h0 f => ?_⟩
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
  refine MetricBundle.jets_induction (P := fun K => P.valueDeriv hA hC
    (lpSmul _ hψ (F.imaginaryForms.jetValue K)) = lpSmul _ hψ (P.valueDeriv hA hC
      (F.imaginaryForms.jetValue K))) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K v hv hK => ?_) K
  rw [← MetricBundle.jetValue_jetSmul]
  have hK' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hψ K).1 fun x => ψ (τ x) • v x :=
    hK.smulJet hψ
  refine Lp.ext ?_
  filter_upwards [P.toForm_valueDeriv hA hC hK, P.toForm_valueDeriv hA hC hK',
    coeFn_lpSmul hψ (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)),
    P.ae_majorant_toForm_ne_top hK, P.ae_majorant_toForm_ne_top hK']
    with x h1 h2 h3 h4 h5
  refine toForm.injective (h2.trans ?_)
  rw [h3, map_smul, h1]
  simp only [map_smul] at h5 ⊢
  exact hR' ψ hψ.contMDiff h0 hA (QuaternionBundle.isConnection_toForm hK.isSmooth) h4 h5

variable {b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hb : ∀ k, (Φ k).bundle.IsConnection (b k)) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hAb : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (b k y))

include hAb in
/-- **The linearised equation on the ends**, at a connection which is constant far out. -/
theorem isEndOperator_sliceDeriv : IsEndOperator τ (fun k => (Φ k).toEnd)
    (fun k => (Φ k).term.hessian (hb k)) R imaginaryPair imaginaryPair
      (P.sliceDeriv hA hA' hC 0) := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  rw [e]
  refine isEndOperator_diracOperator h hR (fun k => (Φ k).isSliceBundle_imaginaryForms)
    (fun p => by rw [imaginarySymbol_zero]) (fun k v y => (Φ k).term.hessian (hb k) v y -
      ∑ i, imaginaryPair (imaginarySymbol i.succ (imaginaryPair.symm
        ((Φ k).bundle.imaginaryPairs.deriv i v y)))) (fun k v y => (add_sub_cancel _ _).symm)
          fun K u hK hu hs k hv => ?_
  filter_upwards [coe_imaginaryPair_zeroOrder (hP k) hR.le hA (hAb k) hC hK hm] with p hp hpR
  refine Subtype.ext ((hp hpR).trans ?_)
  have h1 := QuaternionBundle.coe_hessian (hb k).1 (hv.path p.1) p.2
  have h2 : (∑ i, imaginaryPair (imaginarySymbol i.succ (imaginaryPair.symm
      ((Φ k).bundle.imaginaryPairs.deriv i (hv.path p.1) p.2)))).1 =
      ∑ i, hessianMap i (((Φ k).bundle.toMetricBundle.prod (Φ k).bundle.forms).deriv i
        (fun y => (hv.path p.1 y).1) p.2) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [imaginaryPair_imaginarySymbol, LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (hessianMap i) (MetricBundle.coe_deriv_restrict _ i _ _)
  refine Eq.symm ((congrArg₂ (· - ·) (congrArg (· + _) h1) h2).trans ?_)
  rw [add_assoc, add_sub_cancel_left]
  rfl

include hAb in
/-- **The linearised equation is Fredholm** at a connection which is constant far out, if the limits
are non-degenerate. -/
theorem isFredholm_sliceDeriv [Finite κ]
    (hker : ∀ k v, (Φ k).term.hessian (hb k) v = 0 → v = 0) :
    (P.sliceDeriv hA hA' hC 0).IsFredholm := by
  have h1 := isEndOperator_sliceDeriv h hR hP hA hC hb hA' hAb
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  rw [e] at h1 ⊢
  choose c hc hD using fun k => SliceTerm.exists_isSliceOperator_hessian (hb k) (hker k)
  obtain ⟨c', hc', hc0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hc k)).and
    self_mem_nhdsWithin).exists
  exact (QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_isEndOperator
    isDiracSymbol_imaginarySymbol h (fun k => (Φ k).isSliceBundle_imaginaryForms)
      (fun k => (Φ k).isSliceBundle_imaginaryValues) ((PropertyP.isLayered_fieldMulL hm τ).add
        (isLayered_valueDeriv h hR hP hA hC)) h1 hR
          (fun k => (hD k).mono (le_of_lt hc0) (hc' k).2.le) hc0).1

end IsEndSystem

end FurtherProofs.InstantonKnot
