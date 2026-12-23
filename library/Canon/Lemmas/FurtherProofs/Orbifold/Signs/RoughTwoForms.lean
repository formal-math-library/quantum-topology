/-
Self-dual two-forms of length one which are smooth off a thin set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughSegments
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.RoughProduct

/-!
# Rough self-dual two-forms

A self-dual two-form of length one on a four-orbifold which is smooth off a thin set, with a bounded
derivative, has complex structures of the forms.  Two such forms which are never opposite are joined
by a path, along which the complex structures are continuous.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsRoughTwoForm`: self-dual two-forms which are smooth off a
  set, with a bounded derivative.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_twoForm`: they have complex structures.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_twoForm_path`: paths of such forms.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsThin fieldForm headForm imaginaryProduct imaginarySymbol
  imaginarySymbol_imaginaryProduct norm_headForm symbolPairing symbolPairing_apply)
open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- Off the set `S` the self-dual two-form `w` is smooth, and `C` bounds its covariant
derivative. -/
structure MetricFrame.IsRoughTwoForm (T : MetricFrame I M 4) (S : Set M) (C : ℝ≥0)
    (w : M → PiLp 2 fun _ : Fin 3 => ℝ) : Prop where
  isSmoothAt {x : M} :
    x ∉ S → (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun y => fieldForm (w y)) x
  norm_gradient_le {x : M} :
    x ∉ S → ‖(MetricBundle.trivial T ℝ).values.gradient (fun y => fieldForm (w y)) x‖ ≤ C

private theorem unitSegment_headForm (a b : PiLp 2 fun _ : Fin 3 => ℝ) (s : ℝ) :
    unitSegment (headForm 3 ℝ a) (headForm 3 ℝ b) s = headForm 3 ℝ (unitSegment a b s) := by
  simp only [unitSegment, ← map_smul, ← map_add, norm_headForm]

variable [I.Boundaryless]

private theorem MetricFrame.IsRoughTwoForm.isRough {T : MetricFrame I M 4} {S : Set M} {C : ℝ≥0}
    {w : M → PiLp 2 fun _ : Fin 3 => ℝ} (hw : T.IsRoughTwoForm S C w) (h : ∀ x, ‖w x‖ = 1) :
    (MetricBundle.trivial T ℝ).values.IsRough S (max C 1) fun x => headForm 3 ℝ (w x) where
  isSmoothAt hy := MetricBundle.isSmoothAt_proj.1 (hw.isSmoothAt hy)
  norm_le {x} _ := ((norm_headForm _).trans (h x)).trans_le (le_max_right _ _)
  norm_deriv_le i hy := (congrArg norm ((hw.isSmoothAt hy).isDiffAt.deriv_proj i)).trans_le
    ((PiLp.norm_apply_le _ i).trans ((hw.norm_gradient_le hy).trans (le_max_left _ _)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Operators of Dirac type at products with rough sections. -/
private theorem exists_roughOperators {n : ℕ} {T : MetricFrame I M n} {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T U} {F' : MetricBundle T V}
    {B : U →ₗ[ℝ] V →ₗ[ℝ] V} {γ : Fin n → V →L[ℝ] V} {S : Set M} (hB : IsParallelPairing F F' F' B)
    (hγ : ∀ k u v, γ k (B u v) = B u (γ k v))
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (a : M → U), F.IsRough S C a →
      ∃ (P Q : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume) (A : F'.jets →L[ℝ] F'.jets),
        ‖P‖ ≤ K * C ∧ ‖Q‖ ≤ K * C ∧ ‖A‖ ≤ K * C ∧ (∀ f, P f =ᵐ[T.volume] fun x => B (a x) (f x)) ∧
        (∀ J, F'.jetValue (A J) = P (F'.jetValue J)) ∧
        ∀ J, F'.diracOperator γ 0 (A J) = P (F'.diracOperator γ 0 J) + Q (F'.jetValue J) := by
  obtain ⟨K, hK⟩ := MetricBundle.exists_pairJets hB (F'.dense_isJet_of_isCompact (hS _))
  set B' := B.toContinuousBilinearMap
  set G := (symbolPairing γ B).toContinuousBilinearMap
  refine ⟨(K + ‖B'‖₊ + ‖G‖₊) * (n + 1), fun C a ha => ?_⟩
  set C' : ℝ≥0 := (n + 1) * C
  have hs (x) (hx : x ∉ S) : F.IsSmoothAt a x := ha.isSmoothAt (by rwa [proj_lift])
  have hv := MetricBundle.volume_eq_zero_of_forall_isThin hS
  obtain ⟨h1, h2⟩ := MetricBundle.aestronglyMeasurable_of_isSmoothAt
    (MetricBundle.isClosed_of_forall_isThin hS) hv hs
  have h0 : ∀ᵐ x ∂T.volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hv
  have h3 : ∀ᵐ x ∂T.volume, ‖a x‖ ≤ C' := h0.mono fun x hx =>
    (ha.norm_le hx).trans (NNReal.coe_le_coe.2 (le_mul_of_one_le_left' (by simp)))
  have h4 : ∀ᵐ x ∂T.volume, ‖F.gradient a x‖ ≤ C' := h0.mono fun x hx =>
    (ha.norm_gradient_le hx).trans <| by
      simp only [C']
      push_cast
      gcongr
      simp
  obtain ⟨A, hA, hAJ⟩ := hK C' a _ hs (fun _ _ => rfl) h1 h2 h3 h4
  have h5 : MemLp (fun x => B' (a x)) ∞ T.volume := memLp_top_of_bound
    (B'.continuous.comp_aestronglyMeasurable h1) (‖B'‖ * C') (h3.mono fun x => B'.le_opNorm_of_le)
  have h6 : MemLp (fun x => G (F.gradient a x)) ∞ T.volume := memLp_top_of_bound
    (G.continuous.comp_aestronglyMeasurable h2) (‖G‖ * C') (h4.mono fun x => G.le_opNorm_of_le)
  have hle {r : ℝ≥0} (hr : r ≤ K + ‖B'‖₊ + ‖G‖₊) :
      (r * C' : ℝ) ≤ ((K + ‖B'‖₊ + ‖G‖₊) * (n + 1) : ℝ≥0) * C := by
    rw [← NNReal.coe_mul, ← NNReal.coe_mul, NNReal.coe_le_coe, mul_assoc]
    gcongr
  refine ⟨fieldMulL _ _ h5, fieldMulL _ _ h6, A,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => norm_fieldMulL_apply_le h5 f
      (h3.mono fun x hx _ => (B'.le_opNorm_of_le hx).trans (hle (r := ‖B'‖₊) ?_)),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => norm_fieldMulL_apply_le h6 f
      (h4.mono fun x hx _ => (G.le_opNorm_of_le hx).trans (hle (r := ‖G‖₊) le_add_self)),
    hA.trans (hle ?_), coeFn_fieldMulL h5,
    fun J => Lp.ext ((hAJ J).1.trans (coeFn_fieldMulL h5 _).symm), fun J => Lp.ext ?_⟩
  · rw [add_right_comm]
    exact le_add_self
  · rw [add_assoc]
    exact le_self_add
  · filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := γ) (A J),
      MetricBundle.coeFn_diracOperator_zero (γ := γ) J, (hAJ J).2,
      Lp.coeFn_add (fieldMulL _ _ h5 (F'.diracOperator γ 0 J)) (fieldMulL _ _ h6 (F'.jetValue J)),
      coeFn_fieldMulL h5 (F'.diracOperator γ 0 J), coeFn_fieldMulL h6 (F'.jetValue J)]
      with x h7 h8 h9 h10 h11 h12
    have h13 : G (F.gradient a x) (F'.jetValue J x) =
        ∑ i, γ i (B (F.gradient a x i) (F'.jetValue J x)) := symbolPairing_apply _ _ _ _
    rw [h7, h10, Pi.add_apply, h11, h12, h13, h8, h9, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (map_add (γ i) _ _).trans (congrArg (· + _) (hγ _ _ _))

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The operators of the product with the two-form `w`. -/
private structure IsProduct (F : QuaternionBundle T) (w : M → PiLp 2 fun _ : Fin 3 => ℝ)
    (P B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
    (A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets) : Prop where
  coeFn (f) : P f =ᵐ[T.volume] fun x => -imaginaryProduct (headForm 3 ℝ (w x)) (f x)
  jetValue (K) : F.imaginaryForms.jetValue (A K) = P (F.imaginaryForms.jetValue K)
  principalPart (K) : F.principalPart (A K) =
    P (F.principalPart K) + B (F.imaginaryForms.jetValue K)

namespace IsProduct

variable {w w' : M → PiLp 2 fun _ : Fin 3 => ℝ}
  {P B P' B' : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {A A' : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets} (h : F.IsProduct w P B A)
include h

private theorem unique (h' : F.IsProduct w P' B' A') : P = P' ∧ B = B' ∧ A = A' := by
  obtain rfl : P = P' := ContinuousLinearMap.ext fun f =>
    Lp.ext ((h.coeFn f).trans (h'.coeFn f).symm)
  obtain rfl : A = A' := ContinuousLinearMap.ext fun K =>
    F.imaginaryForms.injective_jetValue ((h.jetValue K).trans (h'.jetValue K).symm)
  exact ⟨rfl, DFunLike.coe_injective (F.imaginaryForms.denseRange_jetValue.equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun K =>
      add_left_cancel ((h.principalPart K).symm.trans (h'.principalPart K)))), rfl⟩

omit [I.Boundaryless] [T2Space M] in
private theorem sub (h' : F.IsProduct w' P' B' A') :
    F.IsProduct (fun x => w x - w' x) (P - P') (B - B') (A - A') where
  coeFn f := by
    filter_upwards [Lp.coeFn_sub (P f) (P' f), h.coeFn f, h'.coeFn f] with x h1 h2 h3
    rw [sub_apply, h1, Pi.sub_apply, h2, h3, map_sub, map_sub, LinearMap.sub_apply, neg_sub_neg,
      neg_sub]
  jetValue K := by
    rw [sub_apply, sub_apply, map_sub, h.jetValue, h'.jetValue]
  principalPart K := by
    rw [sub_apply, sub_apply, sub_apply, map_sub, h.principalPart, h'.principalPart]
    exact add_sub_add_comm _ _ _ _

end IsProduct

omit [I.Boundaryless] [T2Space M] in
private theorem TwoForm.isProduct (w : F.TwoForm) :
    F.IsProduct w.toFun w.lpStructure w.commutator w.jetStructure :=
  ⟨w.coeFn_lpStructure, w.jetValue_jetStructure, w.principalPart_jetStructure⟩

/-- A self-dual two-form of length one has only one complex structure. -/
theorem TwoForm.ext_toFun {w w' : F.TwoForm} (h : w.toFun = w'.toFun) : w = w' := by
  obtain ⟨h1, h2, h3⟩ := w.isProduct.unique (h ▸ w'.isProduct)
  cases w
  cases w'
  simp_all

variable {S : Set M} (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {C : ℝ≥0}
include hS

private theorem exists_isProduct (F : QuaternionBundle T) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (w : M → PiLp 2 fun _ : Fin 3 => ℝ),
      ((MetricBundle.trivial T ℝ).values.IsRough S C fun x => headForm 3 ℝ (w x)) →
        ∃ P B A, ‖P‖ ≤ K * C ∧ ‖B‖ ≤ K * C ∧ ‖A‖ ≤ K * C ∧ F.IsProduct w P B A := by
  obtain ⟨K, hK⟩ := exists_roughOperators F.isParallelPairing_imaginaryProduct
    (γ := imaginarySymbol) (fun k u v => imaginarySymbol_imaginaryProduct u k v) hS
  refine ⟨K, fun C w hw => ?_⟩
  obtain ⟨P, B, A, hP, hB, hA, h1, h2, h3⟩ := hK C _ hw.neg
  exact ⟨P, B, A, hP, hB, hA, fun f => (h1 f).trans (.of_forall fun x =>
    LinearMap.map_neg₂ imaginaryProduct _ _), h2, h3⟩

/-- **Rough self-dual two-forms** of length one have complex structures. -/
theorem exists_twoForm {w : M → PiLp 2 fun _ : Fin 3 => ℝ} (hw : T.IsRoughTwoForm S C w)
    (h : ∀ x, ‖w x‖ = 1) : ∃ w' : F.TwoForm, w'.toFun = w := by
  obtain ⟨K, hK⟩ := F.exists_isProduct hS
  obtain ⟨P, B, A, -, -, -, h1, h2, h3⟩ := hK _ w (hw.isRough h)
  exact ⟨⟨w, h, P, B, A, h1, h2, h3⟩, rfl⟩

/-- **Rough self-dual two-forms which are never opposite** are joined by a path of such forms, which
does not move where they agree. -/
theorem exists_twoForm_path {w w' : F.TwoForm} (hw : T.IsRoughTwoForm S C w.toFun)
    (hw' : T.IsRoughTwoForm S C w'.toFun) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c ≤ ‖w.toFun x + w'.toFun x‖) :
    ∃ f : Icc (0 : ℝ) 1 → F.TwoForm, f ⟨0, by simp⟩ = w ∧ f ⟨1, by simp⟩ = w' ∧
      (∀ s x, w.toFun x = w'.toFun x → (f s).toFun x = w.toFun x) ∧
      Continuous (fun s => (f s).lpStructure) ∧ Continuous (fun s => (f s).commutator) ∧
        Continuous fun s => (f s).jetStructure := by
  obtain ⟨K, hK⟩ := F.exists_isProduct hS
  have hv := hw.isRough w.norm_eq_one
  have hv' := hw'.isRough w'.norm_eq_one
  have hn (w : F.TwoForm) (x) : ‖headForm 3 ℝ (w.toFun x)‖ = 1 :=
    (norm_headForm _).trans (w.norm_eq_one x)
  have hn' (x) : c ≤ ‖headForm 3 ℝ (w.toFun x) + headForm 3 ℝ (w'.toFun x)‖ := by
    rw [← map_add, norm_headForm]
    exact h x
  have h0 (s : Icc (0 : ℝ) 1) : ∃ u : F.TwoForm,
      u.toFun = fun x => unitSegment (w.toFun x) (w'.toFun x) s := by
    obtain ⟨C', hC'⟩ := hv.exists_unitSegment hv' (hn w) (hn w') hc hn' s.2
    simp only [unitSegment_headForm] at hC'
    obtain ⟨P, B, A, -, -, -, h1, h2, h3⟩ := hK C' _ hC'
    exact ⟨⟨_, fun x => norm_unitSegment (w.norm_eq_one x) (w'.norm_eq_one x)
      (norm_ne_zero_iff.1 (hc.trans_le (h x)).ne') s.2, P, B, A, h1, h2, h3⟩, rfl⟩
  choose f hf using h0
  have h1 (s : Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 s,
      ‖(f t).lpStructure - (f s).lpStructure‖ ≤ ε ∧ ‖(f t).commutator - (f s).commutator‖ ≤ ε ∧
        ‖(f t).jetStructure - (f s).jetStructure‖ ≤ ε := by
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have h2 := hv.eventually_sub hv' (hn w) (hn w') hc hn' s.2
      (ε := ⟨ε / (K + 1), by positivity⟩) (div_pos hε hK1)
    rw [← map_nhds_subtype_val s, eventually_map] at h2
    filter_upwards [h2] with t h2
    simp only [unitSegment_headForm, ← map_sub] at h2
    obtain ⟨P, B, A, hP, hB, hA, h3⟩ := hK _ _ h2
    have h6 := (f t).isProduct.sub (f s).isProduct
    rw [hf, hf] at h6
    obtain ⟨rfl, rfl, rfl⟩ := h6.unique h3
    have h7 : K * (ε / (K + 1)) ≤ ε := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right hε.le ((div_le_one hK1).2 (le_add_of_nonneg_right zero_le_one))
    exact ⟨hP.trans h7, hB.trans h7, hA.trans h7⟩
  refine ⟨f, TwoForm.ext_toFun ((hf _).trans (funext fun x => ?_)),
    TwoForm.ext_toFun ((hf _).trans (funext fun x => ?_)), fun s x hx => ?_, ?_, ?_, ?_⟩
  · simp [unitSegment, w.norm_eq_one]
  · simp [unitSegment, w'.norm_eq_one]
  · refine (congrFun (hf s) x).trans ?_
    rw [← hx, unitSegment, ← add_smul, sub_add_cancel, one_smul, w.norm_eq_one, inv_one, one_smul]
  all_goals refine continuous_iff_continuousAt.2 fun s =>
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (h1 s hε).mono fun t ht => ?_
  · exact mem_closedBall_iff_norm.2 ht.1
  · exact mem_closedBall_iff_norm.2 ht.2.1
  · exact mem_closedBall_iff_norm.2 ht.2.2

end QuaternionBundle

end FurtherProofs.Orbifold
