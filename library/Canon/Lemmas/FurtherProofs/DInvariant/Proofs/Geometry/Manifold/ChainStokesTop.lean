import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.Integral.AffineSimplexChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.LowDimensionalCycles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.SimplexCollapse

/-!
# Stokes' formula for smooth singular chains

The integral of `dη` over a smooth chain is the integral of `η` over its boundary, in every degree.
On the standard simplex of `ℝ^{k+1}` a form `G dx₁ ∧ ⋯ ∧ dx_k` vanishes on the faces where one of
`x₁, …, x_k` is zero, so for it the formula is the fundamental theorem of calculus in `x₀`.
Every form of degree `k` differs from such a form by a closed one.  A closed one is constant or
exact by the Poincaré lemma, so by the formula one degree lower it integrates to zero over the
boundary.  A simplex is the image of the standard one by a smooth map of the affine space.

## Main results

* `FurtherProofs.DInvariant.AffineSimplex.setIntegral_succ_eq_sub`: the fundamental theorem of
  calculus in the first coordinate over the affine simplex of any dimension.
* `FurtherProofs.DInvariant.Manifold.chainIntegral_extDeriv`: Stokes' formula in every degree.
* `FurtherProofs.DInvariant.Manifold.chainIntegral_chainBoundary_eq_zero_of_closed`: closed forms
  have zero integral over boundaries. -/

open MeasureTheory Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.AffineSimplex

open _root_.AffineSimplex

variable {k : ℕ}

/-- A point lies in the simplex exactly when its tail does and the first coordinate lies between
zero and what is left. -/
theorem cons_mem_iff (t : ℝ) (a : Fin k → ℝ) :
    (Fin.cons t a : Fin (k + 1) → ℝ) ∈ {x : Fin (k + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ↔
      a ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ∧ t ∈ Icc 0 (1 - ∑ l, a l) := by
  simp only [mem_ofPred_eq, mem_Icc, Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  exact ⟨fun h => ⟨⟨h.1.2, by linarith [h.1.1, h.2]⟩, h.1.1, by linarith [h.2]⟩,
    fun h => ⟨⟨h.2.1, h.1.1⟩, by linarith [h.2.2]⟩⟩

/-- Integration over the simplex, first coordinate first. -/
theorem setIntegral_succ_eq {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F {x : Fin (k + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) :
    ∫ y in {x : Fin (k + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, F y =
      ∫ a in {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1},
        ∫ t in (0 : ℝ)..(1 - ∑ l, a l), F (Fin.cons t a) := by
  set S := {x : Fin (k + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
  have hint : Integrable (S.indicator F) :=
    (hF.integrableOn_compact (isCompact _)).integrable_indicator (isClosed _).measurableSet
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  have hint' : Integrable (fun q : ℝ × (Fin k → ℝ) => S.indicator F (Fin.cons q.1 q.2))
      (volume.prod volume) := by
    have h := hmp.integrable_comp_of_integrable hint
    simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero, Fin.consEquiv,
      Measure.volume_eq_prod] using h
  have h0 : ∫ y, S.indicator F y =
      ∫ q : ℝ × (Fin k → ℝ), S.indicator F (Fin.cons q.1 q.2) := by
    have h := (hmp.integral_comp' (fun y => S.indicator F y)).symm
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero, Fin.consEquiv,
      Measure.volume_eq_prod] using h
  rw [← integral_indicator (isClosed _).measurableSet, h0, Measure.volume_eq_prod,
    integral_prod_symm _ hint', ← integral_indicator (isClosed _).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
  · have hle : (0 : ℝ) ≤ 1 - ∑ l, a l := by linarith [ha.2]
    have e : (fun t => S.indicator F (Fin.cons t a)) =
        (Icc 0 (1 - ∑ l, a l)).indicator fun t => F (Fin.cons t a) := by
      funext t
      by_cases ht : t ∈ Icc 0 (1 - ∑ l, a l)
      · rw [indicator_of_mem ht, indicator_of_mem ((cons_mem_iff t a).2 ⟨ha, ht⟩)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h => ht ((cons_mem_iff t a).1 h).2]
    rw [indicator_of_mem ha]
    simp only [e]
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hle,
      integral_Icc_eq_integral_Ioc]
  · rw [indicator_of_notMem ha]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    exact indicator_of_notMem (fun h => ha ((cons_mem_iff t a).1 h).1) _

/-- **The fundamental theorem of calculus in the first coordinate** over the simplex. -/
theorem setIntegral_succ_eq_sub {G g : (Fin (k + 1) → ℝ) → ℝ} (hG : Continuous G)
    (hg : Continuous g)
    (hd : ∀ (a : Fin k → ℝ) (s : ℝ),
      HasDerivAt (fun s => G (Fin.cons s a)) (g (Fin.cons s a)) s) :
    ∫ y in {x : Fin (k + 1) → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, g y =
      (∫ a in {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, G (Fin.cons (1 - ∑ l, a l) a)) -
        ∫ a in {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, G (Fin.cons 0 a) := by
  have hcons : ∀ s : (Fin k → ℝ) → ℝ, Continuous s →
      Continuous fun a => G (Fin.cons (s a) a) := fun s hs => by fun_prop
  rw [setIntegral_succ_eq hg.continuousOn, ← integral_sub
    ((hcons _ (by fun_prop)).continuousOn.integrableOn_compact (isCompact k))
    ((hcons _ continuous_const).continuousOn.integrableOn_compact (isCompact k))]
  refine setIntegral_congr_fun (isClosed k).measurableSet fun a _ => ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd a t)
    ((hg.comp (by fun_prop)).intervalIntegrable _ _)

end FurtherProofs.DInvariant.AffineSimplex

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

/-- The faces of the standard simplex in affine coordinates. -/
theorem SmoothSimplex.affine_comap_standard {k : ℕ} (i : Fin (k + 2)) {a : Fin k → ℝ}
    (ha : a ∈ affineSimplex k) :
    ((SmoothSimplex.standard (k + 1)).comap i.succAbove).affine 𝓘(ℝ, Fin (k + 1) → ℝ) a =
      Fin.cases (motive := fun _ => Fin (k + 1) → ℝ) (Fin.cons (1 - ∑ l, a l) a)
        (fun j => j.insertNth 0 a) i := by
  rw [SmoothSimplex.affine_of_mem _ ha]
  change Fin.tail (FunOnFinite.linearMap ℝ ℝ i.succAbove
    (Fin.cons (1 - ∑ l, a l) a : Fin (k + 1) → ℝ)) = _
  have hval : ∀ (s : Fin (k + 1) → ℝ) (l : Fin (k + 1)),
      FunOnFinite.linearMap ℝ ℝ i.succAbove s (i.succAbove l) = s l := fun s l => by
    classical
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
    · intro b hb hbl
      exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hbl
    · simp
  induction i using Fin.cases with
  | zero =>
    funext m
    rw [Fin.tail, ← Fin.zero_succAbove, hval]
    rfl
  | succ j =>
    funext m
    induction m using Fin.succAboveCases j with
    | x =>
      classical
      rw [Fin.tail, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_zero]
      · simp
      · intro b hb
        exact absurd (Finset.mem_filter.1 hb).2 (Fin.succAbove_ne j.succ b)
    | p l =>
      rw [Fin.tail, ← Fin.succ_succAbove_succ, hval]
      simp

/-- The constant form `dx₁ ∧ ⋯ ∧ dx_k` on `ℝ^{k+1}`. -/
def tailVolume (k : ℕ) : (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℝ ℝ Fin.succ)) _
    (MultilinearMap.exists_bound_of_continuous _
      (Continuous.matrix_det (by unfold LinearMap.funLeft; fun_prop))).choose_spec.2

theorem tailVolume_apply {k : ℕ} (v : Fin k → Fin (k + 1) → ℝ) :
    tailVolume k v = (Matrix.of fun l => Fin.tail (v l)).det :=
  rfl

/-- The frame of the two faces on which `dx₁ ∧ ⋯ ∧ dx_k` does not vanish. -/
theorem tailVolume_cons {k : ℕ} (c : Fin k → ℝ) :
    tailVolume k (fun l => (Fin.cons (c l) (Pi.single l 1) : Fin (k + 1) → ℝ)) = 1 := by
  rw [tailVolume_apply, show (Matrix.of fun l => Fin.tail
    (Fin.cons (c l) (Pi.single l 1) : Fin (k + 1) → ℝ)) = (1 : Matrix (Fin k) (Fin k) ℝ) from
      Matrix.ext fun l m => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one]

variable {k : ℕ}

/-- The form `G dx₁ ∧ ⋯ ∧ dx_k` on the manifold `ℝ^{k+1}`. -/
@[reducible] def tailForm (G : (Fin (k + 1) → ℝ) → ℝ) : (y : Fin (k + 1) → ℝ) →
    TangentSpace 𝓘(ℝ, Fin (k + 1) → ℝ) y [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => G y • tailVolume k

/-- The integral of `G dx₁ ∧ ⋯ ∧ dx_k` over one face of the standard simplex whose affine map has
linear part `D`. -/
theorem SmoothSimplex.integral_comap_standard_tailVolume (i : Fin (k + 2))
    (G : (Fin (k + 1) → ℝ) → ℝ) (D : (Fin k → ℝ) →L[ℝ] Fin (k + 1) → ℝ) (c : Fin (k + 1) → ℝ)
    (h : ∀ a, Fin.cases (motive := fun _ => Fin (k + 1) → ℝ) (Fin.cons (1 - ∑ l, a l) a)
        (fun j => j.insertNth 0 a) i = c + D a) :
    ((SmoothSimplex.standard (k + 1)).comap i.succAbove).integral 𝓘(ℝ, Fin (k + 1) → ℝ)
        (tailForm G) =
      ∫ a in affineSimplex k, G (c + D a) * tailVolume k (fun l => D (Pi.single l 1)) := by
  refine setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet fun a ha => ?_
  have hA : ContDiff ℝ ∞ fun a => c + D a := contDiff_const.add D.contDiff
  refine (SmoothSimplex.integrand_eq _ (tailForm G) isOpen_univ (subset_univ _)
    hA.contMDiff.contMDiffOn
    (fun b hb => (SmoothSimplex.affine_comap_standard i hb).trans (h b)) ha).trans ?_
  have hm : mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun a => c + D a) a = D := by
    rw [mfderiv_eq_fderiv]
    exact (D.hasFDerivAt.const_add c).fderiv
  exact congrArg (fun L : (Fin k → ℝ) →L[ℝ] Fin (k + 1) → ℝ =>
    G (c + D a) * tailVolume k fun l => L (Pi.single l 1)) hm

/-- The integral of `G dx₁ ∧ ⋯ ∧ dx_k` over the boundary of the standard simplex. -/
theorem chainIntegral_tailVolume_standard (G : (Fin (k + 1) → ℝ) → ℝ) :
    chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) (tailForm G)
        (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) =
      (∫ a in affineSimplex k, G (Fin.cons (1 - ∑ l, a l) a)) -
        ∫ a in affineSimplex k, G (Fin.cons 0 a) := by
  set π : Fin k → (Fin k → ℝ) →L[ℝ] ℝ := fun l => ContinuousLinearMap.proj l
  set D₀ : (Fin k → ℝ) →L[ℝ] Fin (k + 1) → ℝ :=
    ContinuousLinearMap.pi (Fin.cons (-∑ l, π l) π)
  set D₁ : (Fin k → ℝ) →L[ℝ] Fin (k + 1) → ℝ := ContinuousLinearMap.pi (Fin.cons 0 π)
  have h0 : ∀ a : Fin k → ℝ, (Fin.cons (1 - ∑ l, a l) a : Fin (k + 1) → ℝ) =
      Pi.single 0 1 + D₀ a := fun a => by
    funext m
    induction m using Fin.cases <;> simp [D₀, π, sub_eq_add_neg, Fin.succ_ne_zero]
  have h1 : ∀ a : Fin k → ℝ, (Fin.cons 0 a : Fin (k + 1) → ℝ) = 0 + D₁ a := fun a => by
    funext m
    induction m using Fin.cases <;> simp [D₁, π]
  have e0 : (fun l => D₀ (Pi.single l 1)) =
      fun l => (Fin.cons (-1) (Pi.single l 1) : Fin (k + 1) → ℝ) := by
    funext l m
    induction m using Fin.cases <;> simp [D₀, π]
  have e1 : (fun l => D₁ (Pi.single l 1)) =
      fun l => (Fin.cons 0 (Pi.single l 1) : Fin (k + 1) → ℝ) := by
    funext l m
    induction m using Fin.cases <;> simp [D₁, π]
  rw [chainBoundary_single, map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · rw [map_smul, map_smul, chainIntegral_single, chainIntegral_single,
      SmoothSimplex.integral_comap_standard_tailVolume 0 G D₀ (Pi.single 0 1) fun a => h0 a,
      SmoothSimplex.integral_comap_standard_tailVolume (Fin.succ 0) G D₁ 0 fun a => by
        rw [Fin.cases_succ, Fin.insertNth_zero]; exact h1 a,
      e0, e1, tailVolume_cons, tailVolume_cons]
    simp [← h0, ← h1, sub_eq_add_neg]
  · set D : (Fin k → ℝ) →L[ℝ] Fin (k + 1) → ℝ :=
      ContinuousLinearMap.pi (Fin.insertNth (α := fun _ => (Fin k → ℝ) →L[ℝ] ℝ) j.succ 0 π)
    have hD : ∀ a : Fin k → ℝ, j.succ.insertNth (α := fun _ => ℝ) 0 a = 0 + D a := fun a => by
      funext m
      induction m using Fin.succAboveCases j.succ <;> simp [D, π]
    rw [map_smul, chainIntegral_single,
      SmoothSimplex.integral_comap_standard_tailVolume j.succ.succ G D 0 fun a => by
        rw [Fin.cases_succ]; exact hD a,
      tailVolume_apply, Matrix.det_eq_zero_of_column_eq_zero j fun l => ?_]
    · simp
    · simp [Fin.tail, D, π]

/-- Stokes' formula on the standard simplex, once closed forms integrate to zero over its
boundary. -/
theorem chainIntegral_chainBoundary_standard_of_closed
    (hz : ∀ η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ, ContDiff ℝ ∞ η →
      (∀ y, _root_.extDeriv η y = 0) → chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) η
        (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) = 0)
    {ξ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) ξ
        (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) =
      ∫ y in affineSimplex (k + 1), _root_.extDeriv ξ y (fun l => Pi.single l (1 : ℝ)) := by
  set e : Fin (k + 1) → Fin (k + 1) → ℝ := fun l => Pi.single l (1 : ℝ)
  set g : (Fin (k + 1) → ℝ) → ℝ := fun y => _root_.extDeriv ξ y e with hg
  have hgc : ContDiff ℝ ∞ g := by
    rw [show g = fun y => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        ContinuousAlternatingMap.apply ℝ (Fin (k + 1) → ℝ) ℝ (i.removeNth e)
          (fderiv ℝ ξ y (e i)) from
      funext fun y => extDeriv_apply (hξ.differentiable (by simp) y) e |>.trans
        (Finset.sum_congr rfl fun i _ => by simp [fderiv_continuousAlternatingMap_apply_const_apply,
          hξ.differentiable (by simp) y])]
    exact ContDiff.sum fun i _ => ((ContinuousAlternatingMap.apply ℝ (Fin (k + 1) → ℝ) ℝ
      (i.removeNth e)).contDiff.comp
        ((hξ.fderiv_right le_rfl).clm_apply contDiff_const)).const_smul _
  set q : (Fin (k + 1) → ℝ) × ℝ → ℝ := fun p => g (Fin.cons (p.2 * p.1 0) (Fin.tail p.1))
  have hq : ContDiff ℝ ∞ q := hgc.comp <| contDiff_pi.2 fun m => by
    induction m using Fin.cases with
    | zero => simpa using contDiff_snd.mul ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)
    | succ j =>
      simp only [Fin.cons_succ, Fin.tail]
      exact (contDiff_apply ℝ ℝ j.succ).comp contDiff_fst
  set G : (Fin (k + 1) → ℝ) → ℝ := fun y => y 0 * ∫ t in (0 : ℝ)..1, q (y, t)
  have hG : ContDiff ℝ ∞ G := (contDiff_apply ℝ ℝ 0).mul (contDiffOn_univ.1
    (StarConvexPrimitive.contDiffOn_parametric_intervalIntegral isOpen_univ isOpen_univ
      (fun _ _ _ _ => mem_univ _) hq.contDiffOn))
  have hGd : ∀ (a : Fin k → ℝ) (s : ℝ),
      HasDerivAt (fun s => G (Fin.cons s a)) (g (Fin.cons s a)) s := by
    intro a s
    have hcont : Continuous fun τ : ℝ => g (Fin.cons τ a) := hgc.continuous.comp (by fun_prop)
    have he : (fun s : ℝ => G (Fin.cons s a)) = fun s => ∫ τ in (0 : ℝ)..s, g (Fin.cons τ a) :=
      funext fun s => by
        have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
          (fun τ => g (Fin.cons τ a)) s
        simpa [G, q, Fin.tail_cons] using h
    rw [he]
    exact (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt
  set ζ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ := fun y => G y • tailVolume k
  have hζ : ContDiff ℝ ∞ ζ := hG.smul contDiff_const
  have hζd : ∀ y, _root_.extDeriv ζ y e = g y := by
    intro y
    have hGy := (hG.differentiable (by simp) y).hasFDerivAt
    have h0 : fderiv ℝ G y (Pi.single 0 1) = g y := by
      have hc : HasDerivAt (fun s : ℝ => (Fin.cons s (Fin.tail y) : Fin (k + 1) → ℝ))
          (Pi.single 0 1) (y 0) := hasDerivAt_pi.2 fun m => by
        induction m using Fin.cases with
        | zero => simpa using hasDerivAt_id' (y 0)
        | succ j => simpa [Fin.succ_ne_zero] using hasDerivAt_const (y 0) (Fin.tail y j)
      rw [← Fin.cons_self_tail y] at hGy
      have h : HasDerivAt (fun s => G (Fin.cons s (Fin.tail y)))
          (fderiv ℝ G (Fin.cons (y 0) (Fin.tail y)) (Pi.single 0 1)) (y 0) :=
        HasFDerivAt.comp_hasDerivAt (l := G)
          (f := fun s : ℝ => (Fin.cons s (Fin.tail y) : Fin (k + 1) → ℝ)) (y 0) hGy hc
      have h' := h.unique (hGd (Fin.tail y) (y 0))
      rwa [Fin.cons_self_tail] at h'
    have hf : HasFDerivAt ζ ((fderiv ℝ G y).smulRight (tailVolume k)) y :=
      (hG.differentiable (by simp) y).hasFDerivAt.smul_const (tailVolume k)
    rw [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hf.fderiv,
      Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_]
    · have h1 : tailVolume k (Fin.removeNth 0 e) = 1 := by
        have : Fin.removeNth 0 e = fun l => (Fin.cons 0 (Pi.single l 1) : Fin (k + 1) → ℝ) := by
          funext l m
          induction m using Fin.cases <;> simp [e, Fin.removeNth, Pi.single_apply,
            Fin.succ_ne_zero, eq_comm, Fin.succ_inj]
        rw [this, tailVolume_cons]
      have he0 : (e 0 : Fin (k + 1) → ℝ) = Pi.single 0 1 := rfl
      simp only [Fin.val_zero, pow_zero, one_smul, add_zero, ContinuousLinearMap.smulRight_apply,
        ContinuousAlternatingMap.smul_apply, h1, he0, h0, smul_eq_mul, mul_one]
    · have h1 : tailVolume k (Fin.removeNth j.succ e) = 0 := by
        rw [tailVolume_apply]
        refine Matrix.det_eq_zero_of_column_eq_zero j fun l => ?_
        simp [e, Fin.tail, Fin.removeNth]
      simp [h1]
  have hclosed : ∀ y, _root_.extDeriv (fun y => ξ y - ζ y) y = 0 := by
    intro y
    have hsub : _root_.extDeriv (fun y => ξ y - ζ y) y =
        _root_.extDeriv ξ y - _root_.extDeriv ζ y := by
      have h := extDeriv_fun_add (ω₁ := fun y => ξ y - ζ y) (ω₂ := ζ)
        ((hξ.sub hζ).differentiable (by simp) y) (hζ.differentiable (by simp) y)
      simp only [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    rw [hsub]
    have hperm : ∀ σ : Equiv.Perm (Fin (k + 1)),
        (_root_.extDeriv ξ y - _root_.extDeriv ζ y).toAlternatingMap (e ∘ σ) = 0 := fun σ => by
      rw [AlternatingMap.map_perm]
      simp [hζd, hg]
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      ((Pi.basisFun ℝ (Fin (k + 1))).ext_alternating fun v hv => ?_)
    have hv' : Function.Bijective v := ⟨hv, Finite.injective_iff_surjective.1 hv⟩
    have hcomp : (fun i => Pi.basisFun ℝ (Fin (k + 1)) (v i)) = e ∘ Equiv.ofBijective v hv' := by
      funext i; simp [e]
    rw [hcomp]
    exact hperm _
  have hfun : (show (y : Fin (k + 1) → ℝ) → TangentSpace 𝓘(ℝ, Fin (k + 1) → ℝ) y
      [⋀^Fin k]→L[ℝ] ℝ from fun y => ξ y - ζ y) + (show (y : Fin (k + 1) → ℝ) →
        TangentSpace 𝓘(ℝ, Fin (k + 1) → ℝ) y [⋀^Fin k]→L[ℝ] ℝ from ζ) = ξ :=
    funext fun y => sub_add_cancel (ξ y) (ζ y)
  have hsplit := (chainIntegral_add (I := 𝓘(ℝ, Fin (k + 1) → ℝ))
    ((isSmoothForm_self_iff _).2 (hξ.sub hζ)) ((isSmoothForm_self_iff _).2 hζ)
    (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1))).trans
    (congrArg (· + _) (hz _ (hξ.sub hζ) hclosed))
  rw [zero_add] at hsplit
  refine ((congrArg (fun η => chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) η _)
    hfun).symm.trans hsplit).trans ?_
  refine (chainIntegral_tailVolume_standard G).trans ?_
  exact (AffineSimplex.setIntegral_succ_eq_sub hG.continuous hgc.continuous hGd).symm

/-- The standard simplex in affine coordinates is the inclusion. -/
theorem SmoothSimplex.affine_standard {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    (SmoothSimplex.standard k).affine 𝓘(ℝ, Fin k → ℝ) x = x := by
  rw [SmoothSimplex.affine_of_mem _ hx]
  change Fin.tail (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ) = x
  exact Fin.tail_cons _ _

/-- The integral over the standard simplex is the integral over the affine simplex. -/
theorem chainIntegral_standard {k : ℕ} (ζ : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    chainIntegral 𝓘(ℝ, Fin k → ℝ) ζ (Finsupp.single (SmoothSimplex.standard k) 1) =
      ∫ y in affineSimplex k, ζ y (fun l => Pi.single l (1 : ℝ)) := by
  refine ((chainIntegral_single (I := 𝓘(ℝ, Fin k → ℝ)) (show (y : Fin k → ℝ) →
    TangentSpace 𝓘(ℝ, Fin k → ℝ) y [⋀^Fin k]→L[ℝ] ℝ from ζ) _ 1).trans
      (by rw [Int.cast_one, one_mul])).trans (?_ : SmoothSimplex.integral 𝓘(ℝ, Fin k → ℝ)
        (show (y : Fin k → ℝ) → TangentSpace 𝓘(ℝ, Fin k → ℝ) y [⋀^Fin k]→L[ℝ] ℝ from ζ)
        (SmoothSimplex.standard k) = _)
  refine setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet fun x hx => ?_
  refine (SmoothSimplex.integrand_eq _ (show (y : Fin k → ℝ) →
    TangentSpace 𝓘(ℝ, Fin k → ℝ) y [⋀^Fin k]→L[ℝ] ℝ from ζ) isOpen_univ (subset_univ _)
    contMDiffOn_id (fun b hb => SmoothSimplex.affine_standard hb) hx).trans ?_
  exact congrArg (fun L : (Fin k → ℝ) →L[ℝ] Fin k → ℝ => ζ x fun l => L (Pi.single l 1))
    mfderiv_id

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth simplex is the image of the standard one by a smooth map of its affine space. -/
theorem SmoothSimplex.exists_eq_map_standard {k : ℕ} (σ : SmoothSimplex I M k) :
    ∃ (f : (Fin k → ℝ) → M) (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f),
      σ = (SmoothSimplex.standard k).map hf := by
  obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_inclusion
  refine ⟨f ∘ fun x : Fin k → ℝ => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ),
    hf.comp (AffineSimplex.contDiff_cons k).contMDiff,
    Subtype.ext (funext fun u => congrArg f ?_)⟩
  exact (barycentric_tail u.2.2).symm

variable [IsManifold I ∞ M]

/-- Stokes' formula follows from the formula on the standard simplex. -/
theorem chainIntegral_extDeriv_of_standard {k : ℕ}
    (h : ∀ ξ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ, ContDiff ℝ ∞ ξ →
      chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) ξ
          (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) =
        ∫ y in affineSimplex (k + 1), _root_.extDeriv ξ y (fun l => Pi.single l (1 : ℝ)))
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (B : SmoothSimplex I M (k + 1) →₀ ℤ) :
    chainIntegral I (Manifold.extDeriv I η) B = chainIntegral I η (chainBoundary k B) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single σ n =>
    rw [← Finsupp.smul_single_one σ n, map_smul, map_smul, map_smul]
    refine congrArg (n • ·) ?_
    obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_standard
    rw [← pushChain_single hf, chainBoundary_pushChain, chainIntegral_pushChain,
      chainIntegral_pushChain]
    have hs : IsSmoothForm 𝓘(ℝ, Fin (k + 1) → ℝ) (pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f η) :=
      hη.pullback hf
    rw [← Manifold.extDeriv_pullback hη hf]
    refine (congrArg (fun θ => chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) θ
      (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) (extDeriv_self (k := k) (V := ℝ)
        (pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f η))).trans ?_
    exact (chainIntegral_standard _).trans (h _ ((isSmoothForm_self_iff _).1 hs)).symm

omit [IsManifold I ∞ M] in
/-- The integral of a function over a simplex of dimension zero is its value at the point. -/
theorem SmoothSimplex.integral_zero_form (σ : SmoothSimplex I M 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    σ.integral I η = η (σ.affine I 0) ![] := by
  have hS : affineSimplex 0 = (univ : Set (Fin 0 → ℝ)) :=
    eq_univ_of_forall fun x => ⟨fun j => j.elim0, by simp⟩
  rw [SmoothSimplex.integral, hS, Measure.restrict_univ, integral_unique, measureReal_def,
    volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
  have key : ∀ (x : Fin 0 → ℝ) (v : Fin 0 → E),
      (show E [⋀^Fin 0]→L[ℝ] ℝ from η (σ.affine I x)) v = η (σ.affine I 0) ![] := fun x v => by
    obtain rfl := Subsingleton.elim x 0
    exact congrArg (show E [⋀^Fin 0]→L[ℝ] ℝ from η (σ.affine I 0)) (Subsingleton.elim _ _)
  exact key _ _

/-- **Stokes' formula** on the standard simplex. -/
theorem chainIntegral_chainBoundary_standard_eq :
    ∀ (k : ℕ) {ξ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ}, ContDiff ℝ ∞ ξ →
      chainIntegral 𝓘(ℝ, Fin (k + 1) → ℝ) ξ
          (chainBoundary k (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)) =
        ∫ y in affineSimplex (k + 1), _root_.extDeriv ξ y (fun l => Pi.single l (1 : ℝ))
  | 0, ξ, hξ => chainIntegral_chainBoundary_standard_of_closed (fun η hη hd => by
      have h0 : ∀ a b, η a ![] = η b ![] := fun a b => by
        refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun y => η y ![])
          (((ContinuousAlternatingMap.apply ℝ (Fin 1 → ℝ) ℝ ![]).contDiff.comp hη).differentiable
            (by simp)) (fun y => ?_) a b
        refine ContinuousLinearMap.ext fun v => ?_
        have h := congrArg (fun f : (Fin 1 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) (hd y)
        simp only [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
        rw [fderiv_continuousAlternatingMap_apply_const_apply (hη.differentiable (by simp) y)]
        simpa [show Fin.removeNth (0 : Fin 1) ![v] = ![] from Subsingleton.elim _ _] using h
      rw [chainBoundary_single, map_sum, Fin.sum_univ_two, map_smul, map_smul]
      erw [chainIntegral_single, chainIntegral_single, SmoothSimplex.integral_zero_form,
        SmoothSimplex.integral_zero_form]
      show ((-1 : ℤ) ^ 0) • (((1 : ℤ) : ℝ) * η _ ![]) +
        ((-1 : ℤ) ^ 1) • (((1 : ℤ) : ℝ) * η _ ![]) = 0
      conv_lhs =>
        congr
        · rw [h0 _ 0]
        · rw [h0 _ 0]
      simp) hξ
  | j + 1, ξ, hξ => chainIntegral_chainBoundary_standard_of_closed (fun η hη hd => by
      obtain ⟨θ, hθ, hθd⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_univ
        (starConvex_univ (0 : Fin (j + 2) → ℝ)) hη.contDiffOn fun y _ => hd y
      have hθs : IsSmoothForm 𝓘(ℝ, Fin (j + 2) → ℝ) (M := Fin (j + 2) → ℝ) θ :=
        (isSmoothForm_self_iff θ).2 (contDiffOn_univ.1 hθ)
      have heq : Manifold.extDeriv 𝓘(ℝ, Fin (j + 2) → ℝ) (M := Fin (j + 2) → ℝ) θ = η := by
        rw [extDeriv_self]
        exact funext fun y => hθd y (mem_univ y)
      rw [← heq, chainIntegral_extDeriv_of_standard
        (fun _ h => chainIntegral_chainBoundary_standard_eq j h) hθs, chainBoundary_chainBoundary,
        map_zero]) hξ

/-- **Stokes' formula**: the integral of `dη` over a chain is the integral of `η` over its
boundary. -/
theorem chainIntegral_extDeriv {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (B : SmoothSimplex I M (k + 1) →₀ ℤ) :
    chainIntegral I (Manifold.extDeriv I η) B = chainIntegral I η (chainBoundary k B) :=
  chainIntegral_extDeriv_of_standard (fun _ h => chainIntegral_chainBoundary_standard_eq k h) hη B

/-- A closed form integrates to zero over boundaries, in every degree. -/
theorem chainIntegral_chainBoundary_eq_zero_of_closed {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : Manifold.extDeriv I η = 0) (B : SmoothSimplex I M (k + 1) →₀ ℤ) :
    chainIntegral I η (chainBoundary k B) = 0 := by
  rw [← chainIntegral_extDeriv hη, hd, chainIntegral_zero]

end FurtherProofs.DInvariant.Manifold

end
