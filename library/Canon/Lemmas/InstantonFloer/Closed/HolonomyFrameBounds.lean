/-
Derivatives along a frame of functions pulled back and pushed forward between a manifold and a
vector space, bounded by the derivatives of the functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds.Basic
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.Integral.Parametrization
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Derivative bounds along a frame

For a smooth frame `e` of `M` and a finite-dimensional space `P`:

* `Manifold.contDiff_coeff_mfderiv`: the coefficients in the frame of the differential of a smooth
  map `P → M` are smooth;
* `Manifold.exists_norm_iteratedFDeriv_comp_le`: at the points of a compact set the derivatives
  of order `i` of `f ∘ Φ` are bounded by those of order at most `i` of `f` along the frame at the
  image point;
* `Manifold.exists_norm_foldr_frameDeriv_smul_comp_le`: the derivatives along a word of the frame
  of `c • (W ∘ σ)` at `x` are bounded by the derivatives of `W` at `σ x` of order at most the
  length of the word.
-/

open Set Module Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- The coefficients in a smooth frame of the differential of a smooth map from a vector space are
smooth. -/
theorem contDiff_coeff_mfderiv (he : IsLocalFrameOn I E ∞ e univ) {Φ : P → M}
    (hΦ : ContMDiff 𝓘(ℝ, P) I ∞ Φ) (j : ι) (v : P) :
    ContDiff ℝ ∞ fun t => he.coeff j (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) := by
  classical
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  set x₀ := Φ t₀ with hx₀
  set O : Set P := Φ ⁻¹' (extChartAt I x₀).source with hO
  have hOo : IsOpen O := (isOpen_extChartAt_source x₀).preimage hΦ.continuous
  have ht₀ : t₀ ∈ O := mem_extChartAt_source x₀
  set g : P → E := extChartAt I x₀ ∘ Φ with hg
  have hgd : ContDiffOn ℝ ∞ g O := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_extChartAt (n := ∞)).comp hΦ.contMDiffOn fun t ht => by
      rwa [← extChartAt_source I x₀]
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  -- the linear map of the frame read in the chart
  let A : E → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ i : ι, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight
      (chartVectorField (e i) x₀ y)
  have hA : ContDiffOn ℝ ∞ A (extChartAt I x₀).target :=
    ContDiffOn.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).contDiff.comp_contDiffOn
        (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀)
  have hkey : ∀ t ∈ O, (A (g t)).IsInvertible ∧
      he.coeff j (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) =
        (A (g t)).inverse (fderiv ℝ g t v) j := by
    intro t ht
    have hy : g t ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source ht
    obtain ⟨B, hB, hBc⟩ := exists_basis_chartVectorField he x₀ hy
    have hAe : A (g t) = (B.equivFun.symm.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] E) := by
      ext c
      rw [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
        Basis.equivFun_symm_apply]
      simp only [A, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, hB]
    refine ⟨hAe ▸ ContinuousLinearMap.isInvertible_equiv, ?_⟩
    have hΨ : Φ =ᶠ[𝓝 t] (extChartAt I x₀).symm ∘ g := by
      filter_upwards [hOo.mem_nhds ht] with s hs
      exact ((extChartAt I x₀).left_inv hs).symm
    have hd : mfderiv 𝓘(ℝ, P) I Φ t = (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (g t)).comp
        (fderiv ℝ g t) := by
      rw [hΨ.mfderiv_eq,
        mfderiv_comp (I' := 𝓘(ℝ, E)) (g := (extChartAt I x₀).symm) (f := g) t ?_ ?_,
        mfderiv_eq_fderiv]
      · rfl
      · exact (mdifferentiableOn_extChartAt_symm (I := I) (x := x₀)).mdifferentiableAt
          (hT.mem_nhds hy)
      · exact ((hgd.contDiffAt (hOo.mem_nhds ht)).differentiableAt (by simp)).mdifferentiableAt
    have hxy : (extChartAt I x₀).symm (g t) = Φ t := (extChartAt I x₀).left_inv ht
    have h := hBc j ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (g t)) (fderiv ℝ g t v))
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) x₀ hy
    have hinv : (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (g t)).inverse
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (g t)) (fderiv ℝ g t v)) = fderiv ℝ g t v := by
      rw [← hL, ContinuousLinearMap.inverse_equiv]
      exact L.symm_apply_apply _
    rw [hinv] at h
    rw [hAe, ContinuousLinearMap.inverse_equiv]
    show _ = B.equivFun (fderiv ℝ g t v) j
    rw [Basis.equivFun_apply, ← Basis.coord_apply, h, hd]
    have hcongr : ∀ {x y : M} (hxy : x = y) (w : E), he.coeff j x w = he.coeff j y w := by
      intro x y hxy w
      subst hxy
      rfl
    exact hcongr hxy.symm _
  have hg₀ := hgd.contDiffAt (hOo.mem_nhds ht₀)
  have h1 : ContDiffAt ℝ ∞ (fun t => (A (g t)).inverse) t₀ := by
    obtain ⟨L, hL⟩ := (hkey t₀ ht₀).1
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A (g t₀)) := by
      rw [← hL]
      exact contDiffAt_map_inverse _
    exact hi.comp t₀ ((hA.contDiffAt
      (hT.mem_nhds ((extChartAt I x₀).map_source ht₀))).comp t₀ hg₀)
  have h2 : ContDiffAt ℝ ∞ (fun t => (A (g t)).inverse (fderiv ℝ g t v) j) t₀ :=
    (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp t₀
      (h1.clm_apply ((hg₀.fderiv_right (by simp)).clm_apply contDiffAt_const))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hOo.mem_nhds ht₀] with t ht
  exact (hkey t ht).2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The differential of `f ∘ Φ` is the sum over the frame of the coefficient of the differential
of `Φ` times the derivative of `f` along the field. -/
theorem fderiv_comp_eq_sum_coeff (he : IsLocalFrameOn I E ∞ e univ) {Φ : P → M} {t : P}
    (hΦ : MDifferentiableAt 𝓘(ℝ, P) I Φ t) {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (Φ t)) (v : P) :
    fderiv ℝ (f ∘ Φ) t v =
      ∑ a, he.coeff a (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) • frameDeriv e a f (Φ t) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp t hf hΦ]
  show mfderiv I 𝓘(ℝ, V) f (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) = _
  have hv : mfderiv 𝓘(ℝ, P) I Φ t v =
      ∑ a, he.coeff a (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) • e a (Φ t) := by
    conv_lhs => rw [← (he.toBasisAt (mem_univ (Φ t))).sum_repr (mfderiv 𝓘(ℝ, P) I Φ t v)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [IsLocalFrameOn.coeff, dif_pos (mem_univ _), he.toBasisAt_coe]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- At the points `t` of a compact set the derivatives of order `i` of `f ∘ Φ` are bounded by the
derivatives of order at most `i` of `f` along the frame at `Φ t`. -/
theorem exists_norm_iteratedFDeriv_comp_le (he : IsLocalFrameOn I E ∞ e univ) {Φ : P → M}
    (hΦ : ContMDiff 𝓘(ℝ, P) I ∞ Φ) {K : Set P} (hK : IsCompact K) (i : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ t ∈ K, ∀ R : ℝ,
      (∀ w : List ι, w.length ≤ i → ‖w.foldr (frameDeriv e) f (Φ t)‖ ≤ R) →
        ‖iteratedFDeriv ℝ i (f ∘ Φ) t‖ ≤ C * R := by
  classical
  -- the coefficients of the differential, as linear forms
  set b := finBasis ℝ P with hb
  let θ : ι → P → (P →L[ℝ] ℝ) := fun a t =>
    ∑ l, he.coeff a (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t (b l)) •
      LinearMap.toContinuousLinearMap (b.coord l)
  have hθ : ∀ a, ContDiff ℝ ∞ (θ a) := fun a =>
    ContDiff.sum fun l _ => (contDiff_coeff_mfderiv he hΦ a (b l)).smul contDiff_const
  have hθv : ∀ a t v, θ a t v = he.coeff a (Φ t) (mfderiv 𝓘(ℝ, P) I Φ t v) := by
    intro a t v
    let L : P →ₗ[ℝ] ℝ := (he.coeff a (Φ t)).comp (mfderiv 𝓘(ℝ, P) I Φ t).toLinearMap
    show θ a t v = L v
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [θ, _root_.sum_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      Basis.coord_apply, smul_eq_mul, map_smul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      refine ⟨1, zero_le_one, fun f _ t _ R hR => ?_⟩
      rw [norm_iteratedFDeriv_zero, one_mul]
      exact hR [] le_rfl
    | succ i =>
      choose C hC0 hC using ih
      choose D hD using fun (a : ι) (k : ℕ) => hK.exists_bound_of_continuousOn
        ((hθ a).continuous_iteratedFDeriv (mod_cast le_top : (k : WithTop ℕ∞) ≤ ∞)).continuousOn
      set T : ℝ := ∑ a : ι, ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * max (D a k) 0 *
        C (i - k) (Nat.lt_succ_of_le (Nat.sub_le i k)) with hT
      refine ⟨T, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hC0 _ _), fun f hf t ht R hR => ?_⟩
      set B : (P →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] P →L[ℝ] V := ContinuousLinearMap.smulRightL ℝ P V with hB
      have hcomp : ∀ h : M → V, ContMDiff I 𝓘(ℝ, V) ∞ h → ContDiff ℝ ∞ (h ∘ Φ) :=
        fun h hh => contMDiff_iff_contDiff.1 (hh.comp hΦ)
      have hda : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e a f) := fun a =>
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he a) hf
      have hd : fderiv ℝ (f ∘ Φ) =
          fun s => ∑ a, B (θ a s) ((frameDeriv e a f ∘ Φ) s) := by
        funext s
        ext v
        rw [fderiv_comp_eq_sum_coeff he ((hΦ s).mdifferentiableAt (by simp))
          ((hf (Φ s)).mdifferentiableAt (by simp)) v, _root_.sum_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [← hθv]; rfl
      have hterm : ∀ a, ContDiff ℝ ∞ fun s => B (θ a s) ((frameDeriv e a f ∘ Φ) s) := fun a =>
        ((B.contDiff.comp (hθ a)) : ContDiff ℝ ∞ fun s => B (θ a s)).clm_apply (hcomp _ (hda a))
      rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_fun_sum_apply
        (fun a _ => ((hterm a).of_le (mod_cast le_top)).contDiffAt), hT, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one (hθ a) (hcomp _ (hda a)) t
        (mod_cast le_top) ContinuousLinearMap.norm_smulRightL_le).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have h1 : ‖iteratedFDeriv ℝ (i - k) (frameDeriv e a f ∘ Φ) t‖ ≤
          C (i - k) (Nat.lt_succ_of_le (Nat.sub_le i k)) * R := by
        refine hC (i - k) _ _ (hda a) t ht R fun w hw => ?_
        have := hR (w ++ [a]) (by rw [List.length_append, List.length_singleton]; omega)
        rwa [List.foldr_append] at this
      rw [mul_assoc, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul ((hD a k t ht).trans (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [Fintype ι] in
/-- The derivatives along a word of the frame of `c • (W ∘ σ)` at `x` are bounded by the
derivatives of `W` at `σ x` of order at most the length of the word. -/
theorem exists_norm_foldr_frameDeriv_smul_comp_le [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {σ : M → P} (hσ : ContMDiff I 𝓘(ℝ, P) ∞ σ)
    (w : List ι) : ∀ c : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c →
    ∃ K, 0 ≤ K ∧ ∀ W : P → V, ContDiff ℝ ∞ W → ∀ (x : M) (R : ℝ),
      (∀ i ≤ w.length, ‖iteratedFDeriv ℝ i W (σ x)‖ ≤ R) →
        ‖w.foldr (frameDeriv e) (fun y => c y • W (σ y)) x‖ ≤ K * R := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    intro c hc
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun W _ x R hR => ?_⟩
    have h := hR 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h
    show ‖c x • W (σ x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ((hK x (mem_univ x)).trans (le_max_left _ _)) h (norm_nonneg _)
      (le_max_right _ _)
  | append_singleton w a ih =>
    intro c hc
    set b := finBasis ℝ P with hb
    have hea := contMDiff_totalSpace_of_isLocalFrameOn he a
    have hσa : ContMDiff I 𝓘(ℝ, P) ∞ (frameDeriv e a σ) := contMDiff_frameDeriv hea hσ
    have hca : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e a c) := contMDiff_frameDeriv hea hc
    have hcl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun x => c x * b.coord l (frameDeriv e a σ x) := fun l =>
      hc.mul ((LinearMap.toContinuousLinearMap (b.coord l)).contMDiff.comp hσa)
    obtain ⟨K₀, hK₀, hK₀'⟩ := ih _ hca
    choose K hK hK' using fun l => ih _ (hcl l)
    refine ⟨K₀ + ∑ l, K l * ‖b l‖, add_nonneg hK₀ (Finset.sum_nonneg fun l _ =>
      mul_nonneg (hK l) (norm_nonneg _)), fun W hW x R hR => ?_⟩
    have hWσ : ∀ {W' : P → V} {c' : M → ℝ}, ContDiff ℝ ∞ W' → ContMDiff I 𝓘(ℝ) ∞ c' →
        ContMDiff I 𝓘(ℝ, V) ∞ fun y => c' y • W' (σ y) := fun hW' hc' =>
      hc'.smul (hW'.contMDiff.comp hσ)
    have hWl : ∀ l, ContDiff ℝ ∞ fun t => fderiv ℝ W t (b l) := fun l =>
      (hW.fderiv_right (by simp)).clm_apply contDiff_const
    let f : Option (Fin (finrank ℝ P)) → M → V := fun o => o.elim
      (fun y => frameDeriv e a c y • W (σ y))
      fun l y => (c y * b.coord l (frameDeriv e a σ y)) • fderiv ℝ W (σ y) (b l)
    have hf : ∀ o, ContMDiff I 𝓘(ℝ, V) ∞ (f o) := by
      intro o
      cases o with
      | none => exact hWσ hW hca
      | some l => exact hWσ (hWl l) (hcl l)
    have hderiv : frameDeriv e a (fun y => c y • W (σ y)) = fun y => ∑ o, f o y := by
      funext y
      rw [frameDeriv_fun_smul e a (f := fun y => W (σ y)) ((hc y).mdifferentiableAt (by simp))
        (((hW.contMDiff.comp hσ) y).mdifferentiableAt (by simp)), Fintype.sum_option, add_comm]
      congr 1
      have hd : frameDeriv e a (fun y => W (σ y)) y = fderiv ℝ W (σ y) (frameDeriv e a σ y) := by
        show mfderiv I 𝓘(ℝ, V) (W ∘ σ) y (e a y) = _
        rw [mfderiv_comp y ((hW.differentiable (by simp) (σ y)).mdifferentiableAt)
          ((hσ y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        rfl
      rw [hd]
      conv_lhs => rw [← b.sum_repr (frameDeriv e a σ y)]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_smul]
      rfl
    rw [List.foldr_append]
    show ‖w.foldr (frameDeriv e) (frameDeriv e a fun y => c y • W (σ y)) x‖ ≤ _
    rw [hderiv, foldr_frameDeriv_sum he _ (fun o _ => hf o), Fintype.sum_option, add_mul,
      Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)))
    · exact hK₀' W hW x R fun i hi => hR i (by simp; omega)
    · rw [mul_assoc]
      refine hK' l _ (hWl l) x (‖b l‖ * R) fun i hi => ?_
      rw [show (fun t => fderiv ℝ W t (b l)) = ContinuousLinearMap.apply ℝ V (b l) ∘ fderiv ℝ W
        from rfl, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hW.fderiv_right
          (m := ∞) (by simp)).contDiffAt (mod_cast le_top)]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
        (T.le_opNorm (b l)).trans_eq (mul_comm _ _)) ?_ (norm_nonneg _) (norm_nonneg _)
      rw [norm_iteratedFDeriv_fderiv]
      exact hR (i + 1) (by simp; omega)

end Manifold
