/-
Closed two-forms which decay on a product end are exact far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.BoundedGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.PullbackForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Closed two-forms which decay on a product end

A closed two-form on a manifold with a product end which decays exponentially there is the exterior
derivative of a one-form far out, and the product of the one-form with the two-form is integrable.
The primitive is found on the cylinder, where it has no component in the direction of time, so it
grows by at most the integral in time of the two-form.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isClosedTwoForm`: closed two-forms on the end and
  on the cylinder.
* `FurtherProofs.PropertyP.IsProductEnd.exists_productForm_eq`: one-forms on the cylinder and on
  the manifold.
* `FurtherProofs.PropertyP.IsProductEnd.exists_extDeriv_eq`: the primitive.
-/

open Set MeasureTheory Manifold Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square of the integral of a function which decays. -/
theorem sq_lintegral_le {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {q : ℝ → ℝ≥0∞} (_ : Measurable q), (∫⁻ t in Ioi 1, q t) ^ 2 ≤
      K * ∫⁻ t in Ioi 1, (ENNReal.ofReal (Real.exp (δ * t)) * q t) ^ 2 := by
  refine ⟨∫⁻ t in Ioi 1, ENNReal.ofReal (Real.exp (-(δ * t))) ^ 2, ?_, fun {q} hq => ?_⟩
  · have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(δ * t))) ^ 2 =
        ENNReal.ofReal (Real.exp (-(2 * δ) * t)) := fun t => by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    simp only [h1]
    exact (integrableOn_exp_mul_Ioi (by linarith) 1).lintegral_lt_top.ne
  · have h2 : ∀ t, ENNReal.ofReal (Real.exp (-(δ * t))) *
        (ENNReal.ofReal (Real.exp (δ * t)) * q t) = q t := fun t => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi 1))
      Real.HolderConjugate.two_two (f := fun t : ℝ => ENNReal.ofReal (Real.exp (-(δ * t))))
      (g := fun t => ENNReal.ofReal (Real.exp (δ * t)) * q t) (by fun_prop) (by fun_prop)
    simp only [Pi.mul_apply, h2] at h3
    refine (pow_le_pow_left₀ zero_le h3 2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    norm_num

/-- A function on a cylinder which decays, times its integral in time, is integrable. -/
theorem lintegral_add_mul_lt_top {N : Type*} [MeasurableSpace N] {ν : Measure N} [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) {q : ℝ × N → ℝ≥0∞} (hq : Measurable q) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∫⁻ t in Ioi 1, ∫⁻ y, (ENNReal.ofReal (Real.exp (δ * t)) * q (t, y)) ^ 2 ∂ν < ⊤) :
    ∫⁻ t in Ioi 1, ∫⁻ y, (C + ∫⁻ s in Ioi 1, q (s, y)) * q (t, y) ∂ν < ⊤ := by
  obtain ⟨K, hK, hS⟩ := sq_lintegral_le hδ
  set S : N → ℝ≥0∞ := fun y => ∫⁻ s in Ioi 1, q (s, y)
  have hSm : Measurable S := hq.lintegral_prod_left'
  have h1 : ∫⁻ y, S y ^ 2 ∂ν < ⊤ := by
    rw [lintegral_lintegral_swap (by fun_prop)] at h
    refine (lintegral_mono fun y => hS (q := fun t => q (t, y)) (by fun_prop)).trans_lt ?_
    rw [lintegral_const_mul' _ _ hK]
    exact ENNReal.mul_lt_top hK.lt_top h
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h2 : ∀ y, ∫⁻ t in Ioi 1, (C + S y) * q (t, y) = (C + S y) * S y := fun y =>
    lintegral_const_mul _ (by fun_prop)
  refine (lintegral_congr h2).trans_lt ?_
  have h3 : ∀ s : ℝ≥0∞, s ≤ 1 + s ^ 2 := fun s => by
    rcases le_total s 1 with hs | hs
    · exact hs.trans le_self_add
    · exact (le_self_pow hs two_ne_zero).trans le_add_self
  refine (lintegral_mono (g := fun y => C * (1 + S y ^ 2) + S y ^ 2) fun y => ?_).trans_lt ?_
  · dsimp only
    rw [add_mul, ← sq]
    gcongr
    exact h3 _
  · rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ hC,
      lintegral_add_left (by fun_prop)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC.lt_top
      (ENNReal.add_lt_top.2 ⟨by simp, h1⟩), h1⟩

/-- The components of a two-form are not longer than the form. -/
theorem enorm_le_enorm_sqrt {V : Type*} [NormedAddCommGroup V] (F : Fin 4 → Fin 4 → V)
    (i l : Fin 4) : ‖F i l‖ₑ ≤ ‖√(∑ i, ∑ l, ‖F i l‖ ^ 2)‖ₑ := by
  rw [enorm_le_iff_norm_le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun l => ‖F i l‖ ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ l)).trans (Finset.single_le_sum
    (f := fun i => ∑ l, ‖F i l‖ ^ 2) (fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
    (Finset.mem_univ i)))

/-- A two-form is determined by its components in a turned frame. -/
theorem eq_of_rotated_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    {F F' : Fin 4 → Fin 4 → V} (h : rotated R F = rotated R F') : F = F' := by
  have h1 : ∀ i j, rotated R (F - F') i j = 0 := fun i j => by
    rw [← sub_eq_zero.2 (congrFun (congrFun h i) j)]
    simp only [rotated, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  have h2 := sum_norm_rotated_sq hR (F - F')
  simp only [h1, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at h2
  funext i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg ‖(F - F') i j‖).1 h2.symm i (Finset.mem_univ i)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sq_nonneg ‖(F - F') i j‖).1 h3 j (Finset.mem_univ j)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ}
  {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The exterior derivative at a point depends on the one-form near the point only. -/
theorem extDeriv_congr {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {a b : ι → M → ℍ[ℝ]} {x : M} (h : ∀ i, a i =ᶠ[𝓝 x] b i)
    (i l : ι) : extDeriv he a i l x = extDeriv he b i l x := by
  have h1 : ∀ i, mfderiv I 𝓘(ℝ, ℍ[ℝ]) (a i) x = mfderiv I 𝓘(ℝ, ℍ[ℝ]) (b i) x := fun i =>
    (h i).mfderiv_eq
  simp only [extDeriv, frameDeriv, h1, (h _).self_of_nhds]
  rfl

namespace IsProductEnd

/-- A closed two-form on a product end is a closed form on the cylinder, in its frame. -/
theorem exists_isClosedTwoForm (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (hF : IsClosedTwoForm he F) : ∃ F' : Fin 4 → Fin 4 → ℝ × N → ℍ[ℝ],
      IsClosedTwoForm (isLocalFrameOn_cylinderFrame hf) F' ∧
        ∀ i l (p : ℝ × N), 1 < p.1 → F' i l p = rotated (R p.2) (fun i l => F i l (j p)) i l := by
  obtain ⟨φ, hφ, hφ0, -, hφ1⟩ := exists_time_change 0
  have hΦ : ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞ (Prod.map φ id : ℝ × N → ℝ × N) :=
    hφ.contMDiff.prodMap contMDiff_id
  have hjΦ : ContMDiff (𝓘(ℝ).prod J) I ∞ (j ∘ Prod.map φ id) := fun p =>
    (h.contMDiffAt (p := Prod.map φ id p) (hφ0 p.1)).comp p (hΦ p)
  set c : ℝ × N → Fin 4 → ℝ := fun p => Fin.cons (deriv φ p.1) fun _ => 1
  have hA : ∀ (p : ℝ × N) i,
      mfderiv (𝓘(ℝ).prod J) I (j ∘ Prod.map φ id) p (cylinderFrame f i p) =
        ∑ k, (c p i * R p.2 i k) • e k ((j ∘ Prod.map φ id) p) := fun p i => by
    have h1 : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) (Prod.map φ id) p (cylinderFrame f i p) =
        c p i • cylinderFrame f i (Prod.map φ id p) := by
      have h2 : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) (Prod.map φ id) p = _ :=
        mfderiv_prodMap (p := p) (hφ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id
      refine (DFunLike.congr_fun h2 _).trans ?_
      have h3 (v : E') : (mfderiv J J (id : N → N) p.2 : E' →L[ℝ] E') v = v := by
        rw [mfderiv_id]
        rfl
      refine Fin.cases (Prod.ext ?_ ((h3 0).trans (smul_zero (A := E') (c p 0)).symm))
        (fun i => Prod.ext ?_ ((h3 _).trans (one_smul ℝ _).symm)) i
      · have h4 : mfderiv 𝓘(ℝ) 𝓘(ℝ) φ p.1 = fderiv ℝ φ p.1 := mfderiv_eq_fderiv
        exact (DFunLike.congr_fun h4 (1 : ℝ)).trans ((fderiv_apply_one_eq_deriv (f := φ)).trans
          (mul_one _).symm)
      · exact (map_zero (mfderiv 𝓘(ℝ) 𝓘(ℝ) φ p.1)).trans (smul_zero _).symm
    rw [mfderiv_comp p ((h.contMDiffAt (p := Prod.map φ id p) (hφ0 p.1)).mdifferentiableAt
      (by simp)) ((hΦ p).mdifferentiableAt (by simp))]
    refine (congrArg (mfderiv (𝓘(ℝ).prod J) I j (Prod.map φ id p)) h1).trans ?_
    rw [map_smul, h.mfderiv_eq _ i (hφ0 p.1), Finset.smul_sum]
    simp only [smul_smul]
    rfl
  refine ⟨_, hF.comp_map (isLocalFrameOn_cylinderFrame hf) hjΦ hA, fun i l p hp => ?_⟩
  have h1 : deriv φ p.1 = 1 := by
    have h2 : φ =ᶠ[𝓝 p.1] id := by
      filter_upwards [lt_mem_nhds hp] with t ht using hφ1 t (by linarith)
    rw [h2.deriv_eq, deriv_id]
  have h2 : ∀ i, c p i = 1 := Fin.cases h1 fun _ => rfl
  have h3 : Prod.map φ id p = p := Prod.ext (hφ1 p.1 (by linarith)) rfl
  simp only [h2, one_mul, Function.comp_apply, h3, rotated]

omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
/-- The exterior derivative of a one-form on the end in the frame of the cylinder. -/
theorem extDeriv_productForm (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) {b : Fin 4 → M → ℍ[ℝ]} {p : ℝ × N} (hp : 0 < p.1)
    (hb : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (b i) (j p)) (i l : Fin 4) :
    extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j b) i l p =
      rotated (R p.2) (fun i l => extDeriv he b i l (j p)) i l := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => b i (j p)) p := fun i =>
    (hb i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  rw [h.isProductPart.productForm_eq_formIn hf, extDeriv_formIn h1,
    h.isProductPart.frameMatrix_eq_turn hf]
  simp only [extDeriv, h.frameDeriv_comp hp (hb _), h.structureFunction_eq hf he hp]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] in
/-- A one-form on the cylinder is carried to the manifold, where it is cut off near the edge of the
end. -/
theorem exists_productForm_eq (h : IsProductEnd G f e τ R j) (hτ : Continuous τ)
    {a : Fin 4 → ℝ × N → ℍ[ℝ]} (ha : ∀ i, ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    ∃ b : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) ∧
      (∀ i x, τ x ≤ 1 → b i x = 0) ∧ (∀ i (p : ℝ × N), 0 < p.1 → ‖b i (j p)‖ ≤ ∑ k, ‖a k p‖) ∧
      ∀ i (p : ℝ × N), 2 < p.1 → productForm R j b i p = a i p := by
  classical
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ0 : ∀ t, t ≤ 1 → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ t, 2 ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  set c : Fin 4 → ℝ × N → ℍ[ℝ] := fun k p => χ p.1 • ∑ i, R p.2 i k • a i p
  have hc : ∀ k, ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (c k) := fun k =>
    (hχ.contMDiff.comp contMDiff_fst).smul (ContMDiff.sum fun i _ =>
      ((h.contMDiff_turn i k).comp contMDiff_snd).smul (ha i))
  set b : Fin 4 → M → ℍ[ℝ] := fun k x => if 0 < τ x then c k (j.symm x) else 0
  have hjs : ∀ x, 0 < τ x → x ∈ j.target ∧ (j.symm x).1 = τ x := fun x hx => by
    have h1 : x ∈ j.target := by
      rw [h.target_eq]
      exact hx
    have h2 := j.map_target h1
    rw [h.source_eq] at h2
    have h3 := h.height _ h2.1
    rw [j.right_inv h1] at h3
    exact ⟨h1, h3.symm⟩
  have hb0 : ∀ i x, τ x ≤ 1 → b i x = 0 := fun i x hx => by
    by_cases hx0 : 0 < τ x
    · simp only [b, if_pos hx0, c, (hjs x hx0).2, hχ0 _ hx, zero_smul]
    · exact if_neg hx0
  have hbj : ∀ i (p : ℝ × N), 0 < p.1 → b i (j p) = c i p := fun i p hp => by
    simp only [b, h.height p hp, if_pos hp, j.left_inv (h.mem_source hp)]
  refine ⟨b, fun i x => ?_, hb0, fun i p hp => ?_, fun i p hp => ?_⟩
  · rcases le_or_gt (τ x) 0 with hx | hx
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (gt_mem_nhds (hx.trans_lt one_pos))] with y hy
      exact hb0 i y hy.le
    · refine ((hc i _).comp x (h.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds (hjs x hx).1))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact if_pos hy
  · have hR : ∀ k, ‖R p.2 k i‖ ≤ 1 := fun k => entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).1 k i
    rw [hbj i p hp, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hR k)
  · simp only [productForm, hbj _ p (two_pos.trans hp), c, hχ1 _ hp.le, Finset.smul_sum,
      smul_smul, one_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem _), ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N]

/-- **A closed two-form which decays on a product end is exact far out**, and the product with the
primitive is integrable. -/
theorem exists_extDeriv_eq (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (hτ : Continuous τ) (hF : IsClosedTwoForm he F) {δ : ℝ} (hδ : 0 < δ)
    (hFδ : ∀ i l, MemLp (fun x => Real.exp (δ * τ x) • F i l x) 2
      ((frameVolume e).restrict (τ ⁻¹' Ioi 1))) :
    ∃ b : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) ∧
      Integrable (fun x => (∑ i, ‖b i x‖) * ∑ i, ∑ l, ‖F i l x‖) (frameVolume e) ∧
      ∀ x, 3 ≤ τ x → ∀ i l, F i l x = extDeriv he b i l x := by
  have hfin := SeibergWitten.isFiniteMeasure_frameVolume hf
  obtain ⟨F', hF', hFF'⟩ := h.exists_isClosedTwoForm hf hF
  -- the norms of the two forms
  set q : ℝ × N → ℝ := fun p => √(∑ i, ∑ l, ‖F' i l p‖ ^ 2)
  set Q : M → ℝ := fun x => √(∑ i, ∑ l, ‖F i l x‖ ^ 2)
  have hq : Continuous q := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hF'.contMDiff i l).continuous.norm.pow 2).sqrt
  have hQ : Continuous Q := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hF.contMDiff i l).continuous.norm.pow 2).sqrt
  have hqQ : ∀ t, 1 < t → ∀ y, q (t, y) = Q (j (t, y)) := fun t ht y => by
    simp only [q, Q, hFF' _ _ (t, y) ht, sum_norm_rotated_sq
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1]
  have hS : MeasurableSet (Ioi (1 : ℝ)) := measurableSet_Ioi
  have hS0 : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have h1 : ∫⁻ t in Ioi 1, ∫⁻ y, (ENNReal.ofReal (Real.exp (δ * t)) * ‖q (t, y)‖ₑ) ^ 2
      ∂frameVolume f < ⊤ := by
    have h2 := h.setLIntegral_eq hf he hS hS0 hτ.measurable
      (F := fun x => (ENNReal.ofReal (Real.exp (δ * τ x)) * ‖Q x‖ₑ) ^ 2)
      (by have := hτ.measurable; have := hQ.measurable; fun_prop)
    rw [setLIntegral_congr_fun hS (g := fun t => ∫⁻ y,
      (ENNReal.ofReal (Real.exp (δ * τ (j (t, y)))) * ‖Q (j (t, y))‖ₑ) ^ 2 ∂frameVolume f)
      fun t ht => lintegral_congr fun y => by rw [h.height (t, y) (hS0 ht), hqQ t ht], ← h2]
    have h3 : Integrable (fun x => ∑ i, ∑ l, ‖Real.exp (δ * τ x) • F i l x‖ ^ 2)
        ((frameVolume e).restrict (τ ⁻¹' Ioi 1)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
        (hFδ i l).integrable_norm_pow two_ne_zero
    refine (lintegral_congr fun x => ?_).trans_lt h3.lintegral_lt_top
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_pow (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _)]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  have h2 : ∀ {C : ℝ≥0∞}, C ≠ ⊤ → ∫⁻ t in Ioi 1, ∫⁻ y, (C + ∫⁻ s in Ioi 1, ‖q (s, y)‖ₑ) *
      ‖q (t, y)‖ₑ ∂frameVolume f < ⊤ := fun hC =>
    lintegral_add_mul_lt_top hδ (q := fun p => ‖q p‖ₑ) hq.measurable.enorm hC h1
  -- the primitive on the cylinder
  have hint : ∀ i l, Integrable (F' i l) ((volume.restrict (Ioi 1)).prod (frameVolume f)) :=
      fun i l => by
    refine ⟨(hF'.contMDiff i l).continuous.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun p => enorm_le_enorm_sqrt (fun i l => F' i l p) i l).trans_lt ?_
    rw [lintegral_prod _ hq.measurable.enorm.aemeasurable]
    refine (lintegral_mono fun t => lintegral_mono fun y => ?_).trans_lt (h2 ENNReal.one_ne_top)
    exact le_mul_of_one_le_left zero_le le_self_add
  obtain ⟨a, ha, ha0, haF⟩ := hF'.exists_temporalPrimitive (hf := hf) hint
  obtain ⟨C, hC⟩ := (isCompact_univ (X := N)).exists_bound_of_continuousOn
    (f := fun y => ∑ k, ‖a k (1, y)‖) (continuous_finsetSum _ fun k _ =>
      ((ha k).continuous.comp (Continuous.prodMk_right 1)).norm).continuousOn
  have hat : ∀ k t y, 1 < t → ‖a k (t, y)‖ₑ ≤ ENNReal.ofReal C + ∫⁻ s in Ioi 1, ‖q (s, y)‖ₑ :=
      fun k t y ht => by
    have h3 : ‖a k (1, y)‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((Finset.single_le_sum (f := fun k => ‖a k (1, y)‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ k)).trans
        ((Real.le_norm_self _).trans (hC y (mem_univ y))))
    have h4 : ∀ s, HasDerivAt (fun s => a k (s, y)) (F' 0 k (s, y)) s := fun s => by
      have h5 := (((ha k).comp (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ)
        (𝓘(ℝ).prod J) ∞ fun s : ℝ => (s, y))).contDiff.differentiable (by simp) s).hasDerivAt
      refine h5.congr_deriv ?_
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · simp only [ha0, hF'.apply_self]
        exact deriv_const _ _
      · rw [← haF, extDeriv_cylinderFrame_zero_succ hf ha, ha0]
        refine (sub_zero _).symm.trans (congrArg _ (DFunLike.congr_fun
          (mfderiv_const (I := J) (I' := 𝓘(ℝ, ℍ[ℝ])) (c := (0 : ℍ[ℝ])) (x := y)) (f i y)).symm)
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := t) (fun s _ => h4 s)
      (((hF'.contMDiff 0 k).continuous.comp (Continuous.prodMk_left y)).intervalIntegrable 1 t)
    rw [← add_sub_cancel (a k (1, y)) (a k (t, y)), ← h5, intervalIntegral.integral_of_le ht.le]
    refine (enorm_add_le _ _).trans (add_le_add h3 ((enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono fun s => enorm_le_enorm_sqrt (fun i l => F' i l (s, y)) 0 k).trans
      (lintegral_mono_set Ioc_subset_Ioi_self))))
  obtain ⟨b, hb, hb0, hba, hbp⟩ := h.exists_productForm_eq hτ ha
  refine ⟨b, hb, ?_, fun x hx => ?_⟩
  · set W : M → ℝ := fun x => (∑ i, ‖b i x‖) * ∑ i, ∑ l, ‖F i l x‖
    have hW : Continuous W := (continuous_finsetSum _ fun i _ => (hb i).continuous.norm).mul
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
        (hF.contMDiff i l).continuous.norm)
    rw [← integrableOn_iff_integrable_of_support_subset (s := τ ⁻¹' Ioi 1) fun x hx => by
      by_contra h3
      refine hx ?_
      simp only [W, hb0 _ x (not_lt.1 h3), norm_zero, Finset.sum_const_zero, zero_mul]]
    refine ⟨hW.aestronglyMeasurable, ?_⟩
    have h3 := h.setLIntegral_eq hf he hS hS0 hτ.measurable (F := fun x => ‖W x‖ₑ)
      hW.measurable.enorm
    have h4 : ∀ t ∈ Ioi (1 : ℝ), ∀ y, ‖W (j (t, y))‖ₑ ≤
        256 * ((ENNReal.ofReal C + ∫⁻ s in Ioi 1, ‖q (s, y)‖ₑ) * ‖q (t, y)‖ₑ) := fun t ht y => by
      set A : ℝ≥0∞ := ENNReal.ofReal C + ∫⁻ s in Ioi 1, ‖q (s, y)‖ₑ
      have h5 : ‖∑ i, ‖b i (j (t, y))‖‖ₑ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, A := by
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [enorm_norm]
        have h6 : ‖b i (j (t, y))‖ₑ ≤ ‖∑ k, ‖a k (t, y)‖‖ₑ := by
          rw [enorm_le_iff_norm_le]
          exact (hba i (t, y) (hS0 ht)).trans (Real.le_norm_self _)
        refine h6.trans ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        rw [enorm_norm]
        exact hat k t y ht
      have h6 : ‖∑ i, ∑ l, ‖F i l (j (t, y))‖‖ₑ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, ‖q (t, y)‖ₑ := by
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (enorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
        rw [enorm_norm, hqQ t ht]
        exact enorm_le_enorm_sqrt (fun i l => F i l (j (t, y))) i l
      rw [enorm_mul]
      refine (mul_le_mul' h5 h6).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine h3.trans_lt ((setLIntegral_mono' hS fun t ht => lintegral_mono (h4 t ht)).trans_lt ?_)
    simp only [lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 256))]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (h2 ENNReal.ofReal_ne_top)
  · obtain ⟨y, hy⟩ := h.exists_eq (x := x) (by linarith)
    have hx2 : 2 < τ x := by linarith
    have h4 : ∀ i, productForm R j b i =ᶠ[𝓝 (τ x, y)] a i := fun i => by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds
        (show 2 < ((τ x, y) : ℝ × N).1 from hx2))] with p hp using hbp i p hp
    have h5 : rotated (R y) (fun i l => F i l (j (τ x, y))) =
        rotated (R y) fun i l => extDeriv he b i l (j (τ x, y)) := by
      funext i l
      refine (hFF' i l (τ x, y) (one_lt_two.trans hx2)).symm.trans (Eq.trans ?_
        (h.extDeriv_productForm hf he (p := (τ x, y)) (two_pos.trans hx2)
          (fun i => (hb i _).mdifferentiableAt (by simp)) i l))
      rw [← haF, extDeriv_congr _ h4]
    have h6 := eq_of_rotated_eq (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 h5
    rw [hy] at h6
    exact fun i l => congrFun (congrFun h6 i) l

end IsProductEnd

end FurtherProofs.PropertyP
