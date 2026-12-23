import Canon.Lemmas.LatticeDynamics.GapProjectionEigen
import Canon.Lemmas.LatticeDynamics.MinMax
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# Keeping a gap along a segment of Hamiltonians

Let a nonnegative operator have gap one above its kernel, and suppose that along every initial
piece of a segment starting at it on which the gap above as many levels stays at least one half,
the operator at the end is unitarily a scalar plus the first one plus a small relatively bounded
term plus a small remainder.  Then the gap stays close to one on the whole segment.

* `LatticeDynamics.abs_eigenvalues_sub_le`: the sorted eigenvalues are one-Lipschitz.
* `LatticeDynamics.gapProjection_eq_of_one_sub_le`: the projection on the kernel.
* `LatticeDynamics.exists_bands_of_gap_bootstrap`: the bands at the end of the segment.
-/

open Module Set
open scoped InnerProductSpace ComplexOrder

namespace LatticeDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A sorted eigenvalue exceeds the same one of another operator by at most their distance. -/
theorem eigenvalues_le_add_norm_sub {S T : E →L[ℂ] E} (hS : (S : E →ₗ[ℂ] E).IsSymmetric)
    (hT : (T : E →ₗ[ℂ] E).IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) :
    hS.eigenvalues hn i ≤ hT.eigenvalues hn i + ‖S - T‖ := by
  rw [← sub_le_iff_le_add]
  set b := hS.eigenvectorBasis hn
  have hb : LinearIndependent ℂ fun j : Finset.Iic i => b j :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  refine le_eigenvalues_of_subspace hT hn i
    (Submodule.span ℂ (Set.range fun j : Finset.Iic i => b j))
    (by rw [finrank_span_eq_card hb, Fintype.card_coe, Fin.card_Iic]; omega) fun x hx => ?_
  have hzero : ∀ j, i < j → b.repr x j = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      intro j hj
      have : (l : Fin n) ≠ j := ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.1 l.2) hj)
      simp [OrthonormalBasis.repr_self, this.symm]
    | zero => simp
    | add y z _ _ hy hz => intro j hj; simp [hy j hj, hz j hj]
    | smul c y _ hy => intro j hj; simp [hy j hj]
  have hsum : ∑ j, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  have h₁ : hS.eigenvalues hn i * ‖x‖ ^ 2 ≤ RCLike.re ⟪(S : E →ₗ[ℂ] E) x, x⟫_ℂ := by
    rw [re_inner_apply_eq_sum hS hn, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : i < j
    · simp [hzero j hj, b]
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn (not_lt.1 hj)) (sq_nonneg _)
  have h₂ : RCLike.re ⟪S x, x⟫_ℂ - RCLike.re ⟪T x, x⟫_ℂ ≤ ‖S - T‖ * ‖x‖ ^ 2 := by
    rw [← map_sub, ← inner_sub_left, ← sub_apply]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((S - T).le_opNorm x) (norm_nonneg x)
  simp only [ContinuousLinearMap.coe_coe] at h₁ ⊢
  linarith

/-- The sorted eigenvalues are one-Lipschitz in the operator norm. -/
theorem abs_eigenvalues_sub_le {S T : E →L[ℂ] E} (hS : (S : E →ₗ[ℂ] E).IsSymmetric)
    (hT : (T : E →ₗ[ℂ] E).IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) :
    |hS.eigenvalues hn i - hT.eigenvalues hn i| ≤ ‖S - T‖ := by
  have h₁ := eigenvalues_le_add_norm_sub hS hT hn i
  have h₂ := eigenvalues_le_add_norm_sub hT hS hn i
  rw [norm_sub_rev] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [CompleteSpace E]

/-- A real spectral value is one of the sorted eigenvalues. -/
theorem exists_eigenvalues_eq_of_mem_spectrum {T : E →L[ℂ] E}
    (hT : (T : E →ₗ[ℂ] E).IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) {r : ℝ}
    (hr : r ∈ spectrum ℝ T) : ∃ i, hT.eigenvalues hn i = r := by
  rw [← spectrum.preimage_algebraMap (R := ℝ) ℂ, mem_preimage, ContinuousLinearMap.spectrum_eq,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq hn hr
  exact ⟨i, Complex.ofReal_injective (by simpa using hi)⟩

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A larger operator has a larger form. -/
theorem re_inner_le_of_le {S T : E →L[ℂ] E} (h : S ≤ T) (x : E) :
    RCLike.re ⟪S x, x⟫_ℂ ≤ RCLike.re ⟪T x, x⟫_ℂ := by
  have h' := ((ContinuousLinearMap.le_def S T).1 h).2 x
  rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left, map_sub] at h'
  linarith

omit [FiniteDimensional ℂ E] in
/-- A star projection has as its form the squared norm of the image. -/
theorem re_inner_projection_apply {q : E →L[ℂ] E} (hq : IsStarProjection q) (x : E) :
    RCLike.re ⟪q x, x⟫_ℂ = ‖q x‖ ^ 2 := by
  have h := hq.isSelfAdjoint.isSymmetric (q x) x
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← mul_apply_eq_comp, hq.isIdempotentElem.eq] at h
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- For an operator killed by a star projection and at least its complement, the projection below
zero is that projection. -/
theorem gapProjection_eq_of_one_sub_le {H p : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hp : IsStarProjection p) (hHp : H * p = 0) (hgap : 1 - p ≤ H) :
    gapProjection H 0 = p := by
  set b := hH.isSymmetric.eigenvectorBasis rfl
  refine ContinuousLinearMap.coe_inj.1 (b.toBasis.ext fun i => ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  set l := hH.isSymmetric.eigenvalues rfl i
  have hv : H (b i) = (l : ℂ) • b i := hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [gapProjection, cfc_apply_eigenvector hH _ hv]
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have hform : RCLike.re ⟪H (b i), b i⟫_ℂ = l := by
    rw [hv, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  by_cases hl : l ≤ 0
  · have h := re_inner_le_of_le hgap (b i)
    rw [re_inner_projection_apply hp.one_sub, hform] at h
    have h0 : (1 - p) (b i) = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg ((1 - p) (b i))])
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h0
    rw [indicator_of_mem (mem_Iic.2 hl), ← h0]
    simp
  · have hpH : p * H = 0 := by
      simpa [hp.isSelfAdjoint.star_eq, hH.star_eq] using congr(star $hHp)
    have h := DFunLike.congr_fun hpH (b i)
    rw [mul_apply_eq_comp, hv, map_smul, zero_apply, smul_eq_zero] at h
    rw [indicator_of_notMem (fun h' => hl (mem_Iic.1 h')),
      h.resolve_left (Complex.ofReal_ne_zero.2 (ne_of_gt (not_le.1 hl)))]
    simp

/-- A real function on the unit interval that starts above a level and is above it at the end of
every initial piece on which it is at least that level stays above it. -/
theorem lt_of_continuousOn_bootstrap {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : c < f 0)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc 0 x, c ≤ f y) → c < f x) :
    ∀ x ∈ Icc (0 : ℝ) 1, c < f x := by
  by_contra hne
  push Not at hne
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨x, ⟨hx, hfx⟩, hmin⟩ := hK.exists_isLeast hne
  have hlt : ∀ y ∈ Icc (0 : ℝ) x, y ≠ x → c < f y := fun y hy hyx => not_le.1 fun hle =>
    hyx (le_antisymm hy.2 (hmin ⟨⟨hy.1, hy.2.trans hx.2⟩, hle⟩))
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
    ⟨hfx, h0.le⟩
  have hyx : y = x := by_contra fun hne' => absurd (hlt y hy hne') (by rw [hfy]; exact lt_irrefl c)
  refine not_lt.2 (mem_preimage.1 hfx : f x ≤ c) (h x hx fun z hz => ?_)
  rcases eq_or_ne z x with rfl | hz'
  · rw [← hyx, hfy]
  · exact (hlt z hz hz').le

/-- The bands of an operator that is unitarily a scalar plus a nonnegative operator with gap one
above its kernel plus a relatively bounded term plus a remainder. -/
theorem bands_of_unitary_relBound {T H₀ p U W R : E →L[ℂ] E} (hT : (T : E →ₗ[ℂ] E).IsSymmetric)
    {n : ℕ} (hn : finrank ℂ E = n) (hU : U ∈ unitary (E →L[ℂ] E))
    (hp : IsStarProjection p) (hHp : H₀ * p = 0) (hgap : 1 - p ≤ H₀) {e b δ : ℝ} (hb : b ≤ 1)
    (hdec : star U * T * U = (e : ℂ) • 1 + H₀ + W + R)
    (hW₁ : -(b • H₀) ≤ W) (hW₂ : W ≤ b • H₀) (hR : ‖R‖ ≤ δ) :
    (∀ i, e - δ ≤ hT.eigenvalues hn i) ∧
      (∀ i : Fin n, n - finrank ℂ p.range ≤ i → hT.eigenvalues hn i ≤ e + δ) ∧
      ∀ i : Fin n, (i : ℕ) < n - finrank ℂ p.range → e + (1 - b) - δ ≤ hT.eigenvalues hn i := by
  have hUU : ∀ x, U (star U x) = x := fun x => by
    simpa using DFunLike.congr_fun (Unitary.mul_star_self_of_mem hU) x
  have hUU' : ∀ x, star U (U x) = x := fun x => by
    simpa using DFunLike.congr_fun (Unitary.star_mul_self_of_mem hU) x
  have hinner : ∀ a x, ⟪U a, x⟫_ℂ = ⟪a, star U x⟫_ℂ := fun a x => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hnorm : ∀ x, ‖star U x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hinner, hUU, inner_self_eq_norm_sq]
  have hinj : Function.Injective (U : E →ₗ[ℂ] E) := fun a a' h => by
    simpa [hUU'] using congrArg (fun v => (star U : E →L[ℂ] E) v) h
  have key := spectral_bands_of_relBound hT hn
    (H := ((U * H₀ * star U : E →L[ℂ] E) : E →ₗ[ℂ] E))
    (W := ((U * (W + R) * star U : E →L[ℂ] E) : E →ₗ[ℂ] E)) (e := e) (δ := δ) hb
    (p.range.map (U : E →ₗ[ℂ] E)) (fun x => ?_) (fun x => ?_) ?_ (fun x hx => ?_) fun x => ?_
  · rwa [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj p.range).symm] at key
  · have h := congrArg (fun A : E →L[ℂ] E => U (A (star U x))) hdec
    simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
      hUU] at h
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, add_apply, map_add, h]
    abel
  · simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hinner]
    refine le_trans ?_ (re_inner_le_of_le hgap _)
    rw [re_inner_projection_apply hp.one_sub]
    positivity
  · rintro - ⟨_, ⟨y, rfl⟩, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hUU']
    rw [show H₀ (p y) = 0 from DFunLike.congr_fun hHp y, map_zero]
  · simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hinner]
    set y := star U x with hy
    have hpy : p y = 0 := by
      have h := hx (U (p y)) ⟨p y, ⟨y, rfl⟩, rfl⟩
      rw [hinner, ← hy] at h
      have h' := re_inner_projection_apply hp y
      rw [h] at h'
      simpa using h'.symm
    have h := re_inner_le_of_le hgap y
    rw [re_inner_projection_apply hp.one_sub, sub_apply, one_apply_eq_self, hpy, sub_zero] at h
    rwa [← hnorm]
  · simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hinner, add_apply, inner_add_left,
      map_add, ← hnorm x]
    set y := star U x
    have h₁ := re_inner_le_of_le hW₁ y
    have h₂ := re_inner_le_of_le hW₂ y
    rw [neg_apply, inner_neg_left, map_neg] at h₁
    rw [← Complex.coe_smul, smul_apply, inner_smul_left, Complex.conj_ofReal] at h₁ h₂
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h₁ h₂ ⊢
    have h₃ : |(⟪R y, y⟫_ℂ).re| ≤ δ * ‖y‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((R.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hR (norm_nonneg y))) (norm_nonneg y)
    have h₄ := abs_le.1 h₃
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The gap stays along the segment.** -/
theorem exists_bands_of_gap_bootstrap {H₀ V p : E →L[ℂ] E} (h₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hp : IsStarProjection p) (hHp : H₀ * p = 0) (hgap : 1 - p ≤ H₀)
    {n k : ℕ} (hn : finrank ℂ E = n) (hk : finrank ℂ p.range = k) (hk0 : 0 < k) (hkn : k < n)
    {b δ : ℝ} (hδ : 0 ≤ δ) (hsmall : b + 2 * δ < 1 / 2)
    (hdec : ∀ x ∈ Icc (0 : ℝ) 1, ∀ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1,
        spectrum ℝ (H₀ + s • (x • V)) ∩ Ioo (m s) (m s + 1 / 2) = ∅) →
      gapProjection H₀ (m 0) = p →
      ∃ (e : ℝ) (U W R : E →L[ℂ] E), U ∈ unitary (E →L[ℂ] E) ∧
        star U * (H₀ + x • V) * U = (e : ℂ) • 1 + H₀ + W + R ∧
        -(b • H₀) ≤ W ∧ W ≤ b • H₀ ∧ ‖R‖ ≤ δ)
    (hT : ((H₀ + V : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric) :
    ∃ e, (∀ i, e - δ ≤ hT.eigenvalues hn i) ∧
      (∀ i : Fin n, n - k ≤ i → hT.eigenvalues hn i ≤ e + δ) ∧
      ∀ i : Fin n, (i : ℕ) < n - k → e + (1 - b) - δ ≤ hT.eigenvalues hn i := by
  have hsym : ∀ x : ℝ, ((H₀ + x • V : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := fun x =>
    (h₀.add (IsSelfAdjoint.smul (IsSelfAdjoint.all x) hV)).isSymmetric
  set ev : ℝ → Fin n → ℝ := fun x => (hsym x).eigenvalues hn with hev
  set lo : Fin n := ⟨n - k, by omega⟩
  set hi : Fin n := ⟨n - k - 1, by omega⟩
  have hcont : ∀ i, Continuous fun x => ev x i := fun i =>
    (LipschitzWith.of_dist_le_mul (K := ‖V‖₊) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      refine (abs_eigenvalues_sub_le (hsym x) (hsym y) hn i).trans ?_
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm, coe_nnnorm]
      ).continuous
  -- the bands at the start
  have h0 : ev 0 lo = 0 ∧ 1 ≤ ev 0 hi := by
    obtain ⟨g₁, g₂, g₃⟩ := bands_of_unitary_relBound (hsym 0) hn (one_mem _) hp hHp hgap
      (W := 0) (R := 0) (e := 0) (b := 0) (δ := 0) zero_le_one
      (by simp) (by simp) (by simp) (by simp)
    rw [hk] at g₂ g₃
    have l₁ := g₁ lo
    have l₂ := g₂ lo le_rfl
    have l₃ := g₃ hi (by show n - k - 1 < n - k; omega)
    exact ⟨le_antisymm (by simpa [hev] using l₂) (by simpa [hev] using l₁),
      by simpa [hev] using l₃⟩
  have hbands : ∀ x ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc 0 x, 1 / 2 ≤ ev y hi - ev y lo) →
      ∃ e, (∀ i, e - δ ≤ ev x i) ∧ (∀ i : Fin n, n - k ≤ i → ev x i ≤ e + δ) ∧
        ∀ i : Fin n, (i : ℕ) < n - k → e + (1 - b) - δ ≤ ev x i := by
    intro x hx hall
    have hgapseg : ∀ t ∈ Icc (0 : ℝ) 1, spectrum ℝ (H₀ + t • (x • V)) ∩
        Ioo (ev (t * x) lo) (ev (t * x) lo + 1 / 2) = ∅ := fun t ht => by
      rw [smul_smul]
      refine eq_empty_iff_forall_notMem.2 fun r ⟨hr, hr₁, hr₂⟩ => ?_
      obtain ⟨i, rfl⟩ := exists_eigenvalues_eq_of_mem_spectrum (hsym (t * x)) hn hr
      have hy := hall (t * x) ⟨mul_nonneg ht.1 hx.1, mul_le_of_le_one_left hx.1 ht.2⟩
      rcases le_or_gt lo i with h | h
      · exact absurd ((hsym (t * x)).eigenvalues_antitone hn h) (not_le.2 hr₁)
      · have h' : i ≤ hi := by
          have : (i : ℕ) < n - k := h
          show (i : ℕ) ≤ n - k - 1
          omega
        have := (hsym (t * x)).eigenvalues_antitone hn h'
        simp only [hev] at hy hr₂
        linarith
    obtain ⟨e, U, W, R, hU, hd, hW₁, hW₂, hR⟩ := hdec x hx (fun t => ev (t * x) lo)
      ((hcont lo).comp (continuous_mul_const x)).continuousOn hgapseg
      (by simpa [h0.1] using gapProjection_eq_of_one_sub_le h₀ hp hHp hgap)
    refine ⟨e, ?_⟩
    rw [← hk]
    exact bands_of_unitary_relBound (hsym x) hn hU hp hHp hgap (by linarith) hd hW₁ hW₂ hR
  have hgapx : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 < ev x hi - ev x lo :=
    lt_of_continuousOn_bootstrap (f := fun x => ev x hi - ev x lo)
      ((hcont hi).sub (hcont lo)).continuousOn (by rw [h0.1]; linarith [h0.2]) fun x hx hall => by
        obtain ⟨e, -, g₂, g₃⟩ := hbands x hx hall
        have l₂ := g₂ lo le_rfl
        have l₃ := g₃ hi (by show n - k - 1 < n - k; omega)
        linarith
  have := hbands 1 (right_mem_Icc.2 zero_le_one) fun y hy => (hgapx y hy).le
  simpa only [hev, one_smul] using this

end LatticeDynamics
