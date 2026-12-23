/-
Generic translates of a line times the plane against surfaces and curves.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Generic lines of the line times the plane

The line `ℝ × {w}` misses a smooth curve of `ℝ × ℂ`, and is transverse to a smooth surface, for
almost every `w`.  The curve is given by an equation with values in the plane and the surface by a
real one, with surjective derivatives.

## Main results

* `HandleCalculus.Calculus.ae_notMem_zeros`, `HandleCalculus.Calculus.ae_deriv_ne_zero`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

namespace HandleCalculus.Calculus

private abbrev E := ℝ × ℂ

/-- If each point of a set has a neighbourhood in which the set has a null image, the whole image
is null. -/
private theorem null_image_of_locally {S : Set E} {f : E → ℂ}
    (h : ∀ p ∈ S, ∃ V ∈ 𝓝 p, volume (f '' (S ∩ V)) = 0) : volume (f '' S) = 0 := by
  choose! V hV h0 using h
  obtain ⟨t, ht, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) fun p hp => mem_nhdsWithin_of_mem_nhds (hV p hp)
  refine measure_mono_null (t := ⋃ p ∈ t, f '' (S ∩ V p)) ?_
    ((measure_biUnion_null_iff htc).2 fun p hp => h0 p (ht hp))
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcov hq)
  exact mem_iUnion₂.2 ⟨p, hp, q, ⟨hq, hqp⟩, rfl⟩

/-- A local inverse of a map with bijective derivative. -/
private theorem exists_inverse {Φ : E → E} {p : E} (hΦ : ContDiffAt ℝ ∞ Φ p)
    (hb : Bijective (fderiv ℝ Φ p)) :
    ∃ (Ψ : E → E) (V : Set E) (W : Set E), IsOpen V ∧ p ∈ V ∧ IsOpen W ∧ MapsTo Φ V W ∧
      (∀ q ∈ V, Ψ (Φ q) = q) ∧ (∀ q ∈ W, DifferentiableAt ℝ Ψ q) ∧
      ∀ q ∈ V, ∀ v, fderiv ℝ Ψ (Φ q) (fderiv ℝ Φ q v) = v := by
  set L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap hb).toContinuousLinearEquiv
  have hL : HasFDerivAt Φ (L : E →L[ℝ] E) p := (hΦ.differentiableAt (by simp)).hasFDerivAt
  set e := hΦ.toOpenPartialHomeomorph Φ hL (by simp)
  have he : (e : E → E) = Φ := hΦ.toOpenPartialHomeomorph_coe hL (by simp)
  have hp : p ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hinv : ContDiffAt ℝ ∞ e.symm (Φ p) := hΦ.to_localInverse hL (by simp)
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1
    ((hinv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  obtain ⟨V₁, hV₁, hV₁o, hpV₁⟩ := eventually_nhds_iff.1
    ((hΦ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have hdW : ∀ q ∈ W, DifferentiableAt ℝ e.symm q := fun q hq =>
    (hW q hq).differentiableAt (by simp)
  refine ⟨e.symm, e.source ∩ e ⁻¹' W ∩ V₁, W, (e.isOpen_inter_preimage hWo).inter hV₁o,
    ⟨⟨hp, by show e p ∈ W; rwa [he]⟩, hpV₁⟩, hWo, fun q hq => ?_, fun q hq => ?_, hdW,
    fun q hq v => ?_⟩
  · show Φ q ∈ W
    rw [← he]
    exact hq.1.2
  · rw [← he]
    exact e.left_inv hq.1.1
  · have hev : e.symm ∘ Φ =ᶠ[𝓝 q] id := by
      filter_upwards [e.open_source.mem_nhds hq.1.1] with r hr
      show e.symm (Φ r) = r
      rw [← he]
      exact e.left_inv hr
    have h1 := (hdW (Φ q) (by rw [← he]; exact hq.1.2)).hasFDerivAt.comp q
      ((hV₁ q hq.2).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hev)) v

/-- The image of a set where a map of the plane to itself kills a vector is null. -/
private theorem null_image_of_kills {S : Set ℂ} {R : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hR : ∀ v ∈ S, HasFDerivAt R (D v) v) {a : ℂ} (ha : a ≠ 0) (h0 : ∀ v ∈ S, D v a = 0) :
    volume (R '' S) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun v hv => (hR v hv).hasFDerivWithinAt) fun v hv => by
      refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => ha ?_
      exact (Submodule.eq_bot_iff _).1 h a (h0 v hv)

variable {U : Set E}

/-- Almost every line misses a curve given by an equation with surjective derivative. -/
theorem ae_notMem_zeros (hU : IsOpen U) {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ᵐ w : ℂ, ∀ s, (s, w) ∈ U → F (s, w) = 0 → ¬Surjective (fderiv ℝ F (s, w)) := by
  set S := {p : E | p ∈ U ∧ F p = 0 ∧ Surjective (fderiv ℝ F p)}
  suffices volume (Prod.snd '' S) = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with w hw s hs h0 hsur
    exact hw ⟨(s, w), ⟨hs, h0, hsur⟩, rfl⟩
  refine null_image_of_locally fun p hp => ?_
  obtain ⟨hpU, hp0, hsur⟩ := hp
  have hFp : ContDiffAt ℝ ∞ F p := hF.contDiffAt (hU.mem_nhds hpU)
  set D := fderiv ℝ F p
  obtain ⟨a, ha, ha0⟩ : ∃ a : E, D a = 0 ∧ a ≠ 0 := by
    have h := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] ℂ)
    rw [show Module.finrank ℝ E = 3 by simp [Module.finrank_prod, Complex.finrank_real_complex]]
      at h
    have hle : Module.finrank ℝ (LinearMap.range (D : E →ₗ[ℝ] ℂ)) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq Complex.finrank_real_complex
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 fun hb : LinearMap.ker (D : E →ₗ[ℝ] ℂ) = ⊥ =>
      by rw [hb, finrank_bot] at h; omega
    exact ⟨a, ha, ha0⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ a ≠ 0 := SeparatingDual.exists_ne_zero ha0
  set Φ : E → E := fun q => (ℓ q, F q)
  have hΦ : ContDiffAt ℝ ∞ Φ p := ℓ.contDiff.contDiffAt.prodMk hFp
  have hΦd : fderiv ℝ Φ p = ℓ.prod D :=
    (ℓ.hasFDerivAt.prodMk (hFp.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsur' : Surjective (ℓ.prod D) := fun y => by
    obtain ⟨q, hq⟩ := hsur y.2
    refine ⟨q + ((y.1 - ℓ q) / ℓ a) • a, Prod.ext ?_ ?_⟩
    · show ℓ (q + ((y.1 - ℓ q) / ℓ a) • a) = y.1
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ]
      ring
    · show D (q + ((y.1 - ℓ q) / ℓ a) • a) = y.2
      rw [map_add, map_smul, ha, smul_zero, add_zero, hq]
  have hbij : Bijective (fderiv ℝ Φ p) := by
    rw [hΦd]
    exact ⟨(LinearMap.injective_iff_surjective (f := (ℓ.prod D).toLinearMap)).2 hsur', hsur'⟩
  obtain ⟨Ψ, V, W, hV, hpV, -, hVW, hleft, hd, -⟩ := exists_inverse hΦ hbij
  refine ⟨V, hV.mem_nhds hpV, measure_mono_null (t := (fun v : ℂ => (Ψ (v.re, 0)).2) ''
    {v | (v.re, (0 : ℂ)) ∈ W}) ?_ ?_⟩
  · rintro _ ⟨q, ⟨⟨-, hq0, -⟩, hqV⟩, rfl⟩
    have h : Φ q = (ℓ q, 0) := by simp only [Φ, hq0]
    refine ⟨(ℓ q : ℂ), ?_, ?_⟩
    · show (((ℓ q : ℂ)).re, (0 : ℂ)) ∈ W
      rw [Complex.ofReal_re, ← h]
      exact hVW hqV
    · show (Ψ (((ℓ q : ℂ)).re, 0)).2 = q.2
      rw [Complex.ofReal_re, ← h, hleft q hqV]
  · refine null_image_of_kills (D := fun v => (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      ((fderiv ℝ Ψ (v.re, 0)).comp (Complex.reCLM.prod 0))) (fun v hv => ?_)
      Complex.I_ne_zero fun v _ => by simp [← Prod.zero_eq_mk]
    exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp v ((hd _ hv).hasFDerivAt.comp v
      (Complex.reCLM.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℂ) v)))

/-- Almost every line is transverse to a surface given by a real equation with nonzero
derivative. -/
theorem ae_deriv_ne_zero (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ᵐ w : ℂ, ∀ s, (s, w) ∈ U → g (s, w) = 0 → fderiv ℝ g (s, w) ≠ 0 →
      fderiv ℝ g (s, w) (1, 0) ≠ 0 := by
  set S := {p : E | p ∈ U ∧ g p = 0 ∧ fderiv ℝ g p ≠ 0 ∧ fderiv ℝ g p (1, 0) = 0}
  suffices volume (Prod.snd '' S) = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with w hw s hs h0 hne h1
    exact hw ⟨(s, w), ⟨hs, h0, hne, h1⟩, rfl⟩
  refine null_image_of_locally fun p hp => ?_
  obtain ⟨hpU, hp0, hne, hp1⟩ := hp
  have hgp : ContDiffAt ℝ ∞ g p := hg.contDiffAt (hU.mem_nhds hpU)
  set L := fderiv ℝ g p
  set ℓ : E →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp
    ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  set Φ : E → E := fun q => (q.1, (g q : ℂ) + (ℓ q : ℂ) * Complex.I)
  have hΦ : ContDiffAt ℝ ∞ Φ p := contDiffAt_fst.prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hgp).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p ℓ.contDiff.contDiffAt).mul contDiffAt_const))
  have hderiv : ∀ q, DifferentiableAt ℝ g q → HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.ofRealCLM.comp (fderiv ℝ g q) + Complex.I • Complex.ofRealCLM.comp ℓ)) q :=
    fun q hq => hasFDerivAt_fst.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp q hq.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp q ℓ.hasFDerivAt).mul_const Complex.I))
  have hbij : Bijective (fderiv ℝ Φ p) := by
    rw [(hderiv p (hgp.differentiableAt (by simp))).fderiv]
    refine (fun h => ⟨h,
        LinearMap.surjective_of_injective (f := ContinuousLinearMap.toLinearMap _) h⟩)
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    obtain ⟨v1, w⟩ := v
    obtain rfl : v1 = (0 : ℝ) := h1
    have hre : L (0, w) = 0 := by simpa [ℓ, L] using congrArg Complex.re h2
    have him : L (0, Complex.I * w) = 0 := by simpa [ℓ, L] using congrArg Complex.im h2
    by_contra hw
    have hw0 : w ≠ 0 := fun h => hw (by simp [h])
    refine hne (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨u1, z⟩ := u
    obtain ⟨c, hc⟩ : ∃ c : ℂ, z = c * w := ⟨z / w, (div_mul_cancel₀ z hw0).symm⟩
    have e : ((u1, z) : E) = u1 • ((1, 0) : E) + c.re • ((0, w) : E) +
        c.im • ((0, Complex.I * w) : E) := by
      refine Prod.ext (by simp) ?_
      subst hc
      apply Complex.ext <;> simp
      ring
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, show L (1, 0) = 0 from hp1, hre, him]
    simp
  obtain ⟨Ψ, V, W, hV, hpV, -, hVW, hleft, hd, hinv⟩ := exists_inverse hΦ hbij
  set J : ℂ →L[ℝ] E := Complex.reCLM.prod ((Complex.I • Complex.ofRealCLM).comp Complex.imCLM)
  refine ⟨V ∩ U, (hV.inter hU).mem_nhds ⟨hpV, hpU⟩,
    measure_mono_null (t := (fun v : ℂ => (Ψ (J v)).2) ''
      {v | J v ∈ W ∧ fderiv ℝ Ψ (J v) (1, 0) = (1, 0)}) ?_ ?_⟩
  · rintro _ ⟨q, ⟨⟨-, hq0, -, hq1⟩, hqV, hqU⟩, rfl⟩
    have h : J ⟨q.1, ℓ q⟩ = Φ q := by
      simp [J, Φ, hq0, mul_comm]
    refine ⟨⟨q.1, ℓ q⟩, ⟨h ▸ hVW hqV, ?_⟩, ?_⟩
    · rw [h]
      conv_rhs => rw [← hinv q hqV (1, 0)]
      congr 1
      rw [(hderiv q ((hg.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp))).fderiv]
      simp [hq1, ℓ, ← Prod.zero_eq_mk]
    · show (Ψ (J ⟨q.1, ℓ q⟩)).2 = q.2
      rw [h, hleft q hqV]
  · refine null_image_of_kills (D := fun v => (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      ((fderiv ℝ Ψ (J v)).comp J)) (fun v hv => ?_) one_ne_zero fun v hv => ?_
    · exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp v
        ((hd _ hv.1).hasFDerivAt.comp v J.hasFDerivAt)
    · have hJ1 : J 1 = ((1, 0) : E) := by simp [J]
      simp [hJ1, hv.2]

end HandleCalculus.Calculus

end
