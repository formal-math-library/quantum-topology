/-
Holomorphic families of invariant one-forms over a complex torus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSection
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.Liouville

/-!
# Families of invariant one-forms over a complex torus

On a compact surface an exact form of type `(1, 0)` is not holomorphic unless it is zero.  So a
family of invariant holomorphic forms whose antiholomorphic derivatives in the parameter are exact
is holomorphic in the parameter.  If it is periodic up to unitary constants it is constant.

## Main results

* `FurtherTheory.Faithful.dz_eq_zero_of_differentiableOn`: exact holomorphic forms are zero;
* `FurtherTheory.Faithful.exists_isCompact_of_span`: a group that spans the space is cocompact;
* `FurtherTheory.Faithful.IsTorusSection.apply_eq_zero`: families of invariant forms with a zero.
-/

open Complex Function Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- **Exact holomorphic forms are zero**, for a cocompact group and a unitary representation. -/
theorem dz_eq_zero_of_differentiableOn (h : IsProperCocompact ι) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {R : Γ →* (W ≃ₗᵢ[ℂ] W)} {e : ℂ → W}
    (he : ∀ γ, ∀ z ∈ upperHalfPlaneSet, e (moebius (ι γ) z) = R γ (e z))
    (hd : ContDiffOn ℝ ∞ e upperHalfPlaneSet) (hA : DifferentiableOn ℂ (dz e) upperHalfPlaneSet)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : dz e z = 0 := by
  have hat : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ e w := fun w hw =>
    hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  refine (harmonic_coboundary_eq_zero (R := R) (X := 0) h (fun γ w hw => by simp [he γ w hw]) hd hA
    (fun v w hw => ?_) hz).1
  have h1 : DifferentiableAt ℝ (dzbar e) w :=
    (contDiffAt_dz (hat w hw)).2.differentiableAt (by simp)
  refine (differentiableAt_of_dzbar_eq_zero (h1.inner ℂ
    (differentiableAt_const v)) ?_).differentiableWithinAt
  rw [dzbar_eq_wirtingerBar, (wirtinger_inner h1 (differentiableAt_const v)).2,
    dz_dzbar_comm ((hat w hw).of_le ENat.LEInfty.out),
    (dzbar_eq_zero_of_differentiableOn hA).2 w hw]
  simp [dzbar]

/-- A group of vectors that spans the space is cocompact. -/
theorem exists_isCompact_of_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Λ : Submodule ℤ V} (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) :
    ∃ K : Set V, IsCompact K ∧ ∀ a, ∃ l ∈ Λ, a + l ∈ K := by
  set b := Module.Basis.ofSpan hΛ.ge
  have := Fintype.ofFinite ((linearIndepOn_empty ℝ id).extend (empty_subset (Λ : Set V)))
  refine ⟨_, isCompact_closedBall (0 : V) (∑ i, ‖b i‖), fun a => ⟨-ZSpan.floor b a, ?_, ?_⟩⟩
  · exact neg_mem (Submodule.span_le.2 (Module.Basis.ofSpan_subset hΛ.ge) (ZSpan.floor b a).2)
  · rw [← sub_eq_add_neg, mem_closedBall_zero_iff]
    exact ZSpan.norm_fract_le b a

/-- **Families of invariant forms** over a torus with a zero are zero. -/
theorem IsTorusSection.apply_eq_zero (h : IsProperCocompact ι) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Λ : Submodule ℤ V}
    (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) {ψ : V → ℂ} (hψ : ∀ l ∈ Λ, ‖ψ l‖ = 1)
    {f : V → ℂ → ℂ} (hf : IsTorusSection ι Λ 0 1 ψ f) {p : V} {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hp : f p z = 0) (a : V) : f a z = 0 := by
  have hU : IsOpen ((univ : Set V) ×ˢ upperHalfPlaneSet) :=
    isOpen_univ.prod isOpen_upperHalfPlaneSet
  have hat : ∀ a, ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry f) (a, w) := fun a w hw =>
    hf.contDiffOn.contDiffAt (hU.mem_nhds ⟨mem_univ a, hw⟩)
  have hsm : ∀ a, ContDiffAt ℝ ∞ (fun b => f b z) a := fun a =>
    (hat a z hz).comp (f := fun b => (b, z)) a (contDiffAt_id.prodMk contDiffAt_const)
  -- the antiholomorphic derivatives vanish
  have h1 : ∀ a v, cderiv (v, I • v) (fun b => f b z) a = 0 := fun a v => by
    obtain ⟨e, he, hinv, heq⟩ := hf.exact a v
    simp only [torusDeriv, Pi.zero_apply, map_zero, mul_zero, zero_mul, add_zero] at heq
    simp only [Pi.one_apply, MonoidHom.one_apply, one_mul] at hinv
    rw [heq z hz]
    refine dz_eq_zero_of_differentiableOn (R := 1) h hinv he (fun w hw => ?_) hz
    have e1 : ∀ᶠ y in nhds w, cderiv (paramVector (v, I • v)) (uncurry f) (a, y) = dz e y := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with y hy
      rw [cderiv_paramVector ((hat a y hy).differentiableAt (by simp)), ← heq y hy]
      rfl
    have e2 : dzbar (dz e) w = 0 := by
      rw [← (dz_congr e1).2, ← cderiv_barVector ((contDiffAt_cderiv
        (hat a w hw)).differentiableAt (by simp)), cderiv_comm (hat a w hw)]
      refine (cderiv_congr (g := fun _ => 0) ?_).trans (cderiv_const 0)
      filter_upwards [hU.mem_nhds ⟨mem_univ a, hw⟩] with x hx
      rw [← Prod.mk.eta (p := x), cderiv_barVector ((hat _ _ hx.2).differentiableAt (by simp))]
      exact (dzbar_eq_zero_of_differentiableOn (hf.differentiableOn x.1)).2 _ hx.2
    exact (differentiableAt_of_dzbar_eq_zero ((contDiffAt_dz (he.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw))).1.differentiableAt (by simp))
      e2).differentiableWithinAt
  -- so the values are holomorphic in the parameter, and bounded
  have h2 : Differentiable ℂ fun b => f b z := fun a => by
    set L := fderiv ℝ (fun b => f b z) a with hL
    have hc : ∀ (c : ℂ) v, L (c • v) = c * L v := fun c v => by
      have h3 : L v + I * L (I • v) = 0 := h1 a v
      have h4 : c • v = c.re • v + c.im • I • v := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
      rw [h4, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      linear_combination (-I * c.im) * h3 + L v * re_add_im c + c.im * L (I • v) * I_sq
    exact (hasFDerivAt_of_restrictScalars (f' := ⟨⟨L.toAddHom, hc⟩, L.cont⟩) ℝ
      ((hsm a).differentiableAt (by simp)).hasFDerivAt rfl).differentiableAt
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨K, hK, hKΛ⟩ := exists_isCompact_of_span hΛ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_iff_continuousAt.2 fun a => (hsm a).continuousAt).continuousOn
  refine (h2.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩) a p).trans hp
  rintro _ ⟨b, rfl⟩
  obtain ⟨l, hl, hbl⟩ := hKΛ b
  have := hC _ hbl
  rwa [hf.apply_add l hl b z hz, norm_mul, hψ l hl, one_mul] at this

end FurtherTheory.Faithful

end
