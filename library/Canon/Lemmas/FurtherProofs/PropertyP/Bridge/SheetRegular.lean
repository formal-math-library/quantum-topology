/-
Regular zeros of functions of two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPair

/-!
# Regular zeros in a collar

A function of the time and of two maps to the circle is differentiated in a collar of a surface
along the time, and along a second direction which changes one or both of the maps.

## Main result

* `FurtherProofs.PropertyP.IsSheetPair.surjective_mfderiv`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A real linear map to the complex numbers is onto if two of its values are independent. -/
theorem surjective_of_im_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℂ)
    {u v : V} (h : (f u * conj (f v)).im ≠ 0) : Function.Surjective f := fun y => by
  refine ⟨((y * conj (f v)).im / (f u * conj (f v)).im) • u -
    ((y * conj (f u)).im / (f u * conj (f v)).im) • v, ?_⟩
  rw [map_sub, map_smul, map_smul]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  refine Complex.ext ?_ ?_
  · rw [Complex.sub_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h]
    ring
  · rw [Complex.sub_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h]
    ring

section Curve

variable {H : Type*} [TopologicalSpace H] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {I' : ModelWithCorners ℝ V' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The derivative of a function `F`, which is `P` times a function `k` of the angle `α` along the
map `G`, at a zero of `k`. -/
theorem exists_mfderiv_eq {F P : M' → ℂ} {G : M → M'} {α : M → ℝ} {k : ℝ → ℂ} {m : M} {p : M'}
    {w : ℂ} (hp : G m = p) (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F p)
    (hP : MDifferentiableAt I' 𝓘(ℝ, ℂ) P p) (hG : MDifferentiableAt I I' G m)
    (hα : MDifferentiableAt I 𝓘(ℝ) α m) (hα0 : α m = 0) (hk : HasDerivAt k w 0) (hk0 : k 0 = 0)
    (h : ∀ᶠ y in 𝓝 m, F (G y) = P (G y) * k (α y)) {v : TangentSpace I m} {a : ℝ}
    (hv : mfderiv I 𝓘(ℝ) α m v = a) : ∃ u, mfderiv I' 𝓘(ℝ, ℂ) F p u = a • (P p * w) := by
  subst hp
  have h1 := hF.hasMFDerivAt.comp m hG.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => k (α y)) m _ :=
    (hα0 ▸ hk.hasFDerivAt.hasMFDerivAt : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) k (α m) _).comp m hα.hasMFDerivAt
  have h3 := (hP.hasMFDerivAt.comp m hG.hasMFDerivAt).mul h2
  have h4 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h) h1
  refine ⟨mfderiv I I' G m v, ?_⟩
  have h5 : ContinuousLinearMap.toSpanSingleton ℝ w (mfderiv I 𝓘(ℝ) α m v) = a • w := by
    rw [hv]
    rfl
  have h6 (d : ℂ) : P (G m) * ContinuousLinearMap.toSpanSingleton ℝ w (mfderiv I 𝓘(ℝ) α m v) +
      k (α m) * d = a • (P (G m) * w) := by
    rw [h5, hα0, hk0, zero_mul, add_zero, mul_smul_comm]
  exact (DFunLike.congr_fun h4 v).symm.trans (h6 _)

end Curve

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ρ : ℝ} {g b : S → ℂ} {J : S × ℝ → N} {B E : N → ℂ}

/-- **Regular zeros of functions of two sheets.**  The function is differentiated along the time,
and either across the collar or along the surface. -/
theorem IsSheetPair.surjective_mfderiv (h : IsSheetPair ρ g J B E) (hg : IsCrossing g b)
    {F P : ℝ × N → ℂ} {Φ : ℝ → ℂ → ℂ → ℂ} {s t β : ℝ} {x : S} (ht : t ∈ Ioo (-ρ) ρ)
    (hF : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (1 / 2 + s, J (x, t)))
    (hP : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) P (1 / 2 + s, J (x, t)))
    (hP0 : P (1 / 2 + s, J (x, t)) ≠ 0)
    (hΦ : ∀ p, F p = P p * Φ (p.1 - 1 / 2) (E p.2) (B p.2))
    (hβ : B (J (x, t)) = Complex.exp (β * Complex.I))
    (h0 : Φ s (Complex.exp (quickAngle t * Complex.I)) (Complex.exp (β * Complex.I)) = 0)
    {w w' : ℂ} (hw : HasDerivAt (fun u : ℝ => Φ (s + u) (Complex.exp (quickAngle t * Complex.I))
      (Complex.exp (β * Complex.I))) w 0)
    (hw' : HasDerivAt (fun u : ℝ => Φ s (Complex.exp (quickAngle (t + u) * Complex.I))
        (Complex.exp ((β + u : ℝ) * Complex.I))) w' 0 ∨
      g x ≠ 1 ∧ HasDerivAt (fun u : ℝ => Φ s (Complex.exp (quickAngle t * Complex.I))
        (Complex.exp ((β + u : ℝ) * Complex.I))) w' 0) (him : (w * conj w').im ≠ 0) :
    Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (1 / 2 + s, J (x, t))) := by
  have hEt {u : ℝ} (hu : u ∈ Ioo (-ρ) ρ) (y : S) := h.left_apply y hu
  have hBt {u : ℝ} (hu : u ∈ Ioo (-ρ) ρ) (y : S) := h.right_apply y hu
  have hJ : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J := h.contMDiff.mdifferentiable (by simp)
  have hid (v : TangentSpace 𝓘(ℝ) (0 : ℝ)) : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u) 0 v = v := by
    rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u) 0 = _ from mfderiv_id]
    rfl
  -- the direction of the time
  obtain ⟨u₁, h1⟩ := exists_mfderiv_eq (I := 𝓘(ℝ)) (F := F) (P := P)
    (G := fun u : ℝ => (1 / 2 + s + u, J (x, t))) (α := fun u => u) (m := 0) (by rw [add_zero])
    hF hP ((differentiableAt_id.const_add _).mdifferentiableAt.prodMk mdifferentiableAt_const)
    mdifferentiableAt_id rfl hw (by rwa [add_zero]) (.of_forall fun u => by
      rw [hΦ, hEt ht, hβ]
      congr 2
      ring) (hid 1)
  -- the second direction
  obtain ⟨a, ha, u₂, h2⟩ : ∃ a : ℝ, a ≠ 0 ∧ ∃ u, mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F
      (1 / 2 + s, J (x, t)) u = a • (P (1 / 2 + s, J (x, t)) * w') := by
    have hBβ : -(g x * Complex.exp (t * Complex.I)) = Complex.exp (β * Complex.I) := (hBt ht x) ▸ hβ
    rcases hw' with hw' | ⟨hx, hw'⟩
    · refine ⟨1, one_ne_zero, exists_mfderiv_eq (I := 𝓘(ℝ)) (F := F) (P := P)
        (G := fun u : ℝ => (1 / 2 + s, J (x, t + u))) (α := fun u => u) (m := 0) (by rw [add_zero])
        hF hP (mdifferentiableAt_const.prodMk ((hJ _).comp (0 : ℝ) (f := fun u : ℝ => (x, t + u))
          (mdifferentiableAt_const.prodMk (differentiableAt_id.const_add _).mdifferentiableAt)))
        mdifferentiableAt_id rfl hw' (by rwa [add_zero, add_zero]) ?_ (hid 1)⟩
      have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), t + u ∈ Ioo (-ρ) ρ :=
        (continuous_const_add t).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using ht))
      filter_upwards [h3] with u hu
      rw [hΦ, hEt hu, hBt hu, add_sub_cancel_left, Complex.ofReal_add β, add_mul, Complex.exp_add,
        ← hBβ, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, neg_mul]
    · let α : S → ℝ := fun y => (Complex.log (g y * (g x)⁻¹)).im
      have hgx : g x ≠ 0 := norm_pos_iff.1 (hg.norm_eq_one x ▸ one_pos)
      have hgα (y : S) : g y = g x * Complex.exp (α y * Complex.I) := by
        have h3 := Complex.norm_mul_exp_arg_mul_I (g y * (g x)⁻¹)
        rw [norm_mul, norm_inv, hg.norm_eq_one, hg.norm_eq_one, inv_one, mul_one,
          Complex.ofReal_one, one_mul, ← Complex.log_im, ← div_eq_mul_inv, eq_div_iff hgx,
          mul_comm] at h3
        rw [← h3, div_eq_mul_inv]
      have hα : MDifferentiableAt (𝓡 2) 𝓘(ℝ) α x := by
        have h3 : DifferentiableAt ℝ (fun z => (Complex.log (z * (g x)⁻¹)).im) (g x) := by
          refine Complex.imCLM.differentiableAt.comp (g x)
            (f := fun z => Complex.log (z * (g x)⁻¹)) ?_
          refine ((Complex.differentiableAt_log ?_).restrictScalars ℝ).comp (g x)
            (differentiableAt_id.mul_const _)
          exact (mul_inv_cancel₀ hgx).symm ▸ Complex.one_mem_slitPlane
        exact h3.mdifferentiableAt.comp x (hg.contMDiff.mdifferentiable (by simp) x)
      have hα0 : α x = 0 := by
        show (Complex.log (g x * (g x)⁻¹)).im = 0
        rw [mul_inv_cancel₀ hgx, Complex.log_one, Complex.zero_im]
      obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ) α x v ≠ 0 := by
        by_contra! h3
        obtain ⟨D, h4⟩ : DifferentiableAt ℝ (fun a : ℝ => g x * Complex.exp (a * Complex.I))
            (α x) := by fun_prop
        have h5 := (h4.hasMFDerivAt.comp x hα.hasMFDerivAt).congr_of_eventuallyEq (.of_forall hgα)
        exact hg.mfderiv_ne_zero x hx (ContinuousLinearMap.ext fun v =>
          (DFunLike.congr_fun h5.mfderiv v).trans ((congrArg D (h3 v)).trans (map_zero D)))
      refine ⟨mfderiv (𝓡 2) 𝓘(ℝ) α x v, hv, exists_mfderiv_eq (I := 𝓡 2) (F := F) (P := P)
        (G := fun y => (1 / 2 + s, J (y, t))) (α := α) (m := x) rfl hF hP
        (mdifferentiableAt_const.prodMk ((hJ _).comp x (f := fun y => (y, t))
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
        hα hα0 hw' (by rwa [add_zero]) (.of_forall fun y => ?_) rfl⟩
      rw [hΦ, hEt ht, hBt ht, add_sub_cancel_left, Complex.ofReal_add β, add_mul, Complex.exp_add,
        ← hBβ, hgα y]
      ring_nf
  refine surjective_of_im_ne_zero
    (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (1 / 2 + s, J (x, t))).toLinearMap (u := u₁) (v := u₂) ?_
  have h3 : (P (1 / 2 + s, J (x, t)) * w) * conj (a • (P (1 / 2 + s, J (x, t)) * w')) =
      (a * Complex.normSq (P (1 / 2 + s, J (x, t))) : ℝ) * (w * conj w') := by
    rw [Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
      ← Complex.mul_conj]
    ring
  have h4 : ((P (1 / 2 + s, J (x, t)) * w) * conj (a • (P (1 / 2 + s, J (x, t)) * w'))).im ≠ 0 := by
    rw [h3, Complex.im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero ha (Complex.normSq_pos.2 hP0).ne') him
  convert h4 using 3
  · exact h1.trans (one_smul _ _)
  · exact congrArg _ h2

end FurtherProofs.PropertyP
