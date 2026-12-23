/-
Functions on a cone over a manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Cone
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Functions on a cone

The multiples of the values of an immersion `Z` of a manifold, transversal to the rays, fill an open
cone.  A function `s` on the manifold gives the homogeneous function of degree `k` on the cone whose
value at `a Z(p)` is `aᵏ s(p)`.  It depends smoothly on all parameters.

## Main definitions and results

* `FurtherTheory.Faithful.exists_polar`: the inverse of `(r, p) ↦ r Z(p)`.
* `FurtherTheory.Faithful.coneFunction`: the function on the cone.
* `FurtherTheory.Faithful.contDiffAt_coneFunction`
-/

open Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

section Polar

variable {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {μ : ℕ} {P : Type*}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin μ)) P] [IsManifold (𝓡 μ) ∞ P]
  {Z : T → P → V} {t₀ : T} {p₀ : P}

/-- **Polar coordinates** along a smooth family of immersions transversal to the rays. -/
theorem exists_polar
    (hZ : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 μ)) 𝓘(ℝ, V) ∞ (fun x : T × P => Z x.1 x.2) (t₀, p₀))
    (hinj : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin μ)),
      r • Z t₀ p₀ + (id (mfderiv (𝓡 μ) 𝓘(ℝ, V) (Z t₀) p₀ v) : V) = 0 → r = 0 ∧ v = 0)
    (hV : finrank ℝ V = μ + 1) :
    ∃ (ρ : T × V → ℝ) (σ : T × V → P), ContDiffAt ℝ ∞ ρ (t₀, Z t₀ p₀) ∧
      ContMDiffAt 𝓘(ℝ, T × V) (𝓡 μ) ∞ σ (t₀, Z t₀ p₀) ∧ ρ (t₀, Z t₀ p₀) = 1 ∧
      σ (t₀, Z t₀ p₀) = p₀ ∧ ∀ᶠ x in 𝓝 (t₀, Z t₀ p₀), x.2 = ρ x • Z x.1 (σ x) := by
  set φ := extChartAt (𝓡 μ) p₀ with hφ
  have hφp : φ.symm (φ p₀) = p₀ := extChartAt_to_inv p₀
  have hφs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin μ)) (𝓡 μ) ∞ φ.symm (φ p₀) :=
    (contMDiffOn_extChartAt_symm p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds (mem_extChartAt_target p₀))
  -- the family in the chart
  have hW : ContDiffAt ℝ ∞ (fun x : T × EuclideanSpace ℝ (Fin μ) => Z x.1 (φ.symm x.2))
      (t₀, φ p₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, T × EuclideanSpace ℝ (Fin μ)) (𝓘(ℝ, T).prod (𝓡 μ)) ∞
        (fun x : T × EuclideanSpace ℝ (Fin μ) => (x.1, φ.symm x.2)) (t₀, φ p₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (t₀, φ p₀) hφs contDiff_snd.contMDiff.contMDiffAt)
    exact (ContMDiffAt.comp (t₀, φ p₀) (by rw [hφp]; exact hZ) h1).contDiffAt
  have hW' := (hW.differentiableAt (by simp)).hasFDerivAt
  set W' := fderiv ℝ (fun x : T × EuclideanSpace ℝ (Fin μ) => Z x.1 (φ.symm x.2)) (t₀, φ p₀)
  have hZ₀ : ContMDiffAt (𝓡 μ) 𝓘(ℝ, V) ∞ (Z t₀) p₀ :=
    ContMDiffAt.comp (g := fun x : T × P => Z x.1 x.2) (f := fun p => (t₀, p)) p₀ hZ
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hW0 : ∀ v, W' (0, v) = (id (mfderiv (𝓡 μ) 𝓘(ℝ, V) (Z t₀) p₀ v) : V) := fun v => by
    have h1 := HasFDerivAt.comp (f := fun e : EuclideanSpace ℝ (Fin μ) => (t₀, e)) (φ p₀) hW'
      (hasFDerivAt_prodMk_right t₀ (φ p₀))
    have h2 := (hasStrictFDerivAt_extChartAt_symm hZ₀).hasFDerivAt
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin μ) →L[ℝ] V => L v) (h1.unique h2)
    exact (by simp : W' (0, v) = (W'.comp (ContinuousLinearMap.inr ℝ T _)) v).trans h3
  -- the map to the cone
  let G : T × ℝ × EuclideanSpace ℝ (Fin μ) → T × V := fun x => (x.1, x.2.1 • Z x.1 (φ.symm x.2.2))
  have hG : ContDiffAt ℝ ∞ G (t₀, 1, φ p₀) :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp (t₀, (1 : ℝ), φ p₀) contDiffAt_snd).smul
      (ContDiffAt.comp (t₀, (1 : ℝ), φ p₀) (g := fun x : T × EuclideanSpace ℝ (Fin μ) =>
        Z x.1 (φ.symm x.2)) (f := fun x => (x.1, x.2.2)) hW
          (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))))
  let K : ℝ × EuclideanSpace ℝ (Fin μ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ ℝ _).smulRight (Z t₀ p₀) +
      W'.comp ((ContinuousLinearMap.inr ℝ T _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hK : Function.Bijective K := by
    have h1 : Function.Injective K := (injective_iff_map_eq_zero K).2 fun x hx => by
      obtain ⟨h1, h2⟩ := hinj x.1 x.2 (by rw [← hW0]; exact hx)
      exact Prod.ext h1 h2
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := K.toLinearMap) (by simp [hV, add_comm])).1 h1⟩
  let L : T × ℝ × EuclideanSpace ℝ (Fin μ) →L[ℝ] T × V :=
    (ContinuousLinearMap.fst ℝ T _).prod (K.comp (ContinuousLinearMap.snd ℝ T _) +
      W'.comp ((ContinuousLinearMap.inl ℝ T _).comp (ContinuousLinearMap.fst ℝ T _)))
  have hL : HasFDerivAt G L (t₀, 1, φ p₀) := by
    have h1 : HasFDerivAt (fun x : T × ℝ × EuclideanSpace ℝ (Fin μ) => (x.1, x.2.2))
        ((ContinuousLinearMap.fst ℝ T _).prod ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (ContinuousLinearMap.snd ℝ T _))) (t₀, 1, φ p₀) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_snd)
    have h2 : HasFDerivAt (fun x : T × ℝ × EuclideanSpace ℝ (Fin μ) => x.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ T _)) (t₀, 1, φ p₀) :=
      hasFDerivAt_fst.comp _ hasFDerivAt_snd
    refine (hasFDerivAt_fst.prodMk (h2.smul (HasFDerivAt.comp (t₀, (1 : ℝ), φ p₀)
      (g := fun x : T × EuclideanSpace ℝ (Fin μ) => Z x.1 (φ.symm x.2)) hW' h1))).congr_fderiv
        (ContinuousLinearMap.ext fun x => Prod.ext rfl ?_)
    have h3 : W' (x.1, x.2.2) = W' (x.1, 0) + W' (0, x.2.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    simp [K, L, hφp, h3]
    abel
  have hLb : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      have h1' : x.1 = 0 := h1
      have h3 : K x.2 + W' (x.1, 0) = 0 := h2
      rw [h1', Prod.mk_zero_zero, map_zero, add_zero] at h3
      exact Prod.ext h1' (hK.1 (h3.trans (map_zero K).symm))
    · obtain ⟨a, ha⟩ := hK.2 (x.2 - W' (x.1, 0))
      refine ⟨(x.1, a), Prod.ext rfl ?_⟩
      change K a + W' (x.1, 0) = x.2
      rw [ha, sub_add_cancel]
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e : (T × ℝ × EuclideanSpace ℝ (Fin μ)) ≃L[ℝ] T × V :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hLb.1)
      (LinearMap.range_eq_top.2 hLb.2)
  have hL' : HasFDerivAt G (e : T × ℝ × EuclideanSpace ℝ (Fin μ) →L[ℝ] T × V) (t₀, 1, φ p₀) := hL
  have h0 : G (t₀, 1, φ p₀) = (t₀, Z t₀ p₀) := by
    change (t₀, (1 : ℝ) • Z t₀ (φ.symm (φ p₀))) = _
    rw [hφp, one_smul]
  have hI := hG.to_localInverse hL' (by simp)
  have hI0 := hG.localInverse_apply_image hL' (by simp)
  have hIr : ∀ᶠ x in 𝓝 (G (t₀, 1, φ p₀)), G (hG.localInverse hL' (by simp) x) = x :=
    (hG.hasStrictFDerivAt' hL' (by simp)).eventually_right_inverse
  rw [h0] at hI hI0 hIr
  set I := hG.localInverse hL' (by simp) with hIdef
  refine ⟨fun x => (I x).2.1, fun x => φ.symm (I x).2.2, hI.snd.fst, ?_, by simp [hI0],
    by simp [hI0, hφp], hIr.mono fun x hx => ?_⟩
  · exact ContMDiffAt.comp (t₀, Z t₀ p₀) (by simp only [hI0]; exact hφs) hI.snd.snd.contMDiffAt
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have h1' : (I x).1 = x.1 := h1
    have h2' : (I x).2.1 • Z (I x).1 (φ.symm (I x).2.2) = x.2 := h2
    rw [← h2', h1']

end Polar

section Function

variable {m : ℕ} {P : Type*} {Z : P → Fin m → ℂ} {k : ℕ} {s s' : P → ℂ}

/-- The function `s` agrees at the points `p` with a homogeneous function of degree `k` at `Z p`. -/
def IsHomogeneousAlong (Z : P → Fin m → ℂ) (k : ℕ) (s : P → ℂ) : Prop :=
  ∀ (p p' : P) (a : ℂ), Z p' = a • Z p → s p' = a ^ k * s p

open Classical in
/-- The homogeneous function of degree `k` on the cone over the values of `Z` with the values `s p`
at `Z p`, and `0` elsewhere. -/
def coneFunction (Z : P → Fin m → ℂ) (k : ℕ) (s : P → ℂ) (z : Fin m → ℂ) : ℂ :=
  if h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ z = x.1 • Z x.2 then h.choose.1 ^ k * s h.choose.2 else 0

theorem coneFunction_add (Z : P → Fin m → ℂ) (k : ℕ) (s s' : P → ℂ) :
    coneFunction Z k (s + s') = coneFunction Z k s + coneFunction Z k s' := funext fun z => by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ z = x.1 • Z x.2
  · simp [coneFunction, h, mul_add]
  · simp [coneFunction, h]

theorem coneFunction_smul (Z : P → Fin m → ℂ) (k : ℕ) (c : ℂ) (s : P → ℂ) :
    coneFunction Z k (c • s) = c • coneFunction Z k s := funext fun z => by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ z = x.1 • Z x.2
  · simp [coneFunction, h, mul_left_comm]
  · simp [coneFunction, h]

/-- The values of the function on the cone. -/
theorem IsHomogeneousAlong.coneFunction_apply (hs : IsHomogeneousAlong Z k s) {a : ℂ} (ha : a ≠ 0)
    (p : P) : coneFunction Z k s (a • Z p) = a ^ k * s p := by
  have h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ a • Z p = x.1 • Z x.2 := ⟨(a, p), ha, rfl⟩
  have key : ∀ x : ℂ × P, x.1 ≠ 0 → a • Z p = x.1 • Z x.2 → x.1 ^ k * s x.2 = a ^ k * s p := by
    intro x h1 h2
    rw [hs p x.2 (x.1⁻¹ * a) (by rw [mul_smul, h2, smul_smul, inv_mul_cancel₀ h1, one_smul]),
      ← mul_assoc, ← mul_pow, mul_inv_cancel_left₀ h1]
  rw [coneFunction, dif_pos h]
  exact key _ h.choose_spec.1 h.choose_spec.2

/-- The function on the cone is homogeneous. -/
theorem IsHomogeneousAlong.coneFunction_smul_apply (hs : IsHomogeneousAlong Z k s) {a : ℂ}
    (ha : a ≠ 0) (z : Fin m → ℂ) : coneFunction Z k s (a • z) = a ^ k * coneFunction Z k s z := by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ z = x.1 • Z x.2
  · obtain ⟨x, hx, rfl⟩ := h
    rw [smul_smul, hs.coneFunction_apply (mul_ne_zero ha hx), hs.coneFunction_apply hx, mul_pow,
      mul_assoc]
  · have h' : ¬∃ x : ℂ × P, x.1 ≠ 0 ∧ a • z = x.1 • Z x.2 := fun ⟨x, hx, hz⟩ =>
      h ⟨(a⁻¹ * x.1, x.2), mul_ne_zero (inv_ne_zero ha) hx, by
        rw [mul_smul, ← hz, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
    rw [coneFunction, dif_neg h', coneFunction, dif_neg h, mul_zero]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] {μ : ℕ}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin μ)) P] [IsManifold (𝓡 μ) ∞ P]
  {Z : T → P → Fin m → ℂ} {S : T → P → ℂ} {t₀ : T} {p₀ : P}

/-- **The functions on the cone depend smoothly on the parameters and the point.** -/
theorem contDiffAt_coneFunction
    (hZ : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 μ)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun x : T × P => Z x.1 x.2)
      (t₀, p₀))
    (hinj : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin μ)), r • Z t₀ p₀ +
      (id (mfderiv (𝓡 μ) 𝓘(ℝ, Fin m → ℂ) (Z t₀) p₀ v) : Fin m → ℂ) = 0 → r = 0 ∧ v = 0)
    (hm : 2 * m = μ + 1)
    (hS : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 μ)) 𝓘(ℝ, ℂ) ∞ (fun x : T × P => S x.1 x.2) (t₀, p₀))
    (hh : ∀ᶠ t in 𝓝 t₀, IsHomogeneousAlong (Z t) k (S t)) :
    ContDiffAt ℝ ∞ (fun x : T × (Fin m → ℂ) => coneFunction (Z x.1) k (S x.1) x.2)
      (t₀, Z t₀ p₀) := by
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσp, h⟩ := exists_polar hZ hinj (by
    rw [← finrank_mul_finrank ℝ ℂ (Fin m → ℂ), Complex.finrank_real_complex, finrank_fin_fun, hm])
  have h1 : ContMDiffAt 𝓘(ℝ, T × (Fin m → ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun x : T × (Fin m → ℂ) => S x.1 (σ x)) (t₀, Z t₀ p₀) :=
    ContMDiffAt.comp (g := fun x : T × P => S x.1 x.2) (t₀, Z t₀ p₀) (by rw [hσp]; exact hS)
      (contDiffAt_fst.contMDiffAt.prodMk hσ)
  refine (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hρ).pow k).mul
    h1.contDiffAt).congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ x in 𝓝 (t₀, Z t₀ p₀), ρ x ≠ 0 := hρ.continuousAt.eventually_ne (by simp [hρ1])
  filter_upwards [h, h2, continuousAt_fst.eventually hh] with x hx hx2 hx3
  have h3 := hx3.coneFunction_apply (Complex.ofReal_ne_zero.2 hx2) (σ x)
  rw [Complex.coe_smul, ← hx] at h3
  exact h3

end Function

end FurtherTheory.Faithful

end
