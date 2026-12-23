/-
Products of forms on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel

/-!
# Products of forms in dimension four

On an oriented Riemannian four-manifold the product of a one-form and a two-form is a three-form, so
a vector field.  The exterior derivative of `a ∧ db` is `da ∧ db`, which gives the divergence of the
vector field.  So the square `da ∧ da` is a divergence, and the product of two closed forms has no
divergence.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.trivial`: the trivial bundle of quaternion
  algebras.
* `FurtherProofs.InstantonKnot.wedge`: the product of a one-form and a two-form.

## Main results

* `FurtherProofs.InstantonKnot.divergence_wedge`: the divergence of the product.
* `FurtherProofs.InstantonKnot.exists_divergence_eq`: the square is a divergence.
* `FurtherProofs.InstantonKnot.isSmooth_wedge_of_closed`: closed forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The product of a one-form and a two-form in dimension four, as a vector. -/
def wedge (a : PiLp 2 fun _ : Fin 4 => ℝ) (F : Fin 4 → Fin 4 → ℝ) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (Fin.cons (∑ i : Fin 3, a i.succ * F (i + 1).succ (i + 2).succ) fun i =>
    a (i + 1).succ * F 0 (i + 2).succ - a (i + 2).succ * F 0 (i + 1).succ -
      a 0 * F (i + 1).succ (i + 2).succ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The trivial bundle of quaternion algebras. -/
def QuaternionBundle.trivial {n : ℕ} (T : MetricFrame I M n) : QuaternionBundle T where
  toMetricBundle := .trivial T ℍ[ℝ]
  turn_mul _ _ _ _ := rfl
  form_mul _ _ _ _ _ := by simp

/-- The unit imaginary quaternion `i`. -/
private def imagUnit : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- A real form as an imaginary form. -/
private def imagForm (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => a x i • imagUnit

private theorem lie_smul_imagUnit (p q : ℝ) : ⁅p • imagUnit, q • imagUnit⁆ = 0 := by
  rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, sub_self]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {a b : M → PiLp 2 fun _ : Fin 4 => ℝ}

/-- Real forms are connections on the trivial bundle. -/
private theorem isConnection_imagForm (ha : (trivial T ℝ).forms.IsSmooth a) :
    (QuaternionBundle.trivial T).IsConnection (imagForm a) ∧ ∀ i j x,
      (QuaternionBundle.trivial T).curvature (imagForm a) i j x =
        (trivial T ℝ).extDeriv a i j x • imagUnit := by
  let F := QuaternionBundle.trivial T
  let L : ℝ →ₗ[ℝ] ℍ[ℝ] := LinearMap.toSpanSingleton ℝ ℍ[ℝ] imagUnit
  have hL : IsParallel (trivial T ℝ) F.toMetricBundle L :=
    ⟨fun _ _ => rfl, fun _ _ _ => (map_zero L).symm⟩
  have hs : F.forms.IsSmooth (imagForm a) := hL.forms.isSmooth ha
  refine ⟨⟨hs, fun x i => mul_zero (a x i)⟩, fun i j x => ?_⟩
  have h0 : F.curvature 0 i j x = 0 := by
    have h (k : T.Index) : F.localForm k 0 = fun _ _ => 0 := by
      have h1 : innerPart 0 = 0 := by ext; exacts [rfl, zero_div 2, zero_div 2, zero_div 2]
      have h2 (j : Fin 4) (x : M) : F.potential k j x = 0 := h1
      funext i x
      simp [QuaternionBundle.localForm, h2]
    simp [QuaternionBundle.curvature, h, PropertyP.curvature, PropertyP.extDeriv,
      frameDeriv_fun_const, Ring.lie_def]
  have h1 : F.extDeriv (imagForm a) i j x = L ((trivial T ℝ).extDeriv a i j x) :=
    hL.extDeriv (ha.isDiffAt x)
  have h2 : ⁅imagForm a x i, imagForm a x j⁆ = 0 := lie_smul_imagUnit _ _
  rw [QuaternionBundle.curvature_eq (hs.isDiffAt x), h0, zero_add, h1, h2, add_zero]
  rfl

/-- The curvature of the connections `b + c a`. -/
private theorem curvature_imagForm_add (ha : (trivial T ℝ).forms.IsSmooth a)
    (hb : (trivial T ℝ).forms.IsSmooth b) (c : ℝ) :
    (QuaternionBundle.trivial T).IsConnection (imagForm fun x => b x + c • a x) ∧ ∀ i j x,
      (QuaternionBundle.trivial T).curvature (imagForm fun x => b x + c • a x) i j x =
        ((trivial T ℝ).extDeriv b i j x + c * (trivial T ℝ).extDeriv a i j x) • imagUnit := by
  have hc := ha.const_smul c
  refine ⟨(isConnection_imagForm (hb.add hc)).1, fun i j x => ?_⟩
  rw [(isConnection_imagForm (hb.add hc)).2]
  simp only [MetricBundle.extDeriv, MetricBundle.deriv_add (hb.isDiffAt x) (hc.isDiffAt x),
    MetricBundle.deriv_const_smul (ha.isDiffAt x), PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  ring

private theorem inner_smul_imagUnit (p q : ℝ) : ⟪p • imagUnit, q • imagUnit⟫ = p * q := by
  rw [real_inner_smul_left, real_inner_smul_right, Quaternion.inner_self, Quaternion.normSq_def']
  simp [imagUnit]

/-- The product with `db` is the transgression between the connections `b + a / 2` and
`b - a / 2`. -/
private theorem wedge_eq (ha : (trivial T ℝ).forms.IsSmooth a)
    (hb : (trivial T ℝ).forms.IsSmooth b) :
    (fun x => wedge (a x) fun i j => (trivial T ℝ).extDeriv b i j x) =
      (QuaternionBundle.trivial T).transgression (imagForm fun x => b x + (2⁻¹ : ℝ) • a x)
        (imagForm fun x => b x + (-2⁻¹ : ℝ) • a x) := by
  funext x
  have h1 (i : Fin 4) : imagForm (fun x => b x + (-2⁻¹ : ℝ) • a x) x i -
      imagForm (fun x => b x + (2⁻¹ : ℝ) • a x) x i = (-a x i) • imagUnit := by
    simp only [imagForm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    module
  have h2 (p q : ℝ) : (2⁻¹ : ℝ) • ((p + 2⁻¹ * q) • imagUnit + (p + -2⁻¹ * q) • imagUnit) =
      p • imagUnit := by
    module
  rw [QuaternionBundle.transgression]
  simp only [h1, lie_smul_imagUnit, (curvature_imagForm_add ha hb _).2, h2, smul_zero, sub_zero]
  refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
  · simp [PropertyP.wedgeField, wedge, inner_smul_imagUnit]
  · simp only [PropertyP.wedgeField, wedge, inner_smul_imagUnit, Fin.cons_succ]
    ring

/-- The product with an exact two-form is smooth. -/
theorem isSmooth_wedge (ha : (trivial T ℝ).forms.IsSmooth a)
    (hb : (trivial T ℝ).forms.IsSmooth b) : (trivial T ℝ).forms.IsSmooth fun x =>
      wedge (a x) fun i j => (trivial T ℝ).extDeriv b i j x :=
  wedge_eq ha hb ▸ QuaternionBundle.isSmooth_transgression (curvature_imagForm_add ha hb _).1
    (curvature_imagForm_add ha hb _).1

/-- **The divergence of the product** with an exact two-form. -/
theorem divergence_wedge (ha : (trivial T ℝ).forms.IsSmooth a)
    (hb : (trivial T ℝ).forms.IsSmooth b) (x : M) : (trivial T ℝ).divergence (fun x =>
      wedge (a x) fun i j => (trivial T ℝ).extDeriv b i j x) x = ∑ i : Fin 3,
        ((trivial T ℝ).extDeriv a 0 i.succ x *
            (trivial T ℝ).extDeriv b (i + 1).succ (i + 2).succ x +
          (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x *
            (trivial T ℝ).extDeriv b 0 i.succ x) := by
  rw [wedge_eq ha hb, QuaternionBundle.divergence_transgression (curvature_imagForm_add ha hb _).1
    (curvature_imagForm_add ha hb _).1]
  simp only [QuaternionBundle.chargeDensity, (curvature_imagForm_add ha hb _).2,
    inner_smul_imagUnit, neg_sub_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The square of the exterior derivative** of a one-form is a divergence. -/
theorem exists_divergence_eq (ha : (trivial T ℝ).forms.IsSmooth a) :
    ∃ X, (trivial T ℝ).forms.IsSmooth X ∧
      (∀ x, X x 0 = ∑ i : Fin 3,
        a x i.succ * (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x) ∧
      ∀ x, (trivial T ℝ).divergence X x = 2 * ∑ i : Fin 3,
        (trivial T ℝ).extDeriv a 0 i.succ x *
          (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x := by
  refine ⟨_, isSmooth_wedge ha ha, fun x => rfl, fun x => ?_⟩
  rw [divergence_wedge ha ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The product of two closed forms** has no divergence. -/
theorem isSmooth_wedge_of_closed (ha : (trivial T ℝ).forms.IsSmooth a)
    (h0 : ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0) {F : M → Fin 4 → Fin 4 → ℝ}
    (hF : ∀ x, ∃ b, (trivial T ℝ).forms.IsSmooth b ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, (trivial T ℝ).extDeriv b i j y = F y i j) :
    (trivial T ℝ).forms.IsSmooth (fun x => wedge (a x) (F x)) ∧
      ∀ x, (trivial T ℝ).divergence (fun x => wedge (a x) (F x)) x = 0 := by
  have h1 (x : M) : ∃ b, (trivial T ℝ).forms.IsSmooth b ∧ (fun x => wedge (a x) (F x)) =ᶠ[𝓝 x]
      fun x => wedge (a x) fun i j => (trivial T ℝ).extDeriv b i j x := by
    obtain ⟨b, hb, h⟩ := hF x
    exact ⟨b, hb, h.mono fun y hy => congrArg (wedge (a y)) (funext₂ fun i j => (hy i j).symm)⟩
  refine ⟨isSmooth_iff.2 fun x => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, h⟩ := h1 x
    exact ((isSmooth_wedge ha hb).isSmoothAt x).congr_of_eventuallyEq h
  · obtain ⟨b, hb, h⟩ := h1 x
    have h2 := divergence_wedge ha hb x
    simp only [h0, zero_mul, add_zero, Finset.sum_const_zero] at h2
    rw [← h2]
    simp only [divergence, deriv_congr_of_eventuallyEq h]

end FurtherProofs.InstantonKnot
