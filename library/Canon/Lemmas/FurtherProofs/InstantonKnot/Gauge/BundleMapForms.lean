/-
Maps of bundles over isometries carry the covariant derivatives of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature

/-!
# Maps of bundles and derivatives of one-forms

The covariant derivative of a one-form with values in a bundle is made with the Levi-Civita
connection.  It does not depend on the chosen frames, and isomorphisms of bundles of quaternion
algebras over isometries carry it along, up to the difference of the reference connections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.forms_deriv_regauge`: other frames.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.forms_deriv_eq`: maps of bundles.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Isomorphisms of the values of one-forms. -/
theorem formMap_one_apply {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : V ≃ₗᵢ[ℝ] V) (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    formMap 1 (U : V →L[ℝ] V) a i = U (a i) := by
  rw [formMap_apply_eq]
  simp [Matrix.one_apply]

theorem norm_formMap_one {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : V ≃ₗᵢ[ℝ] V) (a : PiLp 2 fun _ : Fin n => V) : ‖formMap 1 (U : V →L[ℝ] V) a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [PiLp.norm_sq_eq_of_L2, formMap_one_apply, LinearIsometryEquiv.norm_map]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- **The covariant derivatives of one-forms** do not depend on the frames. -/
theorem MetricBundle.forms_deriv_regauge [CompleteSpace E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
    (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))
    (a : M → PiLp 2 fun _ : Fin n => V) (x : M) (i m : Fin n) :
    (F.regauge hS hm U hU).forms.deriv i
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x m =
        U x (∑ l, S x m l • ∑ j, S x i j • F.forms.deriv j a x l) := by
  set k := T.index x
  set F₁ := F.regauge hS hm U hU
  have h1 (b : M → PiLp 2 fun _ : Fin n => V) : F₁.forms.read k
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • b x j)) = F.forms.read k b :=
    funext fun y => PiLp.ext fun i => F.forms_read_regauge hS hm U hU k b y i
  have h2 (p : PiLp 2 fun _ : Fin n => V) :
      F₁.forms.form k i x p = ∑ j, S x i j • F.forms.form k j x p := by
    have h3 (b q : Fin n) : (T.regauge S hS hm).connection k i x b q =
        ∑ j, S x i j * T.connection k j x b q := by
      have h4 (c : Fin n) : (T.regauge S hS hm).leviCivita k c b q x = T.leviCivita k c b q x := by
        simp only [MetricFrame.leviCivita, T.bracket_regauge hS hm]
      have h5 (c : Fin n) : (T.regauge S hS hm).turn k x c i = ∑ j, T.turn k x c j * S x i j := rfl
      simp only [MetricFrame.connection, h4, h5, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine PiLp.ext fun b => ?_
    have h4 : F₁.form k i x (p b) = ∑ j, S x i j • F.form k j x (p b) :=
      (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => rfl)
    refine (F₁.forms_form_apply k i x p b).trans ?_
    simp only [h4, h3, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, forms_form_apply,
      smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  have h3 : F₁.forms.turn k x (F₁.forms.deriv i
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x) =
        F.forms.turn k x (∑ j, S x i j • F.forms.deriv j a x) := by
    refine ((F₁.forms.turn k x).apply_symm_apply _).trans ?_
    have h4 (j : Fin n) : F.forms.turn k x (F.forms.deriv j a x) =
        frameDeriv T.frame j (F.forms.read k a) x + F.forms.form k j x (F.forms.read k a x) :=
      (F.forms.turn k x).apply_symm_apply _
    rw [map_sum]
    simp only [map_smul, h4, smul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ((frameDeriv_regauge hS hm i _ x).trans
      (congrArg (fun g => ∑ j, S x i j • frameDeriv T.frame j g x) (h1 a))) ((h2 _).trans
        (congrArg (fun g : M → _ => ∑ j, S x i j • F.forms.form k j x (g x)) (h1 a)))
  have h4 := h3.trans (congrFun (h1 fun _ => ∑ j, S x i j • F.forms.deriv j a x) x).symm
  have h5 := congrArg (fun p : PiLp 2 fun _ : Fin n => V => p m)
    ((F₁.forms.turn k x).injective h4)
  refine h5.trans (congrArg (U x) (Finset.sum_congr rfl fun l _ => congrArg (S x m l • ·) ?_))
  simp

/-- **The covariant derivatives of one-forms correspond** under maps of bundles. -/
theorem QuaternionBundle.IsBundleMap.forms_deriv_eq [FiniteDimensional ℝ E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] {j : OpenPartialHomeomorph N M}
    {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {B : N → Matrix (Fin n) (Fin n) ℝ}
    {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {x : N}
    (hx : x ∈ j.source) {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsDiffAt a (j x))
    (i m : Fin n) : F'.forms.deriv i (fun y => formMap (B y) (U y).symm (a (j y))) x m =
      (U x).symm (∑ l, B x m l • ∑ k, B x i k • F.forms.deriv k a (j x) l) -
        ⁅b x i, formMap (B x) (U x).symm (a (j x)) m⁆ := by
  obtain ⟨S, hS, hm, V, hV, hVmul, b', hb', s, hs, hxs, hbb', hSV, h1⟩ :=
    h.exists_isIdentification hB hx
  set a₁ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun z => WithLp.toLp 2 fun i =>
    V z (∑ l, S z i l • a z l)
  have h2 : a₁ ∘ j.restrOpen s hs =ᶠ[𝓝 x] fun y => formMap (B y) (U y).symm (a (j y)) := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    show a₁ (j y) = _
    simp only [a₁, (hSV y hy).1, (hSV y hy).2]
    exact PiLp.ext fun i => (formMap_apply_eq _ _ _ i).symm
  have h3 : (F.regauge hS hm V hV hVmul).forms.IsDiffAt a₁ (j x) :=
    (F.toMetricBundle.isDiffAt_forms_regauge hS hm V hV).2 ha
  have h4 := (congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p m)
    (h1.forms.deriv_comp hxs h3 i)).trans
      (F.toMetricBundle.forms_deriv_regauge hS hm V hV a (j x) i m)
  rw [forms_deriv_recentre, h2.eq_of_nhds, hbb'.eq_of_nhds,
    MetricBundle.deriv_congr_of_eventuallyEq h2, (hSV x hx).1, (hSV x hx).2] at h4
  exact eq_sub_of_add_eq h4

end FurtherProofs.InstantonKnot
