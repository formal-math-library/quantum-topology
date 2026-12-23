/-
Quasilinear equations with finitely many added unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Zero

/-!
# Added unknowns

The equation of a disc depends on finitely many real unknowns, the motions of its punctures, over
compact parts of the domain only.  There an unknown is seen as a function, so the values of the
sections get a second component with values in a space `U`, and the equation has no second
component.

## Main definitions

* `KnotContact.Gluing.addUnknowns J T`: the jets with the unknown `q` seen as the function `T q`.
* `KnotContact.Gluing.IsTriangular c`: the coefficients give no second component.

## Main results

* `KnotContact.Gluing.IsTriangular.exists_small_solution`: the small solution.
-/

open MeasureTheory Filter Metric
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open FloerAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Type*} [NormedAddCommGroup U]
  [NormedSpace ℝ U] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The jets with an added unknown `q`, which is seen as the function `T q`. -/
def addUnknowns (J : GLUB.Jets μ p V W) (T : Q →L[ℝ] Lp U p μ) (S : ℝ) (hS : 0 ≤ S)
    (hT : ∀ q, ∀ᵐ ω ∂μ, ‖T q ω‖ ≤ S * ‖q‖) : GLUB.Jets μ p (V × U) (W × Q) where
  val := ((ContinuousLinearMap.inl ℝ V U).compLpL p μ).comp
      (J.val.comp (ContinuousLinearMap.fst ℝ W Q)) +
    ((ContinuousLinearMap.inr ℝ V U).compLpL p μ).comp (T.comp (ContinuousLinearMap.snd ℝ W Q))
  ds := ((ContinuousLinearMap.inl ℝ V U).compLpL p μ).comp
    (J.ds.comp (ContinuousLinearMap.fst ℝ W Q))
  dt := ((ContinuousLinearMap.inl ℝ V U).compLpL p μ).comp
    (J.dt.comp (ContinuousLinearMap.fst ℝ W Q))
  supConst := max J.supConst S
  supConst_nonneg := hS.trans (le_max_right _ _)
  ae_norm_val_le x := by
    filter_upwards [J.ae_norm_val_le x.1, hT x.2, Lp.coeFn_add
      ((ContinuousLinearMap.inl ℝ V U).compLpL p μ (J.val x.1))
      ((ContinuousLinearMap.inr ℝ V U).compLpL p μ (T x.2)),
      (ContinuousLinearMap.inl ℝ V U).coeFn_compLpL (J.val x.1),
      (ContinuousLinearMap.inr ℝ V U).coeFn_compLpL (T x.2)] with ω h1 h2 h3 h4 h5
    change ‖((ContinuousLinearMap.inl ℝ V U).compLpL p μ (J.val x.1) +
      (ContinuousLinearMap.inr ℝ V U).compLpL p μ (T x.2) : Lp (V × U) p μ) ω‖ ≤ _
    rw [h3, Pi.add_apply, h4, h5]
    simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add, Prod.norm_mk]
    exact max_le (h1.trans (mul_le_mul (le_max_left _ _) (norm_fst_le x) (norm_nonneg _)
        (hS.trans (le_max_right _ _))))
      (h2.trans (mul_le_mul (le_max_right _ _) (norm_snd_le x) (norm_nonneg _)
        (hS.trans (le_max_right _ _))))

variable {J : GLUB.Jets μ p V W} {T : Q →L[ℝ] Lp U p μ} {S : ℝ} {hS : 0 ≤ S}
  {hT : ∀ q, ∀ᵐ ω ∂μ, ‖T q ω‖ ≤ S * ‖q‖}

/-- The value of a section with unknowns. -/
theorem coeFn_addUnknowns_val (x : W × Q) :
    (addUnknowns J T S hS hT).val x =ᵐ[μ] fun ω => (J.val x.1 ω, T x.2 ω) := by
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.inl ℝ V U).compLpL p μ (J.val x.1))
      ((ContinuousLinearMap.inr ℝ V U).compLpL p μ (T x.2)),
      (ContinuousLinearMap.inl ℝ V U).coeFn_compLpL (J.val x.1),
      (ContinuousLinearMap.inr ℝ V U).coeFn_compLpL (T x.2)] with ω h3 h4 h5
  change ((ContinuousLinearMap.inl ℝ V U).compLpL p μ (J.val x.1) +
      (ContinuousLinearMap.inr ℝ V U).compLpL p μ (T x.2) : Lp (V × U) p μ) ω = _
  rw [h3, Pi.add_apply, h4, h5]
  simp

/-- The size of the values of a section with unknowns. -/
theorem ae_norm_addUnknowns_val_le_iff {m : ℝ} (x : W × Q) :
    (∀ᵐ ω ∂μ, ‖(addUnknowns J T S hS hT).val x ω‖ ≤ m) ↔
      ∀ᵐ ω ∂μ, ‖J.val x.1 ω‖ ≤ m ∧ ‖T x.2 ω‖ ≤ m := by
  refine eventually_congr ?_
  filter_upwards [coeFn_addUnknowns_val (J := J) (hS := hS) (hT := hT) x] with ω h
  rw [h, Prod.norm_mk, max_le_iff]

/-- The first derivative of a section with unknowns. -/
theorem coeFn_addUnknowns_ds (x : W × Q) :
    (addUnknowns J T S hS hT).ds x =ᵐ[μ] fun ω => (J.ds x.1 ω, 0) :=
  (ContinuousLinearMap.inl ℝ V U).coeFn_compLpL (J.ds x.1)

/-- The second derivative of a section with unknowns. -/
theorem coeFn_addUnknowns_dt (x : W × Q) :
    (addUnknowns J T S hS hT).dt x =ᵐ[μ] fun ω => (J.dt x.1 ω, 0) :=
  (ContinuousLinearMap.inl ℝ V U).coeFn_compLpL (J.dt x.1)

/-- The coefficients give an equation without second component. -/
def IsTriangular (c : GLUB.Coefficients μ p (V × U)) : Prop :=
  ∀ᵐ ω ∂μ, ∀ z ∈ closedBall 0 c.radius, (c.b ω z).2 = 0 ∧ ∀ v : V, (c.a ω z (v, 0)).2 = 0

/-- The first component of functions with values in a product. -/
def firstComponent (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (V U : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] : Lp (V × U) p μ →L[ℝ] Lp V p μ :=
  (ContinuousLinearMap.fst ℝ V U).compLpL p μ

theorem norm_firstComponent_le : ‖firstComponent μ p V U‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le _).trans
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x)

/-- The values of a triangular equation are known by their first component. -/
theorem IsTriangular.op_eq_zero {c : GLUB.Coefficients μ p (V × U)} (hc : IsTriangular c)
    (x : W × Q) (hx : c.InBall (addUnknowns J T S hS hT) x)
    (h : firstComponent μ p V U (c.op (addUnknowns J T S hS hT) x) = 0) :
    c.op (addUnknowns J T S hS hT) x = 0 := by
  ext1
  filter_upwards [hc, hx, c.coeFn_op _ hx, coeFn_addUnknowns_ds (J := J) (hS := hS) (hT := hT) x,
    coeFn_addUnknowns_dt (J := J) (hS := hS) (hT := hT) x,
    (ContinuousLinearMap.fst ℝ V U).coeFn_compLpL (c.op (addUnknowns J T S hS hT) x),
    (Lp.eq_zero_iff_ae_eq_zero.1 h), Lp.coeFn_zero (V × U) p μ] with ω h1 h0 h2 h3 h4 h5 h6 h7
  rw [h7, Pi.zero_apply]
  refine Prod.ext (h5.symm.trans h6) ?_
  rw [h2, GLUB.Coefficients.opFun, GLUB.quasilinear, h3, h4]
  simp [(h1 _ h0).1, (h1 _ h0).2]

variable [CompleteSpace W] [CompleteSpace Q] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **The small solution with unknowns.** -/
theorem IsTriangular.exists_small_solution {c : GLUB.Coefficients μ p (V × U)}
    (hc : IsTriangular c) (ℓ : W × Q →L[ℝ] K) {C M L m : ℝ} (hm : 0 < m) (hmr : m ≤ c.radius)
    (hC : c.bound ≤ C) (hL : ‖(addUnknowns J T S hS hT).dt‖ ≤ L ∧
      ‖(addUnknowns J T S hS hT).val‖ ≤ L ∧ max J.supConst S ≤ L)
    (h0 : c.InBall (addUnknowns J T S hS hT) 0) (e : (W × Q) ≃L[ℝ] Lp V p μ × K)
    (he : ∀ x, e x = (firstComponent μ p V U (c.deriv (addUnknowns J T S hS hT) h0 x), ℓ x))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W × Q)‖ ≤ M) (hsmall : 8 * M * C * (1 + L) * m ≤ 1)
    {y : K} {s : ℝ} (hop : ‖c.op (addUnknowns J T S hS hT) 0‖ ≤ s) (hy : ‖y‖ ≤ s)
    (hs : 2 * M * s * (1 + L) ≤ m) :
    ∃ η : W × Q, ‖η‖ ≤ 2 * M * s ∧ (c.op (addUnknowns J T S hS hT) η = 0 ∧ ℓ η = y ∧
        ∀ᵐ ω ∂μ, ‖J.val η.1 ω‖ ≤ m ∧ ‖T η.2 ω‖ ≤ m) ∧
      ∀ ζ : W × Q, c.op (addUnknowns J T S hS hT) ζ = 0 → ℓ ζ = y →
        (∀ᵐ ω ∂μ, ‖J.val ζ.1 ω‖ ≤ m ∧ ‖T ζ.2 ω‖ ≤ m) → ζ = η := by
  obtain ⟨η, h1, ⟨h2, h3, h4⟩, h5⟩ := Gluing.exists_small_solution (addUnknowns J T S hS hT) c
    (firstComponent μ p V U) norm_firstComponent_le (fun x hx => hc.op_eq_zero x hx) ℓ hm hmr hC hL
    h0 e he hM hsmall hop hy hs
  exact ⟨η, h1, ⟨h2, h3, (ae_norm_addUnknowns_val_le_iff η).1 h4⟩, fun ζ g1 g2 g3 =>
    h5 ζ g1 g2 ((ae_norm_addUnknowns_val_le_iff ζ).2 g3)⟩

end KnotContact.Gluing

end
