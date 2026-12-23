/-
Metrics which are carried back along equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.TurnedStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics

/-!
# Equivalences and metrics

The metrics on a manifold which are a given one off a compact set are carried back along an
equivalence of bundles.  Then the diffeomorphism is an isometry, and this determines the metric.
The orthonormal frames of the two metrics correspond up to rotations, which change a little if the
metric does.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.comap`: the metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.comap_eq`: the metric is determined.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.exists_path`: paths of metrics.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.eventually_norm_turnAlong_sub_le`: the
  rotations of near metrics.
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ} {A P P₀ R R₀ S S₀ : Matrix (Fin n) (Fin n) ℝ}

/-- The difference of the rotations in two polar decompositions. -/
private theorem turn_sub_eq (hS : IsUnit S₀.det) (hP : IsUnit P₀.det) (h : S * A = R * P)
    (h₀ : S₀ * A = R₀ * P₀) :
    R - R₀ = (S - S₀) * (S₀⁻¹ * R₀) - R * ((P - P₀) * P₀⁻¹) := by
  have h1 : S₀⁻¹ * R₀ = A * P₀⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right P₀ R₀ hP, ← h₀, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hS]
  have h2 : S₀ * (S₀⁻¹ * R₀) = R₀ := Matrix.mul_nonsing_inv_cancel_left _ _ hS
  rw [sub_mul, h2, h1, ← Matrix.mul_assoc, h, sub_mul, Matrix.mul_nonsing_inv _ hP, mul_sub,
    mul_one, Matrix.mul_assoc, sub_sub_sub_cancel_left]

private theorem abs_mul_le {a b : ℝ} (ha : ∀ i l, |A i l| ≤ a) (hb : ∀ i l, |R i l| ≤ b)
    (i l : Fin n) : |(A * R) i l| ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b)
    fun k _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (ha i k) (hb k l) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))

/-- It is small if the other matrices are near each other. -/
private theorem abs_turn_sub_le {a b δ : ℝ} (hS : IsUnit S₀.det) (hP : IsUnit P₀.det)
    (h : S * A = R * P) (h₀ : S₀ * A = R₀ * P₀) (hR : ∀ i l, |R i l| ≤ 1)
    (hR₀ : ∀ i l, |R₀ i l| ≤ 1) (ha : ∀ i l, |S₀⁻¹ i l| ≤ a) (hb : ∀ i l, |P₀⁻¹ i l| ≤ b)
    (hδ : ∀ i l, |(S - S₀) i l| ≤ δ) (hδ' : ∀ i l, |(P - P₀) i l| ≤ δ) (i l : Fin n) :
    |(R - R₀) i l| ≤ n * n * (a + b) * δ := by
  rw [turn_sub_eq hS hP h h₀]
  refine (abs_sub _ _).trans ((add_le_add (abs_mul_le hδ (abs_mul_le ha hR₀) i l)
    (abs_mul_le hR (abs_mul_le hδ' hb) i l)).trans_eq ?_)
  ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricFrame.Metric

theorem ext {G G' : T.Metric} (h : ∀ x, G.toFun x = G'.toFun x) : G = G' := by
  obtain ⟨G, _, _⟩ := G
  obtain ⟨G', _, _⟩ := G'
  obtain rfl : G = G' := Stretch.ext (funext h)
  rfl

/-- Two metrics are joined by a smooth path. -/
private theorem exists_isSmoothFamily (G₀ G₁ : T.Metric) : ∃ (c : ℝ → T.Metric) (L : Set M),
    IsCompact L ∧
    (∀ t, ∀ x ∉ L, (c t).toFun x = 1) ∧ IsSmoothFamily (fun t => (c t).toStretch) ∧ c 0 = G₀ ∧
      c 1 = G₁ := by
  obtain ⟨L₀, hL₀, h₀⟩ := G₀.exists_isCompact
  obtain ⟨L₁, hL₁, h₁⟩ := G₁.exists_isCompact
  have h2 (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h3 (t : ℝ) (x : M) (hx : x ∉ L₀ ∪ L₁) : (Stretch.line G₀.toStretch G₁.toStretch G₀.posDef
      G₁.posDef ⟨Real.smoothTransition t, h2 t⟩).toFun x = 1 := by
    rw [Stretch.line_toFun, h₀ x fun h => hx (.inl h), h₁ x fun h => hx (.inr h), ← add_smul,
      sub_add_cancel, one_smul]
  refine ⟨fun t => ⟨Stretch.line G₀.toStretch G₁.toStretch G₀.posDef G₁.posDef
    ⟨Real.smoothTransition t, h2 t⟩, fun x => convex_posDef n (G₀.posDef x) (G₁.posDef x)
      (sub_nonneg.2 (h2 t).2) (h2 t).1 (sub_add_cancel _ _), L₀ ∪ L₁, hL₀.union hL₁, h3 t⟩,
    L₀ ∪ L₁, hL₀.union hL₁, h3, (isSmoothFamily_const G₀.toStretch).line
      (isSmoothFamily_const G₁.toStretch) (fun _ => G₀.posDef) (fun _ => G₁.posDef)
        Real.smoothTransition.contDiff h2, ext fun x => ?_, ext fun x => ?_⟩
  · simp [Stretch.line_toFun]
  · simp [Stretch.line_toFun]

/-- The inverse matrices of a metric are bounded. -/
private theorem exists_abs_inv_le (G : T.Metric) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x i l, |(G.toFun x)⁻¹ i l| ≤ C := by
  obtain ⟨L, hL, h⟩ := G.exists_isCompact
  obtain ⟨C, hC⟩ := G.toStretch.inv.exists_abs_le hL
  refine ⟨max C 1, by positivity, fun x i l => ?_⟩
  by_cases hx : x ∈ L
  · exact (hC x hx i l).trans (le_max_left _ _)
  · rw [h x hx, inv_one, Matrix.one_apply]
    split_ifs <;> simp

end MetricFrame.Metric

namespace MetricBundle.IsEquivalence

variable [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M} {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N}
  (h : F'.IsEquivalence F j U K)
include h

omit [FiniteDimensional ℝ E] in
private theorem isCompact_union {L : Set M} (hL : IsCompact L) : IsCompact (K ∪ j ⁻¹' L) :=
  h.isCompact.union (h.diffeomorph.toHomeomorph.isCompact_preimage.2 hL)

variable [T2Space N]

/-- Off compact sets the metric which is carried back does not change. -/
private theorem comap_eq_one {G : T.Stretch} {x : N} (hx : x ∉ K) (hG : G.toFun (j x) = 1) :
    (G.comap h.contMDiff h.det_derivMatrix_pos).toFun x = 1 := by
  have h1 : G.comapMatrix T' j x = 1 := by
    rw [MetricFrame.Stretch.comapMatrix, h.derivMatrix_eq_one hx, inv_one, mul_one, hG]
  show CFC.sqrt ((G.comapMatrix T' j x)ᵀ * G.comapMatrix T' j x) = 1
  rw [h1, Matrix.transpose_one, one_mul, CFC.sqrt_one]

/-- **The metric `G`, carried back** along an equivalence. -/
def comap (G : T.Metric) : T'.Metric where
  toStretch := G.toStretch.comap h.contMDiff h.det_derivMatrix_pos
  posDef := G.toStretch.posDef_comap h.contMDiff h.det_derivMatrix_pos
  exists_isCompact := G.exists_isCompact.imp' (fun L => K ∪ j ⁻¹' L) fun _ hL =>
    ⟨h.isCompact_union hL.1, fun _ hx => h.comap_eq_one (fun h => hx (.inl h))
      (hL.2 _ fun h => hx (.inr h))⟩

/-- The frames of the two metrics correspond up to rotations. -/
theorem turnAlong_comap_mem (G : T.Metric) (x : N) :
    (h.comap G).turnAlong G.toStretch j x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  G.toStretch.comapTurn_mem h.contMDiff h.det_derivMatrix_pos x

/-- The diffeomorphism is an isometry for the metric which is carried back. -/
theorem isIsometry_comap (G : T.Metric) :
    (T'.stretch (h.comap G).toStretch).IsIsometry (T.stretch G.toStretch) j :=
  ⟨h.isPositive.contMDiffOn, h.isPositive.contMDiffOn_symm, fun x _ =>
    ⟨_, h.turnAlong_comap_mem G x,
      MetricFrame.mfderiv_stretch_eq_iff.2 ((h.comap G).turnAlong_mul G.toStretch j x).symm⟩⟩

/-- **The metric is determined** by this. -/
theorem comap_eq {G : T.Metric} {G' : T'.Metric}
    (hG : (T'.stretch G'.toStretch).IsIsometry (T.stretch G.toStretch) j) : h.comap G = G' :=
  MetricFrame.Metric.ext fun x => (h.isIsometry_comap G).toFun_eq hG (h.mem_source x)
    (h.mem_source x) .rfl ((h.comap G).posDef x) (G'.posDef x)

/-- **Two metrics are joined by a path** which is carried back to a path. -/
theorem exists_path (G₀ G₁ : T.Metric) : ∃ c : ℝ → T.Metric, Continuous c ∧
    (Continuous fun t => h.comap (c t)) ∧ c 0 = G₀ ∧ c 1 = G₁ := by
  obtain ⟨c, L, hL, h1, h2, h3⟩ := MetricFrame.Metric.exists_isSmoothFamily G₀ G₁
  refine ⟨c, h2.continuous_metric hL h1, MetricFrame.IsSmoothFamily.continuous_metric (h2.comap
    (r := fun _ => j) (h.contMDiff.comp contMDiff_snd) (fun _ => h.contMDiff) fun _ =>
      h.det_derivMatrix_pos) (h.isCompact_union hL) fun t _ hx => h.comap_eq_one (fun h =>
        hx (.inl h)) (h1 t _ fun h => hx (.inr h)), h3⟩

private theorem abs_turnAlong_le (G : T.Metric) (x : N) (i l : Fin n) :
    |(h.comap G).turnAlong G.toStretch j x i l| ≤ 1 := entry_norm_bound_of_unitary
  (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turnAlong_comap_mem G x)).1 i l

variable {Z X : Type*} [TopologicalSpace Z] [NormedAddCommGroup X] {c : Z → T.Metric}

private theorem eventually_abs_turnAlong_sub_le (hc : Continuous c)
    (hc' : Continuous fun z => h.comap (c z)) (z₀ : Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ x i l, |(h.comap (c z)).turnAlong (c z).toStretch j x i l -
      (h.comap (c z₀)).turnAlong (c z₀).toStretch j x i l| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := (c z₀).exists_abs_inv_le
  obtain ⟨D, hD0, hD⟩ := (h.comap (c z₀)).exists_abs_inv_le
  let δ := ε / (n * n * (D + C) + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hc.continuousAt.eventually ((c z₀).eventually_abs_sub_lt hδ),
    hc'.continuousAt.eventually ((h.comap (c z₀)).eventually_abs_sub_lt hδ)] with z h1 h2 x i l
  refine (abs_turn_sub_le ((h.comap (c z₀)).det_pos x).ne'.isUnit
    ((c z₀).det_pos (j x)).ne'.isUnit ((h.comap (c z)).turnAlong_mul _ j x).symm
      ((h.comap (c z₀)).turnAlong_mul _ j x).symm (h.abs_turnAlong_le _ x)
        (h.abs_turnAlong_le _ x) (hD x) (hC (j x)) (fun i l => (h2 x i l).le)
          (fun i l => (h1 (j x) i l).le) i l).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- **The rotations change a little** if the metric does. -/
theorem eventually_norm_turnAlong_sub_le {a : Matrix (Fin n) (Fin n) ℝ → X} (ha : Continuous a)
    (hc : Continuous c) (hc' : Continuous fun z => h.comap (c z)) (z₀ : Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ x, ‖a ((h.comap (c z)).turnAlong (c z).toStretch j x) -
      a ((h.comap (c z₀)).turnAlong (c z₀).toStretch j x)‖ ≤ ε := by
  have h1 (z x i l) : (h.comap (c z)).turnAlong (c z).toStretch j x i l ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (h.abs_turnAlong_le _ x i l)
  let b (f : Fin n → Fin n → ℝ) : X := a (.of f)
  have hb : Continuous b := ha.comp continuous_id
  have h2 := (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hb.continuousOn
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff_le.1 h2 ε hε
  filter_upwards [h.eventually_abs_turnAlong_sub_le hc hc' z₀ hδ] with z h4 x
  rw [← dist_eq_norm]
  exact h3 _ (fun i _ j _ => h1 z x i j) _ (fun i _ j _ => h1 z₀ x i j) ((dist_pi_le_iff hδ.le).2
    fun i => (dist_pi_le_iff hδ.le).2 fun j => h4 x i j)

end MetricBundle.IsEquivalence

end FurtherProofs.InstantonKnot
