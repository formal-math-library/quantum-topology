/-
The cokernel of the deformation operator on real one-forms which grow slowly on all ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.DecayingSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.EndPrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FrameIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.IntersectionPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.SlowSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.HarmonicRank

/-!
# The cokernel for slow growth

Let an oriented Riemannian four-manifold have cylindrical ends, at least one on each component.  The
smooth solutions of the adjoint of the equation `(d*, d⁺) a = 0` which decay on the ends are closed
self-dual two-forms.  The intersection form on the classes with compact support is positive on them:
they form a space of the dimension of its positive part.

## Main results

* `FurtherProofs.InstantonKnot.exists_selfDual_form`: solutions without function are closed forms.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_finrank_slowValues`: the dimension.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Function Manifold MeasureTheory Module
open FurtherProofs.PropertyP (lateTime lateTime_of_nonpos monotone_lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

section Algebra

variable {K C P : Type*} [Field K] [AddCommGroup C] [Module K C] [AddCommGroup P] [Module K P]

/-- A space is at most as large as another one if a pairing between them is not degenerate. -/
private theorem finrank_le_of_pairing [FiniteDimensional K C] (B : P → C → K)
    (h1 : ∀ p q c, B (p + q) c = B p c + B q c) (h2 : ∀ r p c, B (r • p) c = r * B p c)
    (h3 : ∀ p c d, B p (c + d) = B p c + B p d) (h4 : ∀ r p c, B p (r • c) = r * B p c)
    (h : ∀ p, (∀ c, B p c = 0) → p = 0) : finrank K P ≤ finrank K C := by
  have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1
    ((Submodule.eq_bot_iff (LinearMap.mk₂ K B h1 h2 h3 h4).ker).2 fun p hp =>
      h p fun c => LinearMap.congr_fun hp c))
  rwa [Subspace.dual_finrank_eq] at this

end Algebra

/-- An antisymmetric matrix of size three vanishes if three of its entries do. -/
private theorem eq_zero_of_cyclic {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, w i j = -w j i)
    (h : ∀ i, w (i + 1) (i + 2) = 0) (i j : Fin 3) : w i j = 0 := by
  have h1 : ∀ i j : Fin 3, i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ j = k + 1 ∧ i = k + 2 := by decide
  obtain rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h1 i j
  · linarith [hw i i]
  · exact h k
  · rw [hw, h, neg_zero]

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The values of a two-form on the frame are antisymmetric. -/
private theorem apply_frame_swap {n : ℕ} (T : MetricFrame I M n) {x : M}
    (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin n) :
    η ![T.frame i x, T.frame j x] = -η ![T.frame j x, T.frame i x] :=
  (congrArg η (funext fun l => by fin_cases l <;> rfl)).trans
    (η.toAlternatingMap.map_swap ![T.frame j x, T.frame i x] (zero_ne_one (α := Fin 2)))

/-- Two-forms on a three-manifold are determined by three values. -/
private theorem ext_cyclic (T : MetricFrame I M 3) {x : M} {η θ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i, η ![T.frame (i + 1) x, T.frame (i + 2) x] =
      θ ![T.frame (i + 1) x, T.frame (i + 2) x]) : η = θ :=
  T.ext_twoForm fun i j => sub_eq_zero.1 <| eq_zero_of_cyclic
    (w := fun i j => η ![T.frame i x, T.frame j x] - θ ![T.frame i x, T.frame j x])
    (fun i j => by rw [apply_frame_swap T η, apply_frame_swap T θ]; ring)
    (fun i => sub_eq_zero.2 (h i)) i j

/-- Two-forms on a four-manifold are determined by six values. -/
private theorem ext_pairs (T : MetricFrame I M 4) {x : M} {η θ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i : Fin 3, η ![T.frame 0 x, T.frame i.succ x] = θ ![T.frame 0 x, T.frame i.succ x] ∧
      η ![T.frame (i + 1).succ x, T.frame (i + 2).succ x] =
        θ ![T.frame (i + 1).succ x, T.frame (i + 2).succ x]) : η = θ := by
  set w := fun i j => η ![T.frame i x, T.frame j x] - θ ![T.frame i x, T.frame j x] with hw
  have h0 (i j) : w i j = -w j i := by
    rw [hw]
    simp only [apply_frame_swap T η i, apply_frame_swap T θ i]
    ring
  refine T.ext_twoForm fun i j => sub_eq_zero.1 (show w i j = 0 from ?_)
  refine Fin.cases (Fin.cases (by linarith [h0 0 0]) (fun j => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact sub_eq_zero.2 (h j).1
  · rw [h0, neg_eq_zero]
    exact sub_eq_zero.2 (h i).1
  · exact eq_zero_of_cyclic (w := fun i j => w i.succ j.succ) (fun _ _ => h0 _ _)
      (fun i => sub_eq_zero.2 (h i).2) i j

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}

/-- Closed forms are closed in frames. -/
theorem isClosedTwo_frame {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : Manifold.extDeriv I η = 0) : IsClosedTwo T fun x i j => η x ![T.frame i x, T.frame j x] :=
  fun x => by
    obtain ⟨θ, hθ, h⟩ := exists_isSmoothForm_extDeriv_eventuallyEq hη (fun y => congrFun hd y) x
    refine ⟨T.components θ, T.isSmooth_components hθ, h.mono fun y hy i j => ?_⟩
    exact (T.extDeriv_components hθ i j y).trans
      (congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L ![T.frame i y, T.frame j y]) hy)

/-- **The self-dual form** of a solution of the adjoint equation is a smooth closed form. -/
theorem exists_selfDual_form {b} (hb : (trivial T ℝ).values.IsSmooth b) (h0 : ∀ x, b x 0 = 0)
    (h : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0) :
    ∃ η, IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 ∧ ∀ x (i : Fin 3),
      η x ![T.frame 0 x, T.frame i.succ x] = b x i.succ ∧
        η x ![T.frame (i + 1).succ x, T.frame (i + 2).succ x] = b x i.succ := by
  have h1 (x : M) : ∃ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I θ ∧
      ∀ᶠ y in 𝓝 x, ∀ i : Fin 3,
        Manifold.extDeriv I θ y ![T.frame 0 y, T.frame i.succ y] = b y i.succ ∧
          Manifold.extDeriv I θ y ![T.frame (i + 1).succ y, T.frame (i + 2).succ y] =
            b y i.succ := by
    obtain ⟨a, ha, hab⟩ := exists_extDeriv_eventuallyEq hb h0 h x
    obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq ha
    refine ⟨θ, hθ, hab.mono fun y hy i => ?_⟩
    rw [← T.extDeriv_components hθ, ← T.extDeriv_components hθ]
    exact hy i
  choose θ hθ hθb using h1
  let η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun x => Manifold.extDeriv I (θ x) x
  have hη (x : M) : ∀ᶠ y in 𝓝 x, η y = Manifold.extDeriv I (θ x) y :=
    (hθb x).mono fun y hy => ext_pairs T fun i =>
      ⟨((hθb y).self_of_nhds i).1.trans (hy i).1.symm,
        ((hθb y).self_of_nhds i).2.trans (hy i).2.symm⟩
  refine ⟨η, isSmoothForm_of_forall_contDiffWithinAt fun x => ?_, funext fun x => ?_,
    fun x => (hθb x).self_of_nhds⟩
  · have h1 : formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)]
        formInChartB I x (Manifold.extDeriv I (θ x)) :=
      formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hη x)
    exact (((hθ x).extDeriv x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).congr_of_eventuallyEq h1
        (h1.self_of_nhdsWithin (mem_range_self _))
  · exact (extDeriv_congr_of_eventuallyEq (hη x)).trans (congrFun (extDeriv_extDeriv (hθ x)) x)

end Forms

section Bound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {τ : M → ℝ}

/-- The self-dual part of a two-form, together with the function zero. -/
private def selfDualPart (F : Fin 4 → Fin 4 → ℝ) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (Fin.cons 0 fun i : Fin 3 => F 0 i.succ + F (i + 1).succ (i + 2).succ)

/-- The decaying weight is bounded. -/
private theorem memLp_top_decay (T : MetricFrame I M 4) (hτ : Continuous τ) {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (decay τ δ) ∞ T.volume := by
  refine memLp_top_of_bound (continuous_decay hτ).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [decay, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have h2 : -1 ≤ lateTime (τ x - 1) := (lateTime_of_nonpos (min_le_right _ 0)).ge.trans
    (monotone_lateTime (min_le_left _ 0))
  nlinarith

/-- Decaying solutions are square integrable. -/
private theorem memLp_of_mem_slowValues (hτ : Continuous τ) {δ : ℝ} (hδ : 0 ≤ δ) {b}
    (hb : b ∈ slowValues T τ (-δ)) : MemLp b 2 T.volume := by
  refine ((mem_slowValues_iff.1 hb).2.2.smul (memLp_top_decay T hτ hδ)).ae_eq
    (ae_of_all _ fun x => ?_)
  simp [decay, smul_smul, ← Real.exp_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Forms of a space of finite dimension which have compact support vanish far out. -/
private theorem exists_forall_eq_zero (hτ : Continuous τ)
    {Q : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)} [FiniteDimensional ℝ Q]
    (hQ : ∀ α ∈ Q, ∃ K, IsCompact K ∧ ∀ x ∉ K, α x = 0) :
    ∃ R, 0 ≤ R ∧ ∀ α ∈ Q, ∀ x, R < τ x → α x = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional ℝ Q›
  have hsQ (α) (hα : α ∈ s) : α ∈ Q := hs ▸ Submodule.subset_span hα
  choose! K hK hKs using hQ
  obtain ⟨R, hR⟩ := (s.isCompact_biUnion fun α hα => hK α (hsQ α hα)).bddAbove_image
    hτ.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun α hα x hx => ?_⟩
  rw [← hs] at hα
  induction hα using Submodule.span_induction with
  | mem α hα =>
    refine hKs α (hsQ α hα) x fun hx' => ((le_max_left R 0).trans_lt hx).not_ge ?_
    exact hR (mem_image_of_mem τ (mem_biUnion hα hx'))
  | zero => rfl
  | add α β _ _ hα hβ => exact (congrArg₂ (· + ·) hα hβ).trans (add_zero 0)
  | smul c α _ hα => exact (congrArg (c • ·) hα).trans (smul_zero c)

variable [BoundarylessManifold I M] [T2Space M]

/-- The values of a closed two-form on the frames are square integrable on compact sets. -/
theorem IsClosedTwo.memLp_restrict {F : M → Fin 4 → Fin 4 → ℝ} (hF : IsClosedTwo T F) {K : Set M}
    (hK : IsCompact K) (i j : Fin 4) : MemLp (fun x => F x i j) 2 (T.volume.restrict K) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine hK.induction_on (p := fun K => MemLp (fun x => F x i j) 2 (T.volume.restrict K))
    (by simp) (fun s t hst ht => ht.mono_measure (Measure.restrict_mono hst le_rfl))
    (fun s t hs ht => ?_) fun x _ => ?_
  · have h1 := aestronglyMeasurable_union_iff.2 ⟨hs.1, ht.1⟩
    exact (memLp_two_iff_integrable_sq h1).2 (IntegrableOn.union hs.integrable_sq ht.integrable_sq)
  · obtain ⟨b, hb, hbF⟩ := hF x
    obtain ⟨L, ⟨hLx, hL⟩, hLF⟩ := (compact_basis_nhds x).mem_iff.1 hbF
    refine ⟨L, mem_nhdsWithin_of_mem_nhds hLx, ?_⟩
    refine (((hb.memLp_deriv_restrict 2 i hL).eval_piLp j).sub
      ((hb.memLp_deriv_restrict 2 j hL).eval_piLp i)).ae_eq ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
    exact hLF hy i j

variable [SigmaCompactSpace M] {o : Manifold.Orientation I M}

/-- The integral of the square of a two-form with compact support. -/
private theorem integral_wedgeForms_self (ho : T.IsOriented o)
    {α : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm I α) {K : Set M}
    (hK : IsCompact K) (h : ∀ x ∉ K, α x = 0) :
    Manifold.integral I o (wedgeForms α α) = 2 * ∫ x, ∑ i : Fin 3,
      α x ![T.frame 0 x, T.frame i.succ x] *
        α x ![T.frame (i + 1).succ x, T.frame (i + 2).succ x] ∂T.volume := by
  let a (i j : Fin 4) (x : M) : ℝ := α x ![T.frame i x, T.frame j x]
  have h1 (x : M) : a 0 1 x * a 2 3 x + a 0 2 x * a 3 1 x + a 0 3 x * a 1 2 x + a 1 2 x * a 0 3 x +
      a 3 1 x * a 0 2 x + a 2 3 x * a 0 1 x =
        2 * ∑ i : Fin 3, a 0 i.succ x * a (i + 1).succ (i + 2).succ x := by
    rw [Fin.sum_univ_three]
    change _ = 2 * (a 0 1 x * a 2 3 x + a 0 2 x * a 3 1 x + a 0 3 x * a 1 2 x)
    ring
  rw [ho.integral_wedgeForms hα hα hK h (fun i j x => (rfl : _ = a i j x)) (fun _ _ _ => rfl),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ h1)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {Φ : κ → T.End J}
  (h : IsEndSystem τ Φ)
include h

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- A square integrable self-dual closed form is exact on the slices. -/
theorem IsEndSystem.pullback_slice_mem_exactForms
    {b : M → PiLp 2 fun _ : Fin 4 => ℝ} (hb : (trivial T ℝ).values.IsSmooth b)
    (heq : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0) (hL : MemLp b 2 T.volume) (h0 : ∀ x, b x 0 = 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x (i : Fin 3), η x ![T.frame (i + 1).succ x, T.frame (i + 2).succ x] = b x i.succ)
    (k : κ) {t : ℝ} (ht : 0 < (Φ k).sign * t) :
    pullback J I (fun y => (Φ k).map (t, y)) η ∈ exactForms J (Φ k).Slice 2 := by
  have hG : (trivial (Φ k).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).values
      (Φ k).map := by
    rw [← cylinder_values, cylinder_trivial]
    exact (Φ k).isIdentification.trivial.values
  have hf0 : (trivial T ℝ).gradient (fun x => b x 0) = 0 := by
    simp only [h0]
    exact gradient_const T 0
  obtain ⟨c, hc, hbc⟩ := exists_sliceForm_eq_curl h hb hG heq
    (hL.indicator (Φ k).map.open_target.measurableSet) hf0 ht
  obtain ⟨γ, hγ, rfl⟩ := (Φ k).frame.exists_components_eq hc
  refine ⟨⟨γ, hγ⟩, funext fun y => ext_cyclic (Φ k).frame fun i => ?_⟩
  refine ((Φ k).frame.extDeriv_components hγ (i + 1) (i + 2) y).symm.trans ?_
  rw [← curl_apply, ← hbc]
  refine (hη _ i).symm.trans ((congrArg (η _) (funext fun l => ?_)).trans
    (((Φ k).pullback_slice_frame ht η y ![i + 1, i + 2]).symm.trans
      (congrArg (pullback J I _ η y) (funext fun l => ?_))))
  all_goals fin_cases l <;> rfl

/-- The square of a form whose self-dual part is orthogonal to the decaying solutions is not
positive. -/
private theorem IsEndSystem.exists_integral_nonpos [Finite κ] {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → HasAlternative T τ δ → ∀ F, IsClosedTwo T F →
      (∀ x, R < τ x → F x = 0) →
      (∀ b ∈ slowValues T τ (-δ), ∫ x, ⟪selfDualPart (F x), b x⟫ ∂T.volume = 0) →
        ∫ x, ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ ∂T.volume ≤ 0 := by
  obtain ⟨δ₀, hδ₀, hI⟩ := h.exists_integral_square_nonneg hR
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ hA F hF hFR h0 => ?_⟩
  have hτ := memLp_top_decay T h.contMDiff.continuous hδ0.le
  have hw : (trivial T ℝ).values.IsSmooth fun x => selfDualPart (F x) := hF.isSmooth_selfDualPart
  have hws : HasCompactSupport fun x => selfDualPart (F x) := .intro (h.isCompact_le R) fun x hx =>
    PiLp.ext (Fin.cases rfl fun i => by simp [selfDualPart, hFR x (not_le.1 hx)])
  have hwδ : MemLp (fun x => decay τ δ x • selfDualPart (F x)) 2 T.volume :=
    ((hw.memLp 2 hws).smul hτ).ae_eq (ae_of_all _ fun x => rfl)
  obtain ⟨a, ha, haw, -, hag⟩ := hA.exists_form _ hw hwδ h0
  have h1 (x) (i : Fin 3) := congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p i.succ) (haw x)
  simp only [sum_valueSymbol_deriv_succ] at h1
  have h2 (x) (i : Fin 3) :
      (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x - F x (i + 1).succ (i + 2).succ =
        -1 * ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ) := by
    have h3 : (trivial T ℝ).extDeriv a 0 i.succ x +
      (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x =
        F x 0 i.succ + F x (i + 1).succ (i + 2).succ := h1 x i
    linarith
  have h3 (i : Fin 3) : MemLp (fun x => decay τ δ x * ((trivial T ℝ).extDeriv a 0 i.succ x -
      F x 0 i.succ)) 2 T.volume := by
    have h4 : {x | τ x ≤ R}.indicator (fun x => F x 0 i.succ) = fun x => F x 0 i.succ :=
      indicator_eq_self.2 fun x hx => show τ x ≤ R from
        not_lt.1 fun hxR => hx (by simp [hFR x hxR])
    have h5 := hF.memLp_restrict (h.isCompact_le R) 0 i.succ
    rw [← memLp_indicator_iff_restrict (h.isCompact_le R).measurableSet, h4] at h5
    refine ((((hag.eval_piLp 0).eval_piLp i.succ).sub ((hag.eval_piLp i.succ).eval_piLp 0)).sub
      (h5.smul hτ)).ae_eq (ae_of_all _ fun x => ?_)
    simp [MetricBundle.extDeriv, gradient_apply, mul_sub]
  linarith [(hI δ hδ0.le hδ (-1) (by norm_num) F hF hFR a ha h2 h3).1]

variable [I.Boundaryless] [Finite κ] (hc : ∀ k, ConnectedSpace (Φ k).Slice)
  (hM : ∀ x : M, ∃ y ∈ connectedComponent x, 0 < τ y) (ho : T.IsOriented o)
  {P N : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)}
  (hPN : IsIntersectionPair o P N)
include hc hM ho hPN

/-- The positive classes are not fewer than the decaying solutions. -/
theorem IsEndSystem.finrank_slowValues_le {δ : ℝ} (hδ : 0 ≤ δ) :
    finrank ℝ (slowValues T τ (-δ)) ≤ finrank ℝ P := by
  have := hPN.finite_pos
  have := hPN.finite_neg
  obtain ⟨R, hR, hR0⟩ := exists_forall_eq_zero h.contMDiff.continuous fun β hβ =>
    hPN.exists_isCompact β (Submodule.mem_sup_right hβ)
  obtain ⟨δ₀, hδ₀, hE⟩ := h.exists_integral_square_nonneg hR
  have hb (b : slowValues T τ (-δ)) := mem_slowValues_iff.1 b.2
  have hL (b : slowValues T τ (-δ)) := memLp_of_mem_slowValues h.contMDiff.continuous hδ b.2
  have h0 (b : slowValues T τ (-δ)) :=
    h.apply_zero_eq_zero_of_memLp hc hM (hb b).1 (hb b).2.1 (hL b)
  choose F hF hFd hFb using fun b => exists_selfDual_form (hb b).1 (h0 b) (hb b).2.1
  let L : slowValues T τ (-δ) →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := F
      map_add' := fun b c => funext fun x => ext_pairs T fun i =>
        ⟨(hFb (b + c) x i).1.trans (congrArg₂ (· + ·) (hFb b x i).1 (hFb c x i).1).symm,
          (hFb (b + c) x i).2.trans (congrArg₂ (· + ·) (hFb b x i).2 (hFb c x i).2).symm⟩
      map_smul' := fun r b => funext fun x => ext_pairs T fun i =>
        ⟨(hFb (r • b) x i).1.trans (congrArg (r • ·) (hFb b x i).1).symm,
          (hFb (r • b) x i).2.trans (congrArg (r • ·) (hFb b x i).2).symm⟩ }
  let A := N ⊔ exactForms I M 2
  have hr : LinearMap.range (A.mkQ ∘ₗ L) ≤ P.map A.mkQ := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨γ, hγ, hγb⟩ := h.exists_eq_extDeriv (hF b) (hFd b) fun k =>
      h.pullback_slice_mem_exactForms (hb b).1 (hb b).2.1 (hL b) (h0 b) (fun x i => (hFb b x i).2)
        k (by rw [← mul_assoc, (Φ k).sign_mul_self]; norm_num)
    obtain ⟨α, hα, β, hβ, hαβ⟩ := hPN.exists_eq (F b) (hF b) (hFd b)
      ⟨_, h.isCompact_le 3, γ, hγ, fun x hx => hγb x (not_le.1 hx)⟩
    refine ⟨α, hα, Eq.symm ((Submodule.Quotient.eq A).2 ?_)⟩
    exact Submodule.mem_sup.2 ⟨β, hβ, _, hαβ, add_sub_cancel β (F b - α)⟩
  have hi : Injective (A.mkQ ∘ₗ L) := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun b hbA => ?_)
    obtain ⟨β, hβ, _, ⟨γ, rfl⟩, hβγ⟩ :=
      Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero A).1 hbA)
    have hβ' : -β ∈ P ⊔ N := Submodule.mem_sup_right (N.neg_mem hβ)
    have hs := hPN.isSmoothForm _ hβ'
    obtain ⟨K, hK, hK0⟩ := hPN.exists_isCompact _ hβ'
    have h1 (x) (i j) : (trivial T ℝ).extDeriv (T.components γ.1) i j x -
        (-β) x ![T.frame i x, T.frame j x] = F b x ![T.frame i x, T.frame j x] := by
      rw [T.extDeriv_components γ.2]
      exact (sub_neg_eq_add _ _).trans ((add_comm _ _).trans (congrArg
        (fun θ : E [⋀^Fin 2]→L[ℝ] ℝ => θ ![T.frame i x, T.frame j x]) (congrFun hβγ x)))
    obtain ⟨-, h2⟩ := hE 0 le_rfl hδ₀ 1 (one_mul 1) _
      (isClosedTwo_frame hs (hPN.extDeriv_eq_zero _ hβ')) (fun x hx => funext₂ fun i j =>
        congrArg (fun θ : E [⋀^Fin 2]→L[ℝ] ℝ => θ ![T.frame i x, T.frame j x])
          (hR0 _ (N.neg_mem hβ) x hx)) _ (T.isSmooth_components γ.2)
      (fun x i => by rw [h1, h1, (hFb b x i).1, (hFb b x i).2, one_mul]) fun i => by
        simpa only [h1, (hFb b _ i).1, decay, neg_zero, zero_mul, Real.exp_zero, one_mul] using
          (hL b).eval_piLp i.succ
    have h3 (x) (i : Fin 3) : b.1 x i.succ = 0 := by
      rw [← (hFb b x i).1, ← h1, sub_eq_zero]
      refine h2 ?_ x i
      rcases eq_or_ne (-β) 0 with h3 | h3
      · simp [neg_eq_zero.1 h3]
      · have h4 := hPN.neg _ (N.neg_mem hβ) h3
        rw [integral_wedgeForms_self ho hs hK hK0] at h4
        linarith
    exact Subtype.ext (funext fun x => PiLp.ext (Fin.cases (h0 b x) (h3 x)))
  calc finrank ℝ (slowValues T τ (-δ)) = finrank ℝ (LinearMap.range (A.mkQ ∘ₗ L)) :=
        (LinearMap.finrank_range_of_inj hi).symm
    _ ≤ finrank ℝ (P.map A.mkQ) := Submodule.finrank_mono hr
    _ ≤ finrank ℝ P := Submodule.finrank_map_le _ _

omit [I.Boundaryless] hc hM in
/-- The decaying solutions are not fewer than the positive classes. -/
theorem IsEndSystem.exists_finrank_le_slowValues (hE : finrank ℝ E = 4) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → finrank ℝ P ≤ finrank ℝ (slowValues T τ (-δ)) := by
  have := hPN.finite_pos
  have hτ := h.contMDiff.continuous
  obtain ⟨δ₁, hδ₁, hA⟩ := h.exists_hasAlternative hE
  obtain ⟨R, hR, hR0⟩ := exists_forall_eq_zero hτ fun α hα =>
    hPN.exists_isCompact α (Submodule.mem_sup_left hα)
  obtain ⟨δ₂, hδ₂, hI⟩ := h.exists_integral_nonpos hR
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ0 hδ => ?_⟩
  obtain ⟨hA, -⟩ := hA δ hδ0.ne' ((abs_of_pos hδ0).trans_lt (hδ.trans_le (min_le_left _ _)))
  have := hA.finite_values
  let f (α : P) (x : M) (i j : Fin 4) : ℝ := α.1 x ![T.frame i x, T.frame j x]
  have hf (α : P) : IsClosedTwo T (f α) := isClosedTwo_frame
    (hPN.isSmoothForm _ (Submodule.mem_sup_left α.2))
    (hPN.extDeriv_eq_zero _ (Submodule.mem_sup_left α.2))
  have hfR (α : P) (x) (hx : R < τ x) : f α x = 0 := funext₂ fun i j =>
    congrArg (fun θ : E [⋀^Fin 2]→L[ℝ] ℝ => θ ![T.frame i x, T.frame j x]) (hR0 _ α.2 x hx)
  have hw (α : P) : MemLp (fun x => selfDualPart (f α x)) 2 T.volume :=
    (hf α).isSmooth_selfDualPart.memLp 2 <| .intro (h.isCompact_le R) fun x hx =>
      PiLp.ext (Fin.cases rfl fun i => by simp [hfR α x (not_le.1 hx)])
  have hi (α : P) (b : slowValues T τ (-δ)) :=
    integrable_inner_of_memLp (hw α) (memLp_of_mem_slowValues hτ hδ0.le b.2)
  have hw1 (α β : P) (x) :
      selfDualPart (f (α + β) x) = selfDualPart (f α x) + selfDualPart (f β x) :=
    PiLp.ext (Fin.cases (add_zero 0).symm fun i => add_add_add_comm ..)
  have hw2 (r : ℝ) (α : P) (x) : selfDualPart (f (r • α) x) = r • selfDualPart (f α x) :=
    PiLp.ext (Fin.cases (mul_zero r).symm fun i => (mul_add r _ _).symm)
  refine finrank_le_of_pairing
    (fun (α : P) (b : slowValues T τ (-δ)) => ∫ x, ⟪selfDualPart (f α x), b.1 x⟫ ∂T.volume)
    (fun α β b => ?_) (fun r α b => ?_) (fun α b c => ?_) (fun r α b => ?_) fun α hα => ?_
  · simp only [hw1, inner_add_left]
    exact integral_add (hi α b) (hi β b)
  · simp only [hw2, real_inner_smul_left]
    exact integral_const_mul r _
  · simp only [Submodule.coe_add, Pi.add_apply, inner_add_right]
    exact integral_add (hi α b) (hi α c)
  · simp only [Submodule.coe_smul, Pi.smul_apply, real_inner_smul_right]
    exact integral_const_mul r _
  · have h1 := hI δ hδ0 (hδ.trans_le (min_le_right _ _)) hA _ (hf α) (hfR α) fun b hb => hα ⟨b, hb⟩
    obtain ⟨K, hK, hK0⟩ := hPN.exists_isCompact _ (Submodule.mem_sup_left α.2)
    refine by_contra fun hα0 => ?_
    have h2 := hPN.pos _ α.2 fun h2 => hα0 (Subtype.ext h2)
    rw [integral_wedgeForms_self ho (hPN.isSmoothForm _ (Submodule.mem_sup_left α.2)) hK hK0] at h2
    linarith

/-- **The cokernel for slow growth** has the dimension of a maximal positive space. -/
theorem IsEndSystem.exists_finrank_slowValues (hE : finrank ℝ E = 4) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → finrank ℝ (slowValues T τ (-δ)) = finrank ℝ P := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_finrank_le_slowValues ho hPN hE
  exact ⟨δ₀, hδ₀, fun δ hδ0 hδ => le_antisymm (h.finrank_slowValues_le hc hM ho hPN hδ0.le)
    (h1 δ hδ0 hδ)⟩

end Bound

end FurtherProofs.InstantonKnot
