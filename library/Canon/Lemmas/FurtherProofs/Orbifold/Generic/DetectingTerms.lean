/-
Countably many slice terms which detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses

/-!
# Countably many slice terms

A slice term detects a one-form at a connection if its gradient is not orthogonal to the form.  The
connections and the one-forms on a closed three-manifold have a countable basis in the supremum
norm.  So countably many slice terms detect as much as all of them.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.norm_toFun_sub_le`: gradients are Lipschitz continuous in
  the supremum norm.
* `FurtherProofs.Orbifold.SliceTerm.exists_countable`: countably many slice terms.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

omit [I.Boundaryless] in
/-- Slice terms are Lipschitz continuous in the supremum norm. -/
theorem norm_toFun_sub_le (S : SliceTerm F) {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y, ‖A y - B y‖ ≤ r) (x : N) : ‖S.toFun A x - S.toFun B x‖ ≤ S.bound * r := by
  lift r to ℝ≥0 using hr
  have h1 := S.enorm_mul_sub_le (f := fun _ => 1) x hB hA QuaternionBundle.isSmooth_one
  have h2 : (WithLp.toLp 2 fun i => 1 * S.toFun A x i - S.toFun B x i * 1) =
      S.toFun A x - S.toFun B x := by
    ext i : 1
    simp
  have h3 : (fun y => ‖WithLp.toLp 2 fun i : Fin 3 =>
      F.deriv i (fun _ => 1) y + B y i * 1 - 1 * A y i‖ₑ) ≤ fun _ => (r : ℝ≥0∞) * 1 := fun y => by
    have h4 : (WithLp.toLp 2 fun i : Fin 3 => F.deriv i (fun _ => 1) y + B y i * 1 - 1 * A y i) =
        B y - A y := by
      ext i : 1
      simp [QuaternionBundle.deriv_one]
    refine (congrArg enorm h4).trans_le ?_
    rw [mul_one, enorm_sub_rev]
    exact enorm_le_coe.2 (h y)
  rw [h2] at h1
  have h4 := (h1.trans (S.majorant.mono h3 x)).trans_eq
    (congrFun (S.majorant.smul r measurable_const) x)
  rw [mul_comm]
  exact_mod_cast h4.trans (mul_le_mul' le_rfl (S.majorant_one_le x))

variable [CompactSpace N] [T2Space N]

omit [T2Space N] in
/-- **Countably many slice terms** detect what the slice terms in `𝓢` detect. -/
theorem exists_countable {𝓢 : Set (SliceTerm F)}
    {C : Set ((N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))}
    (hC : ∀ z ∈ C, F.IsConnection z.1 ∧ F.IsConnection z.2 ∧
      ∃ S ∈ 𝓢, ∫ x, ⟪S.toFun z.1 x, z.2 x⟫ ∂T.volume ≠ 0) :
    ∃ 𝓣 ⊆ 𝓢, 𝓣.Countable ∧ ∀ z ∈ C, ∃ S ∈ 𝓣, ∫ x, ⟪S.toFun z.1 x, z.2 x⟫ ∂T.volume ≠ 0 := by
  obtain ⟨Y, hY, hY', Ψ, hΨ⟩ := F.forms.exists_dist_le_iff
  let Θ (z : C) : Y × Y := (Ψ ⟨z.1.1, (hC z z.2).1.1⟩, Ψ ⟨z.1.2, (hC z z.2).2.1.1⟩)
  let U (S : 𝓢) : Set C := {z | ∫ x, ⟪S.1.toFun z.1.1 x, z.1.2 x⟫ ∂T.volume ≠ 0}
  have hU (S : 𝓢) (z : C) : ∃ ε > 0, z ∈ U S → ∀ z', dist (Θ z') (Θ z) < ε → z' ∈ U S := by
    have := CompactSpace.isFiniteMeasure (μ := T.volume)
    obtain ⟨⟨B, b⟩, hz⟩ := z
    obtain ⟨hB, hb, -⟩ := hC _ hz
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hb.1.continuous_norm.continuousOn
    set v := |∫ x, ⟪S.1.toFun B x, b x⟫ ∂T.volume|
    set m := S.1.bound * (|R| + 1) * T.volume.real univ
    have hm : 0 ≤ m := by positivity
    refine ⟨if v = 0 then 1 else v / (m + 1), by split_ifs <;> positivity,
      fun hz0 ⟨⟨B', b'⟩, hz'⟩ hd h0 => ?_⟩
    obtain ⟨hB', hb', -⟩ := hC _ hz'
    have hv : v ≠ 0 := abs_ne_zero.2 hz0
    rw [if_neg hv] at hd
    set d := dist (Θ ⟨(B', b'), hz'⟩) (Θ ⟨(B, b), hz⟩)
    have h1 : ∀ x, ‖B' x - B x‖ ≤ d :=
      (hΨ ⟨B', hB'.1⟩ ⟨B, hB.1⟩ _ dist_nonneg).1 (le_max_left _ _)
    have h2 : ∀ x, ‖b' x - b x‖ ≤ d :=
      (hΨ ⟨b', hb'.1⟩ ⟨b, hb.1⟩ _ dist_nonneg).1 (le_max_right _ _)
    have h3 : v ≤ S.1.bound * d * (|R| + 1) * T.volume.real univ := by
      have h4 := integral_sub (S.1.integrable_inner hB hb) (S.1.integrable_inner hB' hb')
      rw [h0, sub_zero] at h4
      show |_| ≤ _
      rw [← h4, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
      have h5 : ⟪S.1.toFun B x, b x⟫ - ⟪S.1.toFun B' x, b' x⟫ =
          ⟪S.1.toFun B x - S.1.toFun B' x, b x⟫ + ⟪S.1.toFun B' x, b x - b' x⟫ := by
        rw [inner_sub_left, inner_sub_right]
        ring
      have h6 := S.1.norm_toFun_sub_le hB hB' dist_nonneg
        (fun y => (norm_sub_rev _ _).trans_le (h1 y)) x
      have h7 : ‖S.1.toFun B' x‖ ≤ S.1.bound := enorm_le_coe.1 (S.1.enorm_le x hB')
      have h8 : ‖b x‖ ≤ |R| := ((le_abs_self _).trans (hR x (mem_univ x))).trans (le_abs_self R)
      rw [h5, mul_add, mul_one]
      refine norm_add_le_of_le ((norm_inner_le_norm _ _).trans (mul_le_mul h6 h8 (by positivity)
        (by positivity))) ((norm_inner_le_norm _ _).trans (mul_le_mul h7
          ((norm_sub_rev _ _).trans_le (h2 x)) (by positivity) (by positivity)))
    have h4 : d * (m + 1) < v := (lt_div_iff₀ (by positivity)).1 hd
    have h5 : v ≤ d * m := h3.trans_eq (by ring)
    linarith [mul_add d m 1, dist_nonneg (x := Θ ⟨(B', b'), hz'⟩) (y := Θ ⟨(B, b), hz⟩)]
  choose ε hε hεU using hU
  let O (S : 𝓢) : Set (Y × Y) := ⋃ z ∈ U S, Metric.ball (Θ z) (ε S z)
  obtain ⟨s, hs, hsO⟩ := TopologicalSpace.isOpen_iUnion_countable O fun S =>
    isOpen_biUnion fun z _ => Metric.isOpen_ball
  refine ⟨Subtype.val '' s, Subtype.coe_image_subset _ _, hs.image _, fun z hz => ?_⟩
  obtain ⟨S, hS, hzS⟩ := (hC z hz).2.2
  have h1 : Θ ⟨z, hz⟩ ∈ ⋃ S ∈ s, O S := hsO ▸ mem_iUnion.2 ⟨⟨S, hS⟩, mem_iUnion₂.2
    ⟨⟨z, hz⟩, hzS, Metric.mem_ball_self (hε _ _)⟩⟩
  obtain ⟨S', hS', hz'⟩ := mem_iUnion₂.1 h1
  obtain ⟨z', hz', hzz'⟩ := mem_iUnion₂.1 hz'
  exact ⟨S', mem_image_of_mem _ hS', hεU S' z' hz' ⟨z, hz⟩ hzz'⟩

end FurtherProofs.Orbifold.SliceTerm
