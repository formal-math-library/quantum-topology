/-
One-forms with small support over an orbifold which are no covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Infinite
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Poincare
import Mathlib.Topology.NatEmbedding

/-!
# One-forms which are no covariant derivatives

Over each open set of an orbifold of dimension three there are one-forms whose exterior derivative
for a given connection has a given direction at a point.  The exterior derivative of a covariant
derivative is a bracket with the curvature, which is orthogonal to the curvature.  So there are
infinitely many one-forms which are independent modulo the covariant derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_inner_covExtDeriv_ne_zero`: forms with support
  in an open set.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_covForm_eq_sum`: **independent forms**
  modulo the covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The exterior derivative vanishes off the support. -/
theorem covExtDeriv_eq_zero_of_notMem_tsupport {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : X}
    (hx : x ∉ tsupport c) (i j : Fin 3) : F.covExtDeriv A c i j x = 0 := by
  rw [covExtDeriv, MetricBundle.extDeriv, MetricBundle.deriv_eq_zero_of_notMem_tsupport _ hx,
    MetricBundle.deriv_eq_zero_of_notMem_tsupport _ hx, image_eq_zero_of_notMem_tsupport hx]
  simp [Ring.lie_def]

variable [I.Boundaryless] [T2Space X]

/-- One-forms with a given value at a regular point. -/
private theorem exists_isConnection_apply_eq (F : QuaternionBundle T) {y : Cover I X}
    (hy : y ∈ regular) {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : ∀ i, (v i).re = 0) :
    ∃ a, F.IsConnection a ∧ a (proj y) = v := by
  obtain ⟨u, hu, h⟩ := F.imaginaryForms.exists_read_eventuallyEq hy (T.cover.mem_source_index y)
    (F.imaginaryForms.cover.turn _ y (InstantonKnot.imaginaryPart v))
  refine ⟨_, isConnection_toForm hu, ?_⟩
  rw [← InstantonKnot.toForm_imaginaryPart hv]
  exact congrArg _ ((F.imaginaryForms.cover.turn _ y).injective h.self_of_nhds)

/-- **One-forms with support in an open set** whose exterior derivative is not orthogonal to given
directions. -/
theorem exists_inner_covExtDeriv_ne_zero [PreconnectedSpace X] (F : QuaternionBundle T)
    (A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) {q : Fin 3 → X → ℍ[ℝ]}
    (hq : ∀ i x, (q i x).re = 0 ∧ q i x ≠ 0) {O : Set X} (hO : IsOpen O) (hO' : O.Nonempty)
    (hO1 : O ≠ univ) : ∃ c, F.IsConnection c ∧ tsupport c ⊆ O ∧
      ∃ x i, ⟪q i x, F.covExtDeriv A c (i + 1) (i + 2) x⟫ ≠ 0 := by
  have hbump (p : X) (hp : p ∈ O) : ∃ φ : X → ℝ, IsSmoothFunction I φ ∧ tsupport φ ⊆ O ∧
      φ p = 1 := by
    obtain ⟨φ, hφ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl
      (isClosed_singleton (x := p)) (by simpa using hp)
    exact ⟨φ, hφ, fun x hx => by_contra fun hxO => notMem_tsupport_iff_eventuallyEq.2
      (h0.filter_mono (nhds_le_nhdsSet hxO)) hx, h1.self_of_nhdsSet p rfl⟩
  obtain ⟨p, hp⟩ := hO'
  obtain ⟨p', hp'⟩ := (ne_univ_iff_exists_notMem O).1 hO1
  obtain ⟨φ, hφ, hφO, hφp⟩ := hbump p hp
  -- a regular point where the function is not constant
  have h1 := MetricBundle.isSmooth_gradient ((MetricBundle.isSmooth_trivial (T := T)).2 hφ)
  have h2 : ∃ x, (MetricBundle.trivial T ℝ).gradient φ x ≠ 0 := by
    by_contra! h
    have h2 := ((MetricBundle.isSmooth_trivial (T := T)).2 hφ).isClopen_norm_sq_eq (funext h) 0
    have h3 := h2.eq_univ ⟨p', by
      simp [image_eq_zero_of_notMem_tsupport fun h => hp' (hφO h)]⟩
    simpa [hφp] using h3.superset (mem_univ p)
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy, hyr⟩ := (dense_regular (I := I) (X := X)).inter_open_nonempty _
    ((isOpen_ne_fun h1.continuous_norm (continuous_const (y := (0 : ℝ)))).preimage continuous_proj)
      ⟨lift x, by rw [mem_preimage, proj_lift]; exact norm_ne_zero_iff.2 hx⟩
  replace hy : (MetricBundle.trivial T ℝ).gradient φ (proj y) ≠ 0 := norm_ne_zero_iff.1 hy
  have hyO : proj y ∈ O := by_contra fun h => hy
    (MetricBundle.gradient_eq_zero_of_notMem_tsupport fun h' => h (hφO h'))
  obtain ⟨k, hk⟩ : ∃ k, T.frameDeriv k φ (proj y) ≠ 0 := by
    by_contra! h
    exact hy (PiLp.ext fun k => (MetricBundle.deriv_trivial k φ _).trans (h k))
  obtain ⟨χ, hχ, hχO, hχy⟩ := hbump _ hyO
  obtain ⟨hq, hq0⟩ := hq (k + 2) (proj y)
  obtain ⟨a, ha, hay⟩ := F.exists_isConnection_apply_eq hyr
    (v := WithLp.toLp 2 fun i => if i = k then 0 else q (k + 2) (proj y)) fun i => by
      rcases eq_or_ne i k with h | h <;> simp [h, hq]
  have hw : IsSmoothFunction I fun x => φ x + -φ (proj y) := ContMDiff.add hφ contMDiff_const
  have hwa := ha.smul hw
  refine ⟨_, hwa.smul hχ, (tsupport_smul_subset_left χ _).trans hχO, proj y, k + 2, ?_⟩
  have h3 (j i : Fin 3) : F.forms.deriv j (fun x => χ x • (φ x + -φ (proj y)) • a x) (proj y) i =
      T.frameDeriv j φ (proj y) • a (proj y) i := by
    rw [MetricBundle.deriv_smul (hχ.isDiffFunctionAt _) (hwa.1.isDiffAt _),
      MetricBundle.deriv_smul (hw.isDiffFunctionAt _) (ha.1.isDiffAt _), hχy,
      T.frameDeriv_fun_add j (g := fun _ => -φ (proj y)) (hφ.isDiffFunctionAt _) contMDiffAt_const,
      T.frameDeriv_fun_const]
    simp
  rw [covExtDeriv, MetricBundle.extDeriv, h3, h3, show k + 2 + 1 = k by grind,
    show k + 2 + 2 = k + 1 by grind, hay]
  simpa [Ring.lie_def, hk, inner_smul_right] using hq0

/-- **There are infinitely many one-forms** which are independent modulo the covariant derivatives
for a given connection. -/
theorem exists_forall_covForm_eq_sum [ConnectedSpace X] (hA : F.IsConnection A) (m : ℕ) :
    ∃ b : Fin m → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], (∀ j, F.IsConnection (b j)) ∧
      ∀ (c : Fin m → ℝ) (ξ : X → ℍ[ℝ]), F.IsSmooth ξ → F.covForm A ξ = ∑ j, c j • b j → c = 0 := by
  have := T.infinite
  obtain ⟨U, hU, hUo, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q ≠ 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, fun h => one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) h)⟩
  -- directions which are orthogonal to all brackets with the curvature
  have hq (i : Fin 3) (x : X) : ∃ q : ℍ[ℝ], (q.re = 0 ∧ q ≠ 0) ∧
      ∀ p, ⟪q, ⁅F.curvature A (i + 1) (i + 2) x, p⁆⟫ = 0 := by
    by_cases h : F.curvature A (i + 1) (i + 2) x = 0
    · exact ⟨q₀, hq₀, fun p => by simp [h, Ring.lie_def]⟩
    · refine ⟨_, ⟨re_curvature hA.2 (hA.1.isDiffAt x) _ _, h⟩, fun p => ?_⟩
      simp [Ring.lie_def, Quaternion.inner_def]
      ring
  choose q hq hqK using hq
  have hU1 (j) : U j ≠ univ := fun h => by
    obtain ⟨x, hx⟩ := (hU (j + 1)).nonempty
    exact disjoint_left.1 (hd j.succ_ne_self) hx (h ▸ mem_univ x)
  choose b hb hbU x k hk using fun j =>
    F.exists_inner_covExtDeriv_ne_zero A hq (hUo j) (hU j).nonempty (hU1 j)
  refine ⟨fun j => b j, fun j => hb j, fun c ξ hξ h => funext fun j => ?_⟩
  have hx : x j ∈ U j := hbU j (of_not_not fun h => hk j (by
    rw [covExtDeriv_eq_zero_of_notMem_tsupport h, inner_zero_right]))
  have h0 (i : Fin m) (hi : i ≠ j) : b i =ᶠ[𝓝 (x j)] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h' =>
      disjoint_left.1 (hd (Fin.val_injective.ne hi)) (hbU i h') hx
  have h1 : F.covForm A ξ =ᶠ[𝓝 (x j)] c j • b j := by
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_imp_distrib_left.2 (h0 i)]
      with y hy
    rw [h, Finset.sum_apply]
    exact Finset.sum_eq_single j (fun i _ hi => (congrArg (c i • ·) (hy i hi)).trans (smul_zero _))
      (by simp)
  have h2 := covExtDeriv_covForm (hA.1.isDiffAt (x j)) (hξ.isSmoothAt (x j)) (k j + 1) (k j + 2)
  have h3 : F.covExtDeriv A (F.covForm A ξ) (k j + 1) (k j + 2) (x j) =
      c j • F.covExtDeriv A (b j) (k j + 1) (k j + 2) (x j) := by
    rw [← covExtDeriv_smul ((hb j).1.isDiffAt _), covExtDeriv, covExtDeriv, MetricBundle.extDeriv,
      MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h1,
      MetricBundle.deriv_congr_of_eventuallyEq h1, h1.self_of_nhds]
  have h4 := hqK (k j) (x j) (ξ (x j))
  rw [← h2, h3, inner_smul_right] at h4
  exact (mul_eq_zero.1 h4).resolve_right (hk j)

end FurtherProofs.Orbifold.QuaternionBundle
