/-
The mean value inequality on closed Riemannian manifolds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt

/-!
# The mean value inequality

A function on a connected closed Riemannian manifold varies at most as much as its gradient.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_abs_sub_le`: the mean value inequality.
* `FurtherProofs.InstantonKnot.exists_abs_sub_le_of_nhds`: from neighbourhoods to compact sets.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_abs_sub_le_along`: on compact sets of a
  connected space which is locally homeomorphic to the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

namespace FurtherProofs.InstantonKnot

/-- Functions on a connected space which vary little near each point vary little on compact sets. -/
theorem exists_abs_sub_le_of_nhds {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {S : ℝ → Set (X → ℝ)} (hS : ∀ δ, ∀ ψ ∈ S δ, 0 ≤ δ) (hloc : ∀ x₀, ∃ V ∈ 𝓝 x₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ, ∀ ψ ∈ S δ, ∀ x ∈ V, ∀ y ∈ V, |ψ x - ψ y| ≤ C * δ) {K : Set X} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, ∀ ψ ∈ S δ, ∀ x ∈ K, ∀ y ∈ K, |ψ x - ψ y| ≤ D * δ := by
  choose V hV C hC h using hloc
  -- chains of neighbourhoods join any two points
  let P : X → X → Prop := fun x y => ∃ D : ℝ, 0 ≤ D ∧ ∀ δ, ∀ ψ ∈ S δ, |ψ x - ψ y| ≤ D * δ
  have hsymm : Std.Symm P := ⟨fun x y ⟨D, hD, h⟩ => ⟨D, hD, fun δ ψ hψ => by
    rw [abs_sub_comm]
    exact h δ ψ hψ⟩⟩
  have htrans : IsTrans X P := ⟨fun x y z ⟨D, hD, h⟩ ⟨D', hD', h'⟩ => ⟨D + D', add_nonneg hD hD',
    fun δ ψ hψ => by
      rw [add_mul]
      exact (abs_sub_le _ (ψ y) _).trans (add_le_add (h δ ψ hψ) (h' δ ψ hψ))⟩⟩
  have hP (x y : X) : P x y := PreconnectedSpace.induction₂ P (fun x => by
    filter_upwards [hV x] with y hy
    exact ⟨C x, hC x, fun δ ψ hψ => h x δ ψ hψ x (mem_of_mem_nhds (hV x)) y hy⟩) htrans x y
  choose D hD hP using hP
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover V fun x _ => hV x
  refine ⟨∑ x ∈ t, C x + ∑ x ∈ t, ∑ y ∈ t, D x y + ∑ x ∈ t, C x, ?_, fun δ ψ hψ x hx y hy => ?_⟩
  · have h1 := Finset.sum_nonneg fun x (_ : x ∈ t) => hC x
    have h2 := Finset.sum_nonneg fun x (_ : x ∈ t) => Finset.sum_nonneg fun y (_ : y ∈ t) => hD x y
    positivity
  · have hδ0 := hS δ ψ hψ
    have key {x : X} (hx : x ∈ K) : ∃ z ∈ t, |ψ x - ψ z| ≤ (∑ x ∈ t, C x) * δ := by
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨z, hz, (h z δ ψ hψ x hxz z (mem_of_mem_nhds (hV z))).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun x _ => hC x) hz) hδ0)⟩
    obtain ⟨z, hz, hxz⟩ := key hx
    obtain ⟨w, hw, hyw⟩ := key hy
    have h1 : |ψ z - ψ w| ≤ (∑ x ∈ t, ∑ y ∈ t, D x y) * δ := (hP z w δ ψ hψ).trans
      (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun y _ => hD z y) hw).trans
        (Finset.single_le_sum (f := fun x => ∑ y ∈ t, D x y)
          (fun x _ => Finset.sum_nonneg fun y _ => hD x y) hz)) hδ0)
    rw [abs_sub_comm] at hyw
    rw [add_mul, add_mul]
    exact (abs_sub_le _ (ψ w) _).trans (add_le_add ((abs_sub_le _ (ψ z) _).trans
      (add_le_add hxz h1)) hyw)

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless] {n : ℕ} (T : MetricFrame I N n)

/-- The mean value inequality near a point. -/
theorem exists_nhds_abs_sub_le {x₀ : N} {U : Set N} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ V ∈ 𝓝 x₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : N → ℝ) (δ : ℝ), (∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ) φ x ∧
      ‖(MetricBundle.trivial T ℝ).gradient φ x‖ ≤ δ) → ∀ x ∈ V, ∀ y ∈ V, |φ x - φ y| ≤ C * δ := by
  set k := T.index x₀
  have hk : x₀ ∈ T.source k := T.mem_source_index x₀
  obtain ⟨V, K, C, hV, hxV, -, hKU, -, hC, h⟩ := exists_norm_sub_le_of_frameDeriv
    (T.isLocalFrameOn_gaugeFrame k) (hU.preimage continuous_subtype_val)
    (x₀ := (⟨x₀, hk⟩ : T.piece k)) hx₀
  refine ⟨Subtype.val '' V, (T.isOpen_source k).isOpenEmbedding_subtypeVal.image_mem_nhds.2
    (hV.mem_nhds hxV), C, hC, fun φ δ hφ => ?_⟩
  have h1 := h (fun x : T.piece k => φ x) δ ((norm_nonneg _).trans (hφ x₀ hx₀).2)
    (fun y hy => (hφ y (hKU hy)).1.comp y
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)) (fun y hy i => ?_)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h1 x hx y hy
  · obtain ⟨hφy, hδ⟩ := hφ y (hKU hy)
    rw [T.frameDeriv_gaugeFrame_eq hφy]
    have h2 := MetricBundle.forms_read_gradient (F := MetricBundle.trivial T ℝ) y.2 hφy i
    have h3 : (MetricBundle.trivial T ℝ).gaugeForm k i y (φ y) = 0 := by
      rw [MetricBundle.gaugeForm_apply]
      exact Finset.sum_eq_zero fun j _ => smul_zero _
    refine le_trans (le_of_eq (congrArg norm ?_)) ((PiLp.norm_apply_le _ i).trans
      (((MetricBundle.trivial T ℝ).forms.turn k y).norm_map _).le |>.trans hδ)
    exact ((add_zero _).symm.trans (congrArg (_ + ·) h3.symm)).trans h2.symm

/-- **The mean value inequality along a local homeomorphism** `f` to a Riemannian manifold: for
functions on the source which are differentiable functions of `f` near each point. -/
theorem exists_abs_sub_le_along {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → N}
    (hf : IsLocalHomeomorph f) {K : Set X} (hK : IsCompact K) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (ψ : X → ℝ) (δ : ℝ), (∀ x, ∃ φ : N → ℝ, (∀ᶠ z in 𝓝 x, ψ z = φ (f z)) ∧
      MDifferentiableAt I 𝓘(ℝ) φ (f x) ∧ ‖(MetricBundle.trivial T ℝ).gradient φ (f x)‖ ≤ δ) →
        ∀ x ∈ K, ∀ y ∈ K, |ψ x - ψ y| ≤ D * δ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₁⟩⟩
  · exact ⟨0, le_rfl, fun _ _ _ x => (hX.false x).elim⟩
  refine (exists_abs_sub_le_of_nhds (S := fun δ => {ψ | ∀ x, ∃ φ : N → ℝ,
    (∀ᶠ z in 𝓝 x, ψ z = φ (f z)) ∧ MDifferentiableAt I 𝓘(ℝ) φ (f x) ∧
      ‖(MetricBundle.trivial T ℝ).gradient φ (f x)‖ ≤ δ}) (fun δ ψ hψ => ?_) (fun x₀ => ?_)
    hK).imp fun D hD => ⟨hD.1, fun ψ δ => hD.2 δ ψ⟩
  · obtain ⟨_, _, _, hδ⟩ := hψ x₁
    exact (norm_nonneg _).trans hδ
  · obtain ⟨e, hx₀, rfl⟩ := hf x₀
    obtain ⟨V, hV, C, hC, h⟩ := T.exists_nhds_abs_sub_le e.open_target (e.map_source hx₀)
    refine ⟨e.source ∩ e ⁻¹' V, inter_mem (e.open_source.mem_nhds hx₀) ((e.continuousAt hx₀) hV), C,
      hC, fun δ ψ hψ x hx y hy => ?_⟩
    have h1 := h (ψ ∘ e.symm) δ (fun w hw => ?_) _ hx.2 _ hy.2
    · simpa only [Function.comp_apply, e.left_inv hx.1, e.left_inv hy.1] using h1
    obtain ⟨φ, hφ, hφd, hδ⟩ := hψ (e.symm w)
    rw [e.right_inv hw] at hφd hδ
    have h2 : ψ ∘ e.symm =ᶠ[𝓝 w] φ := by
      filter_upwards [(e.continuousAt_symm hw).eventually hφ, e.open_target.mem_nhds hw]
        with z hz hz'
      exact hz.trans (congrArg φ (e.right_inv hz'))
    refine ⟨hφd.congr_of_eventuallyEq h2, le_of_eq_of_le (congrArg norm (PiLp.ext fun i => ?_)) hδ⟩
    exact MetricBundle.deriv_congr_of_eventuallyEq h2 i

/-- **The mean value inequality** on a connected closed manifold. -/
theorem exists_abs_sub_le [CompactSpace N] [PreconnectedSpace N] : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (φ : N → ℝ) (δ : ℝ), MDifferentiable I 𝓘(ℝ) φ →
      (∀ x, ‖(MetricBundle.trivial T ℝ).gradient φ x‖ ≤ δ) → ∀ x y, |φ x - φ y| ≤ D * δ := by
  obtain ⟨D, hD, h⟩ :=
    T.exists_abs_sub_le_along (Homeomorph.refl N).isLocalHomeomorph isCompact_univ
  exact ⟨D, hD, fun φ δ hφ hδ x y => h φ δ (fun x => ⟨φ, .of_forall fun _ => rfl, hφ x, hδ x⟩) x
    (mem_univ x) y (mem_univ y)⟩

end MetricFrame

end FurtherProofs.InstantonKnot
