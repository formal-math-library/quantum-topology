/-
Smooth extension of maps with bounded derivatives across a subspace of high codimension.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ExtendFrom

/-!
# Extension across a thin subspace

Let `U` be an open convex set of a normed space and `ℓ` a closed subspace such that no point
together with `ℓ` spans the space, for example an axis in a space of dimension at least three.
A map on the complement of `ℓ` in `U` with bounded derivative is Lipschitz there, because segments
which avoid `ℓ` are dense among the segments with ends off `ℓ`.  Hence a map all of whose
derivatives are bounded extends smoothly over `ℓ`.

## Main results

* `Gauge.RemovableSingularity.dense_compl_subspace`
* `Gauge.RemovableSingularity.norm_sub_le_of_norm_fderiv_le`
* `Gauge.RemovableSingularity.exists_contDiffOn_extension`
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Gauge.RemovableSingularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℓ : Submodule ℝ E} {U : Set E}

/-- The complement of a subspace which with no further point spans the space is dense. -/
theorem dense_compl_subspace (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤) :
    Dense ((ℓ : Set E)ᶜ) := by
  refine interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun h => hℓ 0 ?_)
  simp [Submodule.eq_top_of_nonempty_interior' ℓ h]

/-- Near every point there are points which, with a given point, span no segment through the
subspace. -/
theorem dense_setOf_disjoint_segment (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤) {x : E}
    (hx : x ∉ ℓ) : Dense {y : E | Disjoint (segment ℝ x y) (ℓ : Set E)} := by
  refine (interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun h =>
    hℓ x (Submodule.eq_top_of_nonempty_interior' _ h))).mono fun y hy => ?_
  refine disjoint_left.2 fun z hz hzℓ => hy ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rcases eq_or_ne b 0 with rfl | hb0
  · exact absurd (by simpa [show a = 1 by simpa using hab] using hzℓ) hx
  · have h : y = b⁻¹ • (a • x + b • y) - (b⁻¹ * a) • x := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul]
      abel
    rw [h]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left hzℓ))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))

/-- A map on the complement of a thin subspace in an open convex set whose derivative is bounded
by `C` is `C`-Lipschitz there. -/
theorem norm_sub_le_of_norm_fderiv_le (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤)
    (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U) (hconv : Convex ℝ U) {f : E → F} {C : ℝ}
    (hf : ∀ x ∈ U \ (ℓ : Set E), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ U \ (ℓ : Set E), ‖fderiv ℝ f x‖ ≤ C) {x y : E} (hx : x ∈ U \ (ℓ : Set E))
    (hy : y ∈ U \ (ℓ : Set E)) : ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  set W : Set E := {z | Disjoint (segment ℝ x z) (ℓ : Set E)}
  have hW : ∀ z ∈ W ∩ (U \ (ℓ : Set E)), ‖f z - f x‖ ≤ C * ‖z - x‖ := by
    rintro z ⟨hz, hzU, -⟩
    have hsub : segment ℝ x z ⊆ U \ (ℓ : Set E) := fun w hw =>
      ⟨hconv.segment_subset hx.1 hzU hw, disjoint_left.1 hz hw⟩
    exact (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le (fun w hw => hf w (hsub hw))
      (fun w hw => hb w (hsub hw)) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  have hopen : IsOpen (U \ (ℓ : Set E)) := hU.sdiff hcl
  have hyc : y ∈ closure (W ∩ (U \ (ℓ : Set E))) := by
    rw [inter_comm]
    exact (dense_setOf_disjoint_segment hℓ hx.2).open_subset_closure_inter hopen hy
  have hne : (𝓝[W ∩ (U \ (ℓ : Set E))] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
  have hcont : ContinuousWithinAt f (W ∩ (U \ (ℓ : Set E))) y :=
    (hf y hy).continuousAt.continuousWithinAt
  refine le_of_tendsto_of_tendsto ((hcont.tendsto.sub_const (f x)).norm)
    ((tendsto_id.sub_const x).norm.const_mul C |>.mono_left nhdsWithin_le_nhds) ?_
  exact eventually_nhdsWithin_of_forall hW

variable [CompleteSpace F]

/-- A map with bounded derivative off a thin subspace has a limit at each point of the convex
open set. -/
theorem exists_tendsto_of_norm_fderiv_le (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤)
    (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U) (hconv : Convex ℝ U) {f : E → F} {C : ℝ}
    (hf : ∀ x ∈ U \ (ℓ : Set E), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ U \ (ℓ : Set E), ‖fderiv ℝ f x‖ ≤ C) {x : E} (hx : x ∈ U) :
    ∃ y, Tendsto f (𝓝[U \ (ℓ : Set E)] x) (𝓝 y) := by
  have hxc : x ∈ closure (U \ (ℓ : Set E)) :=
    (dense_compl_subspace hℓ).open_subset_closure_inter hU hx
  have hne : (𝓝[U \ (ℓ : Set E)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
  have hlip : LipschitzOnWith C.toNNReal f (U \ (ℓ : Set E)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (norm_sub_le_of_norm_fderiv_le hℓ hcl hU hconv hf hb hb' ha).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  have hc : Cauchy (map f (𝓝[U \ (ℓ : Set E)] x)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn
      (le_principal_iff.2 self_mem_nhdsWithin)
  exact CompleteSpace.complete hc

/-- The continuous extension of a map across the subspace. -/
theorem continuousOn_extendFrom_of_norm_fderiv_le
    (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤) (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U)
    (hconv : Convex ℝ U) {f : E → F} {C : ℝ}
    (hf : ∀ x ∈ U \ (ℓ : Set E), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ U \ (ℓ : Set E), ‖fderiv ℝ f x‖ ≤ C) :
    ContinuousOn (extendFrom (U \ (ℓ : Set E)) f) U :=
  continuousOn_extendFrom (fun _ hx => (dense_compl_subspace hℓ).open_subset_closure_inter hU hx)
    fun _ hx => exists_tendsto_of_norm_fderiv_le hℓ hcl hU hconv hf hb hx

/-- If the derivative off a thin subspace extends continuously, so does the map, as a
differentiable map with that derivative. -/
theorem hasFDerivAt_extendFrom (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤)
    (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U) (hconv : Convex ℝ U) {f : E → F} {C : ℝ}
    (hf : ∀ x ∈ U \ (ℓ : Set E), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ U \ (ℓ : Set E), ‖fderiv ℝ f x‖ ≤ C) {f' : E → E →L[ℝ] F}
    (hf' : ContinuousOn f' U) (heq : ∀ x ∈ U \ (ℓ : Set E), fderiv ℝ f x = f' x) {x : E}
    (hx : x ∈ U) : HasFDerivAt (extendFrom (U \ (ℓ : Set E)) f) (f' x) x := by
  set G := extendFrom (U \ (ℓ : Set E)) f
  have hopen : IsOpen (U \ (ℓ : Set E)) := hU.sdiff hcl
  have hGc : ContinuousOn G U :=
    continuousOn_extendFrom_of_norm_fderiv_le hℓ hcl hU hconv hf hb
  have hGeq : EqOn G f (U \ (ℓ : Set E)) := fun y hy =>
    extendFrom_eq (subset_closure hy) ((hf y hy).continuousAt.continuousWithinAt)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hU.mem_nhds hx) ((hf'.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
      (closedBall_mem_nhds (f' x) hc)))
  have hd : ∀ z ∈ ball x δ \ (ℓ : Set E),
      HasFDerivAt (fun z => G z - f' x z) (fderiv ℝ f z - f' x) z := fun z hz => by
    have hzU : z ∈ U \ (ℓ : Set E) := ⟨(hball hz.1).1, hz.2⟩
    exact ((hf z hzU).hasFDerivAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hopen.mem_nhds hzU) hGeq)).sub (f' x).hasFDerivAt
  have hlip : ∀ a ∈ ball x δ \ (ℓ : Set E), ∀ b ∈ ball x δ \ (ℓ : Set E),
      ‖(G b - f' x b) - (G a - f' x a)‖ ≤ c * ‖b - a‖ := fun a ha b hb' => by
    refine norm_sub_le_of_norm_fderiv_le (f := fun z => G z - f' x z) hℓ hcl isOpen_ball
      (convex_ball x δ) (fun z hz => (hd z hz).differentiableAt) (fun z hz => ?_) ha hb'
    rw [(hd z hz).fderiv, heq z ⟨(hball hz.1).1, hz.2⟩, ← dist_eq_norm]
    exact (hball hz.1).2
  have hlip' : ∀ a ∈ ball x δ, ∀ b ∈ ball x δ,
      ‖(G b - f' x b) - (G a - f' x a)‖ ≤ c * ‖b - a‖ := by
    intro a ha b hb'
    have hcq : ContinuousOn (fun p : E × E =>
        ‖(G p.2 - f' x p.2) - (G p.1 - f' x p.1)‖) (ball x δ ×ˢ ball x δ) := by
      have h1 : ContinuousOn (fun z => G z - f' x z) (ball x δ) :=
        (hGc.mono fun z hz => (hball hz).1).sub (f' x).continuous.continuousOn
      exact ((h1.comp continuous_snd.continuousOn fun _ hp => hp.2).sub
        (h1.comp continuous_fst.continuousOn fun _ hp => hp.1)).norm
    set D : Set (E × E) := (ball x δ \ (ℓ : Set E)) ×ˢ (ball x δ \ (ℓ : Set E))
    have hmem : ((a, b) : E × E) ∈ closure D := by
      rw [closure_prod_eq]
      exact ⟨(dense_compl_subspace hℓ).open_subset_closure_inter isOpen_ball ha,
        (dense_compl_subspace hℓ).open_subset_closure_inter isOpen_ball hb'⟩
    have hne : (𝓝[D] ((a, b) : E × E)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    refine le_of_tendsto_of_tendsto
      ((hcq (a, b) ⟨ha, hb'⟩).mono (prod_mono sdiff_subset sdiff_subset)).tendsto
      (((continuous_snd.sub continuous_fst).norm.const_mul c).continuousWithinAt (s := D)) ?_
    exact eventually_nhdsWithin_of_forall fun p hp => hlip p.1 hp.1 p.2 hp.2
  filter_upwards [ball_mem_nhds (0 : E) hδ] with h hh
  have := hlip' x (mem_ball_self hδ) (x + h) (by simpa [dist_eq_norm] using hh)
  rw [add_sub_cancel_left, map_add] at this
  calc ‖G (x + h) - G x - f' x h‖ = ‖G (x + h) - (f' x x + f' x h) - (G x - f' x x)‖ := by
        congr 1; abel
    _ ≤ c * ‖h‖ := this

/-- **Extension across a thin subspace.**  A smooth map on `U \ ℓ` all of whose derivatives are
bounded there extends to a smooth map on the open convex set `U`. -/
theorem exists_contDiffOn_extension (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤)
    (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U) (hconv : Convex ℝ U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (U \ (ℓ : Set E)))
    (hb : ∀ n, ∃ C, ∀ x ∈ U \ (ℓ : Set E), ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U \ (ℓ : Set E)) := by
  have hopen : IsOpen (U \ (ℓ : Set E)) := hU.sdiff hcl
  have hd : ∀ n, ∀ x ∈ U \ (ℓ : Set E), DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    fun n x hx => (hf.contDiffAt (hopen.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)
  have hbd : ∀ n, ∃ C, ∀ x ∈ U \ (ℓ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ n f) x‖ ≤ C :=
    fun n => (hb (n + 1)).imp fun C hC x hx => norm_fderiv_iteratedFDeriv.trans_le (hC x hx)
  set p : E → FormalMultilinearSeries ℝ E F :=
    fun x n => extendFrom (U \ (ℓ : Set E)) (iteratedFDeriv ℝ n f) x
  have hcont : ∀ n, ContinuousOn (fun x => p x n) U := fun n => by
    obtain ⟨C, hC⟩ := hbd n
    exact continuousOn_extendFrom_of_norm_fderiv_le hℓ hcl hU hconv (hd n) hC
  have hpeq : ∀ n, ∀ x ∈ U \ (ℓ : Set E), p x n = iteratedFDeriv ℝ n f x := fun n x hx =>
    extendFrom_eq (subset_closure hx) (hd n x hx).continuousAt.continuousWithinAt
  have hder : ∀ n, ∀ x ∈ U, HasFDerivAt (fun y => p y n) (p x (n + 1)).curryLeft x := by
    intro n x hx
    obtain ⟨C, hC⟩ := hbd n
    refine hasFDerivAt_extendFrom hℓ hcl hU hconv (hd n) hC
      (f' := fun y => (p y (n + 1)).curryLeft) ?_ (fun y hy => ?_) hx
    · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).continuous
        |>.comp_continuousOn (hcont (n + 1))
    · show _ = (p y (n + 1)).curryLeft
      rw [hpeq (n + 1) y hy, fderiv_iteratedFDeriv]
      rfl
  refine ⟨fun x => (p x 0).curry0, ?_, fun x hx => ?_⟩
  · exact HasFTaylorSeriesUpToOn.contDiffOn (f' := p)
      { zero_eq := fun _ _ => rfl
        fderivWithin := fun m _ x hx => (hder m x hx).hasFDerivWithinAt
        cont := fun m _ => hcont m }
  · show (p x 0).curry0 = f x
    rw [hpeq 0 x hx]
    rfl

end Gauge.RemovableSingularity
