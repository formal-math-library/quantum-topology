/-
Holomorphic functions off a set of codimension two.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Holomorphic functions off a set of codimension two

A closed set in a finite-dimensional complex space is thin when near each of its points it lies in
finitely many affine subspaces of codimension at least two.  A holomorphic function off a thin set
extends to an entire function (Hartogs): near each point it is a Cauchy integral over circles which
do not meet the set.  If it is periodic for a cocompact set of translations, it is constant.

## Main definition

* `LaszloRigidity.IsThin`: thin sets.

## Main results

* `LaszloRigidity.IsThin.exists_differentiable`: the extension.
* `LaszloRigidity.IsThin.exists_eq_const`: periodic functions are constant.
-/

open Set Filter Topology Metric

noncomputable section

namespace LaszloRigidity

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A closed set is thin when near each of its points it lies in finitely many affine subspaces of
codimension at least two. -/
structure IsThin (Z : Set E) : Prop where
  isClosed : IsClosed Z
  exists_subspaces : ∀ x₀ ∈ Z, ∃ I : Finset (Submodule ℂ E),
    (∀ W ∈ I, Module.finrank ℂ W + 2 ≤ Module.finrank ℂ E) ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ Z → ∃ W ∈ I, x - x₀ ∈ W

variable [FiniteDimensional ℂ E]

/-- The complement of finitely many proper affine subspaces is dense. -/
theorem dense_sub_notMem (x₀ : E) {I : Finset (Submodule ℂ E)} (hI : ∀ W ∈ I, W ≠ ⊤) :
    Dense {x | ∀ W ∈ I, x - x₀ ∉ W} := by
  have := FiniteDimensional.complete ℂ E
  have h : {x | ∀ W ∈ I, x - x₀ ∉ W} = ⋂ W ∈ (I : Set (Submodule ℂ E)), {x | x - x₀ ∉ W} := by
    ext x
    simp
  rw [h]
  refine dense_biInter_of_isOpen (fun W _ => ?_) I.finite_toSet.countable fun W hW => ?_
  · exact (W.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)).isOpen_compl
  · have h1 : Dense (W : Set E)ᶜ := interior_eq_empty_iff_dense_compl.1
      (not_nonempty_iff_eq_empty.1 fun h => hI W hW (W.eq_top_of_nonempty_interior' h))
    exact h1.preimage (Homeomorph.subRight x₀).isOpenMap

omit [FiniteDimensional ℂ E] in
/-- A subspace of codimension at least two is proper. -/
theorem ne_top_of_finrank_add_two_le {W : Submodule ℂ E}
    (hW : Module.finrank ℂ W + 2 ≤ Module.finrank ℂ E) : W ≠ ⊤ := by
  rintro rfl
  rw [finrank_top] at hW
  omega

/-- A subspace of codimension at least two and a vector span a proper subspace. -/
theorem sup_span_ne_top {W : Submodule ℂ E} (hW : Module.finrank ℂ W + 2 ≤ Module.finrank ℂ E)
    (u : E) : W ⊔ ℂ ∙ u ≠ ⊤ := fun h => by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank W (ℂ ∙ u)
  have h2 : Module.finrank ℂ (ℂ ∙ u) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({u} : Set E)
  rw [h, finrank_top] at h1
  omega

variable {Z : Set E} {f : E → F}

/-- The complement of a thin set is dense. -/
theorem IsThin.dense_compl (hZ : IsThin Z) : Dense Zᶜ := by
  intro x₀
  by_cases hx₀ : x₀ ∈ Z
  · obtain ⟨I, hI, hnear⟩ := hZ.exists_subspaces x₀ hx₀
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 hnear
    refine closure_mono ?_ ((dense_sub_notMem x₀ fun W hW =>
      ne_top_of_finrank_add_two_le (hI W hW)).open_subset_closure_inter hVo hxV)
    rintro x ⟨hx, hxI⟩ hxZ
    obtain ⟨W, hW, hxW⟩ := hV x hx hxZ
    exact hxI W hW hxW
  · exact subset_closure hx₀

variable [FiniteDimensional ℂ F]

/-- A holomorphic function off a thin set extends near every point. -/
theorem IsThin.exists_local (hZ : IsThin Z) (hf : DifferentiableOn ℂ f Zᶜ) (x₀ : E) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ ∃ g : E → F, DifferentiableOn ℂ g V ∧ EqOn g f (V \ Z) := by
  have := FiniteDimensional.complete ℂ F
  by_cases hx₀ : x₀ ∈ Z
  swap
  · exact ⟨Zᶜ, hZ.isClosed.isOpen_compl, hx₀, f, hf, fun _ _ => rfl⟩
  obtain ⟨I, hI, hnear⟩ := hZ.exists_subspaces x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun W : I => W.1)
    fun W => ne_top_of_finrank_add_two_le (hI W.1 W.2)
  have hu1 : 0 < ‖u‖ + 1 := by positivity
  set r : ℝ := ρ / 2 / (‖u‖ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hru : ∀ t : ℂ, ‖t‖ ≤ r → ‖t • u‖ < ρ / 2 := fun t ht => by
    have h1 : r * (‖u‖ + 1) = ρ / 2 := div_mul_cancel₀ _ hu1.ne'
    rw [norm_smul]
    nlinarith [norm_nonneg u, norm_nonneg t]
  set S : Set (E × ℂ) := {p | p.2 ≠ 0 ∧ p.1 + p.2 • u ∈ Zᶜ} with hS
  have hSo : IsOpen S := (isOpen_ne.preimage continuous_snd).inter
    (hZ.isClosed.isOpen_compl.preimage (by fun_prop))
  have hΦ : DifferentiableOn ℂ (fun p : E × ℂ => p.2⁻¹ • f (p.1 + p.2 • u)) S :=
    (differentiableOn_snd.inv fun p hp => hp.1).smul
      (hf.comp (by fun_prop) fun p hp => hp.2)
  have hcirc : ∀ t ∈ sphere (0 : ℂ) r, (x₀, t) ∈ S := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    have ht0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ hr0)
    refine ⟨ht0, fun hmem => ?_⟩
    obtain ⟨W, hW, hxW⟩ := hball (x₀ + t • u) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      linarith [hru t ht.le]) hmem
    rw [add_sub_cancel_left] at hxW
    exact hu ⟨W, hW⟩ ((W.smul_mem_iff ht0).1 hxW)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1
    ((StableMappingClass.Moduli.eventually_forall_sphere hSo hcirc).and
      (ball_mem_nhds x₀ (half_pos hρ)))
  set g : E → F := fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ t in C(0, r), t⁻¹ • f (x + t • u) with hg
  have hgV : DifferentiableOn ℂ g V := fun x hx => by
    obtain ⟨L, hL, -⟩ := StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param hSo hΦ hr0.le
      (hV x hx).1
    exact (hL.differentiableAt.const_smul _).differentiableWithinAt
  refine ⟨V, hVo, hxV, g, hgV, ?_⟩
  have hD := dense_sub_notMem x₀ (I := I.image fun W => W ⊔ ℂ ∙ u) fun W' hW' => by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hW'
    exact sup_span_ne_top (hI W hW) u
  refine EqOn.of_subset_closure (s := (V \ Z) ∩ {x | ∀ W ∈ I.image fun W => W ⊔ ℂ ∙ u, x - x₀ ∉ W})
    ?_ (hgV.continuousOn.mono sdiff_subset) (hf.continuousOn.mono fun x hx => hx.2)
    inter_subset_left (hD.open_subset_closure_inter (hVo.sdiff hZ.isClosed))
  rintro x ⟨⟨hxV, -⟩, hxD⟩
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • u)) (closedBall 0 r) := by
    refine hf.comp (by fun_prop) fun t ht hmem => ?_
    rw [mem_closedBall_zero_iff] at ht
    have hx := mem_ball_iff_norm.1 (hV x hxV).2
    obtain ⟨W, hW, hxW⟩ := hball (x + t • u) (by
      rw [mem_ball_iff_norm, add_sub_right_comm]
      linarith [hru t ht, norm_add_le (x - x₀) (t • u)]) hmem
    refine hxD _ (Finset.mem_image_of_mem _ hW) ?_
    have h1 : x - x₀ = (x + t • u - x₀) - t • u := by abel
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hxW)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
  have h := hd.circleIntegral_sub_inv_smul (mem_ball_self hr0)
  simp only [sub_zero, zero_smul, add_zero] at h
  simp only [hg]
  rw [h, inv_smul_smul₀ Complex.two_pi_I_ne_zero]

/-- **Hartogs' theorem**: a holomorphic function off a thin set extends to an entire function. -/
theorem IsThin.exists_differentiable (hZ : IsThin Z) (hf : DifferentiableOn ℂ f Zᶜ) :
    ∃ g : E → F, Differentiable ℂ g ∧ EqOn g f Zᶜ := by
  choose V hVo hxV g hg hgf using hZ.exists_local hf
  refine ⟨fun x => g x x, fun x₀ => ?_, fun x hx => hgf x ⟨hxV x, hx⟩⟩
  have hV := (hVo x₀).mem_nhds (hxV x₀)
  refine ((hg x₀ x₀ (hxV x₀)).differentiableAt hV).congr_of_eventuallyEq ?_
  filter_upwards [hV] with x hx
  have h : EqOn (g x) (g x₀) (V x ∩ V x₀) := by
    refine EqOn.of_subset_closure (s := V x ∩ V x₀ ∩ Zᶜ) ?_
      ((hg x).continuousOn.mono inter_subset_left) ((hg x₀).continuousOn.mono inter_subset_right)
      inter_subset_left (hZ.dense_compl.open_subset_closure_inter ((hVo x).inter (hVo x₀)))
    rintro y ⟨⟨hy1, hy2⟩, hyZ⟩
    rw [hgf x ⟨hy1, hyZ⟩, hgf x₀ ⟨hy2, hyZ⟩]
  exact h ⟨hxV x, hx⟩

/-- A holomorphic function off a thin set which is periodic for a cocompact set of translations is
constant. -/
theorem IsThin.exists_eq_const (hZ : IsThin Z) (hf : DifferentiableOn ℂ f Zᶜ) {K : Set E}
    (hK : IsCompact K)
    (hper : ∀ x, ∃ l, x + l ∈ K ∧ ∀ y, y ∉ Z → y + l ∉ Z → f (y + l) = f y) :
    ∃ c, ∀ x, x ∉ Z → f x = c := by
  obtain ⟨g, hg, hgf⟩ := hZ.exists_differentiable hf
  have hb : Bornology.IsBounded (range g) := by
    refine (hK.image hg.continuous).isBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨l, hl, hper⟩ := hper x
    refine ⟨x + l, hl, ?_⟩
    have hd : Dense (Zᶜ ∩ {y | y + l ∈ Zᶜ}) := hZ.dense_compl.inter_of_isOpen_left
      (hZ.dense_compl.preimage (Homeomorph.addRight l).isOpenMap) hZ.isClosed.isOpen_compl
    have h := Continuous.ext_on hd (hg.continuous.comp (continuous_add_const l)) hg.continuous
      fun y hy => by
        simp only [Function.comp_apply]
        rw [hgf hy.2, hgf hy.1, hper y hy.1 hy.2]
    exact congrFun h x
  obtain ⟨c, hc⟩ := hg.exists_const_forall_eq_of_bounded hb
  exact ⟨c, fun x hx => by rw [← hgf hx, hc]⟩

end LaszloRigidity

end
