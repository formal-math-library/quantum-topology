/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatHolonomy.HalfSpaceLift
import Canon.Lemmas.Gauge.FlatHolonomy.Lift
import Canon.Lemmas.Gauge.FlatHolonomy.SmallDrive
import Canon.Lemmas.Manifold.SmoothFormTopology.AlongCurve

/-!
# The transport depends continuously on the connection

If flat connections on one principal bundle converge in the smooth topology, their transports
converge along every smooth path.

## Main results

* `PrincipalBundle.IsSmooth.contMDiff_of_smul_eq`: the quotient of two smooth maps to the total
  space is smooth.
* `PrincipalBundle.IsFlatTransport.eventually_mem`: transports of near connections are near.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [LieGroup I ∞ G]

section Division

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- The quotient of two smooth maps to the total space with the same image in the base is
smooth. -/
theorem IsSmooth.contMDiff_of_smul_eq (hP : P.IsSmooth IM I I') {r r' : N → P.E}
    (hr : ContMDiff J I' ∞ r) (hr' : ContMDiff J I' ∞ r') {κ : N → G}
    (h : ∀ n, op (κ n) • r n = r' n) : ContMDiff J I ∞ κ := by
  intro n
  obtain ⟨e, hb, he, hes, -⟩ := hP.exists_trivialization (P.proj (r n))
  have h1 : r n ∈ e.source := e.mem_source.2 hb
  have h2 : r' n ∈ e.source := e.mem_source.2 (by rw [← h, P.proj_smul]; exact hb)
  have hs : ∀ r : N → P.E, ContMDiff J I' ∞ r → r n ∈ e.source →
      ContMDiffAt J I ∞ (fun m => (e (r m)).2) n := fun r hr h1 =>
    contMDiffAt_snd.comp n ((hes.contMDiffAt (e.open_source.mem_nhds h1)).comp n (hr n))
  refine ((hs r hr h1).inv.mul (hs r' hr' h2)).congr_of_eventuallyEq ?_
  filter_upwards [(e.open_source.preimage hr.continuous).mem_nhds h1] with m hm
  show κ m = (e (r m)).2⁻¹ * (e (r' m)).2
  rw [← h, he _ hm, inv_mul_cancel_left]

end Division

variable {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'} {q : M → P.E}
  {Θ₀ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {τ₀ : PathTransport M G}
  [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]

/-- **Continuity of the transport.**  Along a smooth path the transports of connections near `Θ₀` in
the smooth topology are near the transport of `Θ₀`. -/
theorem IsFlatTransport.eventually_mem (hτ₀ : IsFlatTransport IM I' Θ₀ q τ₀)
    (hΘ₀ : P.IsConnection I I' hP Θ₀) (hq : ∀ x, P.proj (q x) = x)
    (hloc₀ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ₀ U s) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) IM ∞ γ.extend (Icc 0 1)) {W : Set G} (hW : W ∈ 𝓝 (τ₀.toFun γ)) :
    ∀ᶠ η in @nhds _ (Manifold.smoothFormTopology I' P.E E 1)
        (fun p => .ofSubsingleton ℝ (TangentSpace I' p) E (0 : Fin 1) (Θ₀ p)),
      ∀ Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
        (fun p => .ofSubsingleton ℝ (TangentSpace I' p) E (0 : Fin 1) (Θ p)) = η →
        P.IsConnection I I' hP Θ → (∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) →
        ∀ τ, IsFlatTransport IM I' Θ q τ → τ.toFun γ ∈ W := by
  obtain ⟨c₀, hc₀, hhor₀, hc₀0⟩ := hτ₀.exists_lift hΘ₀ hq hloc₀ γ hγ 1
  have hc₀1 := hτ₀.lift_one_eq hΘ₀ hq hloc₀ γ hc₀ hhor₀ hc₀0
  obtain ⟨hC₀, hC₀h⟩ := horizontal_comp_smoothTransition hc₀ fun t ht => (hhor₀ t ht).2
  set C₀ := c₀ ∘ Real.smoothTransition with hC₀def
  have hV : (fun k : G => k⁻¹ * τ₀.toFun γ) ⁻¹' W ∈ 𝓝 (1 : G) := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    refine (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds ?_
    simpa using hW
  obtain ⟨ε, hε, hsmall⟩ := LieGroup.exists_forall_mem_of_rightLogDeriv_le (I := I) hV
  filter_upwards [Manifold.eventually_forall_norm_velocity_sub_lt hC₀
    (fun p => .ofSubsingleton ℝ (TangentSpace I' p) E (0 : Fin 1) (Θ₀ p))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hε]
    with η hη Θ hΘη hΘ hloc τ hτ
  subst hΘη
  obtain ⟨c, hc, hhor, hc0⟩ := hτ.exists_lift hΘ hq hloc γ hγ 1
  have hc1 := hτ.lift_one_eq hΘ hq hloc γ hc hhor hc0
  obtain ⟨hC, hCh⟩ := horizontal_comp_smoothTransition hc fun t ht => (hhor t ht).2
  choose κ hκ using fun t => P.exists_smul_eq (p := C₀ t) (q := (c ∘ Real.smoothTransition) t) (by
    have ht : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    exact (hhor₀ _ ht).1.trans (hhor _ ht).1.symm)
  have hκs : ContMDiff 𝓘(ℝ, ℝ) I ∞ κ := hP.contMDiff_of_smul_eq hC₀ hC hκ
  have hκ0 : κ 0 = 1 := P.smul_left_injective (q x) (by
    have h := hκ 0
    rw [hC₀def, Function.comp_apply, Function.comp_apply, Real.smoothTransition.zero, hc₀0, hc0,
      op_one, one_smul] at h
    show op (κ 0) • q x = op (1 : G) • q x
    rw [h, op_one, one_smul])
  have hκ1 : κ 1 ∈ (fun k : G => k⁻¹ * τ₀.toFun γ) ⁻¹' W := by
    refine hsmall κ (fun t => -@id E (Θ (C₀ t) (mfderiv 𝓘(ℝ, ℝ) I' C₀ t (1 : ℝ)))) hκ0
      (fun t _ => hΘ.hasRightLogDerivAt (hC₀.mdifferentiableAt (by simp))
        (hκs.mdifferentiableAt (by simp)) ?_) fun t ht => ?_
    · rw [show (fun s => op (κ s) • C₀ s) = c ∘ Real.smoothTransition from funext hκ]
      exact (form_apply_congr Θ (hκ t) _).trans (hCh t)
    · have h1 := hη t ht
      have h2 : @id E (Θ₀ (C₀ t) (mfderiv 𝓘(ℝ, ℝ) I' C₀ t (1 : ℝ))) = 0 := hC₀h t
      change ‖@id E (Θ (C₀ t) (mfderiv 𝓘(ℝ, ℝ) I' C₀ t (1 : ℝ))) -
        @id E (Θ₀ (C₀ t) (mfderiv 𝓘(ℝ, ℝ) I' C₀ t (1 : ℝ)))‖ < ε at h1
      rw [h2, sub_zero] at h1
      rw [norm_neg]
      exact h1.le
  have e : τ.toFun γ = (κ 1)⁻¹ * τ₀.toFun γ := by
    have h := hκ 1
    rw [hC₀def, Function.comp_apply, Function.comp_apply, Real.smoothTransition.one, hc₀1, hc1,
      smul_smul, ← op_mul, mul_one, mul_one] at h
    have h3 := P.smul_left_injective (q y) h
    rw [← inv_inj, ← h3]
    group
  rw [e]
  exact hκ1

end PrincipalBundle
