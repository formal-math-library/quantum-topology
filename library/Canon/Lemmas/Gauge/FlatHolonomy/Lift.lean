/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatHolonomy.Transport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Horizontal lifts of smooth paths end where the transport says

A flat connection with horizontal sections near every point has a horizontal lift of every smooth
path, and with the transport `τ` read from the points `q` the lift from `q x` of a path `γ` from
`x` to `y` ends at `q y · (τ γ)⁻¹`.

## Main results

* `PrincipalBundle.IsFlatTransport.exists_lift`: the lift.
* `PrincipalBundle.IsFlatTransport.lift_one_eq`: the end of any lift.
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
  {I' : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]
  {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {q : M → P.E}
  {τ : PathTransport M G} [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- Along a horizontal curve the inverse of the coordinate over the chosen points is a potential of
the transport. -/
theorem IsFlatTransport.isPotentialOn_curve (hτ : IsFlatTransport IM I' Θ q τ)
    (hΘ : P.IsConnection I I' hP Θ) (hq : ∀ x, P.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) {C : ℝ → P.E}
    (hC : ContMDiff 𝓘(ℝ, ℝ) I' ∞ C) (hhor : ∀ t, Θ (C t) (mfderiv 𝓘(ℝ, ℝ) I' C t (1 : ℝ)) = 0)
    {a : ℝ → G} {f : C(ℝ, M)} (hf : ∀ t, P.proj (C t) = f t)
    (ha : ∀ t, op (a t) • q (f t) = C t) :
    (τ.comap f).IsPotentialOn univ fun t => (a t)⁻¹ := by
  choose U s hU hs using hloc
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  have hfs : ContMDiff 𝓘(ℝ, ℝ) IM ∞ f := (hπ.comp hC).congr fun t => (hf t).symm
  have hcov : (univ : Set ℝ) = ⋃ x, f ⁻¹' U x :=
    (eq_univ_of_forall fun t => mem_iUnion.2 ⟨f t, hU _⟩).symm
  rw [hcov]
  refine PathTransport.IsPotentialOn.iUnion (fun x => (hs x).1.preimage f.continuous) fun x => ?_
  obtain ⟨g, hg⟩ := exists_coord hq (hs x).2.2.1
  obtain ⟨κ, hκs, hκ⟩ := (hs x).exists_coordinate hP
  have hpot : (τ.comap f).IsPotentialOn (f ⁻¹' U x) fun t => (g (f t))⁻¹ :=
    fun b c γ hγ => hτ (hs x) g hg (γ.map f.continuous) hγ
  have hN : IsOpen (f ⁻¹' U x) := (hs x).1.preimage f.continuous
  have hcoord : ∀ t ∈ f ⁻¹' U x, a t = g (f t) * κ (C t) := fun t ht =>
    P.smul_left_injective (q (f t)) (by
      show op (a t) • q (f t) = op (g (f t) * κ (C t)) • q (f t)
      rw [ha, op_mul, mul_smul, hg _ ht]
      have := hκ (C t) (by rw [hf]; exact ht)
      rw [hf] at this
      exact this.symm)
  have hκC : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => κ (C t)) (f ⁻¹' U x) :=
    hκs.comp hC.contMDiffOn fun t ht => by
      show P.proj (C t) ∈ U x
      rw [hf]
      exact ht
  refine hpot.of_eventually_eq fun t ht => ?_
  have hconst := eventually_eq_of_logDeriv_eq_zero hN hκC (fun t ht v => ?_) ht
  · filter_upwards [hconst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t' h1 h2
    rw [hcoord t' h2, hcoord t ht, h1]
    group
  · have e := (hs x).apply_mfderiv hΘ (J := 𝓘(ℝ, ℝ)) (Φ := C) (f := f)
      ((hκC.contMDiffAt (hN.mem_nhds ht)).mdifferentiableAt (by simp))
      (hfs.mdifferentiableAt (by simp)) ht (eventually_of_mem (hN.mem_nhds ht) fun m hm => by
        have := hκ (C m) (by rw [hf]; exact hm)
        rw [hf] at this
        exact this.symm) v
    have h0 : (Θ (C t) : E' →L[ℝ] E) ∘L (mfderiv 𝓘(ℝ, ℝ) I' C t : ℝ →L[ℝ] E') = 0 :=
      ContinuousLinearMap.ext_ring (hhor t)
    exact e.symm.trans (congrArg (fun L : ℝ →L[ℝ] E => L v) h0)

omit [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
/-- A horizontal curve on `[0, 1]`, run through with a flat start and end, is a smooth horizontal
curve on the line. -/
theorem horizontal_comp_smoothTransition {c : ℝ → P.E}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ c (Icc 0 1))
    (hhor : ∀ t ∈ Icc (0 : ℝ) 1,
      Θ (c t) (mfderivWithin 𝓘(ℝ, ℝ) I' c (Icc 0 1) t (1 : ℝ)) = 0) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ (c ∘ Real.smoothTransition) ∧ ∀ t,
      Θ ((c ∘ Real.smoothTransition) t)
        (mfderiv 𝓘(ℝ, ℝ) I' (c ∘ Real.smoothTransition) t (1 : ℝ)) = 0 := by
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθm : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨hc.comp_contMDiff hθ.contMDiff hθm, fun t => ?_⟩
  have e := mfderivWithin_comp (g := c) (f := Real.smoothTransition) (u := Icc 0 1) (s := univ) t
    ((hc _ (hθm t)).mdifferentiableWithinAt (by simp))
    (hθ.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt (fun s _ => hθm s)
    (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ] at e
  have h0 : (Θ (c (Real.smoothTransition t)) : E' →L[ℝ] E) ∘L
      (mfderivWithin 𝓘(ℝ, ℝ) I' c (Icc 0 1) (Real.smoothTransition t) : ℝ →L[ℝ] E') = 0 :=
    ContinuousLinearMap.ext_ring (hhor _ (hθm t))
  exact (congrArg (fun L : ℝ →L[ℝ] E' => (Θ (c (Real.smoothTransition t)) : E' →L[ℝ] E) (L 1))
    e).trans (congrArg (fun L : ℝ →L[ℝ] E =>
      L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.smoothTransition t (1 : ℝ))) h0)

/-- **The end of a lift.**  A horizontal lift that begins at `q x · k` ends at
`q y · (τ γ)⁻¹ k`. -/
theorem IsFlatTransport.lift_one_eq (hτ : IsFlatTransport IM I' Θ q τ)
    (hΘ : P.IsConnection I I' hP Θ) (hq : ∀ x, P.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) {x y : M} (γ : Path x y)
    {c : ℝ → P.E} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ c (Icc 0 1))
    (hhor : ∀ t ∈ Icc (0 : ℝ) 1, P.proj (c t) = γ.extend t ∧
      Θ (c t) (mfderivWithin 𝓘(ℝ, ℝ) I' c (Icc 0 1) t (1 : ℝ)) = 0) {k : G}
    (h0 : c 0 = op k • q x) : c 1 = op ((τ.toFun γ)⁻¹ * k) • q y := by
  set θ : ℝ → ℝ := Real.smoothTransition with hθdef
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hθm : ∀ t, θ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one
  set f : C(ℝ, M) := γ.extend.comp ⟨θ, hθ.continuous⟩ with hfdef
  have hfx : f 0 = x := by simp [hfdef, hθ0]
  have hfy : f 1 = y := by simp [hfdef, hθ1]
  have hf : ∀ t, P.proj ((c ∘ θ) t) = f t := fun t => (hhor _ (hθm t)).1
  have hC := horizontal_comp_smoothTransition hc fun t ht => (hhor t ht).2
  choose a ha using fun t => P.exists_smul_eq (p := q (f t)) (q := (c ∘ θ) t)
    ((hq _).trans (hf t).symm)
  have h1 := hτ.isPotentialOn_curve hΘ hq hloc hC.1 hC.2 hf ha
    (⟨⟨fun t => t, continuous_subtype_val⟩, rfl, rfl⟩ : Path (0 : ℝ) 1) fun _ => mem_univ _
  have h2 : (τ.comap f).toFun (⟨⟨fun t => t, continuous_subtype_val⟩, rfl, rfl⟩ : Path (0 : ℝ) 1)
      = τ.toFun γ := by
    refine Eq.trans ?_ (τ.map_homotopic (Path.Homotopic.symm ⟨Path.Homotopy.reparam γ
      (fun t => ⟨θ t, hθm t⟩) (by fun_prop) (Subtype.ext hθ0) (Subtype.ext hθ1)⟩))
    exact τ.toFun_congr _ _ fun t => γ.extend_apply (hθm t)
  have h3 : a 0 = k := P.smul_left_injective (q x) (by
    have := ha 0
    rw [hfx, Function.comp_apply, hθ0, h0] at this
    exact this)
  rw [h2, inv_inv, h3] at h1
  have h4 := ha 1
  rw [hfy, Function.comp_apply, hθ1] at h4
  rw [← h4, h1]
  group

/-- **Lifts.**  A smooth path from `x` has a horizontal lift from every point `q x · k` over `x`. -/
theorem IsFlatTransport.exists_lift (hτ : IsFlatTransport IM I' Θ q τ)
    (hΘ : P.IsConnection I I' hP Θ) (hq : ∀ x, P.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) IM ∞ γ.extend (Icc 0 1)) (k : G) :
    ∃ c : ℝ → P.E, ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P.proj (c t) = γ.extend t ∧
        Θ (c t) (mfderivWithin 𝓘(ℝ, ℝ) I' c (Icc 0 1) t (1 : ℝ)) = 0) ∧
      c 0 = op k • q x := by
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace ⟨0, mem_univ _⟩
  obtain ⟨v, hv⟩ := (τ.comap γ.extend).exists_isPotentialOn univ
  set c : ℝ → P.E := fun t => op ((v t)⁻¹ * v 0 * k) • q (γ.extend t) with hcdef
  have key : ∀ t, ∃ (U : Set M) (s : M → P.E), γ.extend t ∈ U ∧ IsHorizontalSection IM I' Θ U s ∧
      c =ᶠ[𝓝 t] fun t' => s (γ.extend t') := by
    intro t
    obtain ⟨U, s, hU, hs⟩ := hloc (γ.extend t)
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    have hN : IsOpen (γ.extend ⁻¹' U) := hs.1.preimage γ.extend.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN t hU
    have hpot : (τ.comap γ.extend).IsPotentialOn (Metric.ball t ε) fun t => (g (γ.extend t))⁻¹ :=
      fun a b δ hδ => hτ hs g hg (δ.map γ.extend.continuous) fun r => hball (hδ r)
    obtain ⟨d, hd⟩ := hpot.exists_const_mul (hv.mono (subset_univ _))
      ((convex_ball t ε).isPathConnected ⟨t, Metric.mem_ball_self hε⟩)
    refine ⟨U, fun y => op (d⁻¹ * v 0 * k) • s y, hU, hs.smul hΘ _, ?_⟩
    filter_upwards [Metric.ball_mem_nhds t hε] with t' ht'
    rw [hcdef]
    dsimp only
    rw [← hg _ (hball ht'), hd _ ht', smul_smul, ← op_mul]
    congr 2
    group
  refine ⟨c, fun t ht => ?_, fun t ht => ⟨(P.proj_smul _ _).trans (hq _), ?_⟩, ?_⟩
  · obtain ⟨U, s, hU, hs, hev⟩ := key t
    exact ((hs.2.1.contMDiffAt (hs.1.mem_nhds hU)).comp_contMDiffWithinAt t
      (hγ t ht)).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds
  · obtain ⟨U, s, hU, hs, hev⟩ := key t
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have e := mfderiv_comp_mfderivWithin (g := s) (f := γ.extend) (s := Icc 0 1) t
      ((hs.2.1.contMDiffAt (hs.1.mem_nhds hU)).mdifferentiableAt (by simp))
      ((hγ t ht).mdifferentiableWithinAt (by simp)) hu
    rw [(hev.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hev.eq_of_nhds]
    refine (form_apply_congr Θ hev.eq_of_nhds _).trans ?_
    exact (congrArg (fun L : ℝ →L[ℝ] E' => (Θ (s (γ.extend t)) : E' →L[ℝ] E) (L 1)) e).trans
      (hs.2.2.2 _ hU _)
  · simp [hcdef]

end PrincipalBundle
