/-
The inverse function theorem at zero, and for maps into a space with a chart.
-/
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Local inverses

A smooth map between finite-dimensional spaces whose derivative at zero is bijective has a smooth
inverse near zero.  The same holds, up to smoothness, for a map into a topological space that is
smooth in a chart.

## Main results

* `LaszloCone.exists_localInverse`: the inverse function theorem at zero.
* `LaszloCone.exists_chartInverse`: local inverses of maps into a space with a chart.
-/

open Filter Topology
open scoped ContDiff

namespace LaszloCone

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The inverse function theorem** at zero. -/
theorem exists_localInverse {f : E → E'} (h0 : f 0 = 0) (hf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x)
    (hb : Function.Bijective (fderiv ℝ f 0)) :
    ∃ ψ : E' → E, ψ 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ ψ y) ∧ (∀ᶠ y in 𝓝 0, f (ψ y) = y) ∧
      ∀ᶠ x in 𝓝 0, ψ (f x) = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let A : E ≃L[ℝ] E' := (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap
    hb).toContinuousLinearEquiv
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hf
  obtain ⟨Γ, hΓ0, -, hΓ, -, hΓt⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hVo hV0
    (fun p hp => (hV p hp).contDiffWithinAt) (A := A)
    ((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
  have hΓz : Γ 0 = 0 := (hΓ 0).trans h0
  have h0t := Γ.open_target.mem_nhds (hΓz ▸ Γ.map_source hΓ0 : (0 : E') ∈ Γ.target)
  refine ⟨Γ.symm, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hΓz]
    exact Γ.left_inv hΓ0
  · exact mem_of_superset h0t fun y hy => hΓt.contDiffAt (Γ.open_target.mem_nhds hy)
  · filter_upwards [h0t] with y hy
    rw [← hΓ, Γ.right_inv hy]
  · filter_upwards [Γ.open_source.mem_nhds hΓ0] with x hx
    rw [← hΓ, Γ.left_inv hx]

/-- **The inverse function theorem** for a map `Φ` into a topological space with a chart `c` near
`Φ 0`. -/
theorem exists_chartInverse {X : Type*} [TopologicalSpace X] {Φ : E → X} {a : X}
    (hΦ : Tendsto Φ (𝓝 0) (𝓝 a)) {c : X → E'} {d : E' → X} (hc : Tendsto c (𝓝 a) (𝓝 0))
    (hd : ∀ᶠ b in 𝓝 a, d (c b) = b) (h0 : c (Φ 0) = 0)
    (hs : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (fun p => c (Φ p)) p)
    (hb : Function.Bijective (fderiv ℝ (fun p => c (Φ p)) 0)) :
    ∃ ψ : X → E, Tendsto ψ (𝓝 a) (𝓝 0) ∧ (∀ᶠ b in 𝓝 a, Φ (ψ b) = b) ∧
      ∀ᶠ p in 𝓝 0, ψ (Φ p) = p := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_localInverse h0 hs hb
  have hψ : Tendsto (fun b => ψ (c b)) (𝓝 a) (𝓝 0) := by
    have h := h2.self_of_nhds.continuousAt.tendsto
    rw [h1] at h
    exact h.comp hc
  refine ⟨fun b => ψ (c b), hψ, ?_, h4⟩
  filter_upwards [hd, hc.eventually h3, (hΦ.comp hψ).eventually hd] with b h5 h6 h7
  rw [Function.comp_apply, h6, h5] at h7
  exact h7.symm

/-- **The implicit function theorem** for the points of a subspace `S` that a map `R` sends into a
subspace `W`. -/
theorem exists_implicit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {i : E →L[ℝ] E'} {q : E' →L[ℝ] E} (hqi : ∀ w, q (i w) = w)
    {S : Submodule ℝ E'} (hi : ∀ w, i w ∈ S) {W : Submodule ℝ V} {R : E' → V} (h0 : R 0 = 0)
    (hs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ R u) (hRi : ∀ w, fderiv ℝ R 0 (i w) = 0)
    (hinj : ∀ u ∈ S, q u = 0 → fderiv ℝ R 0 u ∈ W → u = 0)
    (hsurj : ∀ Y, ∃ u ∈ S, Y - fderiv ℝ R 0 u ∈ W) :
    ∃ σ : E → E', σ 0 = 0 ∧ HasFDerivAt σ i 0 ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ σ w ∧ σ w ∈ S ∧ q (σ w) = w ∧ R (σ w) ∈ W) ∧
      ∀ᶠ u in 𝓝 0, u ∈ S → R u ∈ W → σ (q u) = u := by
  obtain ⟨L, hL⟩ := W.exists_isCompl
  let π : V →L[ℝ] L := LinearMap.toContinuousLinearMap (L.projectionOnto W hL.symm)
  have hπ : ∀ Y, π Y = 0 ↔ Y ∈ W := fun Y => Submodule.projectionOnto_apply_eq_zero_iff hL.symm
  let Θ : S → E × L := fun u => (q u, π (R u))
  have hΘ0 : Θ 0 = 0 := by simp [Θ, h0]
  have hSt : Tendsto (fun u : S => (u : E')) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto' _ _ rfl
  have hΘs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ Θ u := by
    filter_upwards [hSt.eventually hs] with u hu
    exact (q.contDiff.contDiffAt.comp u S.subtypeL.contDiff.contDiffAt).prodMk
      (π.contDiff.contDiffAt.comp u (hu.comp u S.subtypeL.contDiff.contDiffAt))
  have hΘd : ∀ u, fderiv ℝ Θ 0 u = (q u, π (fderiv ℝ R 0 u)) := fun u => by
    have h1 : HasFDerivAt R (fderiv ℝ R 0) (S.subtypeL 0) := by
      rw [map_zero]
      exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt Θ _ 0 := (q ∘L S.subtypeL).hasFDerivAt.prodMk
      (π.hasFDerivAt.comp (0 : S) (h1.comp (0 : S) S.subtypeL.hasFDerivAt))
    rw [h2.fderiv]
    rfl
  obtain ⟨ψ, hψ0, hψs, hψ1, hψ2⟩ := exists_localInverse hΘ0 hΘs (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun ⟨w, Y⟩ => ?_⟩
    · rw [hΘd, Prod.mk_eq_zero, hπ] at hu
      exact Subtype.ext (hinj u u.2 hu.1 hu.2)
    · obtain ⟨u, hu, huY⟩ := hsurj Y
      refine ⟨⟨u - i (q u) + i w, S.add_mem (S.sub_mem hu (hi _)) (hi _)⟩, ?_⟩
      rw [hΘd]
      refine Prod.ext (by simp [hqi]) ?_
      have h1 := (hπ _).2 huY
      rw [map_sub, sub_eq_zero] at h1
      simp only [map_add, map_sub, hRi, sub_zero, add_zero, ← h1]
      exact Submodule.projectionOnto_apply_left hL.symm Y)
  have hj : Tendsto (fun w : E => (w, (0 : L))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  refine ⟨fun w => ψ (w, 0), congrArg Subtype.val hψ0, ?_, ?_, ?_⟩
  · have h1 := (hψs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ 0) (Θ 0) := by rwa [hΘ0]
    replace h2 := (h2.comp (0 : S) (hΘs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id (0 : S)).congr_of_eventuallyEq hψ2)
    have h3 : HasFDerivAt (fun w : E => (ψ (w, 0) : E'))
        (S.subtypeL ∘L fderiv ℝ ψ 0 ∘L ContinuousLinearMap.inl ℝ E L) 0 :=
      S.subtypeL.hasFDerivAt.comp (0 : E) (HasFDerivAt.comp (0 : E) (g := ψ)
        (f := ContinuousLinearMap.inl ℝ E L) h1 (ContinuousLinearMap.inl ℝ E L).hasFDerivAt)
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h4 := congrArg Subtype.val (DFunLike.congr_fun h2 ⟨i w, hi w⟩)
    rw [ContinuousLinearMap.comp_apply, hΘd, hqi, hRi, map_zero] at h4
    exact h4
  · filter_upwards [hj.eventually hψs, hj.eventually hψ1] with w h1 h2
    exact ⟨S.subtypeL.contDiff.contDiffAt.comp w
      (h1.comp w (contDiffAt_id.prodMk contDiffAt_const)), (ψ (w, 0)).2, congrArg Prod.fst h2,
      (hπ _).1 (congrArg Prod.snd h2)⟩
  · rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, eventually_comap] at hψ2
    filter_upwards [hψ2] with u h1 hu hW
    have h2 := h1 ⟨u, hu⟩ rfl
    have h3 : Θ ⟨u, hu⟩ = (q u, 0) := Prod.ext rfl ((hπ _).2 hW)
    rw [h3] at h2
    exact congrArg Subtype.val h2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- What holds near zero holds near zero along all the maps that preserve the norm. -/
theorem eventually_forall_of_norm_eq {ι : Type*} {φ : ι → E → E} (hφ : ∀ i x, ‖φ i x‖ = ‖x‖)
    {Q : E → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) : ∀ᶠ x in 𝓝 0, ∀ i, Q (φ i x) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hQ
  filter_upwards [Metric.ball_mem_nhds 0 hε] with x hx i
  exact h (by rwa [dist_zero_right, hφ, ← dist_zero_right])

end LaszloCone
