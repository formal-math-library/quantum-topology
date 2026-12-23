/-
Tubes in cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension

/-!
# Tubes in cylindrical ends

Let a half line times a manifold be identified with an open subset of a manifold `M`, so that the
time goes to infinity in `M`.  A small ball times the half line is a tube in `M`.

## Main result

* `FurtherProofs.PropertyP.exists_isTube_of_end`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G M] {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **A cylindrical end contains a tube** over any neighbourhood of a point, if the group moves the
tube away from itself. -/
theorem exists_isTube_of_end (hj : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source)
    (hj' : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target)
    (hs : ∀ p, p ∈ j.source ↔ 0 < p.1) (hc : ∀ c : ℝ, 0 < c → IsClosed (j '' {p | c ≤ p.1}))
    {y₀ : N} {U : Set N} (hU : U ∈ 𝓝 y₀)
    (hG : ∀ g : G, ∀ x ∈ j.target, g • x ∈ j.target → (j.symm x).2 ∈ U → (j.symm (g • x)).2 ∈ U →
      g = 1) :
    ∃ k : OpenPartialHomeomorph M (ℝ × E'), IsTube I G k ∧
      ∀ x ∈ k.source, x ∈ j.target ∧ (j.symm x).2 ∈ U := by
  obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.1 hU
  -- coordinates of the slice near the point
  let φ : OpenPartialHomeomorph N E' :=
    { extChartAt J y₀ with
      open_source := isOpen_extChartAt_source y₀
      open_target := isOpen_extChartAt_target y₀
      continuousOn_toFun := continuousOn_extChartAt y₀
      continuousOn_invFun := continuousOn_extChartAt_symm y₀ }
  let ψ := φ.restrOpen _ hVo
  have hψ : y₀ ∈ ψ.source := ⟨mem_extChartAt_source y₀, hV0⟩
  obtain ⟨ρ, hρ, hρψ⟩ := Metric.isOpen_iff.1 ψ.open_target _ (ψ.map_source hψ)
  let a : (ℝ × E') ≃ₜ (ℝ × E') := ((Homeomorph.addRight (3 : ℝ)).prodCongr
    ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addRight (ψ y₀))))
  let k : OpenPartialHomeomorph (ℝ × E') M := a.toOpenPartialHomeomorph.trans
    (((OpenPartialHomeomorph.refl ℝ).prod ψ.symm).trans j)
  have hks : ∀ p : ℝ × E', p ∈ k.source ↔ ρ • p.2 + ψ y₀ ∈ ψ.target ∧ 0 < p.1 + 3 := fun p => by
    simp [k, a, hs]
  have hkt : ∀ x, x ∈ k.target ↔ x ∈ j.target ∧ (j.symm x).2 ∈ ψ.source := fun x => by
    simp [k, a]
  have hsub : ∀ p : ℝ × E', -1 < p.1 ∧ ‖p.2‖ < 1 → p ∈ k.source := fun p hp => by
    refine (hks p).2 ⟨hρψ ?_, by linarith [hp.1]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hp.2
  have hψs : ContMDiffOn J 𝓘(ℝ, E') ∞ ψ ψ.source :=
    (contMDiffOn_extChartAt (x := y₀)).mono fun y hy => extChartAt_source (I := J) y₀ ▸ hy.1
  have hψt : ContMDiffOn 𝓘(ℝ, E') J ∞ ψ.symm ψ.target :=
    (contMDiffOn_extChartAt_symm y₀).mono inter_subset_left
  refine ⟨k.symm, ⟨fun x hx => ?_, fun p hp => ?_, fun p hp => hsub p hp, fun r hr hr1 => ?_,
    fun g x hx hgx => ?_⟩, fun x hx => ⟨((hkt x).1 hx).1, hVU ((hkt x).1 hx).2.2⟩⟩
  · have h1 := (hkt x).1 hx
    have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ j.symm x :=
      hj'.contMDiffAt (j.open_target.mem_nhds h1.1)
    have h3 : ContMDiffAt I 𝓘(ℝ, ℝ × E') ∞ (fun z => ((j.symm z).1, ψ (j.symm z).2)) x :=
      (contMDiffAt_fst.comp x h2).prodMk_space
        ((hψs.contMDiffAt (ψ.open_source.mem_nhds h1.2)).comp x (contMDiffAt_snd.comp x h2))
    have h4 : ContDiff ℝ ∞ fun p : ℝ × E' => (p.1 + -3, ρ⁻¹ • (p.2 + -ψ y₀)) := by fun_prop
    exact (h4.contMDiff.contMDiffAt.comp x h3).contMDiffWithinAt
  · have h1 := (hks p).1 hp
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E') (𝓘(ℝ, ℝ).prod J) ∞
        (fun p : ℝ × E' => (p.1 + 3, ψ.symm (ρ • p.2 + ψ y₀))) p := by
      have h3 : ContDiff ℝ ∞ fun p : ℝ × E' => p.1 + 3 := by fun_prop
      have h4 : ContDiff ℝ ∞ fun p : ℝ × E' => ρ • p.2 + ψ y₀ := by fun_prop
      exact h3.contMDiff.contMDiffAt.prodMk ((hψt.contMDiffAt (ψ.open_target.mem_nhds h1.1)).comp p
        h4.contMDiff.contMDiffAt)
    exact ((hj.contMDiffAt (j.open_source.mem_nhds ((hs _).2 h1.2))).comp p h2).contMDiffWithinAt
  · have hK : IsCompact ((fun v => ψ.symm (ρ • v + ψ y₀)) '' Metric.closedBall (0 : E') r) := by
      refine (isCompact_closedBall 0 r).image_of_continuousOn
        (ψ.continuousOn_symm.comp (by fun_prop) fun v hv => ?_)
      exact ((hks (0, v)).1 (hsub _ ⟨by simp, (mem_closedBall_zero_iff.1 hv).trans_lt hr1⟩)).1
    have h1 : j '' {p | 3 - r ≤ p.1} ⊆ j.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact j.map_source ((hs p).2 (by linarith [show 3 - r ≤ p.1 from hp]))
    convert (continuous_snd.comp_continuousOn (j.continuousOn_symm.mono h1)
      ).preimage_isClosed_of_isClosed (hc _ (by linarith)) hK.isClosed using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h2 : (p.1 + 3, ψ.symm (ρ • p.2 + ψ y₀)) ∈ j.source := (hs _).2 (by
        show 0 < p.1 + 3
        linarith [hp.1])
      refine ⟨⟨_, by show 3 - r ≤ p.1 + 3; linarith [hp.1], rfl⟩, p.2, by simpa using hp.2, ?_⟩
      exact congrArg Prod.snd (j.left_inv h2).symm
    · rintro ⟨⟨q, hq, rfl⟩, v, hv, hvx⟩
      have h2 : q ∈ j.source := (hs q).2 (by linarith [show 3 - r ≤ q.1 from hq])
      refine ⟨(q.1 - 3, v), ⟨by linarith [show 3 - r ≤ q.1 from hq], by simpa using hv⟩, ?_⟩
      have h3 : ψ.symm (ρ • v + ψ y₀) = q.2 := hvx.trans (congrArg Prod.snd (j.left_inv h2))
      show j (q.1 - 3 + 3, ψ.symm (ρ • v + ψ y₀)) = j q
      rw [sub_add_cancel, h3]
  · obtain ⟨hx, h1⟩ := (hkt x).1 hx
    obtain ⟨hgx, h2⟩ := (hkt _).1 hgx
    exact hG g x hx hgx (hVU h1.2) (hVU h2.2)

end FurtherProofs.PropertyP
