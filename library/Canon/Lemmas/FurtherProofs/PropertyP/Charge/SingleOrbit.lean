/-
Twisted functions with a single orbit of zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.MoveOrbits
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.SingleZero

/-!
# Twisted functions with a single orbit of zeros

A twisted function with compact zero set on a connected four-manifold has a change on a compact set
after which its zeros form at most one orbit.  Near it the function is a power of a quaternionic
coordinate.

## Main definitions

* `FurtherProofs.PropertyP.IsFreeChart I G j`: quaternionic coordinates on an open set with
  disjoint translates.

## Main results

* `FurtherProofs.PropertyP.IsTwist.exists_isFreeChart`: such coordinates near a point.
* `FurtherProofs.PropertyP.IsTwist.exists_isTwisted_zeros_mem`: the zeros can be moved.
* `FurtherProofs.PropertyP.IsTwist.exists_isTwisted_eq_pow`: a single orbit of zeros.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

variable (I G) in
/-- Smooth quaternionic coordinates on an open set with disjoint translates. -/
structure IsFreeChart (j : OpenPartialHomeomorph M ℍ[ℝ]) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ j j.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) I ∞ j.symm j.target
  eq_one_of_smul_mem (g : G) : ∀ y ∈ j.source, g • y ∈ j.source → g = 1

/-- **Each point lies in a free chart** whose image is the whole space. -/
theorem IsTwist.exists_isFreeChart [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [Finite G] (h : IsTwist e q) (hE : finrank ℝ E = 4) (x₀ : M) :
    ∃ j : OpenPartialHomeomorph M ℍ[ℝ], IsFreeChart I G j ∧ x₀ ∈ j.source ∧ j.target = univ := by
  obtain ⟨V, -, hVo, hxV, hV⟩ := exists_disjoint_translates h (x := x₀) univ_mem
  let L : E ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hE, Quaternion.finrank_eq_four])
  let φ : OpenPartialHomeomorph M E :=
    { extChartAt I x₀ with
      open_source := isOpen_extChartAt_source x₀
      open_target := isOpen_extChartAt_target x₀
      continuousOn_toFun := continuousOn_extChartAt x₀
      continuousOn_invFun := continuousOn_extChartAt_symm x₀ }
  let j₀ : OpenPartialHomeomorph M ℍ[ℝ] :=
    (φ.restrOpen V hVo).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hx : x₀ ∈ j₀.source := by
    simp [j₀, φ, hxV]
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 j₀.open_target _ (j₀.map_source hx)
  let b := OpenPartialHomeomorph.univBall (j₀ x₀) r
  have hb : b.target = ball (j₀ x₀) r := OpenPartialHomeomorph.univBall_target _ hr
  have hsrc : ∀ y ∈ j₀.source, y ∈ (extChartAt I x₀).source ∧ y ∈ V := fun y hy => hy.1
  have hbm : ∀ y, b y ∈ ball (j₀ x₀) r := fun y => hb ▸ b.map_source (by simp [b])
  refine ⟨j₀.trans b.symm, ⟨fun y hy => ?_, fun y _ => ?_, fun g y hy hgy =>
    hV g y (hsrc y hy.1).2 (hsrc _ hgy.1).2⟩, ⟨hx, ?_⟩,
      eq_univ_of_forall fun y => ⟨?_, hrt (hbm y)⟩⟩
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ j₀ y := L.contDiff.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa using (hsrc y hy.1).1))
    have h2 : ContDiffOn ℝ ∞ b.symm (ball (j₀ x₀) r) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm
    have h3 : j₀ y ∈ ball (j₀ x₀) r := hb ▸ hy.2
    exact ((h2.contDiffAt (isOpen_ball.mem_nhds h3)).contMDiffAt.comp y h1).contMDiffWithinAt
  · have h1 : L.symm (b y) ∈ (extChartAt I x₀).target := (hrt (hbm y)).2.1
    have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm (L.symm (b y)) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds h1)
    exact (h2.comp y ((L.symm.contDiff.comp
      OpenPartialHomeomorph.contDiff_univBall).contMDiff y)).contMDiffWithinAt
  · show j₀ x₀ ∈ b.target
    rw [hb]
    exact mem_ball_self hr
  · simp [b]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [PreconnectedSpace M] [Finite G]

/-- **The zeros of a twisted function can be moved** into the translates of an open set by a change
on a compact set. -/
theorem IsTwist.exists_isTwisted_zeros_mem (h : IsTwist e q) (hE : finrank ℝ E = 4) {v : M → ℍ[ℝ]}
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) {K : Set M} (hK : IsCompact K)
    (hvK : ∀ x ∉ K, v x ≠ 0) {U : Set M} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧
      (∃ L, IsCompact L ∧ ∀ x ∉ L, w x = v x) ∧ ∀ x, w x = 0 → ∃ g : G, g • x ∈ U := by
  obtain ⟨w₀, L₀, hw₀, hw₀t, hL₀, hKL₀, hw₀L, hw₀r⟩ :=
    h.exists_isRegularAt_eq_compl hE hv hvt hK hvK
  have hS : {x | w₀ x = 0}.Finite := finite_setOf_eq_zero hw₀ hw₀r hL₀ fun x hx => by
    rw [hw₀L x hx]
    exact hvK x fun h1 => hx (hKL₀ h1)
  obtain ⟨Ψ, hΨ, hΨS⟩ := h.exists_isOrbitMotion_forall_mem (by omega) hU hUn hS fun g x hx => by
    show w₀ (g • x) = 0
    rw [hw₀t, hx.out]
    simp
  obtain ⟨L₁, hL₁, hΨL₁⟩ := hΨ.symm.exists_isCompact
  refine ⟨w₀ ∘ Ψ.symm, hw₀.comp Ψ.symm.contMDiff, fun g x => ?_, ⟨L₀ ∪ L₁, hL₀.union hL₁,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · simp only [Function.comp_apply, hΨ.symm.apply_smul, hw₀t g]
  · have h2 := not_or.1 hx
    rw [Function.comp_apply, hΨL₁ x h2.2, hw₀L x h2.1]
  · obtain ⟨g, hg⟩ := hΨS (Ψ.symm x) hx
    exact ⟨g, by rwa [Ψ.apply_symm_apply] at hg⟩

/-- **Twisted functions have at most one orbit of zeros after a change on a compact set**, and near
it they are a power of a coordinate. -/
theorem IsTwist.exists_isTwisted_eq_pow [Nonempty M] (h : IsTwist e q) (hE : finrank ℝ E = 4)
    {v : M → ℍ[ℝ]} (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) {K : Set M}
    (hK : IsCompact K) (hvK : ∀ x ∉ K, v x ≠ 0) :
    ∃ (w : M → ℍ[ℝ]) (j : OpenPartialHomeomorph M ℍ[ℝ]) (n : ℕ), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧
      IsTwisted q w ∧ (∃ L, IsCompact L ∧ ∀ x ∉ L, w x = v x) ∧ IsFreeChart I G j ∧ 0 ∈ j.target ∧
        (∀ x ∈ j.source, w x = j x ^ n) ∧ ∀ x, w x = 0 → ∃ g : G, g • x = j.symm 0 := by
  -- a free chart, to which the zeros are moved
  obtain ⟨j₀, hj₀, -, hj₀t⟩ := h.exists_isFreeChart hE (Classical.arbitrary M)
  have hsrc : ∀ y, j₀.symm y ∈ j₀.source := fun y => j₀.map_target (hj₀t ▸ mem_univ y)
  have hjs : ∀ y, j₀ (j₀.symm y) = y := fun y => j₀.right_inv (hj₀t ▸ mem_univ y)
  obtain ⟨w₁, hw₁, hw₁t, ⟨L₀, hL₀, hw₁L₀⟩, hw₁U⟩ := h.exists_isTwisted_zeros_mem hE hv hvt hK hvK
    (j₀.isOpen_inter_preimage (isOpen_ball (x := (0 : ℍ[ℝ])) (ε := 1)))
    ⟨j₀.symm 0, hsrc 0, by simp [hjs]⟩
  have hw₁0 : ∀ x, w₁ x = 0 → ∃ g : G, g • x ∈ j₀.source ∧ ‖j₀ (g • x)‖ < 1 := fun x hx => by
    obtain ⟨g, hg⟩ := hw₁U x hx
    exact ⟨g, hg.1, by simpa using hg.2⟩
  -- Hopf's theorem
  have hsym : ContMDiff 𝓘(ℝ, ℍ[ℝ]) I ∞ j₀.symm := contMDiffOn_univ.1 (hj₀t ▸ hj₀.contMDiffOn_symm)
  obtain ⟨n, κ, f, hf, hf0, hfw, hfκ⟩ := exists_contDiff_eq_pow (f := w₁ ∘ j₀.symm) zero_le_one
    one_lt_two fun y hy => ⟨((hw₁.comp hsym) y).contDiffAt, fun h0 => by
      obtain ⟨g, h1, h2⟩ := hw₁0 _ h0
      have h3 := hj₀.eq_one_of_smul_mem g _ (hsrc y) h1
      rw [h3, one_smul, hjs] at h2
      exact h2.not_gt hy⟩
  -- the change near the zeros
  let C : Set M := j₀.symm '' closedBall 0 2
  have hC : IsCompact C := (isCompact_closedBall 0 2).image hsym.continuous
  obtain ⟨F, hF, hFt, hFV, hF0⟩ := h.exists_isTwisted_of_support j₀.open_source
    hj₀.eq_one_of_smul_mem hC.isClosed (image_subset_iff.2 fun y _ => hsrc y)
    (s := fun x => f (j₀ x) - w₁ x) (fun x hx => ((hf.contMDiff (j₀ x)).comp x
      (hj₀.contMDiffOn.contMDiffAt (j₀.open_source.mem_nhds hx))).sub (hw₁ x)) fun x hx => by
    have h1 : 2 < ‖j₀ x‖ := by
      by_contra! h1
      exact hx.2 ⟨j₀ x, mem_closedBall_zero_iff.2 h1, j₀.left_inv hx.1⟩
    rw [hfw _ h1.le, Function.comp_apply, j₀.left_inv hx.1, sub_self]
  have hwV : ∀ x ∈ j₀.source, w₁ x + F x = f (j₀ x) := fun x hx => by
    rw [hFV x hx, add_sub_cancel]
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.eventually_nhds_iff.1 hfκ
  let k := κ.toHomeomorph.toOpenPartialHomeomorph.restrOpen N hNo
  refine ⟨fun x => w₁ x + F x, j₀.trans k, n, hw₁.add hF, hw₁t.add hFt,
    ⟨L₀ ∪ ⋃ g : G, (fun x => g • x) '' C, hL₀.union
      (isCompact_iUnion fun g => hC.image (h.contMDiff_smul g).continuous), fun x hx => ?_⟩,
    ⟨?_, ?_, fun g y hy hgy => hj₀.eq_one_of_smul_mem g y hy.1 hgy.1⟩, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have h1 := not_or.1 hx
    show w₁ x + F x = v x
    rw [hw₁L₀ x h1.1, (hF0 x fun g hg => h1.2 (mem_iUnion.2 ⟨g⁻¹, g • x, hg,
      inv_smul_smul g x⟩)).eq_of_nhds, Pi.zero_apply, add_zero]
  · exact κ.contDiff.contMDiff.comp_contMDiffOn (hj₀.contMDiffOn.mono fun x hx => hx.1)
  · exact (hsym.comp κ.symm.contDiff.contMDiff).contMDiffOn
  · refine ⟨⟨mem_univ _, ?_⟩, hj₀t ▸ mem_univ _⟩
    show κ.symm 0 ∈ N
    rwa [map_zero]
  · exact (hwV x hx.1).trans (hN _ hx.2.2)
  · have h1 : (j₀.trans k).symm 0 = j₀.symm 0 := congrArg j₀.symm (map_zero κ.symm)
    rw [h1]
    by_cases h2 : ∃ g : G, g • x ∈ j₀.source
    · obtain ⟨g, hg⟩ := h2
      have h3 : f (j₀ (g • x)) = 0 := by
        rw [← hwV _ hg, hw₁t g, hFt g, ← add_mul, ← mul_add, show w₁ x + F x = 0 from hx, mul_zero,
          zero_mul]
      refine ⟨g, ?_⟩
      rw [← not_not.1 fun h4 => hf0 _ h4 h3, j₀.left_inv hg]
    · have h3 : F x = 0 := (hF0 x fun g ⟨y, _, hy⟩ => h2 ⟨g, hy ▸ hsrc y⟩).eq_of_nhds
      obtain ⟨g, hg, -⟩ := hw₁0 x (by simpa [h3] using hx)
      exact (h2 ⟨g, hg⟩).elim

end FurtherProofs.PropertyP
