/-
Parallel sections over a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeCover

/-!
# Parallel sections extend over a solid torus

A bundle over a three-manifold is flat in a solid torus.  The loops of the solid torus can be moved
off a smaller one, so a section which is parallel off the smaller one extends to a parallel section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isParallelAt_extension`: bundles with an inner
  product.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_parallel_extension`: sections which are
  parallel for a connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame (𝓡 3) Y 3} {τ : Circle × ℂ → Y} {b b' : ℝ}

private theorem isPreconnected_ring (hb : 0 < b) :
    IsPreconnected {q : TubeCover b' | b < ‖q.1.2‖} := by
  have h0 : PreconnectedSpace (Ioo b b') :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hn (p : ℝ × Ioo b b' × ℝ) : ‖(p.2.1 : ℂ) * Circle.exp p.2.2‖ = p.2.1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hb.trans p.2.1.2.1).le]
  let g (p : ℝ × Ioo b b' × ℝ) : TubeCover b' :=
    ⟨(p.1, p.2.1 * Circle.exp p.2.2), (hn p).trans_lt p.2.1.2.2⟩
  have hg : Continuous g := by fun_prop
  convert isPreconnected_range hg
  ext q
  refine ⟨fun hq => ⟨(q.1.1, ⟨‖q.1.2‖, hq, q.2⟩, Complex.arg q.1.2), Subtype.ext
    (Prod.ext rfl ?_)⟩, ?_⟩
  · exact (congrArg _ (Circle.coe_exp _)).trans (Complex.norm_mul_exp_arg_mul_I q.1.2)
  · rintro ⟨p, rfl⟩
    exact p.2.1.2.1.trans_eq (hn p).symm

/-- **Parallel sections extend over a solid torus** where the bundle is flat. -/
theorem MetricBundle.exists_isParallelAt_extension [T2Space Y] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} (hτ : IsTube τ)
    (hb : 0 < b) (hb' : b < b') (hF : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvatureMap i j (τ p) = 0)
    {ξ : Y → V} (hξ : ∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → F.IsParallelAt ξ y) :
    ∃ f, (∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → f y = ξ y) ∧ ∀ y, F.IsParallelAt f y := by
  classical
  set f : TubeCover b' → Y := tubeCover τ
  have hf : IsLocalHomeomorph f := hτ.isLocalHomeomorph_tubeCover
  have := TubeCover.simplyConnectedSpace (hb.trans hb')
  -- the part where the section is parallel
  obtain ⟨K, hK⟩ : ∃ K, K = τ '' {p | ‖p.2‖ ≤ b} := ⟨_, rfl⟩
  have hKc : IsClosed K := hK ▸ (hτ.isCompact_image b).isClosed
  have hmem {y : Y} : (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) ↔ y ∉ K := by
    simp [hK]
  simp only [hmem] at hξ ⊢
  have hflat (x : TubeCover b') : ∀ᶠ y in 𝓝 (f x), ∀ i j, F.curvatureMap i j y = 0 := by
    filter_upwards [hf.isOpenMap.range_mem_nhds x]
    rintro _ ⟨z, rfl⟩ i j
    exact hF (_, _) z.2 i j
  have hring (x : TubeCover b') (hx : b < ‖x.1.2‖) : f x ∉ K := by
    rw [hK]
    rintro ⟨p, hp, hpx⟩
    have h2 : p.2 = x.1.2 := congrArg Prod.snd (hτ.injective hpx)
    exact absurd hp (by simpa [h2] using hx)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : TubeCover b', b < ‖x₀.1.2‖ :=
    ⟨⟨(0, (((b + b') / 2 : ℝ) : ℂ)), by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith⟩, by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith⟩
  obtain ⟨u, hu, hu0⟩ := F.exists_isParallelAlong hf.continuous hflat x₀ (ξ (f x₀))
  -- the new section is the old one off the smaller solid torus
  have hu1 (x : TubeCover b') (hx : b < ‖x.1.2‖) : u x = ξ (f x) := by
    let R := {q : TubeCover b' | b < ‖q.1.2‖}
    have : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_ring hb)
    have h2 : F.IsParallelAlong (fun x : R => f x) fun x => u x := fun x => by
      obtain ⟨s, hs, hus⟩ := hu x
      exact ⟨s, hs, continuous_subtype_val.continuousAt.eventually hus⟩
    have h3 : F.IsParallelAlong (fun x : R => f x) fun x => ξ (f x) := fun x =>
      ⟨ξ, eventually_of_mem (hKc.isOpen_compl.mem_nhds (hring x x.2)) hξ, .of_forall fun _ => rfl⟩
    exact congrFun (h2.ext h3 (hf.continuous.comp continuous_subtype_val) (x := ⟨x₀, hx₀⟩) hu0)
      ⟨x, hx⟩
  -- it has the period of the circle
  obtain ⟨s, hs, hsu⟩ := hu.exists_section_tube hτ (x₀ := x₀)
    ((hu1 (.turn 1 x₀) hx₀).trans ((congrArg ξ (TubeCover.tubeCover_turn 1 x₀)).trans hu0.symm))
  let v (y : Y) : V := if y ∈ K then s y else ξ y
  have hvs (x : TubeCover b') : v (f x) = s (f x) := by
    by_cases hx : f x ∈ K
    · exact if_pos hx
    · have h2 : b < ‖x.1.2‖ := by
        by_contra h2
        exact hx (hK ▸ ⟨_, not_lt.1 h2, rfl⟩)
      rw [hsu, hu1 x h2]
      exact if_neg hx
  refine ⟨v, fun y hy => if_neg hy, fun y => ?_⟩
  by_cases hy : y ∈ K
  · obtain ⟨p, hp, rfl⟩ := hK.subset hy
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    obtain ⟨x, hx⟩ : τ p ∈ range f :=
      ⟨⟨(t, p.2), lt_of_le_of_lt hp hb'⟩, congrArg (fun c => τ (c, p.2)) ht⟩
    rw [← hx]
    refine (hs (_, _) x.2).congr_of_eventuallyEq ?_
    filter_upwards [hf.isOpenMap.range_mem_nhds x]
    rintro _ ⟨z, rfl⟩
    exact hvs z
  · refine (hξ y hy).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz using if_neg hz

/-- **Parallel sections extend over a solid torus** where the connection is flat. -/
theorem QuaternionBundle.exists_parallel_extension [T2Space Y] {F : QuaternionBundle T}
    (hτ : IsTube τ) (hb : 0 < b) (hb' : b < b') {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : F.IsConnection B) (hB' : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvature B i j (τ p) = 0)
    {ξ : Y → ℍ[ℝ]}
    (hξ : ∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → F.IsSmoothAt ξ y ∧ F.covForm B ξ y = 0) :
    ∃ f, F.IsSmooth f ∧ (∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → f y = ξ y) ∧ F.covForm B f = 0 := by
  obtain ⟨f, hf, hf'⟩ := MetricBundle.exists_isParallelAt_extension (F := F.between hB hB) hτ hb hb'
    (fun p hp i j => ContinuousLinearMap.ext fun q => by
      rw [curvatureMap_between, hB' p hp, zero_mul, mul_zero, sub_zero]
      rfl)
    (ξ := ξ) fun y hy => ⟨(hξ y hy).1, by rw [gradient_between_self, (hξ y hy).2]⟩
  exact ⟨f, MetricBundle.isSmooth_iff.2 fun y => (hf' y).1, hf, by
    rw [← gradient_between_self hB]
    exact funext fun y => (hf' y).2⟩

end FurtherProofs.InstantonKnot
