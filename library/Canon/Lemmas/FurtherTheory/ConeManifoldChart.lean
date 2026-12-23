/-
Hyperbolic cone manifolds are topological manifolds.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Charts of hyperbolic cone manifolds

The distance of a model cone induces the topology of the pairs `(w, ζ)`.  So a hyperbolic cone
manifold is a topological manifold of dimension three, also at its singular points, and the singular
points form a locally flat submanifold of dimension one.

## Main results

* `FurtherTheory.exists_openPartialHomeomorph_coe_eq`, `exists_openPartialHomeomorph_of_cone`: a
  chart at a singular point that takes the singular points to the axis.
* `FurtherTheory.exists_openPartialHomeomorph`: every point of a hyperbolic cone manifold has a
  neighbourhood that is homeomorphic to an open set of `ℂ × ℝ`.
-/

open Filter Metric Set Topology Real ComplexConjugate
open Hyperbolic Hyperbolic.ConeModel

namespace FurtherTheory

/-- The distance of a model cone is continuous in the coordinates. -/
theorem tendsto_rawDist (α : ℝ) (c : ℂ × ℝ) : Tendsto (fun p => rawDist α p c) (𝓝 c) (𝓝 0) := by
  have h : ContinuousAt (fun p => coshDist α p c) c := by
    by_cases hc : c.1 = 0
    · obtain ⟨w, ζ⟩ := c
      obtain rfl : w = 0 := hc
      simp only [coshDist_axis_right]
      fun_prop
    · have harg : ContinuousAt (fun p : ℂ × ℝ => Complex.arg (p.1 * conj c.1)) c := by
        refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
        rw [Complex.mul_conj]
        exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hc)
      unfold coshDist cylCosh ConeModel.angle
      fun_prop
  have h1 : Tendsto (fun p => coshDist α p c) (𝓝 c) (𝓝[≥] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨coshDist_self α c ▸ h, .of_forall fun p => one_le_coshDist α p c⟩
  simpa [Function.comp_def, rawDist] using (continuousOn_arcosh 1 self_mem_Ici).tendsto.comp h1

variable {Y : Type*} [MetricSpace Y]

/-- The centre of a ball that is isometric to a ball of hyperbolic space has a chart. -/
theorem exists_openPartialHomeomorph_of_smooth {y : Y} (h : HasSmoothChart Y y) :
    ∃ e : OpenPartialHomeomorph Y (ℂ × ℝ), y ∈ e.source := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨ε, hε, f, hd, him⟩ := h
  have hinj : InjOn f (ball y ε) := fun a ha b hb hab =>
    dist_eq_zero.1 (by rw [← hd a ha b hb, hab, dist_self])
  have hinv : ∀ b ∈ ball (f y) ε, Function.invFunOn f (ball y ε) b ∈ ball y ε ∧
      f (Function.invFunOn f (ball y ε) b) = b := fun b hb =>
    Function.invFunOn_pos (by rwa [← him] at hb)
  let e : OpenPartialHomeomorph Y UpperHalfSpace :=
    { toFun := f
      invFun := Function.invFunOn f (ball y ε)
      source := ball y ε
      target := ball (f y) ε
      map_source' := fun a ha => him ▸ mem_image_of_mem f ha
      map_target' := fun b hb => (hinv b hb).1
      left_inv' := fun a ha => hinj.leftInvOn_invFunOn ha
      right_inv' := fun b hb => (hinv b hb).2
      open_source := isOpen_ball
      open_target := isOpen_ball
      continuousOn_toFun := Metric.continuousOn_iff.2 fun b hb δ hδ =>
        ⟨δ, hδ, fun a ha hab => (hd a ha b hb).trans_lt hab⟩
      continuousOn_invFun := Metric.continuousOn_iff.2 fun b hb δ hδ =>
        ⟨δ, hδ, fun a ha hab => by
          rwa [← hd _ (hinv a ha).1 _ (hinv b hb).1, (hinv a ha).2, (hinv b hb).2]⟩ }
  exact ⟨e.trans (UpperHalfSpace.isOpenEmbedding_coords.toOpenPartialHomeomorph _),
    by simpa [e] using hε⟩

/-- An isometry of a ball onto a ball of a model cone about a point of the axis is a chart. -/
theorem exists_openPartialHomeomorph_coe_eq {α : ℝ} {y : Y} {ε : ℝ} (hε : 0 < ε) {ψ : Y → ℂ × ℝ}
    (h0 : (ψ y).1 = 0) (hd : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (him : ψ '' ball y ε = {c | rawDist α (ψ y) c < ε}) :
    ∃ e : OpenPartialHomeomorph Y (ℂ × ℝ), ⇑e = ψ ∧ e.source = ball y (ε / 2) ∧
      e.target = {c | rawDist α (ψ y) c < ε / 2} := by
  have : Nonempty Y := ⟨y⟩
  have hyε := mem_ball_self (x := y) hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hy0 : ψ y = ((0 : ℂ), (ψ y).2) := Prod.ext h0 rfl
  have hcosh : ∀ c, coshDist α (ψ y) c = cosh (c.2 - (ψ y).2) * cosh ‖c.1‖ := fun c => by
    rw [coshDist_comm, hy0, coshDist_axis_right]
  have hcont : Continuous fun c => coshDist α (ψ y) c := by simp only [hcosh]; fun_prop
  have hle : ∀ {c δ}, 0 ≤ δ → (rawDist α (ψ y) c ≤ δ ↔ coshDist α (ψ y) c ≤ cosh δ) :=
    fun {c δ} h0 => by
      rw [← cosh_rawDist, cosh_le_cosh, abs_of_nonneg h0, abs_of_nonneg (rawDist_nonneg ..)]
  have hlt : ∀ {c δ}, 0 ≤ δ → (rawDist α (ψ y) c < δ ↔ coshDist α (ψ y) c < cosh δ) :=
    fun {c δ} h0 => by
      rw [← cosh_rawDist, cosh_lt_cosh, abs_of_nonneg h0, abs_of_nonneg (rawDist_nonneg ..)]
  have hinj : InjOn ψ (ball y ε) := fun a ha b hb hab =>
    dist_eq_zero.1 (by rw [← hd a ha b hb, hab, rawDist_self])
  set g := Function.invFunOn ψ (ball y ε)
  have hg : ∀ c, rawDist α (ψ y) c < ε → g c ∈ ball y ε ∧ ψ (g c) = c := fun c hc =>
    Function.invFunOn_pos (him.ge hc)
  set K := {c | rawDist α (ψ y) c ≤ ε / 2}
  have hKε : ∀ {c}, c ∈ K → rawDist α (ψ y) c < ε := fun hc => hc.trans_lt (half_lt_self hε)
  have hK' : {c | rawDist α (ψ y) c < ε / 2} ⊆ K := fun c hc =>
    show rawDist α (ψ y) c ≤ ε / 2 from le_of_lt hc
  have hK : IsCompact K := by
    refine (isCompact_closedBall (ψ y) (ε / 2)).of_isClosed_subset ?_ fun c hc => ?_
    · simp only [K, hle hδ.le]
      exact isClosed_le hcont continuous_const
    · have h := (hle hδ.le).1 hc
      rw [hcosh] at h
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, hy0, dist_zero_right, Real.dist_eq]
      constructor
      · have := (le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _)).trans h
        rwa [cosh_le_cosh, abs_of_nonneg hδ.le, abs_of_nonneg (norm_nonneg _)] at this
      · have := (le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)).trans h
        rwa [cosh_le_cosh, abs_of_nonneg hδ.le] at this
  have hgK : ContinuousOn g K := fun c hc => by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine ((tendsto_rawDist α c).mono_left inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [← hd _ (hg p (hKε hp)).1 _ (hg c (hKε hc)).1, (hg p (hKε hp)).2, (hg c (hKε hc)).2]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding (K.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hgK).isClosedEmbedding fun c d hcd =>
      Subtype.ext (by rw [← (hg c (hKε c.2)).2, ← (hg d (hKε d.2)).2]; exact congrArg ψ hcd)
  have hball : ∀ {a}, a ∈ ball y (ε / 2) → a ∈ ball y ε := fun ha =>
    ball_subset_ball (half_le_self hε.le) ha
  have hmem : ∀ {a}, a ∈ ball y ε → rawDist α (ψ y) (ψ a) = dist a y := fun ha => by
    rw [hd y hyε _ ha, dist_comm]
  exact ⟨
    { toFun := ψ
      invFun := g
      source := ball y (ε / 2)
      target := {c | rawDist α (ψ y) c < ε / 2}
      map_source' := fun a ha => (hmem (hball ha)).trans_lt ha
      map_target' := fun c hc => by
        have h := hg c (hKε (hK' hc))
        rw [mem_ball, ← hmem h.1, h.2]
        exact hc
      left_inv' := fun a ha => hinj.leftInvOn_invFunOn (hball ha)
      right_inv' := fun c hc => (hg c (hKε (hK' hc))).2
      open_source := isOpen_ball
      open_target := by
        simp only [hlt hδ.le]
        exact isOpen_lt hcont continuous_const
      continuousOn_toFun := by
        have hψK : ∀ a : ball y (ε / 2), ψ a ∈ K := fun a =>
          ((hmem (hball a.2)).trans_lt a.2).le
        have hs : Continuous fun a : ball y (ε / 2) => (⟨ψ a, hψK a⟩ : K) := by
          rw [hemb.isInducing.continuous_iff]
          exact continuous_subtype_val.congr fun a => (hinj.leftInvOn_invFunOn (hball a.2)).symm
        exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hs)
      continuousOn_invFun := hgK.mono hK' }, rfl, rfl, rfl⟩

/-- A singular point has a chart in which the singular points are those of the axis. -/
theorem exists_openPartialHomeomorph_of_cone {Sing : Set Y} {α : ℝ} {y : Y} (hy : y ∈ Sing)
    (h : HasConeChart Y Sing α y) : ∃ e : OpenPartialHomeomorph Y (ℂ × ℝ),
      y ∈ e.source ∧ ∀ a ∈ e.source, (e a).1 = 0 ↔ a ∈ Sing := by
  obtain ⟨ε, hε, ψ, hS, hd, him⟩ := h
  obtain ⟨e, rfl, he, -⟩ :=
    exists_openPartialHomeomorph_coe_eq hε ((hS y (mem_ball_self hε)).2 hy) hd him
  exact ⟨e, he ▸ mem_ball_self (half_pos hε),
    fun a ha => hS a (ball_subset_ball (half_le_self hε.le) (he ▸ ha))⟩

/-- **A hyperbolic cone manifold is a topological manifold** of dimension three. -/
theorem exists_openPartialHomeomorph {Sing : Set Y} {α : Y → ℝ} (h : IsConeManifold Y Sing α)
    (y : Y) : ∃ e : OpenPartialHomeomorph Y (ℂ × ℝ), y ∈ e.source := by
  by_cases hy : y ∈ Sing
  · obtain ⟨e, he, -⟩ := exists_openPartialHomeomorph_of_cone hy (h.2 y hy).2
    exact ⟨e, he⟩
  · exact exists_openPartialHomeomorph_of_smooth (h.1 y hy)

end FurtherTheory
