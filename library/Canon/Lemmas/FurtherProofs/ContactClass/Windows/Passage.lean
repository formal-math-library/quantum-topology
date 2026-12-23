/-
Circles that pass a window of a surface as graphs.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# Passages of a window

A window on a surface consists of positive smooth coordinates in the unit disc.  A family of
disjoint circles which is a flat graph in the window passes it once: one of the circles runs through
the graph, in an interval of angles, and no circle comes back.

## Main definitions

* `FurtherProofs.ContactClass.IsWindow`: positive smooth coordinates in the unit disc.
* `FurtherProofs.ContactClass.IsGraphOn`: a set that is a flat graph in a window.
* `FurtherProofs.ContactClass.IsPassage`: the angles at which a circle runs through the graph.

## Main results

* `FurtherProofs.ContactClass.IsGraphOn.exists_isPassage`: the passage of a family of circles.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open Complex (I)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Coordinates in the unit disc that are smooth and keep the orientation. -/
structure IsWindow (Ψ : OpenPartialHomeomorph S ℂ) : Prop where
  target_eq : Ψ.target = ball 0 1
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ Ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm (ball 0 1)
  isOrientationPreservingOn : IsOrientationPreservingOn Ψ.symm (ball 0 1)

/-- In the coordinates `Ψ`, turned by `ω`, the set `C` is over `[-r, r]` the graph of the flat
function `g`. -/
structure IsGraphOn (Ψ : OpenPartialHomeomorph S ℂ) (ω : ℂ) (r : ℝ) (C : Set S) (g : ℝ → ℝ) :
    Prop where
  contDiffAt : ∀ x ∈ Icc (-r) r, ContDiffAt ℝ 1 g x
  abs_lt : ∀ x ∈ Icc (-r) r, |g x| < 1 / 4
  mem_iff : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, Ψ.symm (ω * (x + y * I)) ∈ C ↔ y = g x

/-- At the increasing angles `θ x` the circle `c k` runs through the graph of `g`, which is in the
window the whole family. -/
structure IsPassage (Ψ : OpenPartialHomeomorph S ℂ) (ω : ℂ) (r : ℝ) {d : ℕ}
    (c : Fin d → Circle → S) (k : Fin d) (g θ : ℝ → ℝ) : Prop
    extends IsGraphOn Ψ ω r (circleSet c) g where
  continuous : Continuous θ
  strictMonoOn : StrictMonoOn θ (Icc (-r) r)
  apply_eq : ∀ x ∈ Icc (-r) r, c k (Circle.exp (θ x)) = Ψ.symm (ω * (x + g x * I))

variable {Ψ : OpenPartialHomeomorph S ℂ} {ω : ℂ} {r : ℝ} {C : Set S} {g : ℝ → ℝ}

/-- Opposite numbers of a symmetric interval. -/
private theorem neg_mem_symm {x : ℝ} (hx : x ∈ Icc (-r) r) : -x ∈ Icc (-r) r :=
  ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩

omit [ChartedSpace ℂ S] in
/-- Turned by a half turn a graph is a graph. -/
theorem IsGraphOn.neg (h : IsGraphOn Ψ ω r C g) : IsGraphOn Ψ (-ω) r C fun x => -g (-x) where
  contDiffAt x hx := ((h.contDiffAt _ (neg_mem_symm hx)).comp x contDiffAt_id.neg).neg
  abs_lt x hx := by simpa using h.abs_lt (-x) (neg_mem_symm hx)
  mem_iff x hx y hy := by
    rw [show -ω * ((x : ℂ) + y * I) = ω * (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) by push_cast; ring,
      h.mem_iff _ (neg_mem_symm hx) _ (neg_mem_symm hy), neg_eq_iff_eq_neg]

/-- The points of a square in the unit disc. -/
theorem mem_ball_of_abs_le (hω : ‖ω‖ = 1) {x y : ℝ} (hx : |x| ≤ 7 / 10) (hy : |y| ≤ 7 / 10) :
    ω * (x + y * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, hω, one_mul, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_add_mul_I]
  have h1 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  have h2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  linarith

variable {d : ℕ} {c : Fin d → Circle → S}

/-- **A family that is a graph in a window passes it**, from the left to the right or from the right
to the left. -/
theorem IsGraphOn.exists_isPassage [T2Space S] (h : IsGraphOn Ψ ω r (circleSet c) g)
    (hc : IsCurveFamily c) (hΨ : Ψ.target = ball 0 1) (hω : ‖ω‖ = 1) (hr : 1 / 4 ≤ r)
    (hr' : r ≤ 7 / 10) :
    ∃ k θ, IsPassage Ψ ω r c k g θ ∨ IsPassage Ψ (-ω) r c k (fun x => -g (-x)) θ := by
  have hle : -r ≤ r := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  set γ : ℝ → S := fun x => Ψ.symm (ω * (x + g x * I)) with hγ
  have hg : ∀ x ∈ Icc (-r) r, g x ∈ Icc (-r) r := fun x hx => abs_le.1
    ((h.abs_lt x hx).le.trans hr)
  have hball : ∀ x ∈ Icc (-r) r, ω * (x + g x * I) ∈ ball (0 : ℂ) 1 := fun x hx =>
    mem_ball_of_abs_le hω ((abs_le.2 hx).trans hr') ((abs_le.2 (hg x hx)).trans hr')
  have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hω
  have hγc : ContinuousOn γ (Icc (-r) r) := by
    refine Ψ.continuousOn_symm.comp (fun x hx => ?_) fun x hx => hΨ ▸ hball x hx
    have := (h.contDiffAt x hx).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.add
      ((Complex.continuous_ofReal.continuousAt.comp this).mul continuousAt_const))
  have hγi : InjOn γ (Icc (-r) r) := fun x hx y hy hxy => by
    have := Ψ.symm.injOn (by simpa [hΨ] using hball x hx) (by simpa [hΨ] using hball y hy) hxy
    simpa using congrArg Complex.re (mul_left_cancel₀ hω0 this)
  -- the graph lies in one circle
  have hcl : ∀ k, IsClosed (range (c k)) := fun k => (isCompact_range (hc.continuous k)).isClosed
  have hmem : ∀ x ∈ Icc (-r) r, γ x ∈ circleSet c := fun x hx =>
    (h.mem_iff x hx _ (hg x hx)).2 rfl
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hmem 0 h0)
  have hsub : γ '' Icc (-r) r ⊆ range (c k) := by
    have hpre := isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image γ hγc) (range (c k)) (⋃ i ∈ {i | i ≠ k}, range (c i)) (hcl k)
      ((Set.toFinite _).isClosed_biUnion fun i _ => hcl i) ?_ ?_
    · refine hpre.resolve_right fun h' => ?_
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (h' (mem_image_of_mem γ h0))
      exact disjoint_left.1 (hc.disjoint hi) hi' hk
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem x hx)
      rcases eq_or_ne i k with rfl | hik
      · exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩)
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hx.2.2
      exact disjoint_left.1 (hc.disjoint hi) hi' hx.2.1
  -- the angles
  choose! s hs using fun x (hx : x ∈ Icc (-r) r) => hsub (mem_image_of_mem γ hx)
  have hsc : ContinuousOn s (Icc (-r) r) :=
    (((hc.continuous k).isClosedEmbedding (hc.injective k)).isInducing.continuousOn_iff).2
      (hγc.congr hs)
  have hclamp : ∀ x : ℝ, max (-r) (min r x) ∈ Icc (-r) r := fun x =>
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (s 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => s (max (-r) (min r x)), hsc.comp_continuous (by fun_prop) hclamp⟩ : C(ℝ, Circle))
    0 t₀ (by
      have : max (-r) (min r 0) = 0 := by rw [min_eq_right h0.2, max_eq_right h0.1]
      simp [ht₀, this])
  have hθs : ∀ x ∈ Icc (-r) r, Circle.exp (θ x) = s x := fun x hx => by
    have := congrFun hθ x
    simpa [min_eq_right hx.2, max_eq_right hx.1] using this
  have happ : ∀ x ∈ Icc (-r) r, c k (Circle.exp (θ x)) = γ x := fun x hx => by
    rw [hθs x hx, hs x hx]
  have hθi : InjOn θ (Icc (-r) r) := fun x hx y hy hxy => hγi hx hy (by
    rw [← happ x hx, ← happ y hy, hxy])
  rcases θ.continuous.continuousOn.strictMonoOn_of_injOn_Icc' hle hθi with hm | hm
  · exact ⟨k, θ, Or.inl ⟨h, θ.continuous, hm, happ⟩⟩
  · refine ⟨k, fun x => θ (-x), Or.inr ⟨h.neg, θ.continuous.comp continuous_neg, ?_, ?_⟩⟩
    · intro x hx y hy hxy
      exact hm (neg_mem_symm hy) (neg_mem_symm hx) (neg_lt_neg hxy)
    · intro x hx
      rw [happ _ (neg_mem_symm hx), hγ]
      push_cast
      ring_nf

end FurtherProofs.ContactClass

end
