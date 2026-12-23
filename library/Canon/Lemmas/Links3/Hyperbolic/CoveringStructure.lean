/-
The orbit space of a metric space by a group of isometries that acts as a group of covering
transformations.
-/
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.QuotientManifold
import Canon.Lemmas.Geometry.GX.Developing
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Coverings by a metric space whose covering transformations are isometries

Let a group `Γ` act by isometries on a metric space `E` and let `p : E → M` be a quotient covering
map for this action: its fibres are the orbits of `Γ`, and each point of `E` has a neighbourhood
that is disjoint from its translates.

## Main results

* `Published3.Hyperbolic.t2Space_of_isQuotientCoveringMap`: the space `M` is Hausdorff.
* `Published3.Hyperbolic.secondCountableTopology_of_isQuotientCoveringMap`: if `E` has a countable
  basis of open sets, so has `M`.
* `Published3.Hyperbolic.exists_chart_of_isQuotientCoveringMap`: a local inverse of `p` followed by
  an isometry `i` of `E` onto another space `X` is a chart of `M`, whose composite with `p` is near
  each point an isometry of `E` onto `X`.
* `Published3.Hyperbolic.isQuotientCoveringMap_mk`: the projection of hyperbolic space onto its
  quotient by a group of isometries that acts freely and properly discontinuously is such a map.
* `Published3.Hyperbolic.nonempty_upperHalfSpace_isometryEquiv`: the upper half-space of `ℂ × ℝ` is
  isometric to hyperbolic space of dimension 3.
-/

namespace Published3.Hyperbolic

open Topology Metric Set _root_.Hyperbolic

section Covering

variable {E M Γ : Type*} [MetricSpace E] [TopologicalSpace M] [Group Γ] [MulAction Γ E]
  [IsIsometricSMul Γ E] {p : E → M}

/-- The orbit space of a metric space by a group of isometries that acts as a group of covering
transformations is Hausdorff. -/
theorem t2Space_of_isQuotientCoveringMap (hp : IsQuotientCoveringMap p Γ) : T2Space M := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := hp.surjective x
  obtain ⟨b, rfl⟩ := hp.surjective y
  have hne : ∀ γ : Γ, γ • a ≠ b := fun γ h => hxy (by rw [← h, hp.map_smul])
  obtain ⟨U, hU, hUw⟩ := hp.disjoint b
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδa⟩ : ∃ δ > 0, ∀ γ : Γ, δ ≤ dist (γ • a) b := by
    by_cases h : ∃ γ : Γ, dist (γ • a) b < ε
    · obtain ⟨γ, hγ⟩ := h
      refine ⟨dist (γ • a) b, dist_pos.2 (hne γ), fun γ' => ?_⟩
      by_contra hlt
      have h1 : γ' * γ⁻¹ = 1 := by
        refine hUw _ ⟨γ' • a, ⟨γ • a, hεU (mem_ball.2 hγ), ?_⟩,
          hεU (mem_ball.2 ((not_le.1 hlt).trans hγ))⟩
        change (γ' * γ⁻¹) • γ • a = γ' • a
        rw [mul_smul, inv_smul_smul]
      rw [mul_inv_eq_one.1 h1] at hlt
      exact hlt le_rfl
    · exact ⟨ε, hε, fun γ => not_lt.1 fun hγ => h ⟨γ, hγ⟩⟩
  have hopen : IsOpenMap p := hp.isCoveringMap.isOpenMap
  refine ⟨p '' ball a (δ / 2), p '' ball b (δ / 2), hopen _ isOpen_ball, hopen _ isOpen_ball,
    ⟨a, mem_ball_self (half_pos hδ), rfl⟩, ⟨b, mem_ball_self (half_pos hδ), rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', hab⟩
  obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
  have h1 : dist (γ • a) (γ • a') < δ / 2 := by
    rw [dist_smul, dist_comm]
    exact ha'
  have h2 : dist (γ • a') b < δ / 2 := hb'
  linarith [hδa γ, dist_triangle (γ • a) (γ • a') b]

omit [IsIsometricSMul Γ E] in
/-- The base of a quotient covering map has a countable basis of open sets when the total space
has one. -/
theorem secondCountableTopology_of_isQuotientCoveringMap [SecondCountableTopology E]
    (hp : IsQuotientCoveringMap p Γ) : SecondCountableTopology M :=
  ((TopologicalSpace.isBasis_countableBasis E).isQuotientMap hp.toIsQuotientMap
    hp.isCoveringMap.isOpenMap).secondCountableTopology
      ((TopologicalSpace.countable_countableBasis E).image _)

/-- A local inverse of `p` followed by an isometry `i` of `E` onto `X` is a chart of `M` near any
given point, and its composite with `p` is near each point an isometry of `E` onto `X`. -/
theorem exists_chart_of_isQuotientCoveringMap {X : Type*} [MetricSpace X] (i : E ≃ᵢ X)
    (hp : IsQuotientCoveringMap p Γ) (a : E) :
    ∃ φ : OpenPartialHomeomorph M X, p a ∈ φ.source ∧ (∀ᶠ e in 𝓝 a, φ (p e) = i e) ∧
      ∀ e, p e ∈ φ.source → ∃ g : E ≃ᵢ X, ∀ᶠ e' in 𝓝 e, φ (p e') = g e' := by
  obtain ⟨f, haf, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph a
  refine ⟨f.symm.trans i.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, fun e he => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨f.map_source haf, mem_univ _⟩
  · filter_upwards [f.open_source.mem_nhds haf] with e he
    change i (f.symm (f e)) = i e
    rw [f.left_inv he]
  · rw [OpenPartialHomeomorph.trans_source] at he
    have he' : f e ∈ f.target := he.1
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (f.right_inv he')
    have hγ' : γ • e ∈ f.source := by
      change (fun m => m • e) γ ∈ f.source
      rw [hγ]
      exact f.map_target he'
    refine ⟨(IsometryEquiv.constSMul γ).trans i, ?_⟩
    have hs : ∀ᶠ e' in 𝓝 e, γ • e' ∈ f.source :=
      (continuous_const_smul γ).continuousAt.eventually
        (f.open_source.mem_nhds hγ')
    filter_upwards [hs] with e' he'
    change i (f.symm (f e')) = i (γ • e')
    rw [← hp.map_smul γ, f.left_inv he']

end Covering

/-- The trivial group of permutations of a metric space acts by isometries. -/
instance {E : Type*} [MetricSpace E] : IsIsometricSMul (⊥ : Subgroup (Equiv.Perm E)) E :=
  ⟨fun γ => Isometry.of_dist_eq fun x y => by simp only [Subsingleton.elim γ 1, one_smul]⟩

/-- A group of isometries of hyperbolic space acts by isometries. -/
instance {n : ℕ} (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    IsIsometricSMul Γ (HalfSpaceModel n) :=
  ⟨fun g => g.1.isometry⟩

/-- A group of isometries of hyperbolic 3-space acts by isometries. -/
instance (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : IsIsometricSMul Γ UpperHalfSpace :=
  ⟨fun g => g.1.isometry⟩

/-- The projection of hyperbolic space onto its quotient by a group of isometries that acts freely
and properly discontinuously is a quotient covering map. -/
theorem isQuotientCoveringMap_mk {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (free : ∀ g ∈ Γ, ∀ x : HalfSpaceModel n, g x = x → g = 1)
    (properlyDiscontinuous : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    IsQuotientCoveringMap (QuotientManifold.mk Γ) Γ := by
  have : ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) :=
    properlyDiscontinuousSMul_of_finite_closedBall fun c r =>
      ((properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun g hg => ⟨g.2, hg⟩
  have : IsCancelSMul Γ (HalfSpaceModel n) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun g p h => Subtype.ext (free g g.2 p h)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The upper half-space of `ℂ × ℝ` with the hyperbolic distance is isometric to hyperbolic space
of dimension 3. -/
theorem nonempty_upperHalfSpace_isometryEquiv : Nonempty (UpperHalfSpace ≃ᵢ Space 3) := by
  let f : UpperHalfSpace → HalfSpaceModel 2 := fun p => ⟨!₂[p.z.re, p.z.im, p.t], p.t_pos⟩
  have hf : Isometry f := Isometry.of_dist_eq fun p q => by
    have h : ‖(f p).1 - (f q).1‖ = √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.normSq_apply]
      simp [f, ← sq]
    change 2 * Real.arsinh (‖(f p).1 - (f q).1‖ / (2 * √(p.t * q.t))) = _
    rw [h]
    rfl
  refine ⟨IsometryEquiv.mk' f (fun x => ⟨(⟨x.1 0, x.1 1⟩, x.1 2), x.2⟩) (fun x => ?_) hf⟩
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> rfl

end Published3.Hyperbolic
