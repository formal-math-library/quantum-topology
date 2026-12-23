/-
Positive pairs of tangent vectors along the lines of a collar of an oriented surface.
-/
import Canon.Lemmas.Knot.Cobordism.OrientedSurface
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LeftField

/-!
# The orientation of a surface along a collar

Along a line of a collar of an oriented surface the vector of the line and a vector of the end are a
positive pair everywhere or nowhere.

## Main results

* `Knot.OrientedSurface.isPositive_collarVector`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Knot.OrientedSurface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] {c : EuclideanHalfSpace 1 × N → F}

/-- The differential of a collar, on the vector with the parts `τ` and `w`. -/
def collarVector (c : EuclideanHalfSpace 1 × N → F) (p : EuclideanHalfSpace 1 × N)
    (τ w : EuclideanSpace ℝ (Fin 1)) : TangentSpace (𝓡∂ 2) (c p) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p (τ, w)

/-- The vectors of a collar vary continuously along its lines. -/
theorem continuous_collarVector (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (y : N)
    (τ w : EuclideanSpace ℝ (Fin 1)) :
    Continuous fun s : EuclideanHalfSpace 1 =>
      (⟨c (s, y), collarVector c (s, y) τ w⟩ : TangentBundle (𝓡∂ 2) F) := by
  have h1 : Continuous fun s : EuclideanHalfSpace 1 =>
      (⟨s, τ⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp (Continuous.prodMk_left τ)
  have h2 := (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡∂ 1) (I' := 𝓡 1)
    (M := EuclideanHalfSpace 1) (M' := N)).continuous.comp
    (h1.prodMk (continuous_const (y := (⟨y, w⟩ : TangentBundle (𝓡 1) N))))
  exact (hc.continuous_tangentMap (by simp)).comp h2

/-- A pair of tangent vectors which is not degenerate is positive, or is so in the other order. -/
theorem isPositive_or_of_det_ne_zero (o : Manifold.Orientation (𝓡∂ 2) F) {x : F}
    {u v : TangentSpace (𝓡∂ 2) x} (h : base.det ![(u : EuclideanSpace ℝ (Fin 2)), v] ≠ 0) :
    ¬ IsPositive o x u v ↔ IsPositive o x v u := by
  have h1 : sgn o x ≠ 0 := left_ne_zero_of_mul_eq_one (sgn_mul_self o x)
  have h2 : ∀ u v : EuclideanSpace ℝ (Fin 2), base.det ![v, u] = -base.det ![u, v] := fun u v => by
    rw [Manifold.det_pair_eq, Manifold.det_pair_eq]
    ring
  have key : ∀ σ a b : ℝ, σ ≠ 0 → a ≠ 0 → b = -a → (¬ 0 < σ * a ↔ 0 < σ * b) := by
    rintro σ a _ hσ ha rfl
    rw [mul_neg, neg_pos, not_lt]
    exact (mul_ne_zero hσ ha).le_iff_lt
  exact key _ _ _ h1 h (h2 u v)

/-- **Positive along a line.**  Along a line of a collar the vector of the line and a vector of the
end are a positive pair everywhere or nowhere. -/
theorem isPositive_collarVector (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) {y : N}
    {τ w : EuclideanSpace ℝ (Fin 1)} (hτ : τ ≠ 0) (hw : w ≠ 0) {s : EuclideanHalfSpace 1}
    (h : IsPositive o (c (s, y)) (collarVector c (s, y) τ 0) (collarVector c (s, y) 0 w))
    (s' : EuclideanHalfSpace 1) :
    IsPositive o (c (s', y)) (collarVector c (s', y) τ 0) (collarVector c (s', y) 0 w) := by
  have hdet : ∀ s, base.det ![(collarVector c (s, y) τ 0 : EuclideanSpace ℝ (Fin 2)),
      collarVector c (s, y) 0 w] ≠ 0 := fun s => by
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (s, y)
    have hD : Function.Injective D :=
      ((hc (s, y)).mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 : LinearIndependent ℝ ![D (τ, 0), D (0, w)] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [← map_smul, ← map_smul, ← map_add] at hab
      have h2 := hD (hab.trans (map_zero D).symm)
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero,
        smul_eq_zero, hτ, hw, or_false] at h2
      exact h2
    exact (base.is_basis_iff_det).1
      ⟨h1, h1.span_eq_top_of_card_eq_finrank (by simp)⟩ |>.ne_zero
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    (Function.Surjective.denseRange fun s => ⟨_, Manifold.halfLineMk_coord s⟩).preconnectedSpace
      Manifold.continuous_halfLineMk
  have hP : IsClopen {s | IsPositive o (c (s, y)) (collarVector c (s, y) τ 0)
      (collarVector c (s, y) 0 w)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · have h1 := (isPositive_or_of_det_ne_zero o (hdet s)).1 hs
      filter_upwards [Manifold.IsPositiveFrame.eventually_comp
        (continuous_collarVector hc.contMDiff y 0 w).continuousAt
        (continuous_collarVector hc.contMDiff y τ 0).continuousAt h1] with s' hs'
      exact (isPositive_or_of_det_ne_zero o (hdet s')).2 hs'
    · exact Manifold.IsPositiveFrame.eventually_comp
        (continuous_collarVector hc.contMDiff y τ 0).continuousAt
        (continuous_collarVector hc.contMDiff y 0 w).continuousAt hs
  exact eq_univ_iff_forall.1 (hP.eq_univ ⟨s, h⟩) s'

omit [IsManifold (𝓡 1) ∞ N] in
/-- A positive pair whose second vector is tangent to the end gives, with the same second vector, a
positive pair whose first vector is that of the line. -/
theorem isPositive_collarVector_of_add {p : EuclideanHalfSpace 1 × N}
    {τ τ' w w' : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 < r) (hτ : τ' = r • τ)
    (h : IsPositive o (c p) (collarVector c p τ' w') (collarVector c p 0 w)) :
    IsPositive o (c p) (collarVector c p τ 0) (collarVector c p 0 w) := by
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p
  have hpos : 0 < sgn o (c p) * base.det ![D (τ', w'), D (0, w)] := h
  have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
      base.det ![u, v] = -base.det ![v, u] := fun u v => by
    rw [Manifold.det_pair_eq, Manifold.det_pair_eq]
    ring
  have hw : w 0 ≠ 0 := fun h0 => by
    have h1 : w = 0 := by
      ext i
      rw [Subsingleton.elim i 0, h0]
      rfl
    have h2 := Manifold.det_pair_smul base (D (τ', w')) 0 0
    rw [zero_smul, zero_mul] at h2
    rw [h1, ← Prod.zero_eq_mk, map_zero, h2, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h1 : D (τ', w') = r • D (τ, 0) + (w' 0 / w 0) • D (0, w) := by
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg D (Prod.ext (by simp [hτ]) ?_)
    ext i
    rw [Subsingleton.elim i 0]
    simp [hw]
  rw [h1, hswap, Manifold.det_pair_add_smul, Manifold.det_pair_self, mul_zero, add_zero, ← mul_neg,
    ← hswap, mul_left_comm] at hpos
  exact pos_of_mul_pos_right hpos hr.le

end Knot.OrientedSurface
