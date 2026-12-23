import Canon.Lemmas.Links2.LocalCoefficients.ConstantCone
import Canon.Published2.LocalCoefficients.Cochains
import Mathlib.Topology.Separation.Lemmas

/-!
# The interval relative to its end points, with constant coefficients

For constant coefficients every relative cycle of degree one of the interval and its end points is
homologous to a multiple of the interval, and no such multiple other than zero is a boundary.
-/

universe u v w

namespace Published2.LocalCoefficients.Constant

open SingularSimplex

/-- A singular simplex of dimension zero is constant. -/
theorem eq_const {X : Type u} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin 1), X)) :
    σ = .const _ (σ (stdSimplex.vertex 0)) :=
  ContinuousMap.ext fun _ =>
    congrArg σ ((inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _)

/-- The faces of a path are constant simplices. -/
theorem comp_succAbove {X : Type u} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin 2), X)) (i : Fin 2) :
    σ.comp (simplexMap i.succAbove) = .const _ (σ (stdSimplex.vertex (i.succAbove 0))) :=
  (eq_const _).trans (congrArg (fun x => ContinuousMap.const _ (σ x)) (stdSimplex.map_vertex _ _))

/-- A path in the set of the two end points of the interval is constant. -/
theorem apply_one_eq_apply_zero {σ : C(stdSimplex ℝ (Fin 2), unitInterval)} (h : Set.range σ ⊆ {0, 1}) :
    σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) :=
  (Set.toFinite {0, 1}).countable.isTotallyDisconnected _ h (isPreconnected_range σ.continuous)
    ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The interval as a singular simplex. -/
noncomputable def interval : C(stdSimplex ℝ (Fin 2), unitInterval) :=
  stdSimplexHomeomorphUnitInterval

theorem interval_zero : interval (stdSimplex.vertex 0) = 0 :=
  stdSimplexHomeomorphUnitInterval_zero

theorem interval_one : interval (stdSimplex.vertex 1) = 1 :=
  stdSimplexHomeomorphUnitInterval_one

variable {R : Type v} [CommRing R] (M : ModuleCat.{w} R)

/-- The boundary of a path with a constant coefficient. -/
theorem boundary_single_zero {X : Type u} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin 2), X)) (a : M) :
    boundary (constant X M) 0 (single M σ a) = single M (.const _ (σ (stdSimplex.vertex 1))) a -
      single M (.const _ (σ (stdSimplex.vertex 0))) a := by
  rw [boundary_single, Fin.sum_univ_two, comp_succAbove, comp_succAbove, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (one_smul ℤ _) (neg_one_smul ℤ _)

variable {M} in
/-- The coboundary of a cochain of degree zero with constant coefficients on a path. -/
theorem coboundary_zero_apply {X : Type u} [TopologicalSpace X] (c : C(stdSimplex ℝ (Fin 1), X) → M)
    (σ : C(stdSimplex ℝ (Fin 2), X)) : coboundary (constant X M) 0 c σ =
      c (.const _ (σ (stdSimplex.vertex 1))) - c (.const _ (σ (stdSimplex.vertex 0))) := by
  have h (c : Cochain (constant X M) 0) : coboundary (constant X M) 0 c σ =
      (-1 : ℤ) ^ 0 • coalong (constant X M) (simplexMap (Fin.succAbove 0)) c σ +
        (-1 : ℤ) ^ 1 • coalong (constant X M) (simplexMap (Fin.succAbove 1)) c σ := by
    rw [coboundary, LinearMap.sum_apply, Finset.sum_apply, Fin.sum_univ_two]
    rfl
  refine (h c).trans ((congrArg₂ (· + ·) (one_smul ℤ _) (neg_one_smul ℤ _)).trans ?_)
  refine (sub_eq_add_neg _ _).symm.trans ?_
  exact congrArg₂ (fun x y => c x - c y) (comp_succAbove σ 0) (comp_succAbove σ 1)

variable {M} in
/-- A cocycle of degree zero of a path connected space is constant, for constant coefficients. -/
theorem eq_of_coboundary_eq_zero {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {c : C(stdSimplex ℝ (Fin 1), X) → M} (hc : coboundary (constant X M) 0 c = 0)
    (σ τ : C(stdSimplex ℝ (Fin 1), X)) : c σ = c τ := by
  let γ := PathConnectedSpace.somePath (τ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 0))
  have h := (coboundary_zero_apply c (γ.toContinuousMap.comp interval)).symm.trans (congrFun hc _)
  rw [eq_const σ, eq_const τ]
  refine sub_eq_zero.1 (Eq.trans (congrArg₂ (fun x y => c (.const _ x) - c (.const _ y)) ?_ ?_) h)
  · exact γ.target.symm.trans (congrArg γ interval_one.symm)
  · exact γ.source.symm.trans (congrArg γ interval_zero.symm)

/-- The ends of the interval lie in the set of its end points. -/
theorem boundary_interval_mem (a : M) : boundary _ 0 (single M interval a) ∈ chainsIn _ {0, 1} 0 := by
  rw [boundary_single_zero, interval_one, interval_zero]
  exact sub_mem (single_mem M (by rintro _ ⟨_, rfl⟩; exact Or.inr rfl) a)
    (single_mem M (by rintro _ ⟨_, rfl⟩; exact Or.inl rfl) a)

variable {M}

/-- The coefficient of a chain of points of the interval at the second end point. -/
noncomputable def coeffOne : Chain (constant unitInterval M) 0 →ₗ[R] M :=
  DFinsupp.lapply (.const _ 1)

/-- The coefficient of a point of the interval. -/
theorem coeffOne_single [DecidableEq unitInterval] (x : unitInterval) (a : M) :
    coeffOne (single M (.const _ x) a) = if x = 1 then a else 0 := by
  classical
  change (DFinsupp.single (.const _ x) a : Chain (constant unitInterval M) 0) (.const _ 1) = _
  split_ifs with h
  · subst h
    exact DFinsupp.single_eq_same
  · exact DFinsupp.single_eq_of_ne fun e =>
      h (DFunLike.congr_fun e (stdSimplex.vertex (S := ℝ) (0 : Fin 1))).symm

/-- The boundary of a chain of the end points is zero. -/
theorem boundary_eq_zero {c : Chain (constant unitInterval M) 1} (hc : c ∈ chainsIn _ {0, 1} 1) :
    boundary _ 0 c = 0 := by
  classical
  rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => (boundary_single_zero M σ (c σ)).trans ?_
  rw [apply_one_eq_apply_zero (hc σ (DFinsupp.mem_support_iff.1 hσ)), sub_self]

/-- The multiple of the interval by a coefficient is a boundary, up to a chain of the end points,
only for the coefficient zero. -/
theorem eq_zero_of_boundary_sub_mem {a : M} {d : Chain (constant unitInterval M) 2}
    (h : boundary _ 1 d - single M interval a ∈ chainsIn _ {0, 1} 1) : a = 0 := by
  classical
  have h0 := congrArg coeffOne (boundary_eq_zero h)
  have hd : boundary (constant unitInterval M) 0 (boundary _ 1 d) = 0 :=
    LinearMap.congr_fun (boundary_comp_boundary _ 0) d
  rw [map_sub, hd, boundary_single_zero, interval_one, interval_zero, zero_sub, map_neg, map_sub,
    coeffOne_single, coeffOne_single] at h0
  simpa using h0

/-- The cone from the first end point of the interval on a point. -/
theorem cone_const_apply {hb : StarConvex ℝ ((0 : unitInterval) : ℝ) (Set.Icc 0 1)} (x : unitInterval)
    (t : stdSimplex ℝ (Fin 2)) :
    (cone (0 : unitInterval) hb (.const (stdSimplex ℝ (Fin 1)) x) t : ℝ) = t 1 * x := by
  obtain ⟨y, hy⟩ := exists_eq_mul t
  have ht := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two, ← eq_sub_iff_add_eq'] at ht
  rw [cone_apply hb _ t y hy, ht]
  simp

/-- The cone from the first end point on a chain of the end points is a multiple of the interval, up
to a chain of the end points. -/
theorem coneChain_sub_mem {hb : StarConvex ℝ ((0 : unitInterval) : ℝ) (Set.Icc 0 1)}
    {c : Chain (constant unitInterval M) 0} (hc : c ∈ chainsIn _ {0, 1} 0) :
    coneChain M hb 0 c - single M interval (coeffOne c) ∈ chainsIn _ {0, 1} 1 := by
  classical
  have hf (x : unitInterval) (hx : x ∈ ({0, 1} : Set unitInterval)) (a : M) :
      (coneChain M hb 0 - single M interval ∘ₗ coeffOne) (single M (.const _ x) a) ∈
        chainsIn _ {0, 1} 1 := by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, coneChain_single, coeffOne_single]
    rcases hx with rfl | rfl
    · rw [if_neg zero_ne_one, map_zero, sub_zero]
      refine single_mem M ?_ a
      rintro _ ⟨t, rfl⟩
      exact Or.inl (Subtype.ext ((cone_const_apply 0 t).trans (mul_zero _)))
    · have h : cone (0 : unitInterval) hb (.const _ 1) = interval := ContinuousMap.ext fun t =>
        Subtype.ext ((cone_const_apply 1 t).trans (mul_one _))
      rw [if_pos rfl, h, sub_self]
      exact zero_mem _
  change (coneChain M hb 0 - single M interval ∘ₗ coeffOne) c ∈ _
  rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  obtain ⟨x, rfl⟩ : ∃ x, σ = .const _ x := ⟨_, eq_const σ⟩
  exact hf x (hc _ (DFinsupp.mem_support_iff.1 hσ) ⟨stdSimplex.vertex 0, rfl⟩) _

/-- Every cycle of the interval relative to its end points is a multiple of the interval, up to a
boundary and a chain of the end points. -/
theorem exists_boundary_sub_mem {c : Chain (constant unitInterval M) 1}
    (hc : boundary _ 0 c ∈ chainsIn _ {0, 1} 0) :
    ∃ d, boundary _ 1 d - (c - single M interval (coeffOne (boundary _ 0 c))) ∈ chainsIn _ {0, 1} 1 := by
  have hb : StarConvex ℝ ((0 : unitInterval) : ℝ) (Set.Icc 0 1) :=
    (convex_Icc 0 1).starConvex (0 : unitInterval).2
  refine ⟨coneChain M hb 1 c, ?_⟩
  rw [boundary_coneChain_succ, sub_sub_sub_cancel_left, ← neg_sub]
  exact neg_mem (coneChain_sub_mem hc)

end Published2.LocalCoefficients.Constant
