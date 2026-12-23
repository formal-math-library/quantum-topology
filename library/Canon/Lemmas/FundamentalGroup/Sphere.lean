/-
Spheres of dimension at least two are simply connected.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible

/-!
# Spheres of dimension at least two are simply connected

The unit sphere of a real inner product space of dimension at least three is simply connected.
The proof covers the sphere by the complements of two antipodal points; each is homeomorphic,
by stereographic projection, to a hyperplane, and their intersection corresponds to a
punctured hyperplane, which is path-connected.

## Main results

* `Metric.simplyConnectedSpace_sphere_of_one_lt_rank_orthogonal`: the covering argument, for a
  unit vector `v` whose orthogonal complement has dimension at least two.
* `Metric.simplyConnectedSpace_sphere`: the unit sphere of a real inner product space of
  dimension greater than two is simply connected.
* `EuclideanSpace.simplyConnectedSpace_sphere`: the unit sphere `S^n` in
  `EuclideanSpace ℝ (Fin (n + 1))` is simply connected for `2 ≤ n`.
-/

open Set Metric Module

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit sphere is simply connected as soon as some unit vector has an orthogonal
complement of dimension at least two. -/
theorem simplyConnectedSpace_sphere_of_one_lt_rank_orthogonal (v : sphere (0 : E) 1)
    (h : 1 < Module.rank ℝ (ℝ ∙ (v : E))ᗮ) : SimplyConnectedSpace (sphere (0 : E) 1) := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hv' : ‖((-v : sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere (-v)
  have hne : v ≠ -v := by
    intro hvv
    have h1 : (v : E) = -(v : E) := by
      have := congrArg (Subtype.val) hvv
      simpa using this
    have h2 : (v : E) = 0 := by
      have : (2 : ℝ) • (v : E) = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
      simpa using this
    rw [h2] at hv
    simp at hv
  -- the two charts
  have simp_conn : ∀ (u : sphere (0 : E) 1),
      IsSimplyConnected (stereographic (norm_eq_of_mem_sphere u)).source := by
    intro u
    let e := (stereographic (norm_eq_of_mem_sphere u)).toHomeomorphSourceTarget
    have ht : (stereographic (norm_eq_of_mem_sphere u)).target = univ := rfl
    have hsc : SimplyConnectedSpace (stereographic (norm_eq_of_mem_sphere u)).target := by
      rw [ht]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hU : IsSimplyConnected ({v}ᶜ : Set (sphere (0 : E) 1)) := simp_conn v
  have hV : IsSimplyConnected ({-v}ᶜ : Set (sphere (0 : E) 1)) := simp_conn (-v)
  refine SimplyConnectedSpace.of_isOpen_union (U := {v}ᶜ) (V := {-v}ᶜ)
    isOpen_compl_singleton isOpen_compl_singleton ?_ hU hV ?_
  · ext x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_contra hx
    rw [not_or, not_not, not_not] at hx
    exact hne (hx.1.symm.trans hx.2)
  · -- the intersection is the image of a punctured hyperplane
    set φ := stereographic hv with hφ
    have hsrc : φ.source = {v}ᶜ := rfl
    have htgt : φ.target = univ := rfl
    have h0 : φ (-v) = 0 := stereographic_apply_neg v
    have hmem : (-v : sphere (0 : E) 1) ∈ φ.source := by
      rw [hsrc]; exact fun hh => hne hh.symm
    have himg : ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)) = φ.symm '' {0}ᶜ := by
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        have hxs : x ∈ φ.source := hx1
        refine ⟨φ x, ?_, φ.left_inv hxs⟩
        intro hx0
        apply hx2
        have : φ.symm (φ x) = φ.symm (φ (-v)) := by rw [h0]; exact congrArg _ hx0
        rwa [φ.left_inv hxs, φ.left_inv hmem] at this
      · rintro ⟨w, hw, rfl⟩
        have hwt : w ∈ φ.target := by rw [htgt]; trivial
        refine ⟨φ.map_target hwt, ?_⟩
        intro hx
        apply hw
        have : φ (φ.symm w) = φ (-v) := congrArg _ hx
        rwa [φ.right_inv hwt, h0] at this
    rw [himg]
    refine (isPathConnected_compl_singleton_of_one_lt_rank h 0).image' ?_
    exact φ.continuousOn_symm.mono (by rw [htgt]; exact subset_univ _)

/-- The unit sphere of a real inner product space of dimension greater than two is simply
connected. -/
theorem simplyConnectedSpace_sphere (h : 2 < Module.rank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have hnt : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact lt_trans (by norm_num) h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let v : sphere (0 : E) 1 := ⟨(‖x‖⁻¹ : ℝ) • x, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
  refine simplyConnectedSpace_sphere_of_one_lt_rank_orthogonal v ?_
  -- the orthogonal complement of a line has codimension at most one
  have hcompl : IsCompl (ℝ ∙ (v : E)) (ℝ ∙ (v : E))ᗮ :=
    Submodule.isCompl_orthogonal _
  have e : (E ⧸ (ℝ ∙ (v : E))) ≃ₗ[ℝ] (ℝ ∙ (v : E))ᗮ :=
    Submodule.quotientEquivOfIsCompl _ _ hcompl
  have hsum := Submodule.rank_quotient_add_rank (ℝ ∙ (v : E))
  rw [e.rank_eq] at hsum
  have hle : Module.rank ℝ (ℝ ∙ (v : E)) ≤ 1 := by
    have := rank_span_le (R := ℝ) ({(v : E)} : Set E)
    simpa using this
  by_contra hcon
  rw [not_lt] at hcon
  have : Module.rank ℝ E ≤ 1 + 1 := by
    rw [← hsum]
    exact add_le_add hcon hle
  rw [one_add_one_eq_two] at this
  exact absurd h (not_lt.2 this)

end Metric

namespace EuclideanSpace

/-- The unit sphere `S^n` in `EuclideanSpace ℝ (Fin (n + 1))` is simply connected for `2 ≤ n`;
in particular the fundamental groups of `S^2` and `S^3` are trivial. -/
theorem simplyConnectedSpace_sphere {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  apply Metric.simplyConnectedSpace_sphere
  rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis]
  simp only [Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_of_le hn

end EuclideanSpace
