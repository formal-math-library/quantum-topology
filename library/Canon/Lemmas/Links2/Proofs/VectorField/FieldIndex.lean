import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainDegree
import Canon.Lemmas.Links2.VectorField.IndexInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Field

/-!
# The index of a field in space

The proofs define the index of a field of `ℝ³` at a point by the degrees of the field on all small
tetrahedra around the point.  It is the official index whenever the field has one, that is, for all
fields that are continuous near the point and have no other zeros there.

## Main results

* `Published2.Links.VectorField.fieldIndex_eq_of_hasIndexAt`: a field with official index `k` has
  index `k` in the proofs.
* `Published2.Links.VectorField.fieldIndex_eq_index`: the two indices agree for every field that is
  continuous near the point and has no other zeros there.
-/

open Set Metric Topology
open Published2.SingularHomology Published2.Links.SingularHomology Published2.Links.EuclideanDegree
open Canon.FieldDegree AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Published2.Links.VectorField

open Published2.VectorField (HasIndexAt hasIndexAt_iff_localDegree)

variable {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
  {k : ℤ}

/-- The small tetrahedron of the proofs around a point, as a singular simplex. -/
def tetrahedronMap (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    C(stdSimplex ℝ (Fin 4), EuclideanSpace ℝ (Fin 3)) :=
  (⟨fun x => p + r • x, by fun_prop⟩ : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3))).comp
    (Canon.straightSimplex tetrahedronVertices)

/-- The small tetrahedra of the proofs are positively oriented. -/
theorem isPositiveSimplex_tetrahedronMap (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsPositiveSimplex (OpenPartialHomeomorph.refl _) p (tetrahedronMap p r) := by
  have h (t : stdSimplex ℝ (Fin 4)) : ∑ i, t i • (p + r • tetrahedronVertices i) =
      tetrahedronMap p r t := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul,
      smul_comm _ r, ← Finset.smul_sum, ← Canon.straightSimplex_apply]
    rfl
  refine ⟨fun i => p + r • tetrahedronVertices i, stdSimplex.barycenter,
    fun t => ⟨trivial, (h t).symm⟩, ?_, trivial, barycenter_pos, ?_⟩
  · simp [Matrix.det_fin_three, tetrahedronVertices]
    ring_nf
    positivity
  · rw [h]
    change p = p + r • Canon.straightSimplex tetrahedronVertices stdSimplex.barycenter
    rw [straightSimplex_tetrahedronVertices_barycenter, smul_zero, add_zero]

/-- A field with official index `k` at a point has index `k` there in the proofs. -/
theorem fieldIndex_eq_of_hasIndexAt (h : HasIndexAt g p k) : fieldIndex g p = k := by
  obtain ⟨U, hU, hg, h0⟩ := h.exists_mem_nhds
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  have hr : 0 < R / 6 := by positivity
  have hc : ContinuousOn g (closedBall p R) := hg.mono hRU
  have hm := tetrahedronAt_mem p hr.le
  rw [mul_div_cancel₀ R (by norm_num)] at hm
  have hτ (t : stdSimplex ℝ (Fin 4)) : tetrahedronMap p (R / 6) t ∈ closedBall p R := by
    have h1 := mem_closedBall_zero_iff.1 (Canon.straightSimplex_mem (convex_closedBall _ _)
      (fun i => mem_closedBall_zero_iff.2 (norm_tetrahedronVertices_le i)) t)
    change dist (p + (R / 6) • Canon.straightSimplex tetrahedronVertices t) p ≤ R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  let w : C(stdSimplex ℝ (Fin 4), EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun t => g (tetrahedronMap p (R / 6) t), hc.comp_continuous (map_continuous _) hτ⟩
  obtain ⟨hw, hk⟩ := hasIndexAt_iff_localDegree (v := g) (w := w)
    (isPositiveSimplex_tetrahedronMap p hr) (fun _ => rfl) fun t ht => h0 _ (hRU (hτ t)) ht
  have e : fieldPush g 3 (tetrahedronAt p (R / 6)) = Canon.SingularSimplex.toChain w := by
    rw [tetrahedronAt, tetrahedron, Canon.pushChain_toChain, fieldPush, Canon.evalChain_toChain]
    exact dif_pos w.continuous
  have hw' : intEquiv _ 3 (Canon.SingularSimplex.toChain w) ∈ relativeCycles ℤ {0}ᶜ 3 := by
    rw [intEquiv_toChain]
    exact hw
  rw [← Canon.FieldDegree.fieldIndex_eq hc
      (fun x hx hne h => hne (h0 x (hRU hx) h)) hr (mul_div_cancel₀ R (by norm_num)).le,
    ← (hk k).1 h, fieldDegree, ← singularBoundary_fieldPush hc hm, e,
    Canon.FieldDegree.sphereDegree_eq (Canon.isCycleAway_succ.1 (isCycleAway_iff.2 hw')) rfl,
    (chainDegree_eq 0 _).1 hw']
  congr 2
  exact intEquiv_toChain w

/-- **The index of a field in space**: the index of the proofs is the official index, for every
field that is continuous near the point and has no other zeros there. -/
theorem fieldIndex_eq_index (hg : ∀ᶠ q in 𝓝 p, ContinuousAt g q) (h0 : ∀ᶠ q in 𝓝[≠] p, g q ≠ 0) :
    fieldIndex g p = Published2.VectorField.index 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g p := by
  obtain ⟨k, hk⟩ := Published2.VectorField.exists_hasIndexAt hg h0
  rw [fieldIndex_eq_of_hasIndexAt hk, Published2.VectorField.index_eq hk]

end Published2.Links.VectorField
