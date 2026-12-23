/-
The Christoffel symbols and the Ricci tensor of a metric in index notation.
-/
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Global.SmoothChart
import Canon.Lemmas.Riemannian.Surgery.Compactness.InitialBound

/-!
# Christoffel symbols and Ricci tensor in index notation

The proofs about Ricci flow compute with the components of a metric `g` in coordinates on `ℝⁿ`.
Their Christoffel symbols are the components of the official ones, `Riemannian.christoffel`, and
their Ricci tensor has the components of the official one: `Riemannian.ricci` for a metric in
coordinates and `Riemannian.ricciTensor` for a metric on a manifold.

## Main definitions

* `Published2.Links.Riemannian.openMetric hg`: a metric in coordinates on an open set `U`, as a
  Riemannian metric of the manifold `U`.

## Main results

* `Published2.Links.Riemannian.gammaJetMap_eq_christoffel`: `Riemannian.Coord.gammaJetMap` gives the
  official Christoffel symbols.
* `Published2.Links.Riemannian.ric_eq_ricci`, `Published2.Links.Riemannian.ricci_eq_sum_ric`: the
  numbers `Riemannian.Coord.ric` are the components of the official Ricci tensor in coordinates.
* `Published2.Links.Riemannian.ricciTensor_eq_sum_ricComp`: in every chart of a Riemannian manifold
  the numbers `Riemannian.Coord.ricComp` are the components of the official Ricci tensor.
* `Published2.Links.Riemannian.ricciTensor_openMetric`: so they are for every metric in coordinates
  on an open set, which makes the open set a Riemannian manifold.
-/

open scoped Manifold ContDiff Topology Matrix
open Bundle Set
open Riemannian Riemannian.Coord
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

noncomputable section

namespace Published2.Links.Riemannian

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-! ### Christoffel symbols -/

/-- The matrix of a bilinear form on `ℝⁿ`, applied to the coordinates of a vector. -/
theorem vecMul_bilin (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (x : Space n) (l : Fin n) :
    (x.ofLp ᵥ* Matrix.of fun i j => B (vec i) (vec j)) l = B x (vec l) := by
  rw [bilin_eq_sum B x (vec l)]
  rfl

/-- A bilinear form on `ℝⁿ` is invertible exactly when its matrix is. -/
theorem isInvertible_iff_isUnit (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    B.IsInvertible ↔ IsUnit (Matrix.of fun i j => B (vec i) (vec j)) := by
  have hB (x : Space n) :
      B x = 0 ↔ x.ofLp ᵥ* (Matrix.of fun i j => B (vec i) (vec j)) = 0 := by
    constructor
    · intro hx
      funext l
      rw [vecMul_bilin, hx]
      rfl
    · intro hx
      ext z
      rw [← sum_smul_vec z, map_sum]
      exact Finset.sum_eq_zero fun l _ => by rw [map_smul, ← vecMul_bilin, hx]; simp
  rw [← Matrix.vecMul_injective_iff_isUnit]
  constructor
  · rintro ⟨e, he⟩ v w hvw
    have h0 : WithLp.toLp 2 (v - w) = 0 := by
      have h := (hB (WithLp.toLp 2 (v - w))).2 (by simpa [Matrix.sub_vecMul, sub_eq_zero] using hvw)
      rw [← he] at h
      exact e.injective (h.trans (map_zero e).symm)
    simpa [sub_eq_zero] using congrArg WithLp.ofLp h0
  · intro h
    have hinj : Function.Injective (B : Space n →ₗ[ℝ] Space n →L[ℝ] ℝ) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have := h (((hB u).1 hu).trans (Matrix.zero_vecMul _).symm)
      exact WithLp.ofLp_injective 2 this
    have hfin : Module.finrank ℝ (Space n) = Module.finrank ℝ (Space n →L[ℝ] ℝ) := by
      have e : (Space n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Space n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
      rw [← e.finrank_eq]
      exact (Subspace.dual_finrank_eq).symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hfin).toContinuousLinearEquiv, rfl⟩

/-- The vector that a bilinear form on `ℝⁿ` pairs to a given linear form has as coordinates those of
the linear form times the inverse matrix.  Both sides are `0` if the bilinear form is degenerate. -/
theorem inverse_apply_eq_sum (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (φ : Space n →L[ℝ] ℝ) (k : Fin n) :
    ContinuousLinearMap.inverse B φ k =
      ∑ l, (Matrix.of fun i j => B (vec i) (vec j))⁻¹ l k * φ (vec l) := by
  by_cases hB : B.IsInvertible
  · have hu := (isInvertible_iff_isUnit B).1 hB
    have h : (ContinuousLinearMap.inverse B φ).ofLp ᵥ* (Matrix.of fun i j => B (vec i) (vec j)) =
        fun l => φ (vec l) := by
      funext l
      rw [vecMul_bilin, hB.self_apply_inverse]
    have h' := congrArg (fun v => (v ᵥ* (Matrix.of fun i j => B (vec i) (vec j))⁻¹) k) h
    simp only [Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.vecMul_one] at h'
    rw [h', Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hB, Matrix.nonsing_inv_apply_not_isUnit]
    · simp
    · rwa [← Matrix.isUnit_iff_isUnit_det, ← isInvertible_iff_isUnit]

/-- **Christoffel symbols.**  The expression `Riemannian.Coord.gammaJetMap` in the inverse matrix of
a metric and in its derivative has as values the components of the official Christoffel symbols, for
every field `g` of bilinear forms and every point. -/
theorem gammaJetMap_eq_christoffel (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (k i j : Fin n) :
    gammaJetMap n (ginvVal g y) (fderiv ℝ g y) k i j = christoffel g y (vec i) (vec j) k := by
  rw [christoffel, inverse_apply_eq_sum]
  simp only [christoffelLower_eq]
  rfl

/-- Every value of `Riemannian.Coord.gammaJetMap` at an invertible matrix `W` and a trilinear form
`P` is an official Christoffel symbol: that of a field of bilinear forms with the matrix `W⁻¹` and
the derivative `P` at the origin. -/
theorem exists_christoffel_eq_gammaJetMap {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (P : Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ∃ g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ, gram g 0 = W⁻¹ ∧ fderiv ℝ g 0 = P ∧
      ∀ k i j, gammaJetMap n W P k i j = christoffel g 0 (vec i) (vec j) k := by
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := ∑ a, ∑ b, W⁻¹ a b •
    (EuclideanSpace.proj a : Space n →L[ℝ] ℝ).smulRight (EuclideanSpace.proj b : Space n →L[ℝ] ℝ)
  have hB : gram (fun z => B + P z) 0 = W⁻¹ := by
    ext i j
    simp [gram, B, vec]
  have hP : fderiv ℝ (fun z => B + P z) 0 = P := by
    rw [fderiv_const_add]
    exact P.fderiv
  refine ⟨fun z => B + P z, hB, hP, fun k i j => ?_⟩
  have hW' : ginvVal (fun z => B + P z) 0 = W := by
    funext a b
    rw [ginvVal, ginv, hB, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hW)]
  rw [← gammaJetMap_eq_christoffel, hP, hW']

/-! ### The Ricci tensor in coordinates -/

/-- **The Ricci tensor in coordinates.**  The number `Riemannian.Coord.ric g j k y` is the value of
the official Ricci tensor of `g` at `y` on the basis vectors `e_j` and `e_k`. -/
theorem ric_eq_ricci (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (j k : Fin n) (y : Space n) :
    ric g j k y = ricci g y (vec j) (vec k) :=
  rfl

/-- The official Ricci tensor of a metric in coordinates is bilinear with the components
`Riemannian.Coord.ric`. -/
theorem ricci_eq_sum_ric (hg : IsMetricOn g U) (hy : y ∈ U) (v w : Space n) :
    ricci g y v w = ∑ j, ∑ k, v j * w k * ric g j k y :=
  Coord.ricci_eq_sum_ric hg hy v w

/-! ### The Ricci tensor of a manifold -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- In a chart `e` the numbers `Riemannian.Coord.ricComp` are the values of the official Ricci
tensor of the manifold on the coordinate vectors `∂_i = d(e⁻¹) e_i`. -/
theorem ricComp_eq_ricciTensor (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hy : y ∈ e.target)
    (a : Fin 2 → Fin n) :
    ricComp (chartMetric G.inner e) a y =
      ricciTensor G (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y (vec (a 0)))
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (vec (a 1))) :=
  (ricciTensor_mfderiv_symm G he hy _ _).symm

/-- **The Ricci tensor of a manifold.**  In every chart `e` the official Ricci tensor has the
components `Riemannian.Coord.ricComp`: this is its value on the tangent vectors with the coordinates
`v` and `w`. -/
theorem ricciTensor_eq_sum_ricComp (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hy : y ∈ e.target)
    (v w : Space n) :
    ricciTensor G (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y w) =
      ∑ i, ∑ j, v i * w j * ricComp (chartMetric G.inner e) ![i, j] y := by
  rw [ricciTensor_mfderiv_symm G he hy]
  exact Coord.ricci_eq_sum_ric (isMetricOn_chartMetric_of_mem_maximalAtlas G he) hy _ _

end Manifold

/-! ### Open subsets of `ℝⁿ` -/

/-- The open set on which a metric in coordinates lives, as a manifold. -/
abbrev openSet (hg : IsMetricOn g U) : TopologicalSpace.Opens (Space n) := ⟨U, hg.isOpen⟩

/-- The charts of an open subset of `ℝⁿ` are the inclusion. -/
theorem chart_apply (hg : IsMetricOn g U) {e : OpenPartialHomeomorph (openSet hg) (Space n)}
    (he : e ∈ atlas (Space n) (openSet hg)) (x : openSet hg) : e x = x.1 := by
  obtain ⟨z, rfl⟩ := TopologicalSpace.Opens.chart_eq ⟨x⟩ he
  rfl

/-- The charts of an open subset `U` of `ℝⁿ` have values in `U`. -/
theorem chart_target_subset (hg : IsMetricOn g U) {e : OpenPartialHomeomorph (openSet hg) (Space n)}
    (he : e ∈ atlas (Space n) (openSet hg)) : e.target ⊆ U := fun y hy => by
  rw [← e.right_inv hy, chart_apply hg he]
  exact (e.symm y).2

/-- A metric in coordinates on an open set is one in each of its charts. -/
theorem isLocalMetric_openSet (hg : IsMetricOn g U) :
    LocalModels.IsLocalMetric (X := openSet hg) fun _ => g where
  contDiffOn e he := hg.contDiffOn.mono (chart_target_subset hg he)
  symm _ _ y _ := hg.symm y
  pos e he y hy := hg.pos y (chart_target_subset hg he hy)
  compat e he e' he' x hx hx' u v := by
    have h : (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
      rw [Function.comp_apply, chart_apply hg he', ← chart_apply hg he, e.right_inv hz, id]
    rw [h.fderiv_eq, fderiv_id, chart_apply hg he, chart_apply hg he']
    rfl

/-- A metric in coordinates on an open set `U` of `ℝⁿ`, as a Riemannian metric of the manifold `U`.
-/
def openMetric (hg : IsMetricOn g U) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : openSet hg => TangentSpace (𝓡 n) x) :=
  LocalModels.metric (isLocalMetric_openSet hg)

/-- The inner product of the Riemannian manifold `U` is the given one. -/
theorem openMetric_inner (hg : IsMetricOn g U) (x : openSet hg) (v w : Space n) :
    (openMetric hg).inner x v w = g x v w :=
  rfl

/-- **The Ricci tensor of an open set.**  For every metric in coordinates on an open set `U` the
numbers `Riemannian.Coord.ricComp` are the components of the official Ricci tensor of the Riemannian
manifold `U`. -/
theorem ricciTensor_openMetric (hg : IsMetricOn g U) (x : openSet hg) (v w : Space n) :
    ricciTensor (openMetric hg) x v w = ∑ i, ∑ j, v i * w j * ricComp g ![i, j] x := by
  set c := chartAt (Space n) x
  have hc : c ∈ atlas (Space n) (openSet hg) := chart_mem_atlas _ x
  have hx : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have h : chartMetric (openMetric hg).inner c =ᶠ[𝓝 (c x)] g :=
    Filter.eventually_of_mem (c.open_target.mem_nhds hx) fun _ hz =>
      (isLocalMetric_openSet hg).chartMetric_metric hc hz
  calc ricciTensor (openMetric hg) x v w
      = ricci g (c x) v w := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
        congrArg (fun z : Space n => z i) (LocalModels.curvature_congr h (vec i) v w)
    _ = ricci g x v w := by rw [chart_apply hg hc]
    _ = _ := Coord.ricci_eq_sum_ric hg x.2 v w

end Published2.Links.Riemannian

end
