/-
Embedded cubes of an oriented manifold are positive up to a reflection.
-/
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Positive cubes

An embedded cube in an oriented manifold has an orientation sign `ε`, decided on a simplex around
its centre: composed with a linear map into a small cube it is positive as soon as the
determinant has the sign `ε`.  So every embedded cube becomes positive on shrinking, perhaps after
a reflection.

## Main results

* `HandleCalculus.LineField.exists_sign_isPositiveCube`: the sign.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Topology
open Canon Canon.GluingSpines

namespace HandleCalculus.LineField

/-- The barycentric coordinates of the simplex of `ℝ⁴` with faces `x i = -1/4` and
`∑ x i = 1/4`. -/
def simplexCoord : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 5 → ℝ) :=
  let π : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  ((4 / 5 : ℝ) • LinearMap.pi ![π 0, π 1, π 2, π 3, -(π 0 + π 1 + π 2 + π 3)]).toAffineMap +
    AffineMap.const ℝ (Fin 4 → ℝ) fun _ : Fin 5 => (1 / 5 : ℝ)

/-- The inverse coordinates. -/
def simplexPoint : (Fin 5 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  let π : Fin 5 → (Fin 5 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  ((5 / 4 : ℝ) • LinearMap.pi ![π 0, π 1, π 2, π 3]).toAffineMap +
    AffineMap.const ℝ (Fin 5 → ℝ) fun _ : Fin 4 => (-(1 / 4) : ℝ)

/-- The values of the coordinates. -/
theorem simplexCoord_apply (x : Fin 4 → ℝ) : simplexCoord x =
    ![4 / 5 * x 0 + 1 / 5, 4 / 5 * x 1 + 1 / 5, 4 / 5 * x 2 + 1 / 5, 4 / 5 * x 3 + 1 / 5,
      -(4 / 5) * (x 0 + x 1 + x 2 + x 3) + 1 / 5] := by
  ext j
  fin_cases j <;> simp [simplexCoord]
  ring

/-- The values of the inverse coordinates. -/
theorem simplexPoint_apply (y : Fin 5 → ℝ) (i : Fin 4) :
    simplexPoint y i = 5 / 4 * y i.castSucc - 1 / 4 := by
  fin_cases i <;> simp [simplexPoint] <;> ring

/-- The coordinates have sum `1` and are inverted by `simplexPoint`. -/
theorem simplexCoord_spec (x : Fin 4 → ℝ) :
    ∑ j, simplexCoord x j = 1 ∧ simplexPoint (simplexCoord x) = x := by
  refine ⟨?_, funext fun i => ?_⟩
  · simp [simplexCoord_apply, Fin.sum_univ_five]
    ring
  · rw [simplexPoint_apply, simplexCoord_apply]
    fin_cases i <;> simp <;> ring

/-- Points with coordinates of sum `1` come back. -/
theorem simplexCoord_simplexPoint {y : Fin 5 → ℝ} (hy : ∑ j, y j = 1) :
    simplexCoord (simplexPoint y) = y := by
  ext j
  rw [Fin.sum_univ_five] at hy
  rw [simplexCoord_apply]
  fin_cases j <;> simp [simplexPoint_apply] <;> linarith

/-- In the standard four-simplex the faces disjoint from a vertex that span a face with it are
those of the opposite tetrahedron. -/
theorem link_stdSimplex_four_aux : ∀ (k : Fin 5) (u : Finset (Fin 5)),
    (∃ w : Finset (Fin 4), w.Nonempty ∧ w.image k.succAbove = u) ↔
      u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by
  decide

/-- The standard four-simplex is a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex_four :
    (SimplicialComplex.stdSimplex 4).IsCombinatorialManifoldWithBoundary 4 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [SimplicialComplex.stdSimplex, link_single_onFinsupp ⊤
    ((⊤ : PreAbstractSimplicialComplex (Fin 4)).map k.succAbove) k (link_stdSimplex_four_aux k)]
  exact Or.inr (nonempty_plEquiv_onFinsupp_map ⊤ (Fin.succAbove_right_injective (p := k)))

/-- The standard four-simplex in coordinates is a manifold in which a point lies exactly when it
has nonnegative coordinates of sum one. -/
theorem exists_manifold_simplex : ∃ K : SimplicialComplex ℝ (Fin 5 → ℝ),
    K.IsCombinatorialManifoldWithBoundary 4 ∧
      ∀ y, y ∈ K.space ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 := by
  classical
  let c : (Fin 5 →₀ ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 5)
  refine ⟨(SimplicialComplex.stdSimplex 4).imageOfInjOn c.toLinearMap c.injective.injOn,
    isCombinatorialManifoldWithBoundary_stdSimplex_four.imageOfInjOn _ c.injective,
    fun y => ?_⟩
  rw [space_imageOfInjOn]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact sum_eq_one_of_mem_space_onFinsupp hz
  · rintro ⟨h0, h1⟩
    refine ⟨c.symm y, (mem_space_onFinsupp _ _).2 ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_, ?_⟩,
      c.apply_symm_apply y⟩
    · intro j; simpa [c] using h0 j
    · simpa [c] using h1
    · intro j hj; exact absurd (Finset.mem_univ j) hj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}

/-- **The sign of an embedded cube.**  An embedded cube in an oriented manifold composed with a
linear map into a small cube is positive when the determinant has the sign of the cube. -/
theorem exists_sign_isPositiveCube (hW : W.IsCombinatorialManifoldWithBoundary 4)
    {g : (Fin 4 → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hgW : g '' Icc (-1) 1 ⊆ W.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ δ > 0, ∀ A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ,
      MapsTo A (Icc (-1) 1) (closedBall 0 δ) → 0 < ε * LinearMap.det A →
        ω.IsPositiveCube (g ∘ A) := by
  classical
  obtain ⟨S, hS, hSspace⟩ := exists_manifold_simplex
  let Δ : Set (Fin 4 → ℝ) := simplexPoint '' S.space
  have hbij : BijOn simplexCoord Δ S.space := by
    refine ⟨?_, fun x _ y _ h => ?_, fun y hy => ⟨_, mem_image_of_mem _ hy,
      simplexCoord_simplexPoint ((hSspace y).1 hy).2⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      rwa [simplexCoord_simplexPoint ((hSspace y).1 hy).2]
    · rw [← (simplexCoord_spec x).2, h, (simplexCoord_spec y).2]
  have hmem : ∀ x, x ∈ Δ ↔ ∀ j, 0 ≤ simplexCoord x j := fun x =>
    ⟨fun hx => ((hSspace _).1 (hbij.mapsTo hx)).1, fun h => ⟨simplexCoord x,
      (hSspace _).2 ⟨h, (simplexCoord_spec x).1⟩, (simplexCoord_spec x).2⟩⟩
  obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_image (f := simplexPoint) ⟨S, hS.1, rfl⟩
    (isPiecewiseAffineOn_continuousAffineMap
      ⟨simplexPoint, simplexPoint.continuous_of_finiteDimensional⟩ _)
  have hPm : P.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn hS hP
      ⟨isPiecewiseAffineOn_continuousAffineMap
        ⟨simplexCoord, simplexCoord.continuous_of_finiteDimensional⟩ _, hPs ▸ hbij⟩
  have hcube : Δ ⊆ Icc (-1 : Fin 4 → ℝ) 1 := fun x hx => by
    have h := (hmem x).1 hx
    rw [simplexCoord_apply] at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp at h0 h1 h2 h3 h4
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  have hball : closedBall (0 : Fin 4 → ℝ) (1 / 16) ⊆ Δ := fun x hx => by
    refine (hmem x).2 ?_
    have h : ∀ i, |x i| ≤ 1 / 16 := fun i =>
      (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
    intro j
    rw [simplexCoord_apply]
    have := abs_le.1 (h 0)
    have := abs_le.1 (h 1)
    have := abs_le.1 (h 2)
    have := abs_le.1 (h 3)
    fin_cases j <;> simp <;> linarith
  have hgP : IsPiecewiseAffineOn g P.space := hPs ▸
    (Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg).mono hcube
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image (f := g) ⟨P, hP, rfl⟩ hgP
  have hconn : IsConnected P.space := hPs ▸ (IsConnected.image
    (s := S.space) ⟨⟨fun _ => 1 / 5, (hSspace _).2 ⟨fun _ => by norm_num, by simp⟩⟩,
      (convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => (hSspace _).2
        ⟨fun j => add_nonneg (mul_nonneg ha.le (((hSspace x).1 hx).1 j))
            (mul_nonneg hb.le (((hSspace y).1 hy).1 j)), by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, ((hSspace x).1 hx).2,
            ((hSspace y).1 hy).2, hab]⟩).isPreconnected⟩
    _ simplexPoint.continuous_of_finiteDimensional.continuousOn)
  have hcard : ∀ s ∈ P.faces, s.card ≤ 3 + 2 := fun _ hs =>
    card_le_of_isCombinatorialManifoldWithBoundary hPm hs
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign (m := 3) hP hW.1 hcard
    (fun _ hs => card_le_of_isCombinatorialManifoldWithBoundary hW hs) (euclideanOrientation P) ω
    hPm hconn subset_rfl hQ
    (hQs.symm ▸ (image_mono (hPs.subset.trans hcube)).trans hgW) (g := g)
    ⟨hgP, hQs.symm ▸ (hg.1.mono (hPs.subset.trans hcube)).bijOn_image⟩
  refine ⟨ε, hε, 1 / 16, by norm_num, fun A hA hdet => ?_⟩
  have hAcube : MapsTo A (Icc (-1) 1) (Icc (-1 : Fin 4 → ℝ) 1) := fun x hx =>
    hcube (hball (hA hx))
  have hAinj : InjOn A.toAffineMap (Icc (-1 : Fin 4 → ℝ) 1) :=
    ((LinearMap.equivOfDetNeZero A fun e => by simp [e] at hdet).injective).injOn
  have hPL : IsPLEmbeddingOn (Icc (-1) 1) (g ∘ A) :=
    Geometry.SimplicialComplex.IsPLEmbeddingOn.comp hg (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A.toAffineMap hAinj) hAcube
  have hcov : simplexUnion W 4 = W.space :=
    simplexUnion_eq_space fun s hs => by
      obtain ⟨t, ht, hst, htc⟩ := exists_topFace hW hs
      obtain ⟨u, hu⟩ : ∃ u : Fin 5 → E, Function.Injective u ∧ Finset.univ.image u = t := by
        let e := t.equivFinOfCardEq htc
        exact ⟨fun i => (e.symm i : E), Subtype.val_injective.comp e.symm.injective,
          Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => (e.symm i).2)
            (by rw [Finset.card_image_of_injective _
                (fun a b h => e.symm.injective (Subtype.ext h)), Finset.card_univ,
              Fintype.card_fin, htc])⟩
      refine ⟨u, ⟨hu.1, hu.2.symm ▸ ht⟩, fun x hx => ?_⟩
      rw [← hu.2] at hst
      simpa using hst hx
  refine ⟨hPL, (exists_cover_iff hW.1 _).2 (hcov ▸ ?_), fun p c hp haff hc => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hgW (mem_image_of_mem g (hAcube hx))
  have hAe : Function.Injective A := (LinearMap.equivOfDetNeZero A fun e => by
    simp [e] at hdet).injective
  by_cases hind : AffineIndependent ℝ p
  swap
  · rw [show standardVolume p = 0 from
      by_contra fun hne => hind (affineIndependent_of_standardVolume_ne_zero hne), zero_mul]
  let q : Fin 5 → Fin 4 → ℝ := fun i => A (p i)
  have hqball : convexHull ℝ (range q) ⊆ P.space := fun y hy => hPs.symm ▸ hball
    (convexHull_min (range_subset_iff.2 fun i => hA (hp i)) (convex_closedBall _ _) hy)
  have hqi : AffineIndependent ℝ q := hind.map' A.toAffineMap hAe
  obtain ⟨t, ht, htc, M, r, hM0, hM1, hMdet, hr, hri, hrt⟩ := exists_common_simplex hP
    hcard hqi (hqball.trans fun y hy => by
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      exact mem_biUnion ht hyt)
  obtain ⟨d, hd⟩ := HandleCalculus.exists_hasSignedVolume (euclideanOrientation P) ht htc hrt
  have hqaff : ∀ w ∈ _root_.stdSimplex ℝ (Fin 5), g (∑ i, w i • q i) = ∑ i, w i • g (q i) :=
    fun w hw => by simpa [q, map_sum] using haff w hw
  obtain ⟨hgr, hrq, hraff⟩ := affineOn_combination hM0 hM1 hr hqaff
  have hsgn := hsign r d (M.det * c) (hrq.trans hqball) hraff hd
    (hasSignedVolume_combination hc hM0 hM1 hgr)
  -- the Euclidean volume has the sign of the rows' determinant
  obtain ⟨u, N, hu, -, hN1, hN, hdN⟩ := id hd
  have hd0 : d ≠ 0 := hd.ne_zero_iff.2 hri
  have hrow : rowsDet r = N.det * rowsDet u := rowsDet_combination u r N hN1 hN
  have hdr : 0 < d * rowsDet r := by
    have hN0 : N.det ≠ 0 := fun e => hd0 (by rw [hdN, e, mul_zero])
    rw [hdN, hrow]
    have := euclideanOrientation_apply hu
    calc (0 : ℝ) < N.det ^ 2 * (((euclideanOrientation P).toFun u : ℝ) * rowsDet u) :=
          mul_pos (sq_pos_of_ne_zero hN0) this
      _ = _ := by ring
  have hrp : rowsDet r = M.det * (LinearMap.det A * standardVolume p) := by
    rw [rowsDet_combination q r M hM1 hr]
    exact congrArg (M.det * ·) (standardVolume_affineMap A.toAffineMap p)
  rw [hrp] at hdr
  refine nonneg_of_mul_nonneg_right (a := (d * M.det) ^ 2 * (ε * LinearMap.det A)) ?_
    (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hd0 hMdet)) hdet)
  calc (0 : ℝ) ≤ ε * (d * (M.det * c)) * (d * (M.det * (LinearMap.det A * standardVolume p))) :=
        mul_nonneg hsgn hdr.le
    _ = _ := by ring

end HandleCalculus.LineField

end
