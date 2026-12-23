import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# The disc with round holes on the first axis

The proofs work with the open region `Canon.BHMVPlanar.planarRegion g` of the plane `ℝ × ℝ`, an
open disc with `g` round holes centred on the first axis.  The official planar surfaces
`GoldmanTuraev.PlanarSurface g` are closed discs with `g` round holes anywhere.  The region is the
interior of one of them, with its orientation.

## Main definitions

* `Published2.Links.PlanarRegion.rowSurface g`: the official surface with the holes on the axis.

## Main results

* `Published2.Links.PlanarRegion.mem_planarRegion_iff`: the region is its interior.
* `Published2.Links.PlanarRegion.exists_diffeomorph_openPart`: the coordinates are an orientation
  preserving diffeomorphism of the interior with the region.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Published2.Links.PlanarRegion

open Canon.BHMVPlanar (planarRegion mem_planarRegion)
open Canon.Skein.Torus (planeManifoldOrientation)

/-- The squared distance of two points of the plane. -/
private theorem dist_lt_iff {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    dist x y < r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 < r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
  simp [Real.dist_eq, sq_abs]

/-- The closed disc of radius `3 g + 2` about the origin with the round holes of radius `1` about
the points `(3, 0), …, (3 g, 0)`, as an official planar surface. -/
def rowSurface (g : ℕ) : GoldmanTuraev.PlanarSurface g where
  centre := 0
  radius := 3 * g + 2
  holeCentre i := !₂[3 * ((i : ℝ) + 1), 0]
  holeRadius _ := 1
  baseAngle := 0
  radius_pos := by positivity
  holeRadius_pos _ := one_pos
  subset_ball i x hx := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have h1 : dist (!₂[3 * ((i : ℝ) + 1), 0] : EuclideanSpace ℝ (Fin 2)) 0 ≤ 3 * g := by
      rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      simp [sq_abs]
      nlinarith
    have h2 := dist_triangle x (!₂[3 * ((i : ℝ) + 1), 0] : EuclideanSpace ℝ (Fin 2)) 0
    exact Metric.mem_ball.2 (by linarith [Metric.mem_closedBall.1 hx])
  disjoint i j hij := by
    refine Metric.closedBall_disjoint_closedBall ?_
    have hne : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
      exact_mod_cast this
    rw [EuclideanSpace.dist_eq, Real.lt_sqrt (by norm_num)]
    have h3 : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((i : ℝ) - j)]
    simp [Real.dist_eq, sq_abs]
    nlinarith

/-- A point of the plane is in the region `planarRegion g` of the proofs exactly when it is in the
interior of the official planar surface `rowSurface g`. -/
theorem mem_planarRegion_iff (g : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0, x 1) ∈ planarRegion g ↔ x ∈ (rowSurface g).openPart := by
  have h : x ∈ (rowSurface g).openPart ↔ dist x 0 < 3 * g + 2 ∧
      ∀ i : Fin g, ¬ dist x (!₂[3 * ((i : ℝ) + 1), 0] : EuclideanSpace ℝ (Fin 2)) ≤ 1 := by
    simp [GoldmanTuraev.PlanarSurface.openPart, rowSurface, ← SetLike.mem_coe]
  rw [h, mem_planarRegion, dist_lt_iff (by positivity)]
  refine and_congr (by simp) (forall_congr' fun i => ?_)
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_one]
  simp [Real.dist_eq, sq_abs]

/-- The coordinates of the plane. -/
private def coordinates : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)

/-- The coordinates of the plane carry its official orientation to that of the proofs. -/
private theorem preserves_coordinates (x : EuclideanSpace ℝ (Fin 2)) :
    Canon.PreservesOrientation
      (Canon.differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
        (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) x).toLinearMap
      (Canon.euclideanOrientation 2) Canon.Skein.Torus.planeOrientation := by
  have hA : Canon.differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) x = coordinates := by
    rw [Canon.differential, mfderiv_eq_fderiv]
    exact coordinates.hasFDerivAt.fderiv
  rw [hA]
  have h : finrank ℝ (ℝ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine (Canon.preservesOrientation_rayOfNeZero_iff _ _ h
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm))).2 ?_
  have hb : Canon.frameMap coordinates.toLinearMap h
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)) =
      (Basis.finTwoProd ℝ).reindex (finCongr (by simp)) := by
    funext i
    obtain ⟨j, rfl⟩ := (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)).surjective i
    fin_cases j <;> simp [Canon.frameMap, coordinates]
  rw [hb, Basis.det_self, Basis.det_self]
  norm_num

/-- **The region of the proofs is an official planar surface.**  The coordinates of the plane are
an orientation preserving diffeomorphism of the interior of the closed disc `rowSurface g` with `g`
round holes on `planarRegion g`. -/
theorem exists_diffeomorph_openPart (g : ℕ) :
    ∃ φ : (rowSurface g).openPart ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g,
      (∀ x, (φ x : ℝ × ℝ) = (x.1 0, x.1 1)) ∧
        Canon.IsOrientationPreserving (rowSurface g).orientation.toOther
          (planeManifoldOrientation.restrict (planarRegion g)) φ := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1) :=
    coordinates.contDiff.contMDiff
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    exacts [contDiff_fst, contDiff_snd]
  let φ : (rowSurface g).openPart ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g :=
    { toFun := fun x => ⟨(x.1 0, x.1 1), (mem_planarRegion_iff g x.1).2 x.2⟩
      invFun := fun q => ⟨!₂[q.1.1, q.1.2], (mem_planarRegion_iff g _).1 q.2⟩
      left_inv := fun x => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
      right_inv := fun q => rfl
      contMDiff_toFun := fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ Set.univ x).1
        ((hf.comp contMDiff_subtype_val) x)
      contMDiff_invFun := fun q => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ Set.univ q).1
        ((hg.comp contMDiff_subtype_val) q) }
  refine ⟨φ, fun _ => rfl, fun x => ?_⟩
  have h1 : Canon.IsOrientationPreserving (rowSurface g).orientation.toOther
      (Canon.standardOrientation 2) (Subtype.val : (rowSurface g).openPart → _) := by
    rw [← _root_.Manifold.Orientation.toOther_euclidean,
      _root_.Manifold.Orientation.preserves_toOther_iff]
    exact _root_.Manifold.Orientation.restrictOpens_preserves _ _
  have h2 : Canon.IsOrientationPreserving (rowSurface g).orientation.toOther
      planeManifoldOrientation ((Subtype.val : planarRegion g → ℝ × ℝ) ∘ φ) :=
    Canon.IsOrientationPreserving.comp (o' := Canon.standardOrientation 2)
      (fun x => preserves_coordinates x) h1 (hf.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
  exact Canon.PreservesOrientationAt.of_comp_left
    (Canon.ManifoldOrientation.isOrientationPreserving_restrict _ _ _) (h2 x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (φ.contMDiff.mdifferentiableAt (by simp))

end Published2.Links.PlanarRegion
