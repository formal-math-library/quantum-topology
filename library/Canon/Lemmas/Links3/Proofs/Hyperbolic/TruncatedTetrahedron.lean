import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation
import Canon.Published3.Hyperbolic.TetrahedronNormal

/-!
# Truncated tetrahedra: unit normals, face coordinates and angles

The computation of the volumes of truncated tetrahedra has a copy of the tetrahedron in the metric
model of hyperbolic space, a polytope of normalised face coordinates, its own unit normals, and a
condition on six angles. They are the truncated tetrahedron, its closure in projective space, the
unit normals of its faces, and the condition to be the dihedral angles of some truncated
tetrahedron.

## Main results

* `Published3.Links.TruncatedTetrahedron.unitNormal_eq`
* `Published3.Links.TruncatedTetrahedron.body_eq`
* `Published3.Links.TruncatedTetrahedron.dualPolytope_eq`
* `Published3.Links.TruncatedTetrahedron.isHyperidealAngles_iff`
-/

namespace Published3.Links.TruncatedTetrahedron

open Filter Matrix Real Set Topology UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

variable (T : UpperHalfSpace.TruncatedTetrahedron)

/-- The two unit normals of a face are the same vector. -/
theorem unitNormal_eq (i : Fin 4) : T.unitNormal i = faceUnitNormal T i := rfl

/-- The copy of a truncated tetrahedron in the metric model consists of its points. -/
theorem body_eq : T.body = toCoord '' T.toSet := T.body_eq_image

/-- The normalised face coordinates of a point: its pairings with the unit normals of the faces,
scaled to have the sum one. -/
noncomputable def normalisedFaceCoord (p : UpperHalfSpace) : Fin 4 → ℝ :=
  (∑ i, minkowskiPairing (toMinkowski p) (faceUnitNormal T i))⁻¹ •
    fun i => minkowskiPairing (toMinkowski p) (faceUnitNormal T i)

/-- The normalised face coordinates of the points of a truncated tetrahedron are the points of the
dual polytope where the quadratic form is positive. -/
theorem image_normalisedFaceCoord :
    normalisedFaceCoord T '' T.toSet = openPolytope T.vertexGram := by
  obtain ⟨e, he⟩ := T.exists_homeomorph_openPolytope
  have h : ∀ p, normalisedFaceCoord T p =
      (∑ i, T.faceCoord (toCoord p) i)⁻¹ • T.faceCoord (toCoord p) := fun p => rfl
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [h, ← he ⟨toCoord p, T.body_eq_image.superset (mem_image_of_mem _ hp)⟩]
    exact (e _).2
  · intro hq
    obtain ⟨p, hp, hpq⟩ := T.body_eq_image.subset (e.symm ⟨q, hq⟩).2
    refine ⟨p, hp, ?_⟩
    rw [h, hpq, ← he, Homeomorph.apply_symm_apply]

/-- A truncated tetrahedron has points: its axis meets the hyperboloid in one. -/
theorem openPolytope_nonempty : (openPolytope T.vertexGram).Nonempty := by
  obtain ⟨e, -⟩ := T.exists_homeomorph_openPolytope
  have hs := Real.sqrt_pos.2 T.axis_self_pos
  obtain ⟨X, hX⟩ := Hyperbolic.UpperHalfSpace.exists_sheetVector_eq
    (x := (√(minkowskiPairing T.axis T.axis))⁻¹ • T.axis)
    (by rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt T.axis_self_pos.le, inv_mul_cancel₀ T.axis_self_pos.ne'])
    (mul_pos (inv_pos.2 hs) T.axis_zero_pos)
  refine ⟨_, (e ⟨X, fun i => ⟨?_, ?_⟩⟩).2⟩
  · rw [faceCoord, hX, minkowskiPairing_smul_left]
    refine mul_nonneg (inv_nonneg.2 hs.le) ?_
    rw [axis, minkowskiPairing_sum_left]
    refine Finset.sum_nonneg fun t _ => ?_
    rw [minkowskiPairing_smul_left, T.minkowskiPairing_dualVertex_unitNormal]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (by split <;> norm_num)
  · rw [T.vertexGram_mulVec_faceCoord, hX, minkowskiPairing_smul_left]
    exact mul_nonneg (inv_nonneg.2 hs.le) (T.axis_dualVertex_pos i).le

/-- The dual polytope is the closure of the part where the quadratic form is positive: it is convex,
and the form is not negative on it. -/
theorem closure_openPolytope : closure (openPolytope T.vertexGram) = dualPolytope T.vertexGram := by
  set V := T.vertexGram
  refine subset_antisymm (closure_minimal (fun p hp => hp.1) ?_) fun p hp => ?_
  · have h : ∀ i, Continuous fun p : Fin 4 → ℝ => (V *ᵥ p) i := fun i => by
      simp only [mulVec, dotProduct]
      fun_prop
    simp only [dualPolytope, ofPred_and, ofPred_forall]
    exact (isClosed_stdSimplex ℝ (Fin 4)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (h i))
  · obtain ⟨q, hq, hq0⟩ := openPolytope_nonempty T
    have hpp : 0 ≤ p ⬝ᵥ (V *ᵥ p) := Finset.sum_nonneg fun i _ => mul_nonneg (hp.1.1 i) (hp.2 i)
    have hpq : 0 ≤ p ⬝ᵥ (V *ᵥ q) := Finset.sum_nonneg fun i _ => mul_nonneg (hp.1.1 i) (hq.2 i)
    have hqp : 0 ≤ q ⬝ᵥ (V *ᵥ p) := Finset.sum_nonneg fun i _ => mul_nonneg (hq.1.1 i) (hp.2 i)
    have hc : Continuous fun t : ℝ => (1 - t) • p + t • q := by fun_prop
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t : ℝ => (1 - t) • p + t • q)
      ((hc.tendsto' 0 p (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    refine ⟨⟨(convex_stdSimplex ℝ (Fin 4)) hp.1 hq.1 h1.le ht.1.le (sub_add_cancel 1 t),
      fun i => ?_⟩, ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_smul]
      exact add_nonneg (mul_nonneg h1.le (hp.2 i)) (mul_nonneg ht.1.le (hq.2 i))
    · simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      have h2 := mul_pos ht.1 (mul_pos ht.1 hq0)
      have h3 := mul_nonneg h1.le (mul_nonneg h1.le hpp)
      have h4 := mul_nonneg ht.1.le (mul_nonneg h1.le hpq)
      have h5 := mul_nonneg h1.le (mul_nonneg ht.1.le hqp)
      linarith

/-- The dual polytope of the proofs is the truncated tetrahedron in projective space together with
its ideal points: the closure of the normalised face coordinates of its points. -/
theorem dualPolytope_eq :
    dualPolytope T.vertexGram = closure (normalisedFaceCoord T '' T.toSet) := by
  rw [image_normalisedFaceCoord, closure_openPolytope]

/-- Six numbers satisfy the inequalities of the proofs at the four vertices if and only if their
absolute values are the dihedral angles of a truncated tetrahedron. -/
theorem isHyperidealAngles_iff (α : Fin 6 → ℝ) :
    IsHyperidealAngles α ↔ ∃ T : UpperHalfSpace.TruncatedTetrahedron,
      T.HasDihedralAngles fun k => |α k| := by
  have h0 : IsHyperidealAngles α ↔ IsHyperidealAngles fun k => |α k| := by
    simp only [IsHyperidealAngles, abs_abs]
  refine ⟨fun h => ?_, fun ⟨T, hT⟩ => h0.2 (hT ▸ T.isHyperidealAngles_angles)⟩
  refine exists_angles_eq (h0.1 h) fun k => ⟨abs_nonneg _, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := UpperHalfSpace.TruncatedTetrahedron.isHyperidealAngles_iff.1 h
  have h5 := fun k => abs_nonneg (α k)
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
    linarith [h5 0, h5 1, h5 2, h5 3, h5 4, h5 5]

end Published3.Links.TruncatedTetrahedron
