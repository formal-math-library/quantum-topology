/-
The self-dual two-forms on the projective plane without a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebraMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Plane

/-!
# Self-dual two-forms on the projective plane

Away from the point `[1 : 1 : 0]` of the projective plane the bundle of the functions and self-dual
two-forms is isomorphic to the sum of the complex numbers and the tautological line bundle.  Both
act on the complements of the lines: these have a frame which consists of the projection of
`(1, 1, 0)` and a vector orthogonal to it.

## Main definitions

* `FurtherProofs.InstantonKnot.axisVector`, `FurtherProofs.InstantonKnot.crossVector`: the two
  vectors, for the line of a unit vector.
* `FurtherProofs.InstantonKnot.complementTurn`: the action on the complement, in coordinates.

## Main result

* `FurtherProofs.InstantonKnot.ProjectiveCover.exists_isCovered_selfDualAlgebra`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate InnerProductSpace Matrix
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space whose lines are the points of the plane. -/
private abbrev Three : Type := EuclideanSpace ℂ (Fin 3)

/-! ### Automorphisms of the quaternions -/

private theorem exists_automorphism {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) {c : Circle}
    (h : star p * q = ofPair 0 c) : ∃ Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ a b, Φ (a * b) = Φ a * Φ b) ∧
      ∀ y z, Φ (ofPair y z) = (p * ofPair y 0 + q * ofPair (conj z) 0) * star p := by
  have h1 : p * star p = 1 := (FarTopology.Excision.ParallelFrame.unit_mul_star hp).1
  have h2 : star p * p = 1 := (FarTopology.Excision.ParallelFrame.unit_mul_star hp).2
  refine ⟨(lineTurn c).trans (Official.conjugation p hp), fun a b => ?_, fun y z => ?_⟩
  · show p * lineTurn c (a * b) * star p = p * lineTurn c a * star p * (p * lineTurn c b * star p)
    rw [lineTurn_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star p) p, h2, one_mul]
  · show p * lineTurn c (ofPair y z) * star p = _
    have h3 : q = p * ofPair 0 c := by rw [← h, ← mul_assoc, h1, one_mul]
    rw [h3, lineTurn_ofPair, mul_assoc p (ofPair 0 c), ← mul_add]
    refine congrArg (fun a => p * a * star p) ?_
    ext <;> simp [sub_eq_add_neg]

/-- The matrix `R` acts on the coordinates of quaternions. -/
private theorem quaternionTurn_mul_eq {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {s v v' w : ℍ[ℝ]}
    (h : R *ᵥ ![v.re, v.imI, v.imJ, v.imK] = ![v'.re, v'.imI, v'.imJ, v'.imK])
    (h' : R *ᵥ ![(s * v).re, (s * v).imI, (s * v).imJ, (s * v).imK] =
      ![w.re, w.imI, w.imJ, w.imK]) : PropertyP.quaternionTurn R s * v' = w := by
  have h1 (s v : ℍ[ℝ]) : ![(s * v).re, (s * v).imI, (s * v).imJ, (s * v).imK] =
      PropertyP.leftMatrix s *ᵥ ![v.re, v.imI, v.imJ, v.imK] := by
    ext i
    fin_cases i <;> simp [PropertyP.leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      ring
  rw [h1, Matrix.mulVec_mulVec, PropertyP.mul_leftMatrix hR, ← Matrix.mulVec_mulVec, h, ← h1] at h'
  exact Quaternion.ext _ _ (congrFun h' 0) (congrFun h' 1) (congrFun h' 2) (congrFun h' 3)

/-! ### Vectors in the complement of a line -/

/-- Twice the square of the distance of the unit vector `u` from the line of `(1, 1, 0)`. -/
def axisDistance (u : EuclideanSpace ℂ (Fin 3)) : ℝ := 2 * ‖u 2‖ ^ 2 + ‖u 0 - u 1‖ ^ 2

/-- The unit vector in the direction of the projection of `(1, 1, 0)` to the complement of `u`. -/
def axisVector (u : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ((√(axisDistance u))⁻¹ : ℂ) • (!₂[1, 1, 0] - (conj (u 0) + conj (u 1)) • u)

/-- The unit vector which is orthogonal to `u` and to `(1, 1, 0)`. -/
def crossVector (u : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ((√(axisDistance u))⁻¹ : ℂ) • !₂[-conj (u 2), conj (u 2), conj (u 0) - conj (u 1)]

private theorem inner_eq (v w : Three) :
    ⟪v, w⟫_ℂ = conj (v 0) * w 0 + conj (v 1) * w 1 + conj (v 2) * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

section Vectors

variable {u : Three} (hu : ‖u‖ = 1)
include hu

private theorem sum_eq_one : conj (u 0) * u 0 + conj (u 1) * u 1 + conj (u 2) * u 2 = 1 := by
  rw [← inner_eq, inner_self_eq_norm_sq_to_K, hu]
  simp

private theorem inner_axisVector : ⟪u, axisVector u⟫_ℂ = 0 := by
  rw [axisVector, inner_smul_right, inner_sub_right, inner_smul_right, inner_eq, inner_eq]
  have h := sum_eq_one hu
  refine mul_eq_zero_of_right _ ?_
  simp
  linear_combination -(conj (u 0) + conj (u 1)) * h

omit hu in
private theorem inner_crossVector : ⟪u, crossVector u⟫_ℂ = 0 := by
  rw [crossVector, inner_smul_right, inner_eq]
  refine mul_eq_zero_of_right _ ?_
  simp
  ring

omit hu in
private theorem coe_axisDistance : (axisDistance u : ℂ) =
    2 * (conj (u 2) * u 2) + (conj (u 0) - conj (u 1)) * (u 0 - u 1) := by
  rw [axisDistance]
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul', map_sub]

omit hu in
private theorem inner_inv_smul (v w : Three) :
    ⟪((√(axisDistance u))⁻¹ : ℂ) • v, ((√(axisDistance u))⁻¹ : ℂ) • w⟫_ℂ =
      (axisDistance u : ℂ)⁻¹ * ⟪v, w⟫_ℂ := by
  have h : 0 ≤ axisDistance u := by
    rw [axisDistance]
    positivity
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt h]

omit hu in
private theorem inner_axisVector_crossVector : ⟪axisVector u, crossVector u⟫_ℂ = 0 := by
  rw [axisVector, crossVector, inner_inv_smul, inner_sub_left, inner_smul_left, inner_eq, inner_eq]
  refine mul_eq_zero_of_right _ ?_
  simp
  ring_nf
  simp

private theorem inner_axisVector_self (h0 : axisDistance u ≠ 0) :
    ⟪axisVector u, axisVector u⟫_ℂ = 1 := by
  have h := sum_eq_one hu
  rw [axisVector, inner_inv_smul, inv_mul_eq_one₀ (by exact_mod_cast h0), coe_axisDistance,
    inner_eq]
  simp
  linear_combination (2 - (conj (u 0) + conj (u 1)) * (u 0 + u 1)) * h

omit hu in
private theorem inner_crossVector_self (h0 : axisDistance u ≠ 0) :
    ⟪crossVector u, crossVector u⟫_ℂ = 1 := by
  rw [crossVector, inner_inv_smul, inv_mul_eq_one₀ (by exact_mod_cast h0), coe_axisDistance,
    inner_eq]
  simp
  ring

end Vectors

private theorem axisDistance_smul (c : Circle) (u : Three) :
    axisDistance ((c : ℂ) • u) = axisDistance u := by
  simp only [axisDistance, PiLp.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Circle.norm_coe,
    one_mul]

private theorem axisVector_smul (c : Circle) (u : Three) :
    axisVector ((c : ℂ) • u) = axisVector u := by
  have h := conj_mul_circle c
  rw [axisVector, axisVector, axisDistance_smul, smul_smul]
  refine congrArg (fun z : ℂ => ((√(axisDistance u))⁻¹ : ℂ) • (!₂[1, 1, 0] - z • u)) ?_
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
  linear_combination (conj (u 0) + conj (u 1)) * h

private theorem crossVector_smul (c : Circle) (u : Three) :
    crossVector ((c : ℂ) • u) = conj (c : ℂ) • crossVector u := by
  rw [crossVector, crossVector, axisDistance_smul, smul_comm]
  refine congrArg _ ?_
  ext i
  fin_cases i <;> simp [mul_sub]

/-! ### Coordinates of the complement -/

/-- The coordinates of the part of `d` in the complement of the line to which `L` moves the first
axis, as a quaternion. -/
def complementCoord (L : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3))
    (d : EuclideanSpace ℂ (Fin 3)) : ℍ[ℝ] :=
  ofPair ⟪L (EuclideanSpace.single 1 1), d⟫_ℂ (Complex.I * ⟪d, L (EuclideanSpace.single 2 1)⟫_ℂ)

variable {L L' : Three ≃ₗᵢ[ℂ] Three}

private theorem complementCoord_smul (c : ℂ) (d : Three) :
    complementCoord L (c • d) = complementCoord L d * ofPair c 0 := by
  rw [complementCoord, complementCoord, inner_smul_right, inner_smul_left]
  ext <;> simp <;> ring

private theorem complementCoord_eq (d : Three) : ![(complementCoord L d).re,
    (complementCoord L d).imI, (complementCoord L d).imJ, (complementCoord L d).imK] =
      fun i => RCLike.re ⟪L (planeBasis.vec i), d⟫_ℂ := by
  have h (i : Fin 3) : L (EuclideanSpace.single i Complex.I) =
      Complex.I • L (EuclideanSpace.single i 1) := by
    rw [← map_smul]
    congr 1
    ext j
    simp
  rw [complementCoord, ← inner_conj_symm d]
  ext i
  fin_cases i <;> simp [-inner_conj_symm, planeBasis, h, inner_smul_left]

private theorem star_mul_ofPair (a b a' b' : ℂ) :
    star (ofPair a (Complex.I * b)) * ofPair a' (Complex.I * b') =
      ofPair (conj a * a' + b * conj b') (Complex.I * (conj a * b' - b * conj a')) := by
  ext <;> simp <;> ring

private theorem star_mul_complementCoord {d : Three}
    (h : ⟪L (EuclideanSpace.single 0 1), d⟫_ℂ = 0) (d' : Three) : ∃ c : ℂ,
      star (complementCoord L d) * complementCoord L d' = ofPair ⟪d, d'⟫_ℂ c := by
  have h1 := ((EuclideanSpace.basisFun (Fin 3) ℂ).map L).sum_inner_mul_inner d d'
  rw [Fin.sum_univ_three] at h1
  simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] at h1
  rw [← inner_conj_symm, h, map_zero, zero_mul, zero_add] at h1
  rw [complementCoord, complementCoord, star_mul_ofPair, inner_conj_symm, inner_conj_symm, h1]
  exact ⟨_, rfl⟩

private theorem norm_complementCoord {d : Three} (h : ⟪L (EuclideanSpace.single 0 1), d⟫_ℂ = 0)
    (h1 : ⟪d, d⟫_ℂ = 1) : ‖complementCoord L d‖ = 1 := by
  obtain ⟨c, hc⟩ := star_mul_complementCoord h d
  rw [h1, Quaternion.star_mul_self] at hc
  have h2 : Quaternion.normSq (complementCoord L d) = 1 := congrArg (fun p : ℍ[ℝ] => p.re) hc
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg (complementCoord L d)]

/-- In the coordinates of `L` the quaternion `z + w j` acts on the complement of a line.  It carries
the vector in the direction of `(1, 1, 0)` to the sum of its multiple by `z` and the multiple of the
orthogonal vector by the conjugate of `w`. -/
def complementTurn (L : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (p : ℍ[ℝ]) :
    ℍ[ℝ] :=
  let u := L (EuclideanSpace.single 0 1)
  (complementCoord L (axisVector u) * ofPair ⟨p.re, p.imI⟩ 0 +
    complementCoord L (crossVector u) * ofPair ⟨p.imJ, -p.imK⟩ 0) *
      star (complementCoord L (axisVector u))

/-- It is an automorphism. -/
private theorem exists_eq_complementTurn (h0 : axisDistance (L (EuclideanSpace.single 0 1)) ≠ 0) :
    ∃ Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ a b, Φ (a * b) = Φ a * Φ b) ∧ ∀ p, Φ p = complementTurn L p := by
  set u := L (EuclideanSpace.single 0 1) with hu
  have hu1 : ‖u‖ = 1 := by simp [hu]
  obtain ⟨c, hc⟩ := star_mul_complementCoord (L := L) (inner_axisVector hu1) (crossVector u)
  have h1 := norm_complementCoord (L := L) (inner_axisVector hu1) (inner_axisVector_self hu1 h0)
  have h2 := norm_complementCoord (L := L) inner_crossVector (inner_crossVector_self h0)
  have h3 : ‖c‖ = 1 := by
    have h4 := congrArg norm hc
    rwa [inner_axisVector_crossVector, norm_ofPair_zero, norm_mul, norm_star, h1, h2, one_mul,
      eq_comm] at h4
  rw [inner_axisVector_crossVector] at hc
  obtain ⟨Φ, h4, h5⟩ := exists_automorphism (c := ⟨c, mem_sphere_zero_iff_norm.2 h3⟩) h1 hc
  exact ⟨Φ, h4, fun p => h5 ⟨p.re, p.imI⟩ ⟨p.imJ, p.imK⟩⟩

private theorem complementCoord_add (d d' : Three) :
    complementCoord L (d + d') = complementCoord L d + complementCoord L d' := by
  rw [complementCoord, complementCoord, complementCoord, inner_add_right, inner_add_left]
  ext <;> simp
  ring

/-- Other coordinates of the complement. -/
private theorem mulVec_complementCoord {R : Matrix (Fin 4) (Fin 4) ℝ} {c : ℂ}
    (h : ∀ i j, R i j = RCLike.re ⟪L' (planeBasis.vec j), c • L (planeBasis.vec i)⟫_ℂ) {d : Three}
    (hd : ⟪L' (EuclideanSpace.single 0 1), d⟫_ℂ = 0) :
    R *ᵥ ![(complementCoord L' d).re, (complementCoord L' d).imI, (complementCoord L' d).imJ,
      (complementCoord L' d).imK] = ![(complementCoord L (conj c • d)).re,
        (complementCoord L (conj c • d)).imI, (complementCoord L (conj c • d)).imJ,
        (complementCoord L (conj c • d)).imK] := by
  rw [complementCoord_eq, complementCoord_eq]
  funext i
  have h0 (v w : Three) : ⟪L'.symm v, L'.symm w⟫_ℂ = ⟪v, w⟫_ℂ := L'.symm.inner_map_map v w
  have h1 := planeBasis.eq_sum (w := L'.symm d) (by
    rw [← L'.inner_map_map, L'.apply_symm_apply]
    exact hd)
  have h2 : RCLike.re ⟪L (planeBasis.vec i), conj c • d⟫_ℂ =
      reInner ℂ (L'.symm (c • L (planeBasis.vec i))) (L'.symm d) := by
    rw [reInner_apply, h0, inner_smul_left, inner_smul_right]
  refine Eq.trans ?_ h2.symm
  conv_rhs => rw [h1, map_sum]
  show ∑ j, R i j * RCLike.re ⟪L' (planeBasis.vec j), d⟫_ℂ = _
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 (w : Three) : ⟪planeBasis.vec j, L'.symm w⟫_ℂ = ⟪L' (planeBasis.vec j), w⟫_ℂ := by
    rw [← L'.inner_map_map, L'.apply_symm_apply]
  have h4 := inner_conj_symm (𝕜 := ℂ) (L'.symm (c • L (planeBasis.vec i))) (planeBasis.vec j)
  rw [map_smul, smul_eq_mul, h3, reInner_apply, ← h4, h3, RCLike.conj_re, ← h, mul_comm]

/-- **Other coordinates** give the same action. -/
private theorem quaternionTurn_complementTurn {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {c : Circle}
    (hc : L' (EuclideanSpace.single 0 1) = (c : ℂ) • L (EuclideanSpace.single 0 1))
    (h : ∀ i j, R i j = RCLike.re ⟪L' (planeBasis.vec j), (c : ℂ) • L (planeBasis.vec i)⟫_ℂ)
    (h0 : axisDistance (L (EuclideanSpace.single 0 1)) ≠ 0) (p : ℍ[ℝ]) :
    PropertyP.quaternionTurn R (complementTurn L' p) = complementTurn L (lineTurn c p) := by
  set u := L (EuclideanSpace.single 0 1) with hu
  have hu1 : ‖u‖ = 1 := by simp [hu]
  have ha : ⟪(c : ℂ) • u, axisVector u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_axisVector hu1, mul_zero]
  have hb : ⟪(c : ℂ) • u, conj (c : ℂ) • crossVector u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_crossVector, mul_zero, mul_zero]
  have h1 := (FarTopology.Excision.ParallelFrame.unit_mul_star (norm_complementCoord (L := L')
    (hc ▸ ha) (inner_axisVector_self hu1 h0))).2
  have h2 := (FarTopology.Excision.ParallelFrame.unit_mul_star (norm_complementCoord (L := L)
    (inner_axisVector hu1) (inner_axisVector_self hu1 h0))).1
  have h3 (z w : ℂ) : ofPair z 0 * ofPair w 0 = ofPair (z * w) 0 := by
    ext <;> simp
  have h4 := conj_mul_circle c
  set z : ℂ := ⟨p.re, p.imI⟩
  set w : ℂ := ⟨p.imJ, -p.imK⟩
  have h5 : complementTurn L' p * complementCoord L' (axisVector u) =
      complementCoord L' (z • axisVector u + w • conj (c : ℂ) • crossVector u) := by
    rw [complementTurn, hc, axisVector_smul, crossVector_smul, mul_assoc, h1, mul_one]
    simp only [complementCoord_add, complementCoord_smul]
    rfl
  have h6 := quaternionTurn_mul_eq hR (mulVec_complementCoord h (hc ▸ ha)) (by
    rw [h5]
    refine mulVec_complementCoord h ?_
    rw [hc, inner_add_right, inner_smul_right, inner_smul_right, ha, hb, mul_zero, mul_zero,
      add_zero])
  have h7 : complementCoord L (conj (c : ℂ) • axisVector u) *
      (ofPair c 0 * star (complementCoord L (axisVector u))) = 1 := by
    rw [complementCoord_smul, mul_assoc, ← mul_assoc (ofPair _ _), h3, h4]
    exact (congrArg (complementCoord L (axisVector u) * ·) (one_mul _)).trans h2
  have h8 : ofPair ⟨(lineTurn c p).re, (lineTurn c p).imI⟩ 0 = ofPair z 0 := rfl
  have h9 : ofPair ⟨(lineTurn c p).imJ, -(lineTurn c p).imK⟩ 0 = ofPair (conj (c : ℂ) * w) 0 := by
    ext <;> simp [lineTurn_apply, w]
    ring
  rw [← mul_one (PropertyP.quaternionTurn R _), ← h7, ← mul_assoc, h6, complementTurn, ← hu, h8, h9,
    ← mul_assoc]
  simp only [complementCoord_add, complementCoord_smul, add_mul, mul_assoc, h3, h4, mul_one]

/-! ### Smoothness -/

private theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun u : Three => u i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℂ) i).contDiff

private theorem contDiffAt_inv_sqrt_axisDistance {u : Three} (h : axisDistance u ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => ((√(axisDistance u))⁻¹ : ℂ)) u := by
  have h1 : ContDiff ℝ ∞ axisDistance := (contDiff_const.mul ((contDiff_coord 2).norm_sq ℝ)).add
    (((contDiff_coord 0).sub (contDiff_coord 1)).norm_sq ℝ)
  have h2 : √(axisDistance u) ≠ 0 := by
    have h3 : 0 ≤ axisDistance u := by
      rw [axisDistance]
      positivity
    exact (Real.sqrt_ne_zero h3).2 h
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp u (h1.contDiffAt.sqrt h)).inv
    (Complex.ofReal_ne_zero.2 h2))

private theorem contDiffAt_axisVector {u : Three} (h : axisDistance u ≠ 0) :
    ContDiffAt ℝ ∞ axisVector u :=
  (contDiffAt_inv_sqrt_axisDistance h).smul (contDiffAt_const.sub
    (((Complex.conjCLE.contDiff.comp (contDiff_coord 0)).add
      (Complex.conjCLE.contDiff.comp (contDiff_coord 1))).contDiffAt.smul contDiffAt_id))

private theorem contDiffAt_crossVector {u : Three} (h : axisDistance u ≠ 0) :
    ContDiffAt ℝ ∞ crossVector u := by
  have h1 (i : Fin 3) : ContDiffAt ℝ ∞ (fun u : Three => conj (u i)) u :=
    (Complex.conjCLE.contDiff.comp (contDiff_coord i)).contDiffAt
  refine (contDiffAt_inv_sqrt_axisDistance h).smul (contDiffAt_piLp' 2 fun i => ?_)
  fin_cases i
  · exact (h1 2).neg
  · exact h1 2
  · exact (h1 0).sub (h1 1)

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

private theorem contMDiffAt_complementCoord {f : M → Three ≃ₗᵢ[ℂ] Three} {d : M → Three}
    (hf : ∀ w, ContMDiffAt I 𝓘(ℝ, Three) ∞ (fun y => f y w) x)
    (hd : ContMDiffAt I 𝓘(ℝ, Three) ∞ d x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => complementCoord (f y) (d y)) x := by
  have h2 : ContDiff ℝ ∞ fun v : Three × Three × Three =>
      ofPair ⟪v.1, v.2.2⟫_ℂ (Complex.I * ⟪v.2.2, v.2.1⟫_ℂ) :=
    contDiff_ofPair.comp ((contDiff_fst.inner ℂ contDiff_snd.snd).prodMk
      (contDiff_const.mul (contDiff_snd.snd.inner ℂ contDiff_snd.fst)))
  exact h2.contMDiff.contMDiffAt.comp x ((hf _).prodMk_space ((hf _).prodMk_space hd))

private theorem contMDiffAt_complementTurn {f : M → Three ≃ₗᵢ[ℂ] Three} {p : M → ℍ[ℝ]}
    (hf : ∀ w, ContMDiffAt I 𝓘(ℝ, Three) ∞ (fun y => f y w) x)
    (hp : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ p x)
    (h0 : axisDistance (f x (EuclideanSpace.single 0 1)) ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => complementTurn (f y) (p y)) x := by
  have h1 := contMDiffAt_complementCoord hf ((contDiffAt_axisVector h0).contMDiffAt.comp x (hf _))
  have h2 := contMDiffAt_complementCoord hf ((contDiffAt_crossVector h0).contMDiffAt.comp x (hf _))
  have h3 : ContDiff ℝ ∞ fun v : (ℍ[ℝ] × ℍ[ℝ]) × ℍ[ℝ] =>
      (v.1.1 * ofPair ⟨v.2.re, v.2.imI⟩ 0 + v.1.2 * ofPair ⟨v.2.imJ, -v.2.imK⟩ 0) * star v.1.1 := by
    have hl (g : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) : ContDiff ℝ ∞ g := g.toContinuousLinearMap.contDiff
    have hr := hl
      { toFun := fun p => ofPair ⟨p.re, p.imI⟩ 0
        map_add' := fun p q => by ext <;> simp
        map_smul' := fun r p => by ext <;> simp }
    have hi := hl
      { toFun := fun p => ofPair ⟨p.imJ, -p.imK⟩ 0
        map_add' := fun p q => by ext <;> simp [add_comm]
        map_smul' := fun r p => by ext <;> simp }
    have hs := hl { toFun := star, map_add' := star_add, map_smul' := fun r p => by ext <;> simp }
    exact ((contDiff_fst.fst.mul (hr.comp contDiff_snd)).add
      (contDiff_fst.snd.mul (hi.comp contDiff_snd))).mul (hs.comp contDiff_fst.fst)
  have h4 := (h1.prodMk_space h2).prodMk_space hp
  exact (h3.comp_contMDiffAt h4).congr_of_eventuallyEq (.of_forall fun y => rfl)

end Manifold

/-! ### The bundle -/

namespace ProjectiveCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {C : ProjectiveCover planeBasis I M}
  {hE : Module.finrank ℝ E = 4} {k l : C.Index} {x : M}

/-- The rotation between the frames of two lifts. -/
private theorem change_toMetricFrame (hk : x ∈ C.source k) (hl : x ∈ C.source l) (i j : Fin 4) :
    (C.toMetricFrame hE).change k l x i j = RCLike.re ⟪C.lift l x (planeBasis.vec j),
      (C.change k l x : ℂ) • C.lift k x (planeBasis.vec i)⟫_ℂ := by
  set T := C.toMetricFrame hE
  have hdk : MDifferentiableAt I 𝓘(ℝ, Three) (fun y => C.lift k y planeBasis.point) x :=
    (contMDiffAt_lift hk planeBasis.point).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (C.change k l y : ℂ)) x :=
    ((contMDiffOn_coe_change k l).contMDiffAt (((C.isOpen_source k).inter
      (C.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_bilin (T.gauge k) i
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Three →L[ℝ] Three) hg hdk
  have h2 : (fun y => C.lift l y planeBasis.point) =ᶠ[𝓝 x] fun y =>
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Three →L[ℝ] Three) (C.change k l y : ℂ)
        (C.lift k y planeBasis.point) := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl]
      with y hy hy' using lift_point_eq_change hy hy'
  have h3 : frameDeriv (T.gauge k) i (fun y => C.lift l y planeBasis.point) x =
      frameDeriv (T.gauge k) i (fun y => (C.change k l y : ℂ)) x • C.lift k x planeBasis.point +
        (C.change k l x : ℂ) • frameDeriv (T.gauge k) i (fun y => C.lift k y planeBasis.point) x :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] Three => L (T.gauge k i x)) h2.mfderiv_eq).trans h1
  have h4 : frameDeriv (T.gauge k) i (fun y => C.lift l y planeBasis.point) x =
      ∑ m, T.change k l x i m •
        frameDeriv (T.gauge l) m (fun y => C.lift l y planeBasis.point) x :=
    (congrArg (mfderiv I 𝓘(ℝ, Three) (fun y => C.lift l y planeBasis.point) x)
      (T.gauge_eq_sum_change k l i x)).trans ((map_sum _ _ _).trans
        (Finset.sum_congr rfl fun m _ => map_smul _ _ _))
  have h5 (m) : ⟪C.lift m x (planeBasis.vec j), C.lift m x planeBasis.point⟫_ℂ = 0 := by
    rw [(C.lift m x).inner_map_map, planeBasis.inner_vec_point]
  have h6 : ⟪C.lift l x (planeBasis.vec j), C.lift k x planeBasis.point⟫_ℂ = 0 := by
    rw [lift_point_eq_change hl hk, inner_smul_right, h5, mul_zero]
  have h7 {m : C.Index} (hm : x ∈ C.source m) (i : Fin 4) :
      frameDeriv (T.gauge m) i (fun y => C.lift m y planeBasis.point) x =
        C.lift m x (planeBasis.vec i) + (C.rate (T.gauge m) m i x * Complex.I : ℂ) •
          C.lift m x planeBasis.point := frameDeriv_lift_point hm i
  have h8 := congrArg (reInner ℂ (C.lift l x (planeBasis.vec j))) (h4.symm.trans h3)
  simp only [map_add, map_sum, map_smul, h7 hl, h7 hk, reInner_apply, inner_add_right,
    inner_smul_right, h5, h6, (C.lift l x).inner_map_map, planeBasis.re_inner_vec, mul_zero,
    map_zero, add_zero, zero_add, smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h8
  rwa [inner_smul_right]

/-- **The self-dual two-forms on the projective plane.**  Away from the point `[1 : 1 : 0]` the sum
of the complex numbers and the tautological line bundle acts on the complements of the lines, and
this identifies it with the quaternions made of functions and self-dual two-forms. -/
theorem exists_isCovered_selfDualAlgebra (C : ProjectiveCover planeBasis I M)
    (hE : Module.finrank ℝ E = 4) {s : Set M} (hs : IsOpen s)
    (h0 : ∀ k, ∀ x ∈ C.source k, x ∈ s → axisDistance (C.lift k x planeBasis.point) ≠ 0) :
    ∃ V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      (C.line hE).toQuaternionBundle.IsCovered (C.toMetricFrame hE).selfDualAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet s hs) V ∧
      ∀ k, ∀ x ∈ C.source k, x ∈ s → ∀ p, (C.toMetricFrame hE).selfDualAlgebra.turn k x (V x p) =
        complementTurn (C.lift k x) ((C.line hE).toQuaternionBundle.turn k x p) := by
  set T := C.toMetricFrame hE
  set F := (C.line hE).toQuaternionBundle
  have h1 (x : M) : ∃ V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, V (p * q) = V p * V q) ∧ ∀ k, x ∈ C.source k →
      x ∈ s → ∀ p, T.selfDualAlgebra.turn k x (V p) =
        complementTurn (C.lift k x) (F.turn k x p) := by
    by_cases hx : x ∈ s
    · obtain ⟨l, hl⟩ : ∃ l, x ∈ C.source l := ⟨T.index x, T.mem_source_index x⟩
      obtain ⟨Φ, h2, h3⟩ := exists_eq_complementTurn (L := C.lift l x) (h0 l x hl hx)
      refine ⟨(F.turn l x).trans (Φ.trans (T.selfDualAlgebra.turn l x).symm), fun p q => ?_,
        fun k hk _ p => ?_⟩
      · have h4 := (T.selfDualAlgebra.turn l x).apply_symm_apply
        exact (T.selfDualAlgebra.turn l x).injective (((h4 _).trans ((congrArg Φ
          (F.turn_mul l x p q)).trans (h2 _ _))).trans ((T.selfDualAlgebra.turn_mul l x _ _).trans
            (congrArg₂ (· * ·) (h4 _) (h4 _))).symm)
      · have hR : T.change k l x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
          mul_mem (T.turn_mem k x) (transpose_mem (T.turn_mem l x))
        have h4 (k l : T.Index) : T.turn k x = T.change k l x * T.turn l x := by
          rw [MetricFrame.change, Matrix.mul_assoc, T.transpose_mul_turn, Matrix.mul_one]
        refine (T.selfDualAlgebra_turn k x _).trans ((congrArg (PropertyP.quaternionTurn · _)
          (h4 k l)).trans ((quaternionTurn_mul_apply hR (T.turn_mem l x) _).trans
            ((congrArg _ ((T.selfDualAlgebra_turn l x _).symm.trans
              (((T.selfDualAlgebra.turn l x).apply_symm_apply _).trans (h3 _)))).trans
                ((quaternionTurn_complementTurn hR (lift_point_eq_change hk hl)
                  (change_toMetricFrame hk hl) (h0 k x hk hx) _).trans
                    (congrArg _ ((lineTurn_lineTurn _ _ p).trans ?_))))))
        rw [← phase_div_phase (hE := hE) hk hl]
        exact congrArg (lineTurn · p) (div_mul_cancel _ _)
    · exact ⟨.refl ℝ _, fun _ _ => rfl, fun _ _ h => absurd h hx⟩
  choose V h2 h3 using h1
  refine ⟨V, h2, fun k l x hx hk hl => contMDiffAt_clm_of_apply fun p => ?_,
    fun k x hk hx => h3 x k hk hx⟩
  refine (contMDiffAt_complementTurn (f := C.lift k) (fun w => contMDiffAt_lift hk w)
    ((F.contMDiffOn_turn k l p).contMDiffAt (((T.isOpen_source k).inter
      (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)) (h0 k x hk hx)).congr_of_eventuallyEq ?_
  filter_upwards [(T.isOpen_source k).mem_nhds hk, hs.mem_nhds hx] with y hy hy'
    using h3 y k hy hy' _

end ProjectiveCover

end FurtherProofs.InstantonKnot
