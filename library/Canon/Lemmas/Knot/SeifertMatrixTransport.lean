/-
The unit normal field of the image of an oriented surface under a diffeomorphism of Euclidean
3-space.
-/
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Transport of the normal field of a surface by a diffeomorphism

Let `Φ` be a diffeomorphism of `ℝ³`, `F` a smooth surface and `ν` a unit normal field of `F`.
The image `Φ '' F` has the unit normal field obtained from `ν` by the inverse transpose of the
derivative of `Φ`: at `q = Φ p` it is the unit vector in the direction of the vector `N q` with
`⟨N q, w⟩ = ⟨ν p, (dΦ⁻¹)_q w⟩`.  When the Jacobian determinant of `Φ` is positive, the rule that
relates the normal to the direction of the boundary is preserved as well: if
`det (w, ν, L') ≥ 0` for the vectors `w` pointing from the boundary curve `L` into `F`, then the
same holds for the image surface, the transported normal and the image curve.

## Main definitions and results

* `Knot.transportNormal Φ ν`, `Knot.transportUnitNormal Φ ν`: the transported normal field before
  and after normalization; the second is smooth on all of `ℝ³` when `ν` is
  (`Knot.contDiff_transportUnitNormal`) and has length one where `ν` has
  (`Knot.norm_transportUnitNormal`).
* `Knot.transportUnitNormal_velocity`: the transported unit normal is orthogonal to the
  velocities of the curves of the image surface and satisfies the determinant rule for the image
  link.

The hypotheses are those of the definition of a Seifert matrix, written out, so that the file
does not depend on the module of Seifert matrices.
-/

open scoped Manifold ContDiff Topology

namespace Knot

section Diffeo

variable (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))

/-- A diffeomorphism of `ℝ³` is a smooth map in the usual sense. -/
theorem contDiff_diffeo : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff

/-- The inverse of a diffeomorphism of `ℝ³` is a smooth map in the usual sense. -/
theorem contDiff_diffeo_symm : ContDiff ℝ ∞ Φ.symm := contMDiff_iff_contDiff.1 Φ.symm.contMDiff

/-- The derivative of the inverse of a diffeomorphism undoes the derivative of the
diffeomorphism. -/
theorem fderiv_diffeo_symm_comp (p x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p x) = x := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ p) p :=
    ((contDiff_diffeo Φ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ p)) (Φ p) :=
    ((contDiff_diffeo_symm Φ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h3 := h2.comp p h1
  have h4 : HasFDerivAt (Φ.symm ∘ Φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
    have e : (Φ.symm ∘ Φ) = id := funext fun x => Φ.symm_apply_apply x
    rw [e]
    exact hasFDerivAt_id p
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T x)
    (h3.unique h4)

/-- The derivative of a diffeomorphism undoes the derivative of its inverse. -/
theorem fderiv_diffeo_comp_symm (q x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ Φ (Φ.symm q) (fderiv ℝ Φ.symm q x) = x := by
  exact fderiv_diffeo_symm_comp Φ.symm q x

/-- The derivative of the inverse at `q`, after the derivative of the diffeomorphism at the
preimage of `q`, is the identity. -/
theorem fderiv_diffeo_symm_comp' (q x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ Φ.symm q (fderiv ℝ Φ (Φ.symm q) x) = x := by
  have h := fderiv_diffeo_symm_comp Φ (Φ.symm q) x
  rwa [Φ.apply_symm_apply] at h

/-- The transport of a normal field `ν` by a diffeomorphism `Φ`, before normalization: the vector
at `q` whose inner product with `w` is the inner product of `ν` at the preimage of `q` with the
image of `w` under the derivative of the inverse of `Φ`. -/
noncomputable def transportNormal (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k =>
    inner ℝ (ν (Φ.symm q)) (fderiv ℝ Φ.symm q (EuclideanSpace.single k (1 : ℝ)))

/-- The defining property of the transported normal. -/
theorem inner_transportNormal (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (transportNormal Φ ν q) w = inner ℝ (ν (Φ.symm q)) (fderiv ℝ Φ.symm q w) := by
  conv_rhs => rw [eq_sum_single_three w]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right]
  simp [transportNormal, PiLp.inner_apply, Fin.sum_univ_three]

/-- The transported normal vanishes exactly where the normal field vanishes. -/
theorem transportNormal_eq_zero_iff (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : transportNormal Φ ν q = 0 ↔ ν (Φ.symm q) = 0 := by
  constructor
  · intro h
    have h2 := inner_transportNormal Φ ν q (fderiv ℝ Φ (Φ.symm q) (ν (Φ.symm q)))
    rw [h, inner_zero_left, fderiv_diffeo_symm_comp'] at h2
    exact inner_self_eq_zero.1 h2.symm
  · intro h
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_transportNormal, h, inner_zero_left, inner_zero_left]

/-- The transported normal of a smooth field is smooth. -/
theorem contDiff_transportNormal {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ ν) : ContDiff ℝ ∞ (transportNormal Φ ν) := by
  rw [contDiff_euclidean]
  intro k
  have h1 : ContDiff ℝ ∞ fun q => fderiv ℝ Φ.symm q (EuclideanSpace.single k (1 : ℝ)) :=
    ((contDiff_diffeo_symm Φ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hν.comp (contDiff_diffeo_symm Φ)).inner ℝ h1

/-- The radicand used to normalize the transported normal is positive everywhere. -/
theorem transportNormal_radicand_pos (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    0 < ‖transportNormal Φ ν q‖ ^ 2 + (‖ν (Φ.symm q)‖ ^ 2 - 1) ^ 2 := by
  by_cases h : ν (Φ.symm q) = 0
  · have h2 : (‖ν (Φ.symm q)‖ ^ 2 - 1) ^ 2 = 1 := by
      rw [h]
      norm_num
    rw [h2]
    positivity
  · have h2 : transportNormal Φ ν q ≠ 0 := mt (transportNormal_eq_zero_iff Φ ν q).1 h
    have h3 : 0 < ‖transportNormal Φ ν q‖ := norm_pos_iff.2 h2
    positivity

/-- The transport of a normal field `ν` by a diffeomorphism `Φ`: the transported normal divided
by `√(|N|² + (|ν|² - 1)²)`, which is its length wherever `ν` has length one. -/
noncomputable def transportUnitNormal
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (‖transportNormal Φ ν q‖ ^ 2 + (‖ν (Φ.symm q)‖ ^ 2 - 1) ^ 2))⁻¹ •
    transportNormal Φ ν q

/-- The transported unit normal of a smooth field is smooth. -/
theorem contDiff_transportUnitNormal
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (transportUnitNormal Φ ν) := by
  have hN := contDiff_transportNormal Φ hν
  have hrad : ContDiff ℝ ∞ fun q =>
      ‖transportNormal Φ ν q‖ ^ 2 + (‖ν (Φ.symm q)‖ ^ 2 - 1) ^ 2 :=
    (hN.norm_sq ℝ).add ((((hν.comp (contDiff_diffeo_symm Φ)).norm_sq ℝ).sub contDiff_const).pow 2)
  have hsqrt : ContDiff ℝ ∞ fun q =>
      Real.sqrt (‖transportNormal Φ ν q‖ ^ 2 + (‖ν (Φ.symm q)‖ ^ 2 - 1) ^ 2) :=
    hrad.sqrt fun q => (transportNormal_radicand_pos Φ ν q).ne'
  exact (hsqrt.inv fun q => (Real.sqrt_pos.2 (transportNormal_radicand_pos Φ ν q)).ne').smul hN

/-- Where the normal field has length one, the transported unit normal is the transported normal
divided by its length. -/
theorem transportUnitNormal_eq {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖ν (Φ.symm q)‖ = 1) :
    transportUnitNormal Φ ν q = ‖transportNormal Φ ν q‖⁻¹ • transportNormal Φ ν q := by
  unfold transportUnitNormal
  rw [h]
  norm_num

/-- Where the normal field has length one, the transported normal is not zero. -/
theorem transportNormal_ne_zero {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖ν (Φ.symm q)‖ = 1) : transportNormal Φ ν q ≠ 0 := by
  have h0 : ν (Φ.symm q) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  exact mt (transportNormal_eq_zero_iff Φ ν q).1 h0

/-- Where the normal field has length one, so has the transported unit normal. -/
theorem norm_transportUnitNormal {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖ν (Φ.symm q)‖ = 1) :
    ‖transportUnitNormal Φ ν q‖ = 1 := by
  rw [transportUnitNormal_eq Φ h, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (transportNormal_ne_zero Φ h))]

end Diffeo

/-- The inner product of `ℝ³` in coordinates. -/
theorem inner_fin_three (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The determinant of the matrix whose rows are three vectors of `ℝ³` is their determinant in
the standard basis. -/
theorem det_rows_eq_basis_det (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i => (v i).ofLp).det =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- A linear map multiplies the determinant of three vectors of `ℝ³` by its determinant. -/
theorem det_rows_map (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![(D x).ofLp, (D y).ofLp, (D z).ofLp]).det =
      D.det * (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]).det := by
  have h1 : (Matrix.of ![(D x).ofLp, (D y).ofLp, (D z).ofLp]) =
      Matrix.of fun i => ((D ∘ ![x, y, z]) i).ofLp := by
    ext i j
    fin_cases i <;> rfl
  have h2 : (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]) =
      Matrix.of fun i => ((![x, y, z] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i).ofLp := by
    ext i j
    fin_cases i <;> rfl
  rw [h1, h2, det_rows_eq_basis_det, det_rows_eq_basis_det]
  exact Module.Basis.det_comp _
    (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) _

/-- Three vectors of `ℝ³` orthogonal to one nonzero vector have determinant zero. -/
theorem det_rows_eq_zero_of_orthogonal {a x y z : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    (hx : inner ℝ a x = 0) (hy : inner ℝ a y = 0) (hz : inner ℝ a z = 0) :
    (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨a.ofLp, fun h => ha ?_, ?_⟩
  · ext i
    exact congrFun h i
  · rw [inner_fin_three] at hx hy hz
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith

/-- The sign rule survives a transport.  Let `D` be an invertible linear map of `ℝ³` with positive
determinant and inverse `D'`, let `ν` be a unit vector orthogonal to `w` and `ℓ`, and let `N` be
the vector with `⟨N, x⟩ = ⟨ν, D' x⟩` for all `x`.  If `det (w, ν, ℓ) ≥ 0`, then
`det (D w, N, D ℓ) ≥ 0`. -/
theorem det_transport_nonneg (D D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hD'D : ∀ x, D (D' x) = x) (hdet : 0 < D.det) {ν N w ℓ : EuclideanSpace ℝ (Fin 3)}
    (hN : ∀ x, inner ℝ N x = inner ℝ ν (D' x)) (hν : ‖ν‖ = 1) (hw : inner ℝ ν w = 0)
    (hℓ : inner ℝ ν ℓ = 0) (h : 0 ≤ (Matrix.of ![w.ofLp, ν.ofLp, ℓ.ofLp]).det) :
    0 ≤ (Matrix.of ![(D w).ofLp, N.ofLp, (D ℓ).ofLp]).det := by
  have e1 : (Matrix.of ![(D w).ofLp, N.ofLp, (D ℓ).ofLp]).det =
      D.det * (Matrix.of ![w.ofLp, (D' N).ofLp, ℓ.ofLp]).det := by
    rw [← det_rows_map, hD'D]
  have hu : inner ℝ ν (D' N) = ‖N‖ ^ 2 := by
    rw [← hN, real_inner_self_eq_norm_sq]
  have e2 : (Matrix.of ![w.ofLp, (D' N).ofLp, ℓ.ofLp]).det =
      ‖N‖ ^ 2 * (Matrix.of ![w.ofLp, ν.ofLp, ℓ.ofLp]).det +
        (Matrix.of ![w.ofLp, (D' N - ‖N‖ ^ 2 • ν).ofLp, ℓ.ofLp]).det := by
    simp [Matrix.det_fin_three]
    ring
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    exact zero_ne_one hν
  have e3 : (Matrix.of ![w.ofLp, (D' N - ‖N‖ ^ 2 • ν).ofLp, ℓ.ofLp]).det = 0 := by
    refine det_rows_eq_zero_of_orthogonal hν0 hw ?_ hℓ
    rw [inner_sub_right, inner_smul_right, hu, real_inner_self_eq_norm_sq, hν]
    ring
  rw [e1, e2, e3, add_zero]
  exact mul_nonneg hdet.le (mul_nonneg (sq_nonneg _) h)

/-- Scaling the middle row of a `3 × 3` determinant scales the determinant. -/
theorem det_rows_smul_middle (c : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![x.ofLp, (c • y).ofLp, z.ofLp]).det =
      c * (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- **Transport of the orientation rule.**  Let `Φ` be a diffeomorphism of `ℝ³` with positive
Jacobian determinant, `L` a link, `F` a set that is a surface with boundary curve `L` near the
points of `L`, and `ν` a vector field of length one on `F` that is orthogonal to the velocity `w`
of every curve starting at time `0` and staying in `F`, with `det (w, ν, L_i'(t)) ≥ 0` when the
curve starts at `L i t`.  Then the transported unit normal has the same two properties for the
image surface and the image link. -/
theorem transportUnitNormal_velocity
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ s, 0 ≤ s → γ s ∈ Φ '' F) (hd : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (transportUnitNormal Φ ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L.mapDiffeo Φ i t →
      0 ≤ (Matrix.of ![w.ofLp, (transportUnitNormal Φ ν (γ 0)).ofLp,
        (deriv (L.mapDiffeo Φ i) t).ofLp]).det := by
  obtain ⟨p, hpF, hpq⟩ := hγ 0 le_rfl
  have hp : Φ.symm (γ 0) = p := by rw [← hpq, Φ.symm_apply_apply]
  have hunit : ‖ν (Φ.symm (γ 0))‖ = 1 := by
    rw [hp]
    exact h1 p hpF
  have hγF : ∀ s, 0 ≤ s → Φ.symm (γ s) ∈ F := fun s hs => by
    obtain ⟨x, hxF, hx⟩ := hγ s hs
    rw [← hx, Φ.symm_apply_apply]
    exact hxF
  have hDsymm : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (γ 0)) (γ 0) :=
    ((contDiff_diffeo_symm Φ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd2 : HasDerivWithinAt (fun s => Φ.symm (γ s)) (fderiv ℝ Φ.symm (γ 0) w) (Set.Ici 0) 0 :=
    hDsymm.comp_hasDerivWithinAt 0 hd
  obtain ⟨horth, hdetc⟩ := ho (fun s => Φ.symm (γ s)) _ hγF hd2
  have hinner : inner ℝ (transportNormal Φ ν (γ 0)) w = 0 := by
    rw [inner_transportNormal]
    exact horth
  rw [transportUnitNormal_eq Φ hunit]
  refine ⟨by rw [inner_smul_left, hinner, mul_zero], fun i t hit => ?_⟩
  have hLp : Φ.symm (γ 0) = L i t := by
    rw [hit]
    exact Φ.symm_apply_apply _
  have h0 : 0 ≤ (Matrix.of ![(fderiv ℝ Φ.symm (γ 0) w).ofLp, (ν (L i t)).ofLp,
      (deriv (L i) t).ofLp]).det := by
    have h := hdetc i t hLp
    rwa [show ν (Φ.symm (γ 0)) = ν (L i t) from congrArg ν hLp] at h
  have hL : HasDerivAt (L i) (deriv (L i) t) t :=
    ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (L i t)) (L i t) :=
    ((contDiff_diffeo Φ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hderiv : deriv (L.mapDiffeo Φ i) t = fderiv ℝ Φ (L i t) (deriv (L i) t) :=
    (hΦ.comp_hasDerivAt t hL).deriv
  have hcar : ∀ s, L i s ∈ L.carrier := fun s => Set.mem_iUnion.2 ⟨i, s, rfl⟩
  have hℓ : inner ℝ (ν (L i t)) (deriv (L i) t) = 0 := by
    have hc : ∀ s : ℝ, 0 ≤ s → L i (t + s) ∈ F := fun s _ =>
      mem_of_isSurfaceWithEdgeAt (hedge _ (hcar _)) (hcar _)
    have hcd : HasDerivWithinAt (fun s : ℝ => L i (t + s)) (deriv (L i) t) (Set.Ici 0) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => L i (t + s)) (deriv (L i) t) 0 := by
        have h3 : HasDerivAt (L i) (deriv (L i) t) (t + 0) := by rwa [add_zero]
        exact HasDerivAt.comp_const_add t 0 h3
      exact h2.hasDerivWithinAt
    have h4 := (ho _ _ hc hcd).1
    simpa using h4
  have hD'D : ∀ x, fderiv ℝ Φ (L i t) (fderiv ℝ Φ.symm (γ 0) x) = x := fun x => by
    have h := fderiv_diffeo_comp_symm Φ (γ 0) x
    rwa [hLp] at h
  have hN : ∀ x, inner ℝ (transportNormal Φ ν (γ 0)) x =
      inner ℝ (ν (L i t)) (fderiv ℝ Φ.symm (γ 0) x) := fun x => by
    rw [inner_transportNormal, hLp]
  have hw : inner ℝ (ν (L i t)) (fderiv ℝ Φ.symm (γ 0) w) = 0 := by
    rw [← hN]
    exact hinner
  have key := det_transport_nonneg (fderiv ℝ Φ (L i t)) (fderiv ℝ Φ.symm (γ 0)) hD'D
    (hdet _) hN (by rw [← hLp]; exact hunit) hw hℓ h0
  rw [hD'D] at key
  rw [hderiv, det_rows_smul_middle]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) key

end Knot
