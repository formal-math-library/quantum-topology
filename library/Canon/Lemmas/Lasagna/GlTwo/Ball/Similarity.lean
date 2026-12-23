/-
Similarities of space as diffeomorphisms of the sphere.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Similarities on the sphere

The similarity `x ↦ s • (x - v)` of space with `s > 0` extends to the 3-sphere: in the coordinates
`(p, x₃)`, with `w = 1 - x₃`, by a rational map with a positive denominator.  It fixes the pole and
keeps the orientation.

## Main definitions and results

* `Lasagna.GlTwo.similarity v s hs`: the diffeomorphism, with `similarity_stereoInv`,
  `similarity_pole`, `preserves_similarity`, `similarity_trans`, `similarity_zero_one`.
* `Lasagna.GlTwo.similarityMotion v s hs`: a motion of space that ends with it.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The fourth coordinate of the image, before the division. -/
def simWeight (v : R3) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 + x 3 - 2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (1 - x 3)

/-- The denominator of the extended similarity. -/
def simDenom (v : R3) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  s ^ 2 * simWeight v x + (1 - x 3)

/-- The extended similarity in the coordinates of `ℝ⁴`. -/
def simMap (v : R3) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (simDenom v s x)⁻¹ • !₂[2 * s * (x 0 - (1 - x 3) * v 0), 2 * s * (x 1 - (1 - x 3) * v 1),
    2 * s * (x 2 - (1 - x 3) * v 2), s ^ 2 * simWeight v x - (1 - x 3)]

/-- On the sphere the two coordinates multiply to the squared length of the first three. -/
theorem sphere_coord_eq (x : S3) :
    (1 + (x : EuclideanSpace ℝ (Fin 4)) 3) * (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) =
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 := by
  have h2 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
  simp [Fin.sum_univ_four, norm_eq_of_mem_sphere] at h2
  linarith

theorem simWeight_mul (v : R3) (x : S3) :
    simWeight v x * (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) =
      ((x : EuclideanSpace ℝ (Fin 4)) 0 - (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) * v 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 4)) 1 - (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) * v 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 4)) 2 - (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) * v 2) ^ 2 := by
  have h := sphere_coord_eq x
  simp only [simWeight]
  linear_combination h

theorem simDenom_pos (v : R3) {s : ℝ} (hs : 0 < s) (x : S3) : 0 < simDenom v s x := by
  have h := sphere_coord_eq x
  have hw : 0 ≤ 1 - (x : EuclideanSpace ℝ (Fin 4)) 3 := by
    by_contra hlt
    nlinarith
  rcases hw.eq_or_lt with hw | hw
  · have h0 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by linarith
    rw [← hw, mul_zero] at h
    obtain ⟨e0, e1, e2⟩ : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
        (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    simp only [simDenom, simWeight, h0, e0, e1, e2]
    nlinarith
  · have hn : 0 ≤ simWeight v x := by
      have := simWeight_mul v x
      by_contra hlt
      nlinarith
    simp only [simDenom]
    nlinarith

theorem norm_simMap (v : R3) {s : ℝ} (hs : 0 < s) (x : S3) : ‖simMap v s x‖ = 1 := by
  have hd := simDenom_pos v hs x
  have h := simWeight_mul v x
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, simMap, mul_pow, sq_abs]
  simp only [simDenom] at hd ⊢
  field_simp
  linear_combination (-4 * s ^ 2) * h

/-- A similarity of space on the sphere. -/
def simSphere (v : R3) {s : ℝ} (hs : 0 < s) (x : S3) : S3 :=
  ⟨simMap v s x, mem_sphere_zero_iff_norm.2 (norm_simMap v hs x)⟩

theorem contMDiff_simSphere (v : R3) {s : ℝ} (hs : 0 < s) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (simSphere v hs) := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hw : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => simWeight v z := by
    unfold simWeight
    exact ((contDiff_const.add (hc 3)).sub (contDiff_const.mul
      ((((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)).add
        ((hc 2).mul contDiff_const)))).add (contDiff_const.mul (contDiff_const.sub (hc 3)))
  have hd : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => simDenom v s z :=
    (contDiff_const.mul hw).add (contDiff_const.sub (hc 3))
  have hnum : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) =>
      (!₂[2 * s * (z 0 - (1 - z 3) * v 0), 2 * s * (z 1 - (1 - z 3) * v 1),
        2 * s * (z 2 - (1 - z 3) * v 2), s ^ 2 * simWeight v z - (1 - z 3)] :
          EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [contDiff_const.mul ((hc 0).sub ((contDiff_const.sub (hc 3)).mul contDiff_const)),
      contDiff_const.mul ((hc 1).sub ((contDiff_const.sub (hc 3)).mul contDiff_const)),
      contDiff_const.mul ((hc 2).sub ((contDiff_const.sub (hc 3)).mul contDiff_const)),
      (contDiff_const.mul hw).sub (contDiff_const.sub (hc 3))]
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (simMap v s) {z | simDenom v s z ≠ 0} :=
    ((hd.contDiffOn.inv fun _ hz => hz).smul hnum.contDiffOn).contMDiffOn
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x : S3 => simMap v s x :=
    h1.comp_contMDiff (contMDiff_coe_sphere (n := 3)) fun x => (simDenom_pos v hs x).ne'
  exact h2.codRestrict_sphere fun x => mem_sphere_zero_iff_norm.2 (norm_simMap v hs x)

/-- In space it is the similarity. -/
theorem simSphere_stereoInv (v : R3) {s : ℝ} (hs : 0 < s) (u : R3) :
    simSphere v hs (Knot.stereoInv u) = Knot.stereoInv (s • (u - v)) := by
  refine Subtype.ext ?_
  show simMap v s (Knot.stereoInv u) = _
  have hd := simDenom_pos v hs (Knot.stereoInv u)
  set D := ‖u‖ ^ 2 + 1 with hD
  have hD0 : 0 < D := by positivity
  have hn : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hn' : ‖s • (u - v)‖ ^ 2 = s ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, sq_abs]
    ring
  have hW : simWeight v (Knot.stereoInv u) =
      2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) / D := by
    simp [simWeight, Knot.stereoInv_apply, hD]
    field_simp
    rw [hn]
    ring
  have hden : simDenom v s (Knot.stereoInv u) = 2 * (‖s • (u - v)‖ ^ 2 + 1) / D := by
    rw [simDenom, hW, hn']
    simp [Knot.stereoInv_apply, hD]
    field_simp
    ring
  simp only [simMap, hden, hW]
  rw [Knot.stereoInv_apply (s • (u - v))]
  ext i
  fin_cases i <;> simp [Knot.stereoInv_apply, hD, hn'] <;> field_simp <;> ring

theorem simSphere_pole (v : R3) {s : ℝ} (hs : 0 < s) : simSphere v hs Pole.pole = Pole.pole := by
  refine Subtype.ext ?_
  show simMap v s (Pole.pole : EuclideanSpace ℝ (Fin 4)) = _
  ext i
  fin_cases i <;> simp [simMap, simDenom, simWeight, Pole.pole]
  field_simp

/-- Similarities compose to the identity in space, so on the sphere. -/
theorem simSphere_simSphere {v v' : R3} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : ∀ u, s' • (s • (u - v) - v') = u) (x : S3) :
    simSphere v' hs' (simSphere v hs x) = x := by
  by_cases hx : x = Pole.pole
  · rw [hx, simSphere_pole, simSphere_pole]
  · have hne : x ≠ Knot.spherePole := by rwa [spherePole_eq_pole]
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne, simSphere_stereoInv,
      simSphere_stereoInv, h]

/-- The similarity `x ↦ s • (x - v)` as a diffeomorphism of the sphere. -/
def similarity (v : R3) (s : ℝ) (hs : 0 < s) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := simSphere v hs
  invFun := simSphere (-(s • v)) (inv_pos.2 hs)
  left_inv := simSphere_simSphere hs (inv_pos.2 hs) fun u => by
    rw [sub_neg_eq_add, ← smul_add, sub_add_cancel, inv_smul_smul₀ hs.ne']
  right_inv := simSphere_simSphere (inv_pos.2 hs) hs fun u => by
    rw [sub_neg_eq_add, smul_sub, smul_inv_smul₀ hs.ne', add_sub_cancel_right]
  contMDiff_toFun := contMDiff_simSphere v hs
  contMDiff_invFun := contMDiff_simSphere _ (inv_pos.2 hs)

@[simp] theorem similarity_stereoInv (v : R3) {s : ℝ} (hs : 0 < s) (u : R3) :
    similarity v s hs (Knot.stereoInv u) = Knot.stereoInv (s • (u - v)) :=
  simSphere_stereoInv v hs u

@[simp] theorem similarity_pole (v : R3) {s : ℝ} (hs : 0 < s) :
    similarity v s hs Pole.pole = Pole.pole :=
  simSphere_pole v hs

/-- Similarities keep the orientation. -/
theorem preserves_similarity (v : R3) {s : ℝ} (hs : 0 < s) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (similarity v s hs) := by
  intro x
  have : ConnectedSpace S3 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  set g := similarity v s hs
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (x₀ := Knot.stereoInv 0)
    isPreconnected_univ (fun y _ => (g.contMDiff.of_le (by simp)).contMDiffAt)
    (fun y _ => (g.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ _) ?_
    (mem_univ x)
  have hf : HasFDerivAt (fun u : R3 => s • (u - v)) (s • ContinuousLinearMap.id ℝ R3) 0 :=
    ((hasFDerivAt_id 0).sub_const v).const_smul s
  have h3 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun u : R3 => s • (u - v)) 0 := by
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (D := s • ContinuousLinearMap.id ℝ R3) rfl rfl ?_ ?_
    · rw [mfderiv_eq_fderiv, hf.fderiv]
    · rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
        LinearMap.det_id, mul_one]
      exact pow_pos hs _
  have hcomp : (fun u : R3 => Knot.stereoInv (s • (u - v))) = g ∘ Knot.stereoInv :=
    funext fun u => (similarity_stereoInv v hs u).symm
  have h4 := Manifold.Orientation.PreservesAt.comp (Knot.preserves_stereoInv _) h3
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _) (mdifferentiableAt_iff_differentiableAt.2
      hf.differentiableAt)
  have h5 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (g ∘ Knot.stereoInv) 0 := hcomp ▸ h4
  exact (Knot.preserves_stereoInv 0).of_comp_right h5 (g.contMDiff.mdifferentiable (by simp) _)
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)

/-- Similarities compose to similarities. -/
theorem similarity_trans (v v' : R3) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    (similarity v s hs).trans (similarity v' s' hs') =
      similarity (v + s⁻¹ • v') (s * s') (mul_pos hs hs') := by
  refine Diffeomorph.ext fun x => ?_
  show similarity v' s' hs' (similarity v s hs x) = _
  by_cases hx : x = Pole.pole
  · simp [hx]
  · have hne : x ≠ Knot.spherePole := by rwa [spherePole_eq_pole]
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne, similarity_stereoInv,
      similarity_stereoInv, similarity_stereoInv]
    congr 1
    simp only [smul_sub, smul_add, smul_smul]
    rw [show s * s' * s⁻¹ = s' by field_simp, mul_comm s' s]
    abel

/-- Scaling by one is the identity of the sphere. -/
theorem similarity_zero_one (h : (0 : ℝ) < 1) :
    similarity 0 1 h = Diffeomorph.refl (𝓡 3) S3 ∞ := by
  refine Diffeomorph.ext fun x => ?_
  by_cases hx : x = Pole.pole
  · simp [hx]
  · have hne : x ≠ Knot.spherePole := by rwa [spherePole_eq_pole]
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne, similarity_stereoInv]
    simp

/-- Equal data give equal similarities. -/
theorem similarity_congr {v v' : R3} {s s' : ℝ} {hs : 0 < s} {hs' : 0 < s'} (hv : v = v')
    (e : s = s') : similarity v s hs = similarity v' s' hs' := by
  subst hv e
  rfl

theorem simScale_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < 1 + Real.smoothTransition u * (s - 1) := by
  rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
  · rw [h]; linarith
  · nlinarith [mul_nonneg (Real.smoothTransition.nonneg u) hs.le]

/-- A motion of space from the identity to a similarity. -/
def similarityMotion (v : R3) (s : ℝ) (hs : 0 < s) : SpaceMotion ℝ where
  toFun u x := (1 + Real.smoothTransition u * (s - 1)) • (x - Real.smoothTransition u • v)
  contDiff' := (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    contDiff_const)).smul (contDiff_snd.sub
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
  injective' u := fun x y h =>
    sub_left_injective (smul_right_injective _ (simScale_pos hs u).ne' h)
  fderiv_injective' u x := by
    have hpos : 0 < 1 + Real.smoothTransition u * (s - 1) := simScale_pos hs u
    have h : HasFDerivAt
        (fun x : R3 => (1 + Real.smoothTransition u * (s - 1)) • (x - Real.smoothTransition u • v))
        ((1 + Real.smoothTransition u * (s - 1)) • ContinuousLinearMap.id ℝ R3) x :=
      ((hasFDerivAt_id x).sub_const (Real.smoothTransition u • v)).const_smul
        (1 + Real.smoothTransition u * (s - 1))
    rw [h.fderiv]
    exact fun a b e => smul_right_injective R3 hpos.ne' e

@[simp] theorem similarityMotion_zero (v : R3) {s : ℝ} (hs : 0 < s) (x : R3) :
    (similarityMotion v s hs).toFun 0 x = x := by
  simp [similarityMotion]

@[simp] theorem similarityMotion_one (v : R3) {s : ℝ} (hs : 0 < s) (x : R3) :
    (similarityMotion v s hs).toFun 1 x = s • (x - v) := by
  simp [similarityMotion]

end Lasagna.GlTwo

end
