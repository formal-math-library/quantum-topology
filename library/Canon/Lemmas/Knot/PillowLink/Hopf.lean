/-
Hopf links and mirror images in Schubert's normal form.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.HopfOpenBook
import Canon.Lemmas.Knot.HopfPairDirections
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.Topology.SphereOrientationHomotopy

/-!
# Hopf links and mirror images in Schubert's normal form

The Hopf link of the two axes of `ℂ²`, both directed counterclockwise, is in the position of
Schubert's normal form for the slope `(1, 2)`.  A reflection of the sphere carries the normal form
for `q` to that for `-q`, so the Hopf link with one component run backwards is in the position for
the slope `(-1, 2)`.  It is not equivalent to the Hopf link as an oriented link.

## Main results

* `Knot.PillowLink.inPosition_hopfLink`, `Knot.PillowLink.inPosition_hopfLink_neg`
* `Knot.PillowLink.inPosition_sphereMirror`
* `Knot.PillowLink.not_orientedLinkEquivalent_hopfLink_neg`
-/

open Metric Set
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### The Hopf link -/

/-- The square of the factor of the unitary map. -/
theorem inv_sqrt_two_mul_self : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two]

/-- The unitary map that carries the axes of `ℂ²` to the lines of `(1, 1)` and `(i, -i)`. -/
def hopfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := (√2)⁻¹ • !₂[v 0 - v 3, v 1 + v 2, v 0 + v 3, v 1 - v 2]
  invFun v := (√2)⁻¹ • !₂[v 0 + v 2, v 1 + v 3, v 1 - v 3, v 2 - v 0]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i
    · simp; linear_combination 2 * v 0 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 1 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 2 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 3 * inv_sqrt_two_mul_self
  right_inv v := by
    ext i
    fin_cases i
    · simp; linear_combination 2 * v 0 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 1 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 2 * inv_sqrt_two_mul_self
    · simp; linear_combination 2 * v 3 * inv_sqrt_two_mul_self
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_four, mul_pow]
    ring

/-- The unitary map has determinant one. -/
theorem det_hopfTurn : LinearMap.det (hopfTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (hopfTurn.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (√2)⁻¹ • !![1, 0, 0, -1; 0, 1, 1, 0; 1, 0, 0, 1; 0, 1, -1, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [hopfTurn]
  rw [h, Matrix.det_smul]
  have h4 : √2 ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h4]
  norm_num

/-- The Hopf link is in the position of Schubert's normal form for the slope `(1, 2)`. -/
theorem inPosition_hopfLink :
    InPosition (arcs 2 1) (fun b t => pillowPoint 1 t b) (HopfBook.link 1) := by
  refine InPosition.of_equivalent ?_ (inPosition_torusLink 2)
  refine ⟨(Manifold.sphereDiffeomorph (n := 3) hopfTurn).toHomeomorph, Equiv.refl _,
    fun _ => OrderIso.refl ℝ,
    Sphere.isOrientationPreserving_of_det_eq_one hopfTurn det_hopfTurn fun _ => rfl,
    fun _ _ => rfl, fun i t => Subtype.ext ?_⟩
  have h0 : torusCurve 2 2 0 t = torusPoint (1 / √2) (1 / √2) t t := by
    simp [torusCurve]
  have h1 : torusCurve 2 2 1 t =
      torusPoint (1 / √2) (1 / √2) (t + Real.pi / 2) (t - Real.pi / 2) := by
    rw [torusCurve]
    congr 1 <;> norm_num <;> ring
  show hopfTurn (HopfBook.curve 1 i t) = torusCurve 2 2 i t
  fin_cases i
  · refine Eq.trans ?_ h0.symm
    ext j
    fin_cases j <;> simp [hopfTurn, HopfBook.curve, torusPoint]
  · refine Eq.trans ?_ h1.symm
    ext j
    fin_cases j <;> simp [hopfTurn, HopfBook.curve, torusPoint, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

open HopfPair in
/-- The Hopf link is not equivalent, as an oriented link, to the Hopf link with the second component
run backwards. -/
theorem not_orientedLinkEquivalent_hopfLink_neg :
    ¬ OrientedLinkEquivalent (HopfBook.link 1) (HopfBook.link (-1)) := by
  have h0 : ∀ e t, HopfBook.link e 0 t = fibrePoint firstAxis t := fun e t =>
    coord_injective (Subtype.ext (by
      rw [coord_fibrePoint_firstAxis]
      simp [coord, complexPair, HopfBook.link_apply, HopfBook.curve, Complex.ext_iff,
        Complex.exp_re, Complex.exp_im]))
  have h1 : ∀ (e : ℤˣ) t, HopfBook.link e 1 t = fibrePoint secondAxis (e * t) := fun e t =>
    coord_injective (Subtype.ext (by
      rw [coord_fibrePoint_secondAxis]
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [coord, complexPair, HopfBook.link_apply, HopfBook.curve, Complex.ext_iff,
          Complex.exp_re, Complex.exp_im]))
  rintro ⟨g, σ, θ, hg, hθ, hγ⟩
  have hid := Sphere.homotopic_id_of_isOrientationPreserving (g : C(Sphere3, Sphere3)) g.injective
    (fun _ => rfl) hg
  have hc : ∀ i, Continuous (θ i) := fun i => (θ i).continuous
  have hn : ∀ i t, -θ i (t + 2 * Real.pi) = -θ i t - 2 * Real.pi := fun i t => by rw [hθ]; ring
  have hγ1 : ∀ t, g (fibrePoint secondAxis t) = HopfBook.link (-1) (σ 1) (θ 1 t) := fun t => by
    rw [← hγ, h1, Units.val_one, Int.cast_one, one_mul]
  have hγ0 : ∀ t, g (fibrePoint firstAxis t) = HopfBook.link (-1) (σ 0) (θ 0 t) := fun t => by
    rw [← hγ, h0]
  rcases (by decide : ∀ σ : Fin 2 ≃ Fin 2, σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0) σ with
    ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact not_homotopic_id_of_axes (g : C(Sphere3, Sphere3)) g.injective (hc 0) (hc 1).neg (hθ 0)
      (hn 1) (fun t => (hγ0 t).trans (by rw [e0, h0]))
      (fun t => (hγ1 t).trans (by rw [e1, h1]; simp)) hid
  · refine not_homotopic_id_of_axes ((g : C(Sphere3, Sphere3)).comp swapAxes)
      (g.injective.comp (Function.LeftInverse.injective swapAxes_swapAxes)) (hc 1) (hc 0).neg (hθ 1)
      (hn 0) (fun t => ?_) (fun t => ?_)
      (hid.comp (linearMap_homotopic_id (0, 1) (1, 0) (by norm_num)))
    · rw [ContinuousMap.comp_apply, swapAxes_firstAxis]
      exact (hγ1 t).trans (by rw [e1, h0])
    · rw [ContinuousMap.comp_apply, swapAxes_secondAxis]
      exact (hγ0 t).trans (by rw [e0, h1]; simp)

/-! ### Mirror images -/

/-- An orientation-preserving homeomorphism of the sphere, conjugated by a linear isometry,
preserves the orientation. -/
theorem preservesSphereOrientation_conj
    {g r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (hr : ∀ x, (r x).1 = R x.1)
    (hg : PreservesSphereOrientation g) :
    PreservesSphereOrientation (r.symm.trans (g.trans r)) := by
  obtain ⟨F, hF, hx⟩ := hg
  have hs : ∀ x, (r.symm x).1 = R.symm x.1 := fun x => by
    rw [← R.symm_apply_apply (r.symm x).1, ← hr, r.apply_symm_apply]
  refine ⟨R ∘ F ∘ R.symm, fun p s h => ?_, fun x _ => ?_⟩
  · show R (F (R.symm (s • p.1.1))) = s • (r (g (r.symm p.1))).1
    rw [map_smul, ← hs, hF ⟨r.symm p.1, trivial⟩ s h, map_smul, hr]
  · have h := (hx (r.symm x) (by simp)).conj R.toContinuousLinearEquiv
    rwa [hs, show R.toContinuousLinearEquiv (R.symm x.1) = x.1 from R.apply_symm_apply x.1] at h

/-- The half turn that changes the signs of the last two coordinates. -/
def halfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (SphereDegree.coordReflection 2).trans (SphereDegree.coordReflection 3)

/-- The half turn has determinant one. -/
theorem det_halfTurn : LinearMap.det (halfTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  change LinearMap.det
    (((SphereDegree.coordReflection (3 : Fin 4)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((SphereDegree.coordReflection (2 : Fin 4)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 1
  rw [LinearMap.det_comp, SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
  norm_num

/-- The mirror image, followed by the half turn, changes the sign of the last coordinate. -/
theorem halfTurn_sphereMirrorMap (x : EuclideanSpace ℝ (Fin 4)) :
    halfTurn (sphereMirrorMap x) = !₂[x 0, x 1, x 2, -x 3] := by
  rw [sphereMirrorMap_apply]
  ext j
  fin_cases j <;> simp [halfTurn, SphereDegree.coordReflection_apply]

/-- A change of sign of the last coordinate changes that of the first coordinate in the
pillowcase. -/
theorem pillowPoint_neg (ε x y : ℝ) : !₂[pillowPoint ε x y 0, pillowPoint ε x y 1,
    pillowPoint ε x y 2, -pillowPoint ε x y 3] = pillowPoint ε (-x) y := by
  ext j
  fin_cases j <;> simp [pillowPoint]

/-- The reflection keeps the bridges. -/
theorem pillowPoint_neg_bridge {b : ℝ} (hb : b ∈ ({0, 1} : Set ℝ)) (t : ℝ) :
    pillowPoint 1 (-t) b = pillowPoint 1 t b := by
  rcases hb with rfl | rfl <;> simp [pillowPoint]

variable {n : ℕ} {p : ℕ} {q : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A reflection carries the arcs of Schubert's normal form for `q` to those for `-q`. -/
theorem image_arcs_neg
    {m : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hm : ∀ x, (m x).1 = !₂[x.1 0, x.1 1, x.1 2, -x.1 3]) : m '' arcs p q = arcs p (-q) := by
  have hmm : ∀ x, m (m x) = x := fun x => Subtype.ext (by
    rw [hm, hm]
    ext j
    fin_cases j <;> simp)
  have harcs : ∀ (q : ℤ) z, z ∈ arcs p q → m z ∈ arcs p (-q) := by
    rintro q z ⟨t, ht, b, hb, h | h⟩
    · exact ⟨t, ht, b, hb, Or.inl (by rw [hm, h, pillowPoint_neg, pillowPoint_neg_bridge hb])⟩
    · exact ⟨t, ht, b, hb, Or.inr (by rw [hm, h, pillowPoint_neg, Int.cast_neg, neg_mul])⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact harcs q y hy
  · intro hz
    exact ⟨m z, neg_neg q ▸ harcs (-q) z hz, hmm z⟩

/-- The mirror image of a link in the position of Schubert's normal form for `q` is in that for
`-q`. -/
theorem inPosition_sphereMirror (hK : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) :
    InPosition (arcs p (-q)) (fun b t => pillowPoint 1 t b) K.sphereMirror := by
  obtain ⟨g, hg, hgA, hgβ⟩ := hK
  obtain ⟨r, hr⟩ : ∃ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ x, (r x).1 = sphereMirrorMap x.1 :=
    ⟨(Manifold.sphereDiffeomorph (n := 3) sphereMirrorMap).toHomeomorph, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ x, (s x).1 = halfTurn x.1 :=
    ⟨(Manifold.sphereDiffeomorph (n := 3) halfTurn).toHomeomorph, fun _ => rfl⟩
  have hm : ∀ x, (s (r x)).1 = !₂[x.1 0, x.1 1, x.1 2, -x.1 3] := fun x => by
    rw [hs, hr, halfTurn_sphereMirrorMap]
  have hK : ∀ i t, r.symm (K.sphereMirror i t) = K i t := fun i t =>
    r.symm_apply_eq.2 (Subtype.ext (hr _).symm)
  have hso : PreservesSphereOrientation s :=
    Sphere.isOrientationPreserving_of_det_eq_one halfTurn det_halfTurn fun x => hs x
  refine ⟨(r.symm.trans (g.trans r)).trans s, Sphere.IsOrientationPreserving.comp isOpen_univ hso
    (preservesSphereOrientation_conj sphereMirrorMap hr hg), ?_, fun b hb => ?_⟩
  · rw [← image_arcs_neg hm, ← hgA, image_image]
    ext z
    simp only [mem_image, Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, congrArg (fun y => s (r (g y))) (hK i t).symm⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, congrArg (fun y => s (r (g y))) (hK i t)⟩
  · obtain ⟨i, θ, h⟩ := hgβ b hb
    refine ⟨i, θ, fun t ht => ?_⟩
    show (s (r (g (r.symm (K.sphereMirror i (θ t)))))).1 = _
    rw [hK, hm, h t ht, pillowPoint_neg, pillowPoint_neg_bridge hb]

/-- The Hopf link with the second component run backwards is in the position of Schubert's normal
form for the slope `(-1, 2)`. -/
theorem inPosition_hopfLink_neg :
    InPosition (arcs 2 (-1)) (fun b t => pillowPoint 1 t b) (HopfBook.link (-1)) := by
  refine InPosition.of_equivalent ⟨Homeomorph.refl _, Equiv.refl _,
    ![OrderIso.refl ℝ, OrderIso.addRight Real.pi], Sphere.isOrientationPreserving_id,
    fun i t => ?_, fun i t => Subtype.ext ?_⟩ (inPosition_sphereMirror inPosition_hopfLink)
  · fin_cases i
    · rfl
    · exact add_right_comm t (2 * Real.pi) Real.pi
  · show HopfBook.curve (-1) i t = sphereMirrorMap (HopfBook.curve 1 i _)
    rw [sphereMirrorMap_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [HopfBook.curve]

end Knot.PillowLink
