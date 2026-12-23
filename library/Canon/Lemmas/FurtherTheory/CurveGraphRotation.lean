/-
The rotation of order four of the sphere with five punctures, and three of its curves.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.Homeotopy
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# A rotation that moves curves to their images and not to their preimages

The plane without the four points `±1`, `±i` is a sphere with five punctures, so `3 g - 3 + n = 2`.
The quarter rotation `z ↦ i z` preserves its orientation and permutes four of the punctures.  The
circle of radius `1` about `(1 + i) / 2` encloses `1` and `i`; its image encloses `i` and `-1`,
its preimage `-i` and `1`, and the three classes of curves are different.

## Main results

* `FurtherTheory.CurveGraphRotation.rotation_mem`: the rotation preserves the orientation.
* `FurtherTheory.CurveGraphRotation.rotation_image`: it turns every round circle by a quarter.
* `FurtherTheory.CurveGraphRotation.isEssentialCurve_curve`: the three circles are essential.
* `FurtherTheory.CurveGraphRotation.not_isotopicB_curve`: round circles of radius `1`, one
  enclosing a puncture that the other does not enclose, are not isotopic.
-/

namespace FurtherTheory.CurveGraphRotation

open Surface Manifold Topology Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

/-- The four punctures `1`, `i`, `-1`, `-i` in the plane. -/
def corners : Set ℂ := {1, I, -1, -I}

/-- There are finitely many punctures. -/
theorem finite_corners : corners.Finite :=
  (((finite_singleton _).insert _).insert _).insert _

/-- Multiplication by `i` permutes the punctures. -/
theorem I_mul_mem_corners_iff (z : ℂ) : I * z ∈ corners ↔ z ∈ corners := by
  simp only [corners, mem_insert_iff, mem_singleton_iff]
  have h : ∀ w : ℂ, I * z = w ↔ z = -I * w := fun w => by
    constructor
    · rintro rfl
      ring_nf
      simp
    · rintro rfl
      ring_nf
      simp
  simp only [h, neg_mul, mul_neg, mul_one, I_mul_I, neg_neg]
  tauto

/-- The coordinates of the plane. -/
def coord : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The plane without the four points, as an open submanifold. -/
def surface : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨coord ⁻¹' cornersᶜ, finite_corners.isClosed.isOpen_compl.preimage coord.continuous⟩

/-- The orientation of the plane, restricted. -/
def orientation : Manifold.Orientation (𝓡 2) ↥surface :=
  (Manifold.Orientation.ofModel (𝓡 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation).restrictOpens surface

/-- The submanifold is the subset of the complex plane. -/
def toPlane : ↥surface ≃ₜ ↥cornersᶜ :=
  coord.toHomeomorph.subtype fun _ => Iff.rfl

/-- The quarter rotation of the plane. -/
def planeRotation : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (coord.trans (_root_.rotation ⟨I, mem_sphere_zero_iff_norm.2 (by simp)⟩)).trans coord.symm

/-- In the coordinates it is multiplication by `i`. -/
theorem coord_planeRotation (x : EuclideanSpace ℝ (Fin 2)) :
    coord (planeRotation x) = I * coord x := by
  refine (coord.apply_symm_apply _).trans ?_
  exact _root_.rotation_apply _ _

/-- The quarter rotation of the surface. -/
def rotation : ↥surface ≃ₜ ↥surface :=
  planeRotation.toHomeomorph.subtype fun x => by
    show coord x ∈ cornersᶜ ↔ coord (planeRotation x) ∈ cornersᶜ
    rw [coord_planeRotation]
    exact (I_mul_mem_corners_iff _).not.symm

/-- The linear rotation has determinant one. -/
theorem det_planeRotation :
    LinearMap.det (planeRotation.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  have h := LinearMap.det_conj
    ((_root_.rotation ⟨I, mem_sphere_zero_iff_norm.2 (by simp)⟩).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
    coord.toLinearEquiv.symm
  refine Eq.trans (congrArg _ (LinearMap.ext fun x => ?_)) (h.trans ?_)
  · rfl
  · exact det_rotation _

/-- The rotation preserves the orientation. -/
theorem rotation_mem : rotation ∈ homeoGroup orientation (∅ : Set ↥surface) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planeRotation.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContMDiff (𝓡 2) (𝓡 2) ∞ L := L.contDiff.contMDiff
  have hval : ∀ x : ↥surface,
      (rotation x : EuclideanSpace ℝ (Fin 2)) = L (x : EuclideanSpace ℝ (Fin 2)) := fun _ => rfl
  have hd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) rotation x := fun x => by
    have hsub : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : ↥surface → EuclideanSpace ℝ (Fin 2)) :=
      contMDiff_subtype_val
    have heq : Subtype.val ∘ rotation = L ∘ Subtype.val := funext hval
    have this : ContMDiff (𝓡 2) (𝓡 2) ∞ rotation :=
      (ContMDiff.subtypeVal_comp_iff surface _).1 (heq ▸ hL.comp hsub)
    exact this.mdifferentiableAt (by simp)
  have hp : ∀ x, (Manifold.Orientation.ofModel (𝓡 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 2)
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation) L x := fun x => by
    refine ⟨planeRotation.toLinearEquiv, fun v => ?_,
      (Manifold.Orientation.reindex_finCongr_self _ _).trans
        ((_root_.Orientation.map_eq_iff_det_pos
          (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
          planeRotation.toLinearEquiv (Fintype.card_fin _)).2
            (det_planeRotation ▸ zero_lt_one))⟩
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  exact ⟨Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt (fun x _ => hd x)
    fun x _ => Manifold.Orientation.preserves_restrictOpens_of_comp hval hd
      (fun y _ => hL.mdifferentiableAt (by simp)) (fun y _ => hp y) x,
    fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx, image_empty _⟩

/-- The unit circle about `c`, as a subset of the surface. -/
def curve (c : ℂ) : Set ↥surface := {x | coord x.1 ∈ sphere c 1}

/-- The rotation turns circles by a quarter. -/
theorem rotation_image (c : ℂ) : rotation '' curve c = curve (I * c) := by
  have key : ∀ x : ↥surface, rotation x ∈ curve (I * c) ↔ x ∈ curve c := fun x => by
    show coord (planeRotation x.1) ∈ sphere (I * c) 1 ↔ coord x.1 ∈ sphere c 1
    rw [coord_planeRotation, mem_sphere_iff_norm, mem_sphere_iff_norm, ← mul_sub, norm_mul,
      norm_I, one_mul]
  ext y
  obtain ⟨x, rfl⟩ := rotation.surjective y
  rw [rotation.injective.mem_set_image]
  exact (key x).symm

/-- A circle of radius one that encloses two of the punctures, leaves one outside and avoids all
of them is essential. -/
theorem isEssentialCurve_curve {c u v w : ℂ} (hS : sphere c 1 ⊆ cornersᶜ) (hu : u ∈ corners)
    (hv : v ∈ corners) (hw : w ∈ corners) (huv : u ≠ v) (hcu : u ∈ ball c 1) (hcv : v ∈ ball c 1)
    (hcw : w ∉ ball c 1) : IsEssentialCurve (curve c) := by
  have h : IsEssentialCurve {x : ↥cornersᶜ | (x : ℂ) ∈ sphere c 1} := by
    refine ⟨PuncturedPlane.exists_isEmbedding_circle one_pos hS, fun h => ?_, fun h => ?_⟩
    · exact ((PuncturedPlane.exists_isEmbedding_closedBall_iff one_pos hS).1 h
        (ball_subset_closedBall hcu)) hu
    · rcases (PuncturedPlane.exists_isClosedEmbedding_iff
        (by rw [compl_compl]; exact finite_corners) one_pos hS).1 h with ⟨p, hp⟩ | hsub
      · have mem : ∀ q ∈ corners, q ∈ ball c 1 → q = p := fun q hq hb => by
          rw [← mem_singleton_iff, ← hp, compl_compl]
          exact ⟨hq, hb⟩
        exact huv ((mem u hu hcu).trans (mem v hv hcv).symm)
      · exact hcw (hsub (by rwa [compl_compl]))
  have h' := h.image toPlane.symm
  convert h' using 1
  ext x
  constructor
  · exact fun hx => ⟨toPlane x, hx, toPlane.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    show (toPlane (toPlane.symm y) : ℂ) ∈ sphere c 1
    rwa [toPlane.apply_symm_apply]

/-- The direction of a non-zero complex number. -/
def unit (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [w.2])⟩

/-- The direction depends continuously on the number. -/
theorem continuous_unit : Continuous unit :=
  Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun w =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)) _

/-- Non-vanishing functions joined through non-vanishing functions have directions of one
degree. -/
theorem degree_unit_eq (f g : C(Circle, Circle)) (w : unitInterval × Circle → ℂ)
    (hw : Continuous w) (hne : ∀ p, w p ≠ 0) (h0 : ∀ z, f z = unit ⟨w (0, z), hne _⟩)
    (h1 : ∀ z, g z = unit ⟨w (1, z), hne _⟩) : Circle.degree f = Circle.degree g :=
  Circle.degree_eq_of_homotopic
    ⟨{ toFun := fun p => unit ⟨w p, hne p⟩
       continuous_toFun := continuous_unit.comp (hw.subtype_mk hne)
       map_zero_left := fun z => (h0 z).symm
       map_one_left := fun z => (h1 z).symm }⟩

/-- Circles of radius one are not isotopic when a puncture is inside the first and outside the
second: loops on them wind once and not at all around it. -/
theorem not_isotopicB_curve {c d p : ℂ} (hc : sphere c 1 ⊆ cornersᶜ) (hp : p ∈ corners)
    (hin : ‖c - p‖ < 1) (hout : 1 < ‖d - p‖) : ¬ IsotopicB (curve c) (curve d) := by
  intro h
  have hoff : ∀ x : ↥surface, coord x.1 - p ≠ 0 := fun x => sub_ne_zero.2 fun hx => x.2 (hx ▸ hp)
  let from_p : C(↥surface, Circle) :=
    ⟨fun x => unit ⟨coord x.1 - p, hoff x⟩, continuous_unit.comp (by fun_prop)⟩
  let loop : C(Circle, ↥surface) :=
    ⟨fun z => toPlane.symm ⟨c + z, hc (mem_sphere_iff_norm.2 (by simp [Circle.norm_coe]))⟩,
      by fun_prop⟩
  have hloop : ∀ z, coord (loop z).1 = c + z := fun z => coord.apply_symm_apply _
  obtain ⟨δ, hδ, hhom⟩ := h.exists_homotopic loop fun z => by
    show coord (loop z).1 ∈ sphere c 1
    rw [hloop, mem_sphere_iff_norm]
    simp [Circle.norm_coe]
  have hdeg := Circle.degree_eq_of_homotopic
    (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl from_p) hhom)
  have hl : Circle.degree (from_p.comp loop) = 1 := by
    rw [← Circle.degree_id]
    refine degree_unit_eq _ _ (fun q => (q.2 : ℂ) + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (c - p))
      (by fun_prop) (fun q hq => ?_) (fun z => ?_) fun z => ?_
    · have h' := congrArg norm (eq_neg_of_add_eq_zero_left hq)
      rw [Circle.norm_coe, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [q.1.2.2])] at h'
      nlinarith [q.1.2.1, norm_nonneg (c - p)]
    · refine congrArg unit (Subtype.ext ?_)
      show coord (loop z).1 - p = (z : ℂ) + ((1 - (0 : ℝ) : ℝ) : ℂ) * (c - p)
      rw [hloop]
      push_cast
      ring
    · refine Circle.ext ?_
      show (z : ℂ) = ((z : ℂ) + ((1 - (1 : ℝ) : ℝ) : ℂ) * (c - p)) / (‖_‖ : ℂ)
      simp [Circle.norm_coe]
  have hd : d - p ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hout
    linarith
  have hr : Circle.degree (from_p.comp δ) = 0 := by
    rw [← Circle.degree_const (unit ⟨d - p, hd⟩)]
    refine degree_unit_eq _ _
      (fun q => ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (coord (δ q.2).1 - d) + (d - p))
      (by fun_prop) (fun q hq => ?_) (fun z => ?_) fun z => ?_
    · have h' := congrArg norm (eq_neg_of_add_eq_zero_right hq)
      rw [norm_neg, norm_mul, mem_sphere_iff_norm.1 (hδ q.2), Complex.norm_real,
        Real.norm_of_nonneg (by linarith [q.1.2.2])] at h'
      linarith [q.1.2.1]
    · refine congrArg unit (Subtype.ext ?_)
      show coord (δ z).1 - p = ((1 - (0 : ℝ) : ℝ) : ℂ) * (coord (δ z).1 - d) + (d - p)
      push_cast
      ring
    · refine congrArg unit (Subtype.ext ?_)
      show d - p = ((1 - (1 : ℝ) : ℝ) : ℂ) * (coord (δ z).1 - d) + (d - p)
      simp
  rw [hl, hr] at hdeg
  exact one_ne_zero hdeg

/-- The centre of the circle around `1` and `i`. -/
def centre : ℂ := (1 + I) / 2

/-- The three circles avoid the punctures. -/
theorem sphere_centre_subset (k : Fin 4) : sphere (I ^ (k : ℕ) * centre) 1 ⊆ cornersᶜ := by
  intro z hz hmem
  rw [mem_sphere_iff_norm, Complex.norm_def, Real.sqrt_eq_one] at hz
  simp only [corners, mem_insert_iff, mem_singleton_iff] at hmem
  fin_cases k <;> rcases hmem with rfl | rfl | rfl | rfl <;>
    norm_num [centre, normSq_apply, pow_succ] at hz

/-- The circle around `1` and `i` is essential. -/
theorem isEssentialCurve_centre : IsEssentialCurve (curve centre) := by
  refine isEssentialCurve_curve (u := 1) (v := I) (w := -1) ?_ (by simp [corners])
    (by simp [corners]) (by simp [corners]) ?_ ?_ ?_ ?_
  · simpa using sphere_centre_subset 0
  · intro h
    simpa using congrArg Complex.im h
  all_goals
    rw [mem_ball_iff_norm, Complex.norm_def, Real.sqrt_lt' one_pos]
    norm_num [centre, normSq_apply]

/-- Its image under the rotation, the circle around `i` and `-1`, is essential. -/
theorem isEssentialCurve_next : IsEssentialCurve (curve (I * centre)) :=
  rotation_image centre ▸ isEssentialCurve_centre.image rotation

/-- The inverse rotation turns circles back. -/
theorem rotation_symm_image (c : ℂ) : rotation.symm '' curve c = curve (-I * c) := by
  apply rotation.injective.image_injective
  rw [rotation.image_symm, image_preimage_eq _ rotation.surjective, rotation_image]
  congr 1
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- Its preimage, the circle around `-i` and `1`, is essential. -/
theorem isEssentialCurve_previous : IsEssentialCurve (curve (-I * centre)) :=
  rotation_symm_image centre ▸ isEssentialCurve_centre.image rotation.symm

/-- The image is isotopic neither to the circle nor to its preimage. -/
theorem not_isotopicB_next :
    ¬ IsotopicB (curve (I * centre)) (curve centre) ∧
      ¬ IsotopicB (curve (I * centre)) (curve (-I * centre)) := by
  have hS : sphere (I * centre) 1 ⊆ cornersᶜ := by simpa using sphere_centre_subset 1
  constructor <;>
    refine not_isotopicB_curve (p := -1) hS (by simp [corners]) ?_ ?_ <;>
    (rw [Complex.norm_def]
     first
      | rw [Real.sqrt_lt' one_pos]
      | rw [Real.lt_sqrt zero_le_one]
     norm_num [centre, normSq_apply])

end

end FurtherTheory.CurveGraphRotation
