/-
Moving framed links of the 3-sphere given by curves of `ℂ²` up to positive multiples.
-/
import Canon.Lemmas.Analysis.PlaneRotation
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Isotopy
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Families of rays

A link of the 3-sphere may be given by curves in `ℂ²` and read on the rays through their points.
When a smooth family of such curves with fields stays off the cone `|y| = 2|x|`, a rotation takes
a point of this cone to the pole of the stereographic projection, so that framed isotopy extension
in `ℝ³` moves the first link of the family to the last one.

## Main results

* `Lasagna.EndLinkModel.IsRayImage`: the link given by curves and fields in `ℂ²`.
* `Lasagna.EndLinkModel.exists_preserves_isMappedTo_of_rayFamily`: the first link of a family is
  carried to the last one by an orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Set InnerProductGeometry

noncomputable section

namespace Lasagna.EndLinkModel

open SphereSquare (complexCoords unitPoint)

/-- The sphere link `K` consists of the rays through the curves `c`, with the images of the
fields `ν`. -/
def IsRayImage {n : ℕ} (K : SphereLink) (c ν : Fin n → ℝ → ℂ × ℂ) : Prop :=
  K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨unitPoint (c i t),
    a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (c i s)) t (1 : ℝ)⟩} ∧
  K.framing = {v | ∃ i t, v = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨c i t, ν i t⟩}

/-- The first coordinate vector of `ℝ⁴`. -/
def firstAxis : (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.single 0 1

/-- The last coordinate vector of `ℝ⁴`. -/
def lastAxis : (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.single 3 1

/-- The rotation of the plane of the first and last coordinates by `u` times `arctan (1/2)`. -/
def tilt (u : ℝ) : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
  planeRotationEquiv firstAxis lastAxis (by simp [firstAxis]) (by simp [lastAxis])
    (by simp [firstAxis, lastAxis, EuclideanSpace.inner_single_left]) (u * Real.arctan 2⁻¹)

/-- The tilt as a diffeomorphism of the sphere. -/
def tiltDiffeo (u : ℝ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (sphere (0 :
    EuclideanSpace ℝ (Fin 4)) 1) where
  toEquiv := Manifold.sphereEquiv (tilt u)
  contMDiff_toFun :=
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
    (Manifold.contMDiff_sphereEquiv (n := 3) (tilt u)).of_le le_top
  contMDiff_invFun :=
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
    (Manifold.contMDiff_sphereEquiv (n := 3) (tilt u).symm).of_le le_top

/-- The tilt preserves the orientation of the sphere. -/
theorem preserves_tiltDiffeo :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (tiltDiffeo 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family tiltDiffeo ?_ ?_ 1
  · refine ContMDiff.codRestrict_sphere (f := fun q : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 4))
      1) => tilt q.1 (q.2 : (EuclideanSpace ℝ (Fin 4)))) ?_ fun q =>
      (tiltDiffeo q.1 q.2).2
    exact ((contDiff_planeRotation firstAxis lastAxis).contMDiff).comp
      (f := fun q : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (q.1 * Real.arctan 2⁻¹, (q.2
          : (EuclideanSpace ℝ (Fin 4)))))
      (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd))
  · ext1 x
    refine Subtype.ext ?_
    show tilt 0 (x : (EuclideanSpace ℝ (Fin 4))) = x
    simp [tilt]

/-- The tilted vector of a pair. -/
def tiltedVec (z : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 4)) := tilt 1 (complexCoords.symm z)

/-- The stereographic image of the tilted ray through a pair. -/
def tiltProj (z : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 3)) := Knot.stereoProj (‖tiltedVec z‖⁻¹ •
    tiltedVec z)

/-- A pair off the cone is not zero, and its ray is not sent to the pole. -/
theorem tiltedVec_ne {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    tiltedVec z ≠ 0 ∧ (‖tiltedVec z‖⁻¹ • tiltedVec z) 3 ≠ 1 := by
  have h0 : z ≠ 0 := fun h => hz (by simp [h])
  have hne : tiltedVec z ≠ 0 := fun h => h0 <|
    complexCoords.symm.map_eq_zero_iff.1 ((tilt 1).map_eq_zero_iff.1 h)
  refine ⟨hne, fun h => hz ?_⟩
  have hn : 0 < ‖tiltedVec z‖ := norm_pos_iff.2 hne
  simp only [PiLp.smul_apply, smul_eq_mul] at h
  rw [inv_mul_eq_one₀ hn.ne'] at h
  have hsq : tiltedVec z 0 ^ 2 + tiltedVec z 1 ^ 2 + tiltedVec z 2 ^ 2 = 0 := by
    have := Knot.norm_sq_eq_sum_four (tiltedVec z)
    rw [h] at this
    linarith
  have e0 : tiltedVec z 0 = 0 := by nlinarith [sq_nonneg (tiltedVec z 1), sq_nonneg (tiltedVec z 2)]
  have e1 : tiltedVec z 1 = 0 := by nlinarith [sq_nonneg (tiltedVec z 0), sq_nonneg (tiltedVec z 2)]
  have e2 : tiltedVec z 2 = 0 := by nlinarith [sq_nonneg (tiltedVec z 1), sq_nonneg (tiltedVec z 0)]
  simp [tiltedVec, tilt, planeRotation_apply, firstAxis, lastAxis, complexCoords,
    EuclideanSpace.inner_single_left,
    Real.cos_arctan, Real.sin_arctan] at e0 e1 e2
  have hs : (√(1 + ((2 : ℝ) ^ 2)⁻¹))⁻¹ ≠ 0 := by positivity
  have e : z.2.im = 2 * z.1.re := by
    have h' : (z.1.re - z.2.im / 2) * (√(1 + ((2 : ℝ) ^ 2)⁻¹))⁻¹ = 0 := by
      linear_combination e0
    have := (mul_eq_zero.1 h').resolve_right hs
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, e1, e2, e]
  ring

/-- The tilted projection is smooth off the cone. -/
theorem contDiffAt_tiltProj {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    ContDiffAt ℝ ∞ tiltProj z := by
  obtain ⟨h0, h3⟩ := tiltedVec_ne hz
  have hq : ContDiffAt ℝ ∞ tiltedVec z :=
    ((tilt 1).contDiff.comp complexCoords.symm.contDiff).contDiffAt
  have hy : ContDiffAt ℝ ∞ (fun z => ‖tiltedVec z‖⁻¹ • tiltedVec z) z :=
    ((hq.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hq
  have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => (‖tiltedVec z‖⁻¹ • tiltedVec z) j) z :=
    contDiffAt_euclidean.1 hy
  unfold tiltProj Knot.stereoProj
  refine ((contDiffAt_const.sub (hj 3)).inv (sub_ne_zero.2 (Ne.symm h3))).smul
    (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact hj 0
  · exact hj 1
  · exact hj 2

/-- The cone is closed. -/
theorem eventually_off {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 z, ‖w.2‖ ≠ 2 * ‖w.1‖ :=
  (isOpen_ne_fun (continuous_norm.comp continuous_snd)
    (continuous_const.mul (continuous_norm.comp continuous_fst))).mem_nhds hz

/-- The point of the sphere above the tilted projection, in `ℝ⁴`. -/
theorem coe_stereoInv_tiltProj {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    (Knot.stereoInv (tiltProj z) : (EuclideanSpace ℝ (Fin 4))) = ‖tiltedVec z‖⁻¹ • tiltedVec z :=
  Knot.stereoInv_stereoProj (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (tiltedVec_ne hz).1)]) (tiltedVec_ne hz).2

/-- The tilted projection followed by the inverse projection is the tilted point of the ray. -/
theorem stereoInv_tiltProj {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    Knot.stereoInv (tiltProj z) = tiltDiffeo 1 (unitPoint z) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  refine Subtype.ext ((coe_stereoInv_tiltProj hz).trans ?_)
  show _ = tilt 1 (unitPoint z : (EuclideanSpace ℝ (Fin 4)))
  rw [show (unitPoint z : (EuclideanSpace ℝ (Fin 4))) = ‖complexCoords.symm z‖⁻¹ •
      complexCoords.symm z by
    simp [unitPoint, hz0], map_smul]
  rw [tiltedVec, LinearIsometryEquiv.norm_map]

/-- Vectors sent to one vector by the tilted projection differ by a multiple of the point. -/
theorem eq_smul_of_fderiv_tiltProj_eq_zero {z v : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖)
    (h : fderiv ℝ tiltProj z v = 0) : ∃ r : ℝ, v = r • z := by
  obtain ⟨h0, -⟩ := tiltedVec_ne hz
  set f : ℂ × ℂ → (EuclideanSpace ℝ (Fin 4)) := fun w => (Knot.stereoInv (tiltProj w) :
      (EuclideanSpace ℝ (Fin 4))) with hf
  have hd : DifferentiableAt ℝ tiltProj z :=
    (contDiffAt_tiltProj hz).differentiableAt (by simp)
  have hfd : HasFDerivAt f ((fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 3)) => (Knot.stereoInv x :
      (EuclideanSpace ℝ (Fin 4)))) (tiltProj z)).comp
      (fderiv ℝ tiltProj z)) z :=
    (Knot.contDiff_coe_stereoInv.differentiable (by simp) _).hasFDerivAt.comp z hd.hasFDerivAt
  have hnd : DifferentiableAt ℝ (fun w => ‖tiltedVec w‖) z :=
    ((((tilt 1).contDiff (n := ∞)).comp complexCoords.symm.contDiff).differentiable (by simp)
        z).norm ℝ h0
  have hev : tiltedVec =ᶠ[𝓝 z] fun w => ‖tiltedVec w‖ • f w := by
    filter_upwards [eventually_off hz] with w hw
    have hw0 := (tiltedVec_ne hw).1
    simp [hf, coe_stereoInv_tiltProj hw, hw0]
  have hq : HasFDerivAt tiltedVec
      ((tilt 1).toContinuousLinearEquiv.toContinuousLinearMap.comp
        complexCoords.symm.toContinuousLinearMap) z :=
    ((tilt 1).toContinuousLinearEquiv.toContinuousLinearMap.comp
      complexCoords.symm.toContinuousLinearMap).hasFDerivAt
  have he := DFunLike.congr_fun
    (hq.unique ((hnd.hasFDerivAt.smul hfd).congr_of_eventuallyEq hev)) v
  simp [h] at he
  refine ⟨fderiv ℝ (fun w => ‖tiltedVec w‖) z v * ‖tiltedVec z‖⁻¹, ?_⟩
  refine complexCoords.symm.injective ((tilt 1).injective ?_)
  rw [he, map_smul, map_smul, mul_smul]
  congr 1
  simp [hf, coe_stereoInv_tiltProj hz, tiltedVec]

/-- The radial projection is differentiable off the cone. -/
theorem mdifferentiableAt_unitPoint {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint z := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3)
      ((tiltDiffeo 1).symm ∘ (Knot.stereoInv ∘ tiltProj)) z :=
    ((tiltDiffeo 1).symm.mdifferentiable (by simp) _).comp z
      ((Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)).comp z
        ((contDiffAt_tiltProj hz).differentiableAt (by simp)).mdifferentiableAt)
  exact h1.congr_of_eventuallyEq ((eventually_off hz).mono fun w hw => by
    simp [stereoInv_tiltProj hw])

/-- The differential of the tilt on a vector of a ray. -/
theorem tangentMap_tiltDiffeo {z : ℂ × ℂ} (hz : ‖z.2‖ ≠ 2 * ‖z.1‖) (v : ℂ × ℂ) :
    tangentMap (𝓡 3) (𝓡 3) (tiltDiffeo 1) (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨z, v⟩) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨tiltProj z, fderiv ℝ tiltProj z v⟩ := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) tiltProj z :=
    ((contDiffAt_tiltProj hz).differentiableAt (by simp)).mdifferentiableAt
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (tiltProj z) :=
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have he : (Knot.stereoInv ∘ tiltProj) =ᶠ[𝓝 z] (tiltDiffeo 1 ∘ unitPoint) :=
    (eventually_off hz).mono fun w hw => stereoInv_tiltProj hw
  have hu := mdifferentiableAt_unitPoint hz
  rw [← tangentMap_comp_at ⟨z, v⟩ ((tiltDiffeo 1).mdifferentiable (by simp) _) hu]
  have h2 := tangentMap_comp_at (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) hs hd
  have h3 : tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) tiltProj ⟨z, v⟩ = ⟨tiltProj z, fderiv ℝ tiltProj z v⟩ :=
    Bundle.TotalSpace.ext rfl (heq_of_eq (by rw [← mfderiv_eq_fderiv]; rfl))
  rw [h3] at h2
  rw [← h2]
  refine Bundle.TotalSpace.ext he.eq_of_nhds.symm (heq_of_eq ?_)
  rw [tangentMap, tangentMap]
  simp only
  rw [he.mfderiv_eq]
  rfl

/-- The velocity of the ray through a curve. -/
theorem unitPoint_velocity {γ : ℝ → ℂ × ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hz : ‖(γ t).2‖ ≠ 2 * ‖(γ t).1‖) (a : ℝ) :
    (⟨unitPoint (γ t), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (γ s)) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨γ t, a • deriv γ t⟩ := by
  have hu := mdifferentiableAt_unitPoint hz
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (γ s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint (γ t) (deriv γ t) := by
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (unitPoint ∘ γ) t (1 : ℝ) = _
    rw [mfderiv_comp t hu hγ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (γ s)) t (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint (γ t) (a • deriv γ t)
  exact (congrArg (a • ·) hm).trans (map_smul _ a _).symm

/-- The ray link of curves off the cone is carried by the tilt to the image of the projected
framed link. -/
theorem IsRayImage.isMappedTo {n : ℕ} {K K' : SphereLink} {c ν : Fin n → ℝ → ℂ × ℂ}
    {M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hK : IsRayImage K c ν) (hK' :
        IsSphereImage K' M)
    (hc : ∀ i, Differentiable ℝ (c i)) (hoff : ∀ i t, ‖(c i t).2‖ ≠ 2 * ‖(c i t).1‖)
    (hM : ∀ i t, M.toFun i t = tiltProj (c i t) ∧
      M.framing i t = fderiv ℝ tiltProj (c i t) (ν i t)) :
    K.IsMappedTo (tiltDiffeo 1) K' := by
  have hd : ∀ i t, deriv (M.toFun i) t = fderiv ℝ tiltProj (c i t) (deriv (c i) t) := by
    intro i t
    rw [funext fun s => (hM i s).1]
    exact (((contDiffAt_tiltProj (hoff i t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hc i t).hasDerivAt).deriv
  have hv : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) (tiltDiffeo 1) ⟨unitPoint (c i t),
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (c i s)) t (1 : ℝ)⟩ =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M.toFun i t, a • deriv (M.toFun i) t⟩ := fun i t a
          => by
    rw [unitPoint_velocity (hc i t) (hoff i t), tangentMap_tiltDiffeo (hoff i t), map_smul,
      hd, (hM i t).1]
  have hf : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (tiltDiffeo 1)
      (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨c i t, ν i t⟩) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M.toFun i t, M.framing i t⟩ := fun i t => by
    rw [tangentMap_tiltDiffeo (hoff i t), (hM i t).1, (hM i t).2]
  refine ⟨Set.ext fun v => ?_, Set.ext fun v => ?_⟩
  · rw [hK.1, hK'.1]
    constructor
    · rintro ⟨w, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, hv i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, hv i t a⟩
  · rw [hK.2, hK'.2]
    constructor
    · rintro ⟨w, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, hf i t⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, hf i t⟩

/-- A family of curves and fields in `ℂ²` off the cone, injective on rays, immersed on rays and
with fields nowhere tangent on rays. -/
structure RayFamily (n : ℕ) where
  /-- The curves. -/
  curve : ℝ → Fin n → ℝ → ℂ × ℂ
  /-- The fields. -/
  field : ℝ → Fin n → ℝ → ℂ × ℂ
  /-- The curves are smooth in both variables. -/
  contDiff_curve : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve p.1 i p.2
  /-- The fields are smooth in both variables. -/
  contDiff_field : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => field p.1 i p.2
  /-- The curves are periodic. -/
  periodic_curve : ∀ u i, Function.Periodic (curve u i) (2 * Real.pi)
  /-- The fields are periodic. -/
  periodic_field : ∀ u i, Function.Periodic (field u i) (2 * Real.pi)
  /-- The curves avoid the cone. -/
  off : ∀ u i t, ‖(curve u i t).2‖ ≠ 2 * ‖(curve u i t).1‖
  /-- The rays through different points differ. -/
  injective : ∀ u i j s t (r : ℝ), 0 < r → curve u i s = r • curve u j t →
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The rays move along each curve. -/
  velocity_ne : ∀ u i t (b : ℝ), deriv (curve u i) t ≠ b • curve u i t
  /-- The fields are nowhere tangent. -/
  field_ne : ∀ u i t (a b : ℝ), field u i t ≠ a • deriv (curve u i) t + b • curve u i t

namespace RayFamily

variable {n : ℕ} (G : RayFamily n)

/-- The velocity of the projected curve. -/
theorem hasDerivAt_tiltProj (u : ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => tiltProj (G.curve u i s))
      (fderiv ℝ tiltProj (G.curve u i t) (deriv (G.curve u i) t)) t :=
  ((contDiffAt_tiltProj (G.off u i t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((((G.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      t).hasDerivAt

/-- The framed link of `ℝ³` at a parameter. -/
def projected (u : ℝ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := tiltProj (G.curve u i t)
  contMDiff' i := ContDiff.contMDiff <| contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_tiltProj (G.off u i t)).comp t
      ((G.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  periodic' i t := congrArg tiltProj (G.periodic_curve u i t)
  mfderiv_ne_zero' i t h := by
    rw [mfderiv_eq_fderiv] at h
    have h1 : deriv (fun s => tiltProj (G.curve u i s)) t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, h]
      rfl
    rw [(G.hasDerivAt_tiltProj u i t).deriv] at h1
    obtain ⟨r, hr⟩ := eq_smul_of_fderiv_tiltProj_eq_zero (G.off u i t) h1
    exact G.velocity_ne u i t r hr
  injective' i j s t h := by
    have h' := congrArg Knot.stereoInv h
    rw [stereoInv_tiltProj (G.off u i s), stereoInv_tiltProj (G.off u j t)] at h'
    have h'' := (tiltDiffeo 1).injective h'
    have hn : ∀ k r, complexCoords.symm (G.curve u k r) ≠ 0 := fun k r e =>
      G.off u k r (by simp [complexCoords.symm.map_eq_zero_iff.1 e])
    have hu : ∀ k r, (unitPoint (G.curve u k r) : (EuclideanSpace ℝ (Fin 4))) =
        ‖complexCoords.symm (G.curve u k r)‖⁻¹ • complexCoords.symm (G.curve u k r) := fun k r => by
      have : G.curve u k r ≠ 0 := fun e => hn k r (by simp [e])
      simp [unitPoint, this]
    have he := congrArg Subtype.val h''
    simp only [hu, ← map_smul] at he
    have he' := congrArg (‖complexCoords.symm (G.curve u i s)‖ • ·) (complexCoords.symm.injective
        he)
    simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hn i s)), one_smul] at he'
    exact G.injective u i j s t _ (by have := hn i s; have := hn j t; positivity) he'
  framing i t := fderiv ℝ tiltProj (G.curve u i t) (G.field u i t)
  contDiff_framing' i := contDiff_iff_contDiffAt.2 fun t =>
    (((contDiffAt_tiltProj (G.off u i t)).fderiv_right (m := ∞) (by simp)).comp t
      ((G.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt).clm_apply
      ((G.contDiff_field i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  periodic_framing' i t := by simp only [G.periodic_curve u i t, G.periodic_field u i t]
  not_tangent' i t a h := by
    rw [(G.hasDerivAt_tiltProj u i t).deriv, ← map_smul, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨r, hr⟩ := eq_smul_of_fderiv_tiltProj_eq_zero (G.off u i t) h
    exact G.field_ne u i t a r (by rw [← hr]; abel)

/-- The projected links of a family are isotopic as framed links. -/
theorem isotopicB_projected : (G.projected 0).IsotopicB (G.projected 1) :=
  ⟨G.projected, fun i => contDiff_iff_contDiffAt.2 fun p =>
      (contDiffAt_tiltProj (G.off p.1 i p.2)).comp (f := fun q : ℝ × ℝ => G.curve q.1 i q.2) p
        (G.contDiff_curve i).contDiffAt,
    fun i => contDiff_iff_contDiffAt.2 fun p =>
      (((contDiffAt_tiltProj (G.off p.1 i p.2)).fderiv_right (m := ∞) (by simp)).comp p
        (G.contDiff_curve i).contDiffAt).clm_apply (G.contDiff_field i).contDiffAt, rfl, rfl⟩

end RayFamily

/-- **The ends of a family of rays differ by an orientation-preserving diffeomorphism.** -/
theorem exists_preserves_isMappedTo_of_rayFamily {n : ℕ} (G : RayFamily n) {K K' : SphereLink}
    (hK : IsRayImage K (G.curve 0) (G.field 0)) (hK' : IsRayImage K' (G.curve 1) (G.field 1)) :
    ∃ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (sphere (0 : EuclideanSpace ℝ
        (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        K.IsMappedTo g K' := by
  obtain ⟨T, hT⟩ := exists_isSphereImage (G.projected 0)
  obtain ⟨T', hT'⟩ := exists_isSphereImage (G.projected 1)
  have hd : ∀ u i, Differentiable ℝ (G.curve u i) := fun u i =>
    ((G.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h0 := hK.isMappedTo hT (hd 0) (G.off 0) fun i t => ⟨rfl, rfl⟩
  have h1 := (hK'.isMappedTo hT' (hd 1) (G.off 1) fun i t => ⟨rfl, rfl⟩).symm
  obtain ⟨g, hg, hgm⟩ := hT.exists_preserves_isMappedTo hT' G.isotopicB_projected
  have hA := (tiltDiffeo 1).mdifferentiable (by simp)
  have hA' := (tiltDiffeo 1).symm.mdifferentiable (by simp)
  have hgd := g.mdifferentiable (by simp)
  refine ⟨(tiltDiffeo 1).trans (g.trans (tiltDiffeo 1).symm),
    preserves_tiltDiffeo.diffeomorph_trans (hg.diffeomorph_trans
      (Manifold.Orientation.Preserves.of_inverse preserves_tiltDiffeo
        (tiltDiffeo 1).apply_symm_apply hA hA')), ?_⟩
  have hcomp : ⇑((tiltDiffeo 1).trans (g.trans (tiltDiffeo 1).symm)) =
      ⇑(tiltDiffeo 1).symm ∘ (⇑g ∘ ⇑(tiltDiffeo 1)) := rfl
  unfold OrientedFramedLink.IsMappedTo at *
  rw [hcomp, tangentMap_comp hA' (hgd.comp hA), tangentMap_comp hgd hA,
    Set.image_comp, Set.image_comp, Set.image_comp, Set.image_comp, h0.1, h0.2, hgm.1, hgm.2,
    h1.1, h1.2]
  exact ⟨rfl, rfl⟩

end Lasagna.EndLinkModel

end
