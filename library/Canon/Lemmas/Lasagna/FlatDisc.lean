/-
The flat disc of ℝ⁴ bounded by the great circle.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeCoreField
import Canon.Lemmas.Kirby.DiscPoint

/-!
# The flat disc of the great circle

The inclusion of the closed 2-disc, modelled on the upper hemisphere, in the plane `x₂ = x₃ = 0` of `ℝ⁴`, with the constant field
`e₂`: the disc bounded by the great circle of the 3-sphere, with the framing that the untwisted
tube gives to the circle.
-/

open scoped Manifold ContDiff
open Metric Module Knot Kirby.UnknotZeroTrace

noncomputable section

namespace Lasagna.FlatDisc

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

/-- The plane `x₂ = x₃ = 0`. -/
def plane : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

theorem plane_apply (x : EuclideanSpace ℝ (Fin 2)) : plane x = !₂[x 0, x 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [plane]

theorem plane_injective : Function.Injective plane := fun x y h => by
  rw [plane_apply, plane_apply] at h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h
  simp at h0 h1
  ext i
  fin_cases i <;> assumption

theorem norm_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖plane x‖ = ‖x‖ := by
  rw [plane_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, Fin.sum_univ_two]

/-- The constant field `e₂`. -/
def normalVector : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)

theorem plane_ne_normalVector (x : EuclideanSpace ℝ (Fin 2)) : plane x ≠ normalVector := fun h => by
  rw [plane_apply] at h
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h
  simp [normalVector] at h2

/-- The disc, as a map of the closed 2-ball. -/
def disc (s : Disc) : EuclideanSpace ℝ (Fin 4) := plane s.val

theorem contMDiff_disc : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ disc :=
  plane.contMDiff.comp Disc.contMDiff_val

theorem disc_injective : Function.Injective disc := fun _ _ h =>
  Disc.ext (plane_injective h)

/-- The differential of the projection of the disc at a point is bijective. -/
theorem bijective_mvfderiv_val (s : Disc) :
    Function.Bijective
      (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s) := by
  have e : ∀ v, mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s v =
      SeifertSurface.GreatCircleDisc.dProj s v := fun v =>
    congrArg (fun D => D v) (SeifertSurface.GreatCircleDisc.hasMFDerivAt_planeProj s).mfderiv
  refine ⟨fun u v h => SeifertSurface.GreatCircleDisc.dProj_injective s
    ((e u).symm.trans (h.trans (e v))), fun y => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
    (f := (SeifertSurface.GreatCircleDisc.dProj s :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1
    (SeifertSurface.GreatCircleDisc.dProj_injective s) y
  exact ⟨v, (e v).trans hv⟩

/-- The differential of the disc. -/
theorem mfderiv_disc (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    mfderiv (𝓡∂ 2) (𝓡 4) disc s w =
      plane (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s w) := by
  have h := HasMFDerivAt.comp s
    (plane.hasFDerivAt.hasMFDerivAt (x := s.val))
    ((Disc.contMDiff_val.mdifferentiable (by simp)) s).hasMFDerivAt
  have e : disc = plane ∘ (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) := rfl
  rw [e, h.mfderiv]
  rfl

theorem mfderiv_disc_injective (s : Disc) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) disc s) := fun u w h => by
  rw [mfderiv_disc, mfderiv_disc] at h
  exact (bijective_mvfderiv_val s).1 (plane_injective h)

/-- The field `e₂` along the disc. -/
def discField (s : Disc) : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  ⟨disc s, normalVector⟩

theorem contMDiff_discField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ discField := by
  intro s
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_disc s, ?_⟩
  simp only [discField]
  exact contMDiffAt_const (c := normalVector) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp)

theorem discField_ne (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    discField s ≠ ⟨disc s, mfderiv (𝓡∂ 2) (𝓡 4) disc s w⟩ := fun h => by
  have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  exact plane_ne_normalVector _ ((mfderiv_disc s w).symm.trans h2.symm)

/-- The point of `ℝ⁴` at the parameter `t` of the great circle lies in the plane. -/
theorem coe_greatCircle_eq_plane (t : ℝ) :
    ((SphereTube.greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = plane !₂[Real.cos t, Real.sin t] := by
  rw [SphereTube.coe_greatCircle, plane_apply]
  simp

/-- The points of the great circle are the images of the boundary of the disc. -/
theorem disc_image_boundary :
    disc '' ((𝓡∂ 2).boundary (Disc)) =
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ''
        SphereTube.greatCircle.carrier := by
  ext x
  rw [show (𝓡∂ 2).boundary Disc = {s | ‖s.val‖ = 1} from
    Set.ext fun s => (Disc.norm_val_eq_one_iff s).symm]
  constructor
  · rintro ⟨s, hs, rfl⟩
    set z : ℂ := ⟨s.val 0, s.val 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      have h1 : ‖s.val‖ = Real.sqrt (s.val 0 ^ 2 + s.val 1 ^ 2) := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      exact h1.symm.trans hs
    refine ⟨SphereTube.greatCircle 0 z.arg, Set.mem_iUnion.2 ⟨0, z.arg, rfl⟩, ?_⟩
    have h0 : z ≠ 0 := fun h => by simp [h] at hn
    rw [coe_greatCircle_eq_plane, Complex.cos_arg h0, Complex.sin_arg, hn, div_one, div_one]
    refine congrArg plane ?_
    ext i
    fin_cases i <;> simp [hz]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    exact ⟨Disc.mk _ hn.le, (congrArg norm (Disc.val_mk _ hn.le)).trans hn,
      (congrArg plane (Disc.val_mk _ hn.le)).trans (coe_greatCircle_eq_plane t).symm⟩

/-- The velocity of the great circle, in `ℝ⁴`. -/
theorem mfderiv_coe_greatCircle (t a : ℝ) :
    mfderiv (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (SphereTube.greatCircle 0 t)
      (a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle 0) t (1 : ℝ)) =
      plane (a • !₂[-Real.sin t, Real.cos t]) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (SphereTube.greatCircle 0 t) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle 0) t :=
    ((SphereTube.greatCircle.contMDiff 0).mdifferentiable (by simp)) t
  have hv : HasFDerivAt (fun u : ℝ => plane !₂[Real.cos u, Real.sin u])
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (plane !₂[-Real.sin t, Real.cos t])) t := by
    have h : HasDerivAt (fun u : ℝ => (!₂[Real.cos u, Real.sin u] : EuclideanSpace ℝ (Fin 2)))
        !₂[-Real.sin t, Real.cos t] t := by
      have e2 : ∀ x y : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
          x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun x y => by
        ext i
        fin_cases i <;> simp
      simp only [e2]
      exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
    exact (plane.hasFDerivAt.comp_hasDerivAt t h).hasFDerivAt
  have e : (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
      SphereTube.greatCircle 0) = fun u : ℝ => plane !₂[Real.cos u, Real.sin u] :=
    funext coe_greatCircle_eq_plane
  have h := mfderiv_comp t hc hK
  rw [e, mfderiv_eq_fderiv, hv.fderiv] at h
  have h1 := (congrArg (fun φ => φ (1 : ℝ)) h).symm
  refine (map_smul _ a _).trans ?_
  rw [map_smul]
  refine congrArg (a • ·) (h1.trans ?_)
  exact one_smul ℝ _

/-- In `ℝ⁴` the core field of the untwisted tube is `e₂`. -/
theorem tangentMap_coe_coreField (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      ((SphereTube.tube 0).coreField 1 0 t) =
      ⟨plane !₂[Real.cos t, Real.sin t], normalVector⟩ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set T := SphereTube.tubeMap 0
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (T (t, 0)) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (t, (0 : ℂ)) :=
    ((SphereTube.contMDiff_tubeMap 0).mdifferentiable (by simp)) _
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (t, (s : ℂ))) 0
      ((0 : ℝ →L[ℝ] ℝ).prod Complex.ofRealCLM) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) t (0 : ℝ)).prodMk Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt
  have hd : HasDerivAt (fun s : ℝ => SphereTube.tubeFun 0 (t, (s : ℂ))) normalVector 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹) 0 0 := by
      have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ)
      refine ((h.sqrt (by norm_num)).fun_inv (by norm_num)).congr_deriv ?_
      simp
    have h2 : HasDerivAt
        (fun s : ℝ => (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
          s • normalVector) normalVector 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normalVector).const_add
        (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))
    have e : (fun s : ℝ => SphereTube.tubeFun 0 (t, (s : ℂ))) = fun s : ℝ =>
        (Real.sqrt (1 + s ^ 2))⁻¹ •
          ((!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) + s • normalVector) := by
      funext s
      unfold SphereTube.tubeFun SphereTube.rho
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine congrArg _ ?_
      ext i
      fin_cases i <;> simp [SphereTube.twist, normalVector]
    rw [e]
    refine (h1.fun_smul h2).congr_deriv ?_
    simp
  have hg : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ T ∘
      (fun s : ℝ => (t, (s : ℂ))) = fun s : ℝ => SphereTube.tubeFun 0 (t, (s : ℂ)) := rfl
  have h := (HasMFDerivAt.comp (f := fun s : ℝ => (t, (s : ℂ))) (0 : ℝ) (hc.hasMFDerivAt.comp (t, (0 : ℂ)) hT.hasMFDerivAt) hl).mfderiv
  rw [Function.comp_assoc, hg, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  have h1 := congrArg (fun φ => φ (1 : ℝ)) h
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact (congrArg Subtype.val ((SphereTube.tube 0).proj_coreField 1 0 t)).trans
      (coe_greatCircle_eq_plane t)
  · refine Eq.trans ?_ ((h1.symm.trans ?_))
    · rfl
    · exact one_smul ℝ _

/-- The positively oriented bases of the tangent planes of the flat disc, in coordinates: two
vectors of the plane at a point of the disc, the first coordinates first. -/
def discFrames : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {p | ∃ x u v : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 ∧ 0 < u 0 * v 1 - u 1 * v 0 ∧
    p = (⟨plane x, plane u⟩, ⟨plane x, plane v⟩)}

/-- The images of the positive bases of the closed disc are `discFrames`. -/
theorem frames_eq :
    {p : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) |
      ∃ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          ((Disc.orientation).toFun s) ∧
        p = (⟨disc s, mfderiv (𝓡∂ 2) (𝓡 4) disc s (b 0)⟩,
          ⟨disc s, mfderiv (𝓡∂ 2) (𝓡 4) disc s (b 1)⟩)} = discFrames := by
  have crit : ∀ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        (Disc.orientation.toFun s) ↔
      0 < (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0)) 0 *
          (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1)) 1 -
        (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0)) 1 *
          (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1)) 0 :=
      fun s b₀ => by
    let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b₀
    obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap
      (Manifold.Orientation.euclidean 2)
      (fun y : SeifertSurface.Hemisphere.Hemi => SeifertSurface.GreatCircleDisc.planeProj y.1)
      (SeifertSurface.GreatCircleDisc.contMDiff_planeProj.of_le (by simp))
      (fun y => bijective_mvfderiv_val y) s
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    have hL : ∀ v, L v = mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s v :=
      fun v => hA v
    set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L
        (b.reindex σ.symm).orientation =
        _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm (b.map L).orientation := by
      rw [← Basis.orientation_map, ← Basis.orientation_reindex]
      congr 1
    have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b.map L) =
        (L (b 0)) 0 * (L (b 1)) 1 - (L (b 0)) 1 * (L (b 1)) 0 := by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply]
      ring
    have hstd : Disc.orientation.toFun s = (b₀.reindex σ.symm).orientation ↔
        0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b.map L) := by
      rw [← Basis.orientation_eq_iff_det_pos]
      constructor
      · intro h
        refine ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm).injective
          (key.symm.trans ?_)).symm
        exact (congrArg _ h.symm).trans hA'
      · intro h
        refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L).injective ?_
        exact hA'.trans ((congrArg _ h).trans key.symm)
    rw [show mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b₀ 0) = L (b 0) from
        (hL _).symm,
      show mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b₀ 1) = L (b 1) from
        (hL _).symm]
    change _ ↔ 0 < (L (b 0)) 0 * (L (b 1)) 1 - (L (b 0)) 1 * (L (b 1)) 0
    rw [← hdet, ← hstd, Basis.orientation_reindex, ← _root_.Orientation.reindex_symm]
    rw [Equiv.eq_symm_apply]
    exact eq_comm
  ext p
  constructor
  · rintro ⟨s, b, hb, rfl⟩
    exact ⟨s.val, _, _, Disc.norm_val_le s, (crit s b).1 hb,
      by rw [mfderiv_disc, mfderiv_disc]; rfl⟩
  · rintro ⟨x, u, v, hx, hd, rfl⟩
    set s := Disc.mk x hx
    set e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s).toLinearMap)
        (bijective_mvfderiv_val s)
    have hli : LinearIndependent ℝ ![e.symm u, e.symm v] := by
      rw [LinearIndependent.pair_iff]
      intro a c h
      have h' := congrArg e h
      rw [map_add, map_smul, map_smul, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h'
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h'
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h'
      simp at h0 h1
      constructor
      · have : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (v 1) * h0 - (v 0) * h1
        exact (mul_eq_zero.1 this).resolve_right hd.ne'
      · have : c * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (u 0) * h1 - (u 1) * h0
        exact (mul_eq_zero.1 this).resolve_right hd.ne'
    have hc : Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc
    have hb0 : e (b 0) = u := by
      rw [show b 0 = e.symm u from congrFun
        (coe_basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc) 0]
      exact e.apply_symm_apply u
    have hb1 : e (b 1) = v := by
      rw [show b 1 = e.symm v from congrFun
        (coe_basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc) 1]
      exact e.apply_symm_apply v
    refine ⟨s, b, (crit s b).2 (by
      change 0 < (e (b 0)) 0 * (e (b 1)) 1 - (e (b 0)) 1 * (e (b 1)) 0
      rw [hb0, hb1]
      exact hd), ?_⟩
    rw [mfderiv_disc, mfderiv_disc, ← hb0, ← hb1]
    conv_lhs => rw [show x = s.val from (Disc.val_mk x hx).symm]
    rfl

/-- Two vectors of the plane with positive determinant are the projection of a positive basis of
the disc. -/
theorem exists_basis {x u v : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1)
    (hd : 0 < u 0 * v 1 - u 1 * v 0) :
    ∃ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (Disc.orientation.toFun s) ∧
        s.val = x ∧
        mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0) = u ∧
        mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1) = v := by
  obtain ⟨s, b, hb, he⟩ := frames_eq.symm.subset
    (show _ ∈ discFrames from ⟨x, u, v, hx, hd, rfl⟩)
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
  exact ⟨s, b, hb, (plane_injective (congrArg Bundle.TotalSpace.proj e0)).symm,
    plane_injective (((eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e0).2).trans
      (mfderiv_disc s (b 0))).symm),
    plane_injective (((eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e1).2).trans
      (mfderiv_disc s (b 1))).symm)⟩

end Lasagna.FlatDisc

end
