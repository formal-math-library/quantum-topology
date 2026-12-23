/-
The framed tori over one component of `X` lie in one path component of the 1-morphisms.
-/
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Torus.FrameHomotopy
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.FurtherTheorems.ToriDetect
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The framed tori over one component of `X`

The framed torus depends on a point `x` of `X` and a frame of the fibre over `x`. Up to isotopy it
depends only on the path component of `x`: frames continue along paths, frames of one orientation are
joined by a path of frames, and reversing the first circle, which a rotation of the ambient space does,
changes the orientation of the frame.

## Main results

* `FurtherTheorems.ToriDetect.piZero_mk_structuredTorus_eq`: tori whose structures move.
* `FurtherTheorems.ToriDetect.piZero_mk_structuredTorus_reverse`: reversing the first circle.
* `FurtherTheorems.ToriDetect.piZero_mk_framedTorus_eq`: the framed tori over one component.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open HigherBord HigherBord.Torus
open scoped ContDiff Matrix unitInterval

namespace FurtherTheorems.ToriDetect

variable {m r : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

section Model

variable {L : ℝ → (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ)} {hL : ContDiff ℝ ∞ L}
  {hinj : ∀ p, Injective (L p)} {γ : I → X} {hγ : Continuous γ}
  {g : ∀ p, (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E (γ p))}
  {hg : Continuous fun q : I × (Fin m → Circle) × ((Fin m → ℝ) × ℝ) =>
    TotalSpace.mk' F (γ q.1) (g q.1 q.2.1 q.2.2)}

/-- The tori at the two ends of a model lie in one path component. -/
theorem piZero_mk_cell_torusModel :
    SSet.π₀.mk ((torusModel L hL hinj γ hγ g hg).cell lieCuts 0 (fits_torusModel_lieCuts 0)) =
      SSet.π₀.mk
        ((torusModel L hL hinj γ hγ g hg).cell lieCuts 1 (fits_torusModel_lieCuts 1)) := by
  have h : ∀ t a : ℝ, (1 - t) * a + t * a = a := fun t a => by ring
  exact Model.piZero_mk_cell_zero_eq _ (fits_torusModel
    (fun s => ⟨(h _ _).trans_lt neg_one_lt_zero, one_pos.trans_eq (h _ _).symm⟩)
    fun s => ⟨(h _ _).ge, (h _ _).le⟩) _ _

/-- The torus of a model at a parameter where the linear map gives the coordinates. -/
theorem cell_torusModel_eq {p : I}
    (hp : ∀ v, extendZero r (L p v) = extendZero (m + m) (planeCoords v))
    (hg' : Continuous fun q : (Fin m → Circle) × ((Fin m → ℝ) × ℝ) => g p q.1 q.2) :
    (torusModel L hL hinj γ hγ g hg).cell lieCuts p (fits_torusModel_lieCuts p) =
      structuredTorus F (γ p) (g p) hg' :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (graph_torusModel p).trans (by simp only [hp]; rfl)))

end Model

/-- Tori whose structures are joined by a path of structures over points lie in one path
component. -/
theorem piZero_mk_structuredTorus_eq {γ : I → X} (hγ : Continuous γ)
    {g : ∀ p, (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E (γ p))}
    (hg : Continuous fun q : I × (Fin m → Circle) × ((Fin m → ℝ) × ℝ) =>
      TotalSpace.mk' F (γ q.1) (g q.1 q.2.1 q.2.2))
    (h0 : Continuous fun q : (Fin m → Circle) × ((Fin m → ℝ) × ℝ) => g 0 q.1 q.2)
    (h1 : Continuous fun q : (Fin m → Circle) × ((Fin m → ℝ) × ℝ) => g 1 q.1 q.2) :
    SSet.π₀.mk (structuredTorus F (γ 0) (g 0) h0) =
      SSet.π₀.mk (structuredTorus F (γ 1) (g 1) h1) := by
  have h := piZero_mk_cell_torusModel (L := fun _ => planeCoords) (hL := contDiff_const)
    (hinj := fun _ => planeCoords_injective) (hγ := hγ) (hg := hg)
  rwa [cell_torusModel_eq (fun _ => rfl) h0, cell_torusModel_eq (fun _ => rfl) h1] at h

/-! ### The reflection of the first circle -/

section Reflection

variable {k : ℕ}

/-- The second coordinate of the first plane. -/
def firstIm : (Fin (k + 1) → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => Fin 2 → ℝ) 0)

/-- The vector of the planes whose only coordinate that is not zero is the second one of the first
plane, which is `1`. -/
def firstImVector : Fin (k + 1) → Fin 2 → ℝ := Pi.single 0 ![0, 1]

/-- The coordinates of the planes, with the second coordinate of the first plane turned by the angle
`θ` towards a new coordinate. -/
def turnedCoords (θ : ℝ) :
    (Fin (k + 1) → Fin 2 → ℝ) →L[ℝ] (Fin ((k + 1) + (k + 1) + 1) → ℝ) :=
  ((padCLM _ _).comp planeCoords).comp (ContinuousLinearMap.id ℝ _ +
    firstIm.smulRight ((Real.cos θ - 1) • firstImVector)) +
    firstIm.smulRight (Real.sin θ • Pi.single (Fin.last _) 1)

/-- The maps depend smoothly on the angle. -/
theorem contDiff_turnedCoords : ContDiff ℝ ∞ fun p : ℝ => turnedCoords (k := k) (Real.pi * p) := by
  have h : ContDiff ℝ ∞ fun p : ℝ => Real.pi * p := contDiff_const.mul contDiff_id
  have h1 : ContDiff ℝ ∞ fun p : ℝ => (Real.cos (Real.pi * p) - 1) • firstImVector (k := k) :=
    ((Real.contDiff_cos.comp h).sub contDiff_const).smul contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ => Real.sin (Real.pi * p) •
      (Pi.single (Fin.last _) 1 : Fin ((k + 1) + (k + 1) + 1) → ℝ) :=
    (Real.contDiff_sin.comp h).smul contDiff_const
  exact (contDiff_const.clm_comp (contDiff_const.add (contDiff_const.smulRight h1))).add
    (contDiff_const.smulRight h2)

/-- The maps are injective. -/
theorem turnedCoords_injective (θ : ℝ) : Injective (turnedCoords (k := k) θ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hs : firstIm v * Real.sin θ = 0 := by
    simpa [turnedCoords, padCLM] using congrFun hv (Fin.last _)
  have hv' : v + firstIm v • (Real.cos θ - 1) • firstImVector = 0 := by
    refine planeCoords_injective ((funext fun i => ?_).trans (map_zero _).symm)
    simpa [turnedCoords, padCLM, (Fin.castSucc_lt_last i).ne] using congrFun hv i.castSucc
  have hc : firstIm v * Real.cos θ = 0 := by
    have h := congrArg firstIm hv'
    rw [map_add, map_smul, map_smul, map_zero,
      show firstIm (firstImVector (k := k)) = 1 by simp [firstIm, firstImVector]] at h
    simp only [smul_eq_mul, mul_one] at h
    linear_combination h
  have h0 : firstIm v = 0 := by
    have h := Real.sin_sq_add_cos_sq θ
    linear_combination firstIm v * (-h) + Real.sin θ * hs + Real.cos θ * hc
  rwa [h0, zero_smul, add_zero] at hv'

/-- At the angle `0` the maps give the coordinates. -/
theorem extendZero_turnedCoords_zero (v : Fin (k + 1) → Fin 2 → ℝ) :
    extendZero ((k + 1) + (k + 1) + 1) (turnedCoords 0 v) =
      extendZero ((k + 1) + (k + 1)) (planeCoords v) := by
  rw [← extendZero_padCLM (Nat.le_succ _) (planeCoords v)]
  simp [turnedCoords]

/-- At the angle `π` the maps give the coordinates with the conjugate of the first component. -/
theorem extendZero_turnedCoords_pi (v : Fin (k + 1) → ℂ) :
    extendZero ((k + 1) + (k + 1) + 1) (turnedCoords Real.pi (planeVector v)) =
      extendZero ((k + 1) + (k + 1)) (realCoords (update v 0 (starRingEnd ℂ (v 0)))) := by
  have h : planeVector (update v 0 (starRingEnd ℂ (v 0))) =
      planeVector v + firstIm (planeVector v) • (Real.cos Real.pi - 1) • firstImVector := by
    funext i j
    rcases eq_or_ne i 0 with rfl | hi
    · fin_cases j <;> simp [planeVector, firstIm, firstImVector]
      ring
    · simp [planeVector, firstImVector, hi]
  change _ = extendZero _ (planeCoords (planeVector (update v 0 (starRingEnd ℂ (v 0)))))
  rw [← extendZero_padCLM (Nat.le_succ _) (planeCoords _), h]
  simp [turnedCoords]

/-- Reversing the first circle does not change the path component of the torus. -/
theorem piZero_mk_structuredTorus_reverse (x : X)
    {g g' : (Fin (k + 1) → Circle) → (((Fin (k + 1) → ℝ) × ℝ) ≃ₗ[ℝ] E x)}
    (hg : Continuous fun q : (Fin (k + 1) → Circle) × ((Fin (k + 1) → ℝ) × ℝ) => g q.1 q.2)
    (hg' : Continuous fun q : (Fin (k + 1) → Circle) × ((Fin (k + 1) → ℝ) × ℝ) => g' q.1 q.2)
    (h : ∀ z w s, g' z (w, s) = g (update z 0 (z 0)⁻¹) (update w 0 (-w 0), s)) :
    SSet.π₀.mk (structuredTorus F x g hg) = SSet.π₀.mk (structuredTorus F x g' hg') := by
  have hz : ∀ z : Fin (k + 1) → Circle,
      extendZero _ (turnedCoords (Real.pi * ((1 : I) : ℝ)) (planeVector fun i => (z i : ℂ))) =
        extendZero _ (realCoords fun i => (update z 0 (z 0)⁻¹ i : ℂ)) := fun z => by
    rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, extendZero_turnedCoords_pi]
    congr 2
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self, update_self, Circle.coe_inv_eq_conj]
    · simp [hi]
  have hw : ∀ (z : Fin (k + 1) → Circle) (w : Fin (k + 1) → ℝ),
      extendZero _ (turnedCoords (Real.pi * ((1 : I) : ℝ))
        (planeVector fun i => w i * Complex.I * z i)) = extendZero _
          (realCoords fun i => update w 0 (-w 0) i * Complex.I * update z 0 (z 0)⁻¹ i) :=
      fun z w => by
    rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, extendZero_turnedCoords_pi]
    congr 2
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self, update_self, update_self, Circle.coe_inv_eq_conj]
      simp
    · simp [hi]
  have key := piZero_mk_cell_torusModel (L := fun p => turnedCoords (Real.pi * p))
    (hL := contDiff_turnedCoords) (hinj := fun _ => turnedCoords_injective _)
    (hγ := continuous_const) (g := fun _ => g)
    (hg := (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp (hg.comp continuous_snd))
  rw [cell_torusModel_eq (fun v => ?_) hg] at key
  · refine key.trans (congrArg SSet.π₀.mk (Subtype.ext (Prod.ext rfl (funext fun _ =>
      (graph_torusModel 1).trans ?_))))
    ext q
    constructor <;> rintro ⟨z, t, w, s, rfl⟩ <;>
      refine ⟨update z 0 (z 0)⁻¹, t, update w 0 (-w 0), s, ?_⟩
    · simp only [hz, hw, h]
      simp
    · simp only [hz, hw, h]
      simp
  · rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero]
    exact extendZero_turnedCoords_zero v

end Reflection

/-! ### The framed tori over one component -/

section FramedTorus

variable {k : ℕ}

/-- Reversing the first circle conjugates the first component of the frame. -/
theorem piZero_mk_framedTorus_conj (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    SSet.π₀.mk (framedTorus F x b) = SSet.π₀.mk (framedTorus F x
      ((Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))).trans b)) :=
  piZero_mk_structuredTorus_reverse x _ _ fun z w s => congrArg b (Prod.ext (by
    change (starRingEnd ℂ) ((z 0 : ℂ) * (w 0 * Complex.I - s)) =
      (update z 0 (z 0)⁻¹ 0 : ℂ) * (update w 0 (-w 0) 0 * Complex.I - s)
    rw [update_self, update_self, Circle.coe_inv_eq_conj]
    simp) (funext fun i => by
      change w i.succ = update w 0 (-w 0) i.succ
      rw [update_of_ne (Fin.succ_ne_zero i)]))

/-- Framed tori whose frames are the ends of a path of frames lie in one path component. -/
theorem piZero_mk_framedTorus_of_frames {γ : I → X} (hγ : Continuous γ)
    {ℓ : ∀ p, (ℂ × (Fin k → ℝ)) ≃ₗ[ℝ] E (γ p)}
    (hℓ : Continuous fun q : I × (ℂ × (Fin k → ℝ)) => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
    {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E (γ 0)} {b' : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E (γ 1)}
    (hb : ∀ v, ℓ 0 v = b v) (hb' : ∀ v, ℓ 1 v = b' v) :
    SSet.π₀.mk (framedTorus F (γ 0) b) = SSet.π₀.mk (framedTorus F (γ 1) b') := by
  let g : ∀ p, (Fin (k + 1) → Circle) → (((Fin (k + 1) → ℝ) × ℝ) ≃ₗ[ℝ] E (γ p)) :=
    fun p z => (torusFraming (z 0)).trans (ℓ p)
  have h0 : (fun z => (torusFraming (z 0)).trans b.toLinearEquiv) = g 0 :=
    funext fun z => LinearEquiv.ext fun v => (hb _).symm
  have h1 : (fun z => (torusFraming (z 0)).trans b'.toLinearEquiv) = g 1 :=
    funext fun z => LinearEquiv.ext fun v => (hb' _).symm
  unfold framedTorus
  simp only [h0, h1]
  exact piZero_mk_structuredTorus_eq hγ
    (hℓ.comp (continuous_fst.prodMk (continuous_torusFraming.comp continuous_snd))) _ _

/-- A linear automorphism of positive determinant is joined to the identity by a path of linear
automorphisms. -/
theorem exists_path_of_det_pos {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V) (hA : 0 < LinearMap.det A.toLinearMap) :
    ∃ T : I → V ≃ₗ[ℝ] V, Continuous (fun q : I × V => T q.1 q.2) ∧ T 0 = A ∧
      T 1 = LinearEquiv.refl ℝ V := by
  let B := Module.finBasis ℝ V
  obtain ⟨M, hM⟩ := Matrix.joinedIn_detPos_one (A := LinearMap.toMatrix B B A.toLinearMap)
    (hA.trans_eq (LinearMap.det_toMatrix B _).symm)
  refine ⟨fun p => LinearEquiv.ofIsUnitDet (f := Matrix.toLin B B (M p)) (v := B) (v' := B)
      (by rw [LinearMap.toMatrix_toLin]; exact (ne_of_gt (hM p)).isUnit), ?_,
    LinearEquiv.ext fun v => ?_, LinearEquiv.ext fun v => ?_⟩
  · have h : ∀ q : I × V, Matrix.toLin B B (M q.1) q.2 =
        B.equivFunL.symm (M q.1 *ᵥ B.equivFunL q.2) := fun q =>
      (Matrix.toLin_apply B B _ _).trans (B.equivFun_symm_apply _).symm
    refine Continuous.congr ?_ fun q => (h q).symm
    exact B.equivFunL.symm.continuous.comp
      ((M.continuous.comp continuous_fst).matrix_mulVec (B.equivFunL.continuous.comp continuous_snd))
  · change Matrix.toLin B B (M 0) v = A v
    rw [M.source, Matrix.toLin_toMatrix]
    rfl
  · change Matrix.toLin B B (M 1) v = v
    rw [M.target, Matrix.toLin_one]
    rfl

/-- Framed tori over the ends of a path whose frames differ, after continuation along the path, by a
linear map of positive determinant lie in one path component. -/
theorem piZero_mk_framedTorus_eq_of_det_pos {γ : I → X} (hγ : Continuous γ)
    {ℓ : ∀ p, (ℂ × (Fin k → ℝ)) ≃ₗ[ℝ] E (γ p)}
    (hℓ : Continuous fun q : I × (ℂ × (Fin k → ℝ)) => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
    {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E (γ 0)} (hb : ∀ v, ℓ 0 v = b v)
    (b' : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E (γ 1))
    (hdet : 0 < LinearMap.det ((ℓ 1).trans b'.toLinearEquiv.symm).toLinearMap) :
    SSet.π₀.mk (framedTorus F (γ 0) b) = SSet.π₀.mk (framedTorus F (γ 1) b') := by
  obtain ⟨T, hT, hT0, hT1⟩ := exists_path_of_det_pos _ hdet
  exact (piZero_mk_framedTorus_of_frames hγ hℓ hb
    (b' := ((ℓ 1).trans b'.toLinearEquiv.symm).toContinuousLinearEquiv.trans b')
    fun v => (b'.apply_symm_apply _).symm).trans
      (piZero_mk_framedTorus_of_frames continuous_const (ℓ := fun p => (T p).trans b'.toLinearEquiv)
        ((FiberBundle.totalSpaceMk_isInducing F E (γ 1)).continuous.comp (b'.continuous.comp hT))
        (fun v => by rw [hT0]; rfl) fun v => by rw [hT1]; rfl)

/-- **The framed tori over the points of one path component of `X`, with any frames, lie in one path
component of the space of 1-morphisms.** -/
theorem piZero_mk_framedTorus_eq {x y : X} (hxy : Joined x y) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x)
    (b' : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E y) :
    SSet.π₀.mk (framedTorus F x b) = SSet.π₀.mk (framedTorus F y b') := by
  obtain ⟨γ, h0, h1⟩ := hxy
  obtain rfl := h0
  obtain rfl := h1
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_frames_of_path (F := F) γ.continuous b.toLinearEquiv
  have hb : ∀ v, ℓ 0 v = b v := fun v => by rw [hℓ0]; rfl
  obtain hd | hd := lt_or_gt_of_ne
    (LinearEquiv.isUnit_det' ((ℓ 1).trans b'.toLinearEquiv.symm)).ne_zero
  · let R := Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))
    refine (piZero_mk_framedTorus_conj _ b).trans (piZero_mk_framedTorus_eq_of_det_pos γ.continuous
      (ℓ := fun p => R.toLinearEquiv.trans (ℓ p))
      (hℓ.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd))) (fun v => hb _) b' ?_)
    have hR : LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
      (LinearMap.det_prodMap Complex.conjAe.toLinearMap LinearMap.id).trans (by
        rw [Complex.det_conjAe, LinearMap.det_id, mul_one])
    rw [LinearEquiv.trans_assoc, LinearEquiv.coe_trans, LinearMap.det_comp, hR, mul_neg_one]
    exact neg_pos.2 hd
  · exact piZero_mk_framedTorus_eq_of_det_pos γ.continuous hℓ hb b' hd

end FramedTorus

end FurtherTheorems.ToriDetect
