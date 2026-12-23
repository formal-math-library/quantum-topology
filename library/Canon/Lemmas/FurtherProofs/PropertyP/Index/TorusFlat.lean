import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndModel
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusSlices

/-!
# Flat models on the slices of torus ends

A flat model of a connection on torus ends is `v d(v⁻¹)` there, with a function `v` which is
periodic and twisted up to signs.  So the conjugation with `v⁻¹` is defined on the tori and makes
the model trivial as a connection of rotations.

## Main definitions

* `FurtherProofs.PropertyP.TorusSlices.flatSlice Φ v`: the model on the tori.
* `FurtherProofs.PropertyP.TorusSlices.flatTurn Φ v`: the conjugation.

## Main result

* `FurtherProofs.PropertyP.TorusSlices.isTrivialisation_flatSlice`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type}
  {Φ : κ → TorusEnd e G} {q : G → ℍ[ℝ]}
  {σ : κ → Fin 3 ⊕ G → ℤˣ} {v : κ → Space 4 → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]}

namespace TorusSlices

/-- The flat connection `v k d(v k)⁻¹` on the torus of the end `k`. -/
def flatSlice (Φ : κ → TorusEnd e G) (v : κ → Space 4 → ℍ[ℝ]) (l : Fin 3) : TorusSlices Φ → ℍ[ℝ] :=
  descend fun k x => flatForm (v k) l.succ (torusPoint (Φ k).length (1, x))

/-- The conjugation with `v k⁻¹` on the torus of the end `k`. -/
def flatTurn (Φ : κ → TorusEnd e G) (v : κ → Space 4 → ℍ[ℝ]) : TorusSlices Φ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  descend fun k x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]
    (v k (torusPoint (Φ k).length (1, x)))⁻¹ (v k (torusPoint (Φ k).length (1, x)))

private theorem periodic {W : Type} {ℓ : Fin 3 → ℝ} {f : Space 4 → W}
    (hf : IsSlicePeriodic ℓ univ f) (x : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    f (torusPoint ℓ (1, fun i => x i + n i)) = f (torusPoint ℓ (1, x)) :=
  hf.isPeriodic (mem_univ (1 : ℝ)) x n

variable (hv : ∀ k, (Φ k).IsSignedGauge q (σ k) univ (v k)) (hq : ∀ g, q g ≠ 0)

include hv hq in
/-- The flat connection in the coordinates. -/
theorem flatSlice_point (l : Fin 3) (k : κ) (x : Fin 3 → ℝ) : flatSlice Φ v l (point Φ k x) =
    flatForm (v k) l.succ (torusPoint (Φ k).length (1, x)) :=
  descend_point (F := fun k x => flatForm (v k) l.succ (torusPoint (Φ k).length (1, x)))
    (fun k => periodic ((hv k).isTwistedOn_flatForm isOpen_univ hq l.succ).isSlicePeriodic) k x

include hv in
/-- The conjugation does not see the signs. -/
theorem isSlicePeriodic_conj (k : κ) : IsSlicePeriodic (Φ k).length univ fun y =>
    ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (v k y)⁻¹ (v k y) :=
  TorusEnd.isSlicePeriodic_of_single fun i y hy => by
    rw [(hv k).add_single i y hy]
    rcases Int.units_eq_one_or (σ k (.inl i)) with h | h <;> rw [h] <;> ext w : 1 <;> simp

include hv in
/-- The conjugation in the coordinates. -/
theorem flatTurn_point (k : κ) (x : Fin 3 → ℝ) : flatTurn Φ v (point Φ k x) =
    ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (v k (torusPoint (Φ k).length (1, x)))⁻¹
      (v k (torusPoint (Φ k).length (1, x))) :=
  descend_point (F := fun k x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]
    (v k (torusPoint (Φ k).length (1, x)))⁻¹ (v k (torusPoint (Φ k).length (1, x))))
      (fun k => periodic (isSlicePeriodic_conj hv k)) k x

/-- Functions on four-space at the time `1` in the coordinates of a torus are smooth. -/
private theorem contDiff_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ℓ : Fin 3 → ℝ}
    {f : Space 4 → W} (hf : ContDiffOn ℝ ∞ f (slab univ)) :
    ContDiff ℝ ∞ fun x : Fin 3 → ℝ => f (torusPoint ℓ (1, x)) :=
  hf.comp_contDiff ((torusPoint ℓ).contDiff.comp (contDiff_const.prodMk contDiff_id))
    fun _ => mem_univ _

include hv in
/-- The conjugation is smooth. -/
theorem contDiffOn_conj (k : κ) : ContDiffOn ℝ ∞
    (fun y => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (v k y)⁻¹ (v k y)) (slab univ) := by
  have h1 := contDiffOn_inv_of_norm_eq_one (hv k).contDiffOn (hv k).norm_eq_one
  exact ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp_contDiffOn h1).clm_apply
    (hv k).contDiffOn

include hv hq in
/-- The flat connection on the tori. -/
theorem isConnection_flatSlice : IsConnection (𝓡 3) q (flatSlice Φ v) := fun l => by
  have hS : IsOpen (slab univ) := isOpen_slab isOpen_univ
  refine ⟨?_, fun y => ?_, fun g y => ?_⟩
  · exact contMDiff_descend (F := fun k x => flatForm (v k) l.succ (torusPoint (Φ k).length (1, x)))
      (fun k => periodic ((hv k).isTwistedOn_flatForm isOpen_univ hq l.succ).isSlicePeriodic)
      fun k => contDiff_slice (contDiffOn_flatForm hS (hv k).contDiffOn (hv k).norm_eq_one l.succ)
  · obtain ⟨k, x, rfl⟩ := exists_point_eq y
    rw [flatSlice_point hv hq]
    exact re_flatForm hS (hv k).contDiffOn (hv k).norm_eq_one l.succ (mem_univ _)
  · obtain ⟨k, x, rfl⟩ := exists_point_eq y
    rw [smul_point, flatSlice_point hv hq, flatSlice_point hv hq,
      ← ((hv k).isTwistedOn_flatForm isOpen_univ hq l.succ).add_step g _ (mem_univ _),
      TorusEnd.step, ← map_add]
    simp [Prod.mk_add_mk, Pi.add_def]

/-- The derivatives of the conjugation with a function. -/
theorem fderiv_conj {u : Space 4 → ℍ[ℝ]} (hu : ContDiffOn ℝ ∞ u (slab univ))
    (hu1 : ∀ y ∈ slab univ, ‖u y‖ = 1) (y : Space 4) (i : Fin 4) (w : ℍ[ℝ]) :
    fderiv ℝ (fun y => (u y)⁻¹ * w * u y) y (basisVec i) = (u y)⁻¹ * ⁅flatForm u i y, w⁆ * u y := by
  have hS : IsOpen (slab univ) := isOpen_slab isOpen_univ
  have hy : y ∈ slab univ := mem_univ _
  have h0 : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 y hy])
  have h1 := (differentiableAt_of_contDiffOn hS hu hy).hasFDerivAt
  have h2 := (differentiableAt_of_contDiffOn hS (contDiffOn_inv_of_norm_eq_one hu hu1)
    hy).hasFDerivAt
  have h3 : fderiv ℝ u y (basisVec i) = -(flatForm u i y * u y) := by
    have h4 : HasFDerivAt (fun y => u y * (u y)⁻¹) _ y := h1.mul' h2
    have h5 : HasFDerivAt (fun y => u y * (u y)⁻¹) (0 : Space 4 →L[ℝ] ℍ[ℝ]) y :=
      (hasFDerivAt_const (1 : ℍ[ℝ]) y).congr_of_eventuallyEq (.of_forall fun z =>
        mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hu1 z (mem_univ _)])))
    have h6 := DFunLike.congr_fun (h4.unique h5) (basisVec i)
    have h7 : flatForm u i y + fderiv ℝ u y (basisVec i) * (u y)⁻¹ = 0 := h6
    have h8 := congrArg (· * u y) h7
    simp only [add_mul, zero_mul, inv_mul_cancel_right₀ h0] at h8
    exact eq_neg_of_add_eq_zero_right h8
  have h9 := DFunLike.congr_fun ((h2.mul_const' w).mul' h1).fderiv (basisVec i)
  have h10 : fderiv ℝ (fun z => (u z)⁻¹) y (basisVec i) = (u y)⁻¹ * flatForm u i y :=
    (inv_mul_cancel_left₀ h0 _).symm
  refine h9.trans ?_
  show (u y)⁻¹ * w * fderiv ℝ u y (basisVec i) +
    fderiv ℝ (fun z => (u z)⁻¹) y (basisVec i) * w * u y = _
  rw [h3, h10, Ring.lie_def]
  noncomm_ring

include hv in
/-- The conjugation is smooth. -/
theorem contMDiff_flatTurn :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (flatTurn Φ v) :=
  contMDiff_descend (F := fun k x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]
    (v k (torusPoint (Φ k).length (1, x)))⁻¹ (v k (torusPoint (Φ k).length (1, x))))
      (fun k => periodic (isSlicePeriodic_conj hv k)) fun k => contDiff_slice (contDiffOn_conj hv k)

/-- **The flat connection is trivial** as a connection of rotations. -/
theorem isTrivialisation_flatSlice {G : Type*} [CommGroup G] [MulAction G M]
    {Φ : κ → TorusEnd e G} {q : G → ℍ[ℝ]} {σ : κ → Fin 3 ⊕ G → ℤˣ}
    (hv : ∀ k, (Φ k).IsSignedGauge q (σ k) univ (v k)) (hq : ∀ g, q g ≠ 0) :
    IsTrivialisation (𝓡 3) (frame Φ) q (flatSlice Φ v) univ (flatTurn Φ v) where
  contMDiffOn := (contMDiff_flatTurn hv).contMDiffOn
  exists_eq y _ := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    refine ⟨(v k (torusPoint (Φ k).length (1, x)))⁻¹, by
      rw [norm_inv, (hv k).norm_eq_one _ (mem_univ _), inv_one], fun w => ?_⟩
    rw [flatTurn_point hv, inv_inv]
    rfl
  smul_eq g y _ w := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    have h1 : torusPoint (Φ k).length (1, fun i => x i + (Φ k).shift g i) =
        torusPoint (Φ k).length (1, x) + (Φ k).step g := by
      rw [TorusEnd.step, ← map_add]
      simp [Prod.mk_add_mk, Pi.add_def]
    have h2 := (hv k).add_step g (torusPoint (Φ k).length (1, x)) (mem_univ _)
    rw [smul_point, flatTurn_point hv, flatTurn_point hv, h1, h2]
    show (_ : ℍ[ℝ])⁻¹ * (q g * w * (q g)⁻¹) * _ = q g * (_ * w * _) * (q g)⁻¹
    have h3 := hq g
    rcases Int.units_eq_one_or (σ k (.inr g)) with h | h <;> rw [h] <;> simp [mul_assoc, h3]
  frameDeriv_eq i y _ w := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => flatTurn Φ v y w :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).contMDiff.comp (contMDiff_flatTurn hv)
    refine smul_right_injective ℍ[ℝ] ((Φ k).length_pos i).ne' ((frameDeriv_point h1 i k x).trans ?_)
    have h2 : (fun y => flatTurn Φ v y w) ∘ point Φ k = (fun y => (v k y)⁻¹ * w * v k y) ∘
        fun x => torusPoint (Φ k).length (1, x) := funext fun x => by
      show flatTurn Φ v (point Φ k x) w = _
      rw [flatTurn_point hv]
      rfl
    have hS : IsOpen (slab univ) := isOpen_slab isOpen_univ
    have hy := mem_univ (torusPoint (Φ k).length (1, x))
    have h3 : DifferentiableAt ℝ (fun y => (v k y)⁻¹ * w * v k y)
        (torusPoint (Φ k).length (1, x)) :=
      ((differentiableAt_of_contDiffOn hS (contDiffOn_inv_of_norm_eq_one (hv k).contDiffOn
        (hv k).norm_eq_one) hy).mul_const w).mul
          (differentiableAt_of_contDiffOn hS (hv k).contDiffOn hy)
    have h4 : HasFDerivAt (fun x => torusPoint (Φ k).length (1, x))
        ((torusPoint (Φ k).length).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) x :=
      (torusPoint (Φ k).length).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (1 : ℝ) x)
    have h5 : torusPoint (Φ k).length (0, Pi.single i 1) = (Φ k).length i • basisVec i.succ := by
      simp [torusPoint, Pi.single_apply]
    rw [h2, (h3.hasFDerivAt.comp x h4).fderiv]
    refine (congrArg (fderiv ℝ (fun y => (v k y)⁻¹ * w * v k y) _) h5).trans ?_
    rw [map_smul, fderiv_conj (hv k).contDiffOn (hv k).norm_eq_one, flatTurn_point hv,
      flatSlice_point hv hq]
    rfl

end TorusSlices

end FurtherProofs.PropertyP
