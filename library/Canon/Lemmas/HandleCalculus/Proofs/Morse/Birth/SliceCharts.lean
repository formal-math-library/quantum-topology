/-
Coordinates which vary with a parameter, along a curve of centres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates varying with a parameter

A family of maps with bijective derivative along a curve of centres over a compact interval gives,
near the curve, one partial homeomorphism of the product with the parameter line over the
projection to the parameter, smooth both ways; each slice is a change of coordinates.  Coordinates
of four-space with a prescribed first covector are given by the multiplication of quaternions.

## Main definitions

* `HandleCalculus.BirthModel.frame`: coordinates with prescribed first covector;
* `HandleCalculus.sliceChart`: the slice of a partial homeomorphism over the parameter line.

## Main results

* `HandleCalculus.exists_openPartialHomeomorph_fibred`: the partial homeomorphism.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The coordinates of `v` in the frame of `u`: the product of the quaternion conjugate to `u`
with `v`.  The first is the scalar product with `u`. -/
def frame (u v : Space 3) : Space 3 :=
  WithLp.toLp 2 ![u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3,
    -(u 1) * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3,
    -(u 2) * v 0 + u 3 * v 1 + u 0 * v 2 - u 1 * v 3,
    -(u 3) * v 0 - u 2 * v 1 + u 1 * v 2 + u 0 * v 3]

/-- The frame of a vector as a linear map. -/
def frameLinear (u : Space 3) : Space 3 →ₗ[ℝ] Space 3 where
  toFun := frame u
  map_add' v w := by
    ext i
    fin_cases i <;> simp [frame] <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp [frame] <;> ring

/-- The first coordinate in the frame of the vector of a covector is the covector. -/
theorem frame_apply_zero (L : Space 3 →L[ℝ] ℝ) (v : Space 3) :
    frame (WithLp.toLp 2 fun l => L (EuclideanSpace.single l 1)) v 0 = L v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [frame, Fin.sum_univ_four, map_add, mul_comm]

/-- The frame of a vector that is not zero is injective. -/
theorem frame_injective {u : Space 3} (hu : u ≠ 0) : Injective (frame u) := by
  have hsq : ∀ w : Space 3, ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := fun w => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  refine (injective_iff_map_eq_zero (frameLinear u)).2 fun v hv => norm_eq_zero.1 ?_
  have h : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ‖frame u v‖ ^ 2 := by
    rw [hsq, hsq, hsq]
    simp [frame]
    ring
  rw [show frame u v = 0 from hv, norm_zero, zero_pow two_ne_zero, mul_eq_zero] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (h.resolve_left (by simpa using hu))

/-- The frames depend smoothly on both vectors. -/
theorem contDiff_frame : ContDiff ℝ ∞ fun q : Space 3 × Space 3 => frame q.1 q.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [frame] <;> fun_prop

end BirthModel

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A family of maps with bijective derivative along a curve over the unit interval
gives near the curve one partial homeomorphism over the parameter line, smooth both ways. -/
theorem exists_openPartialHomeomorph_fibred {O : Set (ℝ × V)} (hO : IsOpen O) {η : ℝ × V → V}
    (hη : ContDiffOn ℝ ∞ η O) {z : ℝ → V} (hz : Continuous z)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s, z s) ∈ O)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∃ A : V →L[ℝ] V,
      HasFDerivAt (fun y => η (s, y)) A (z s) ∧ Injective A) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × V) (ℝ × V), Θ.source ⊆ O ∧
      (∀ q, Θ q = (q.1, η q)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (s, z s) ∈ Θ.source) ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set Φ : ℝ × V → ℝ × V := fun q => (q.1, η q) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ O := contDiff_fst.contDiffOn.prodMk hη
  have hΦat : ∀ q ∈ O, ContDiffAt ℝ ∞ Φ q := fun q hq => hΦs.contDiffAt (hO.mem_nhds hq)
  set O' : Set (ℝ × V) :=
    O ∩ fderiv ℝ Φ ⁻¹' range ((↑) : ((ℝ × V) ≃L[ℝ] (ℝ × V)) → ((ℝ × V) →L[ℝ] (ℝ × V))) with hO'def
  have hO' : IsOpen O' :=
    (hΦs.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  have hd' : ∀ q ∈ O', ∃ L : (ℝ × V) ≃L[ℝ] (ℝ × V),
      HasFDerivAt Φ (L : (ℝ × V) →L[ℝ] (ℝ × V)) q := by
    rintro q ⟨hq, L, hL⟩
    exact ⟨L, hL ▸ ((hΦat q hq).differentiableAt (by simp)).hasFDerivAt⟩
  set c : ℝ → ℝ × V := fun s => (s, z s)
  have hK : IsCompact (c '' Icc 0 1) := isCompact_Icc.image (continuous_id.prodMk hz)
  have hcmem : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ O' := fun s hs => by
    obtain ⟨A, hA, hAinj⟩ := hd s hs
    have hη' := ((hη.contDiffAt (hO.mem_nhds (hmem s hs))).differentiableAt (by simp)).hasFDerivAt
    set D := fderiv ℝ η (c s)
    have hAD : A = D.comp (ContinuousLinearMap.inr ℝ ℝ V) :=
      hA.unique (hη'.comp (z s) (hasFDerivAt_prodMk_right s (z s)))
    have hP : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ V).prod D) (c s) :=
      hasFDerivAt_fst.prodMk hη'
    have hPinj : Injective ((ContinuousLinearMap.fst ℝ ℝ V).prod D) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, v⟩ hv
      obtain ⟨rfl, hv'⟩ : a = 0 ∧ D (a, v) = 0 := by simpa using hv
      exact Prod.ext rfl (hAinj (show A v = A 0 by rw [map_zero, hAD]; simpa using hv'))
    refine ⟨hmem s hs, (LinearEquiv.ofInjectiveEndo _ hPinj).toContinuousLinearEquiv, ?_⟩
    rw [hP.fderiv]
    ext q <;> rfl
  have hinjK : InjOn Φ (c '' Icc 0 1) := by
    rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ he
    obtain rfl : s = t := congrArg Prod.fst he
    rfl
  obtain ⟨U, hUo, hKU, hU⟩ := hinjK.exists_isOpen_superset hK
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact (hΦat _ (hmem s hs)).continuousAt)
    (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨L, hL⟩ := hd' _ (hcmem s hs)
      exact ⟨_, ((hΦat _ (hmem s hs)).toOpenPartialHomeomorph Φ hL (by simp)).open_source.mem_nhds
        ((hΦat _ (hmem s hs)).mem_toOpenPartialHomeomorph_source hL (by simp)),
        ((hΦat _ (hmem s hs)).toOpenPartialHomeomorph Φ hL (by simp)).injOn⟩)
  have hW : IsOpen (O' ∩ U) := hO'.inter hUo
  have hopen : IsOpenMap ((O' ∩ U).domRestrict Φ) := by
    intro S hS
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨x, hx⟩, hxS, rfl⟩
    obtain ⟨L, hL⟩ := hd' x hx.1
    have hst : HasStrictFDerivAt Φ (L : (ℝ × V) →L[ℝ] (ℝ × V)) x :=
      (hΦat x hx.1.1).hasStrictFDerivAt' hL (by simp)
    have h := (hst.map_nhds_eq_of_equiv).symm ▸
      image_mem_map ((hW.isOpenMap_subtype_val S hS).mem_nhds ⟨_, hxS, rfl⟩)
    rwa [image_image] at h
  let Θ := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hU.mono inter_subset_right).toPartialEquiv
    (hΦs.continuousOn.mono fun x hx => hx.1.1) hopen hW
  have hsrc : Θ.source = O' ∩ U := rfl
  have hfun : (Θ : ℝ × V → ℝ × V) = Φ := rfl
  refine ⟨Θ, fun x hx => hx.1.1, fun q => rfl,
    fun s hs => ⟨hcmem s hs, hKU ⟨s, hs, rfl⟩⟩, hΦs.mono fun x hx => hx.1.1, fun w hw => ?_⟩
  have hmem' : Θ.symm w ∈ O' ∩ U := Θ.map_target hw
  obtain ⟨L, hL⟩ := hd' _ hmem'.1
  exact (Θ.contDiffAt_symm hw (by rw [hfun]; exact hL)
    (by rw [hfun]; exact hΦat _ hmem'.1.1)).contDiffWithinAt

/-- The slice at one parameter of a partial homeomorphism over the parameter line. -/
def sliceChart (Θ : OpenPartialHomeomorph (ℝ × V) (ℝ × V)) (hΘ : ∀ q, (Θ q).1 = q.1) (s : ℝ) :
    OpenPartialHomeomorph V V where
  toFun y := (Θ (s, y)).2
  invFun w := (Θ.symm (s, w)).2
  source := Prod.mk s ⁻¹' Θ.source
  target := Prod.mk s ⁻¹' Θ.target
  map_source' y hy := by
    rw [mem_preimage, show (s, (Θ (s, y)).2) = Θ (s, y) from Prod.ext (hΘ (s, y)).symm rfl]
    exact Θ.map_source hy
  map_target' w hw := by
    have h := (hΘ (Θ.symm (s, w))).symm
    rw [Θ.right_inv hw] at h
    rw [mem_preimage, show (s, (Θ.symm (s, w)).2) = Θ.symm (s, w) from Prod.ext h.symm rfl]
    exact Θ.map_target hw
  left_inv' y hy := by
    rw [show (s, (Θ (s, y)).2) = Θ (s, y) from Prod.ext (hΘ (s, y)).symm rfl, Θ.left_inv hy]
  right_inv' w hw := by
    have h := (hΘ (Θ.symm (s, w))).symm
    rw [Θ.right_inv hw] at h
    rw [show (s, (Θ.symm (s, w)).2) = Θ.symm (s, w) from Prod.ext h.symm rfl, Θ.right_inv hw]
  open_source := Θ.open_source.preimage (Continuous.prodMk_right s)
  open_target := Θ.open_target.preimage (Continuous.prodMk_right s)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (Θ.continuousOn.comp (Continuous.prodMk_right s).continuousOn fun _ h => h)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (Θ.continuousOn_symm.comp (Continuous.prodMk_right s).continuousOn fun _ h => h)

omit [FiniteDimensional ℝ V] in
/-- The slice of a smooth partial homeomorphism is smooth both ways. -/
theorem contDiffOn_sliceChart {Θ : OpenPartialHomeomorph (ℝ × V) (ℝ × V)}
    (hΘ : ∀ q, (Θ q).1 = q.1) (h₁ : ContDiffOn ℝ ∞ Θ Θ.source)
    (h₂ : ContDiffOn ℝ ∞ Θ.symm Θ.target) (s : ℝ) :
    ContDiffOn ℝ ∞ (sliceChart Θ hΘ s) (sliceChart Θ hΘ s).source ∧
      ContDiffOn ℝ ∞ (sliceChart Θ hΘ s).symm (sliceChart Θ hΘ s).target :=
  ⟨contDiff_snd.comp_contDiffOn
      (h₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h => h),
    contDiff_snd.comp_contDiffOn
      (h₂.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h => h)⟩

end Slices

end HandleCalculus
