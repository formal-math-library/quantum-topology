/-
The covering of a manifold on which given functions without zeros have square roots.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Coverings by square roots

Finitely many functions without zeros on a manifold `W` have square roots on a covering of `W`:
its points are the points `w` of `W` with a square root of every function at `w`.  The changes of
the signs act on it, and `W` is the space of orbits.  For two functions this is the covering of
their classes modulo two, and the quaternions `1`, `i`, `j` and `k` twist it.

## Main definitions

* `FurtherProofs.PropertyP.RootData ι W`: the functions.
* `FurtherProofs.PropertyP.RootData.Cover`: the covering, with its projection
  `FurtherProofs.PropertyP.RootData.proj` and the roots `FurtherProofs.PropertyP.RootData.root`.
* `FurtherProofs.PropertyP.RootData.liftFrame`: the fields over fields of `W`.
* `FurtherProofs.PropertyP.pairTwist`: the quaternions of the twist.

## Main results

* `FurtherProofs.PropertyP.RootData.isLocalDiffeomorph_proj`,
  `FurtherProofs.PropertyP.RootData.contMDiff_root`.
* `FurtherProofs.PropertyP.RootData.isCompact_preimage_proj`.
* `FurtherProofs.PropertyP.RootData.isLocalFrameOn_liftFrame`,
  `FurtherProofs.PropertyP.RootData.isTwist`: the covering of two functions is twisted.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- Finitely many continuous functions without zeros on the space `W`. -/
structure RootData (ι W : Type*) [TopologicalSpace W] where
  /-- The functions. -/
  toFun : ι → W → ℂ
  continuous_toFun (i : ι) : Continuous (toFun i)
  ne_zero (i : ι) (w : W) : toFun i w ≠ 0

namespace RootData

variable {ι W : Type*} [TopologicalSpace W] (a : RootData ι W)

/-- The covering on which the functions have square roots. -/
def Cover : Type _ := {p : W × (ι → ℂ) // ∀ i, p.2 i ^ 2 = a.toFun i p.1}

instance : TopologicalSpace a.Cover := inferInstanceAs (TopologicalSpace {_p // _})

instance [T2Space W] : T2Space a.Cover := inferInstanceAs (T2Space {_p // _})

/-- The projection of the covering. -/
def proj (p : a.Cover) : W := p.1.1

/-- The square root of the function `i` on the covering. -/
def root (i : ι) (p : a.Cover) : ℂ := p.1.2 i

variable {a}

theorem root_sq (i : ι) (p : a.Cover) : a.root i p ^ 2 = a.toFun i (a.proj p) := p.2 i

theorem root_ne_zero (i : ι) (p : a.Cover) : a.root i p ≠ 0 := fun h =>
  a.ne_zero i (a.proj p) (by rw [← root_sq, h, zero_pow two_ne_zero])

theorem continuous_proj : Continuous a.proj := continuous_fst.comp continuous_subtype_val

theorem continuous_root (i : ι) : Continuous (a.root i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

@[ext]
theorem Cover.ext {p p' : a.Cover} (h : a.proj p = a.proj p') (h' : ∀ i, a.root i p = a.root i p') :
    p = p' :=
  Subtype.ext (Prod.ext h (funext h'))

/-- The changes of the signs of the roots act on the covering. -/
instance : MulAction (ι → ℤˣ) a.Cover where
  smul g p := ⟨(p.1.1, fun i => (g i : ℤ) * p.1.2 i), fun i => by
    rw [mul_pow, p.2 i, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    simp⟩
  one_smul p := Subtype.ext (Prod.ext rfl (funext fun i => by
    show ((1 : ℤˣ) : ℤ) * p.1.2 i = p.1.2 i
    simp))
  mul_smul g h p := Subtype.ext (Prod.ext rfl (funext fun i => by
    show (((g i * h i : ℤˣ) : ℤ) : ℂ) * p.1.2 i = (g i : ℤ) * ((h i : ℤ) * p.1.2 i)
    push_cast
    ring))

@[simp] theorem proj_smul (g : ι → ℤˣ) (p : a.Cover) : a.proj (g • p) = a.proj p := rfl

@[simp] theorem root_smul (g : ι → ℤˣ) (i : ι) (p : a.Cover) :
    a.root i (g • p) = (g i : ℤ) * a.root i p := rfl

/-- The action is free. -/
theorem eq_one_of_smul_eq {g : ι → ℤˣ} {p : a.Cover} (h : g • p = p) : g = 1 := by
  funext i
  have h1 : ((g i : ℤ) : ℂ) * a.root i p = a.root i p := congrArg (a.root i) h
  have h2 := mul_right_cancel₀ (root_ne_zero i p) (h1.trans (one_mul _).symm)
  exact Units.ext (show ((g i : ℤˣ) : ℤ) = 1 by exact_mod_cast h2)

/-- The fibres of the covering are the orbits of the action. -/
theorem proj_eq_iff {p p' : a.Cover} : a.proj p = a.proj p' ↔ ∃ g : ι → ℤˣ, g • p = p' := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : ∀ i, ∃ s : ℤˣ, ((s : ℤ) : ℂ) * a.root i p = a.root i p' := fun i => by
      have h2 : a.root i p ^ 2 = a.root i p' ^ 2 := by rw [root_sq, root_sq, h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact ⟨1, by simp [h3]⟩
      · exact ⟨-1, by simp [h3]⟩
    choose g hg using h1
    exact ⟨g, Cover.ext h hg⟩
  · rintro ⟨g, rfl⟩
    rfl

/-! ### The projection is a local homeomorphism -/

/-- A number with positive real part has its square off the negative half line. -/
theorem sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left
    simp [pow_two, h, hz]
  · right
    simp only [pow_two, Complex.mul_im]
    rw [mul_comm z.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz.ne' h)

/-- The square root of a number off the negative half line has positive real part. -/
theorem re_cpow_two_inv_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (z ^ (2⁻¹ : ℂ)).re := by
  obtain ⟨h1, h0⟩ := Complex.mem_slitPlane_iff_arg.1 hz
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h2 : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by simp, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h2]
  have h3 := Complex.neg_pi_lt_arg z
  have h4 := lt_of_le_of_ne (Complex.arg_le_pi z) h1
  constructor <;> linarith

/-- The root near a given point, as a function on the base. -/
def localRoot (p : a.Cover) (i : ι) (w : W) : ℂ :=
  a.root i p * (a.toFun i w / a.toFun i (a.proj p)) ^ (2⁻¹ : ℂ)

theorem localRoot_sq (p : a.Cover) (i : ι) (w : W) : localRoot p i w ^ 2 = a.toFun i w := by
  rw [localRoot, mul_pow, root_sq, Complex.cpow_ofNat_inv_pow]
  exact mul_div_cancel₀ _ (a.ne_zero i _)

variable [Finite ι]

/-- The inverse of the projection near a given point. -/
def localInverse (p : a.Cover) : OpenPartialHomeomorph a.Cover W where
  toFun := a.proj
  invFun w := ⟨(w, fun i => localRoot p i w), fun i => localRoot_sq p i w⟩
  source := {p' | ∀ i, 0 < (a.root i p' / a.root i p).re}
  target := {w | ∀ i, a.toFun i w / a.toFun i (a.proj p) ∈ Complex.slitPlane}
  map_source' p' hp' i := by
    rw [← root_sq, ← root_sq, ← div_pow]
    exact sq_mem_slitPlane (hp' i)
  map_target' w hw i := by
    show 0 < (localRoot p i w / a.root i p).re
    rw [localRoot, mul_div_cancel_left₀ _ (root_ne_zero i p)]
    exact re_cpow_two_inv_pos (hw i)
  left_inv' p' hp' := Cover.ext rfl fun i => by
    show localRoot p i (a.proj p') = _
    rw [localRoot, ← root_sq, ← root_sq, ← div_pow, Complex.sq_cpow_two_inv (hp' i)]
    exact mul_div_cancel₀ _ (root_ne_zero i p)
  right_inv' w _ := rfl
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_root i).div_const _))
  open_target := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => Complex.isOpen_slitPlane.preimage
      ((a.continuous_toFun i).div_const _)
  continuousOn_toFun := continuous_proj.continuousOn
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.prodMk
    (continuousOn_pi.2 fun i => continuousOn_const.mul fun w hw =>
      (ContinuousAt.comp (f := fun w => a.toFun i w / a.toFun i (a.proj p))
        (continuousAt_cpow_const (hw i))
        ((a.continuous_toFun i).div_const _).continuousAt).continuousWithinAt))

theorem isLocalHomeomorph_proj : IsLocalHomeomorph a.proj := fun p =>
  ⟨localInverse p, fun i => by
    show 0 < (a.root i p / a.root i p).re
    rw [div_self (root_ne_zero i p)]
    exact one_pos, rfl⟩

omit [Finite ι] in
theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : a.Cover → W × (ι → ℂ)) := by
  have h : {p : W × (ι → ℂ) | ∀ i, p.2 i ^ 2 = a.toFun i p.1} =
      ⋂ i, {p | p.2 i ^ 2 = a.toFun i p.1} := by
    ext p
    simp
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  show IsClosed {p : W × (ι → ℂ) | ∀ i, p.2 i ^ 2 = a.toFun i p.1}
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq
    (((continuous_apply i).comp continuous_snd).pow 2) ((a.continuous_toFun i).comp continuous_fst)

instance [SigmaCompactSpace W] : SigmaCompactSpace a.Cover :=
  isClosedEmbedding_val.sigmaCompactSpace

omit [Finite ι] in
/-- The part of the covering over a compact set is compact. -/
theorem isCompact_preimage_proj {K : Set W} (hK : IsCompact K) : IsCompact (a.proj ⁻¹' K) := by
  have h : ∀ i, ∃ C : ℝ, ∀ w ∈ K, ‖a.toFun i w‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (a.continuous_toFun i).continuousOn
  choose C hC using h
  have h2 : a.proj ⁻¹' K = (Subtype.val : a.Cover → W × (ι → ℂ)) ⁻¹'
      (K ×ˢ univ.pi fun i => Metric.closedBall 0 (1 + C i)) := by
    ext p
    refine ⟨fun hp => ⟨hp, fun i _ => mem_closedBall_zero_iff.2 ?_⟩, fun hp => hp.1⟩
    have h1 : ‖a.root i p‖ ^ 2 ≤ C i := by
      rw [← norm_pow, root_sq]
      exact hC i _ hp
    show ‖a.root i p‖ ≤ 1 + C i
    nlinarith [norm_nonneg (a.root i p)]
  rw [h2]
  exact isClosedEmbedding_val.isCompact_preimage
    (hK.prod (isCompact_univ_pi fun i => isCompact_closedBall 0 _))

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H W]

instance : ChartedSpace H a.Cover := (isLocalHomeomorph_proj (a := a)).pullbackChartedSpace

instance [IsManifold I n W] : IsManifold I n a.Cover :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace I n

variable (I n) in
theorem isLocalDiffeomorph_proj [IsManifold I n W] : IsLocalDiffeomorph I I n a.proj :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace I n

variable [IsManifold I n W]

theorem contMDiff_proj : ContMDiff I I n a.proj := (isLocalDiffeomorph_proj I n).contMDiff

/-- The roots of smooth functions are smooth. -/
theorem contMDiff_root {i : ι} (ha : ContMDiff I 𝓘(ℝ, ℂ) n (a.toFun i)) :
    ContMDiff I 𝓘(ℝ, ℂ) n (a.root i) := by
  intro p
  have h1 : ∀ᶠ p' in 𝓝 p, a.root i p' = localRoot p i (a.proj p') := by
    filter_upwards [(localInverse p).open_source.mem_nhds (show p ∈ (localInverse p).source from
      fun i => by
        show 0 < (a.root i p / a.root i p).re
        rw [div_self (root_ne_zero i p)]
        exact one_pos)] with p' hp'
    exact (congrArg (a.root i) ((localInverse p).left_inv hp')).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h2 : ContDiffAt ℝ n (fun z : ℂ => a.root i p * (z / a.toFun i (a.proj p)) ^ (2⁻¹ : ℂ))
      (a.toFun i (a.proj p)) := by
    have h3 : a.toFun i (a.proj p) / a.toFun i (a.proj p) ∈ Complex.slitPlane := by
      rw [div_self (a.ne_zero i _)]
      exact Complex.one_mem_slitPlane
    exact (contDiffAt_const.mul ((AnalyticAt.cpow (analyticAt_id.div_const) analyticAt_const
      h3).contDiffAt)).restrict_scalars ℝ
  exact ContDiffAt.comp_contMDiffAt (f := fun p => a.toFun i (a.proj p)) h2
    ((ha _).comp p (contMDiff_proj p))

/-- The group acts by diffeomorphisms. -/
theorem contMDiff_smul (g : ι → ℤˣ) : ContMDiff I I n fun p : a.Cover => g • p := fun p => by
  have hc : Continuous fun p : a.Cover => g • p := isClosedEmbedding_val.isInducing.continuous_iff.2
    (continuous_proj.prodMk (continuous_pi fun i => continuous_const.mul (continuous_root i)))
  have hl := isLocalDiffeomorph_proj I n (g • p)
  have h : ContMDiffAt I I n (hl.localInverse ∘ a.proj) p :=
    ContMDiffAt.comp p hl.localInverse_contMDiffAt (contMDiff_proj p)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually hl.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

end Manifold

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W]
  {κ : Type*} {e : κ → (w : W) → TangentSpace I w}

variable (a e) in
/-- The fields on the covering over given fields. -/
def liftFrame (k : κ) (p : a.Cover) : TangentSpace I p :=
  VectorField.mpullback I I a.proj (e k) p

omit [CompleteSpace E] in
theorem isInvertible_mfderiv_proj (p : a.Cover) : (mfderiv I I a.proj p).IsInvertible :=
  ⟨(isLocalDiffeomorph_proj I ∞ p).mfderivToContinuousLinearEquiv (by simp), rfl⟩

omit [CompleteSpace E] in
@[simp]
theorem mfderiv_proj_liftFrame (k : κ) (p : a.Cover) :
    mfderiv I I a.proj p (a.liftFrame e k p) = e k (a.proj p) := by
  rw [liftFrame, VectorField.mpullback_apply]
  exact (isInvertible_mfderiv_proj p).self_apply_inverse _

/-- A frame lifts to a frame. -/
theorem isLocalFrameOn_liftFrame [Fintype κ] (he : IsLocalFrameOn I E ∞ e univ) :
    IsLocalFrameOn I E ∞ (a.liftFrame e) univ where
  linearIndependent {p} _ := by
    refine LinearIndependent.of_comp (mfderiv I I a.proj p).toLinearMap ?_
    convert he.linearIndependent (mem_univ (a.proj p)) using 1
    exact funext fun k => mfderiv_proj_liftFrame k p
  generating {p} _ := by
    rintro v -
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (he.generating
      (mem_univ (a.proj p)) (Submodule.mem_top (x := mfderiv I I a.proj p v)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, ?_⟩
    refine (isInvertible_mfderiv_proj p).injective ?_
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mfderiv_proj_liftFrame]
  contMDiffOn k := contMDiffOn_univ.2 (ContMDiff.mpullback_vectorField
    (contMDiffOn_univ.1 (he.contMDiffOn k)) (contMDiff_proj (n := ∞)) isInvertible_mfderiv_proj
      le_rfl)

omit [CompleteSpace E] in
/-- The group preserves lifted fields. -/
theorem mfderiv_smul_liftFrame (g : ι → ℤˣ) (k : κ) (p : a.Cover) :
    mfderiv I I (fun p : a.Cover => g • p) p (a.liftFrame e k p) = a.liftFrame e k (g • p) := by
  refine (isInvertible_mfderiv_proj (I := I) (g • p)).injective ?_
  rw [mfderiv_proj_liftFrame, ← mfderiv_comp_apply _
    ((contMDiff_proj (I := I) (n := ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_smul (I := I) (n := ∞) g p).mdifferentiableAt (by simp))]
  exact mfderiv_proj_liftFrame k p

end Frame

end RootData

/-! ### The twist of two functions -/

/-- The quaternion `i`. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem unitI_mul_self : unitI * unitI = -1 := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [unitI]

theorem unitJ_mul_self : unitJ * unitJ = -1 := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [unitJ]

theorem unitJ_mul_unitI : unitJ * unitI = -(unitI * unitJ) := by
  ext <;> simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [unitI, unitJ]

/-- The quaternions `1`, `i`, `j` and `i j`, as a representation up to sign of the group of the
changes of two signs. -/
def pairTwist (g : Fin 2 → ℤˣ) : ℍ[ℝ] :=
  (if g 0 = 1 then 1 else unitI) * if g 1 = 1 then 1 else unitJ

theorem norm_pairTwist (g : Fin 2 → ℤˣ) : ‖pairTwist g‖ = 1 := by
  have h : ∀ v : ℍ[ℝ], v * v = -1 → ‖v‖ = 1 := fun v hv => by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [pow_two, ← norm_mul, hv, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h1
  rw [pairTwist, norm_mul]
  split_ifs <;> simp [h _ unitI_mul_self, h _ unitJ_mul_self]

theorem pairTwist_mul (g h : Fin 2 → ℤˣ) : pairTwist (g * h) = pairTwist g * pairTwist h ∨
    pairTwist (g * h) = -(pairTwist g * pairTwist h) := by
  have h1 : ∀ x, unitI * (unitI * x) = -x := fun x => by
    rw [← mul_assoc, unitI_mul_self, neg_one_mul]
  have h2 : ∀ x, unitJ * (unitI * x) = -(unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]
  rcases Int.units_eq_one_or (g 0) with h3 | h3 <;>
    rcases Int.units_eq_one_or (g 1) with h4 | h4 <;>
    rcases Int.units_eq_one_or (h 0) with h5 | h5 <;>
    rcases Int.units_eq_one_or (h 1) with h6 | h6 <;>
    simp [pairTwist, h3, h4, h5, h6, mul_assoc, unitI_mul_self, unitJ_mul_self, unitJ_mul_unitI,
      h1, h2]

/-- The covering of two functions with the group of the changes of the signs and the quaternions
`pairTwist` is a twisted manifold. -/
theorem RootData.isTwist {W : Type*} [TopologicalSpace W] (a : RootData (Fin 2) W) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W] {κ : Type*}
    (e : κ → (w : W) → TangentSpace I w) : IsTwist (a.liftFrame e) pairTwist where
  contMDiff_smul := contMDiff_smul
  eq_one_of_smul_eq _ _ := eq_one_of_smul_eq
  mfderiv_smul := mfderiv_smul_liftFrame
  norm_eq_one := norm_pairTwist
  mul := pairTwist_mul

end FurtherProofs.PropertyP
