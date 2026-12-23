/-
The linearised equation along a chord, in coordinates of the plane normal to the covector.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ChordFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameAlgebra
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TamePath
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TwistTerm

/-!
# The linearised equation along a chord

The covector of a chord splits off the trivial equation.  On the plane normal to it the equation is
given by a path of frames that carries the real vectors to tangent planes of conormals.

## Main definitions

* `KnotContact.basisMap`, `KnotContact.phaseCoords`: coordinates for an orthonormal basis of space.
* `KnotContact.LinkField.planarFrame`: the path of frames.

## Main results

* `KnotContact.LinkField.exists_planar`: the linearised equation along a chord.
-/

open Set
open scoped RealInnerProductSpace ContDiff
open FloerAnalysis (CR.realSubspace Continuation.standardForm Continuation.standardForm_apply)
open ScaledHalfPlane (consTerm consTerm_apply twistTerm twistTerm_conj twistTerm_consTerm
  conormalFrame consZero consZero_apply tailMap)

noncomputable section

namespace KnotContact

section Basis

variable (b : OrthonormalBasis (Fin 3) ℝ Space)

/-- The complex linear map that takes the unit vectors to an orthonormal basis of space. -/
def basisMap : Vec →L[ℂ] Vec :=
  .pi fun i => ∑ j, (b j i : ℂ) • .proj j

/-- The coordinates for an orthonormal basis of space. -/
def basisInv : Vec →L[ℂ] Vec :=
  .pi fun j => ∑ i, (b j i : ℂ) • .proj i

theorem basisMap_apply (ξ : Vec) (i : Fin 3) : basisMap b ξ i = ∑ j, (b j i : ℂ) * ξ j := by
  simp [basisMap]

theorem basisInv_apply (ξ : Vec) (j : Fin 3) : basisInv b ξ j = ∑ i, (b j i : ℂ) * ξ i := by
  simp [basisInv]

theorem basisMap_basisInv (ζ : Vec) : basisMap b (basisInv b ζ) = ζ := by
  funext i
  simp only [basisMap_apply, basisInv_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (k : Fin 3) : ∑ j, (b j i : ℂ) * ((b j k : ℂ) * ζ k) = if i = k then ζ k else 0 := by
    have h₁ : ∑ j, b j i * b j k = if i = k then 1 else 0 := by
      have h₂ := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ))
      simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, Pi.single_apply,
        eq_comm] using h₂
    have h₃ := congrArg (fun r : ℝ => (r : ℂ) * ζ k) h₁
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc] at h₃
    rw [h₃]
    split_ifs <;> simp
  simp [h]

theorem basisInv_basisMap (ξ : Vec) : basisInv b (basisMap b ξ) = ξ := by
  funext i
  simp only [basisMap_apply, basisInv_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (k : Fin 3) : ∑ j, (b i j : ℂ) * ((b k j : ℂ) * ξ k) = if i = k then ξ k else 0 := by
    have h₁ : ∑ j, b i j * b k j = if i = k then 1 else 0 := by
      simpa [PiLp.inner_apply, mul_comm] using b.inner_eq_ite i k
    have h₃ := congrArg (fun r : ℝ => (r : ℂ) * ξ k) h₁
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc] at h₃
    rw [h₃]
    split_ifs <;> simp
  simp [h]

theorem basisMap_mem {a : Vec} (ha : a ∈ CR.realSubspace 3) : basisMap b a ∈ CR.realSubspace 3 := by
  intro k
  rw [basisMap_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Complex.im_ofReal_mul, ha j, mul_zero]

theorem basisInv_mem {a : Vec} (ha : a ∈ CR.realSubspace 3) : basisInv b a ∈ CR.realSubspace 3 := by
  intro k
  rw [basisInv_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Complex.im_ofReal_mul, ha j, mul_zero]

/-- Coordinates of tangent vectors: in the direction `b 0` the covector part plus `i` times the
vector part, in the two others the vector part less `i` times the covector part. -/
def phaseCoords : Phase →L[ℝ] Vec :=
  .pi (Fin.cons
    (Complex.ofRealCLM.comp ((innerSL ℝ (b 0)).comp (.snd ℝ Space Space)) +
      Complex.I • Complex.ofRealCLM.comp ((innerSL ℝ (b 0)).comp (.fst ℝ Space Space)))
    fun k : Fin 2 => Complex.ofRealCLM.comp ((innerSL ℝ (b k.succ)).comp (.fst ℝ Space Space)) -
      Complex.I • Complex.ofRealCLM.comp ((innerSL ℝ (b k.succ)).comp (.snd ℝ Space Space)))

theorem phaseCoords_zero (v : Phase) :
    phaseCoords b v 0 = ⟪b 0, v.2⟫ + Complex.I * ⟪b 0, v.1⟫ := by
  simp [phaseCoords]

theorem phaseCoords_succ (v : Phase) (k : Fin 2) :
    phaseCoords b v k.succ = ⟪b k.succ, v.1⟫ - Complex.I * ⟪b k.succ, v.2⟫ := by
  simp [phaseCoords]

theorem isInvertible_phaseCoords : (phaseCoords b).IsInvertible := by
  have hi : Function.Injective (phaseCoords b) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h (j : Fin 3) : ⟪b j, v.1⟫ = 0 ∧ ⟪b j, v.2⟫ = 0 := by
      refine Fin.cases ?_ (fun k => ?_) j
      · have := (phaseCoords_zero b v).symm.trans (congrFun hv 0)
        exact ⟨by simpa using congrArg Complex.im this, by simpa using congrArg Complex.re this⟩
      · have := (phaseCoords_succ b v k).symm.trans (congrFun hv k.succ)
        exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
    have h' (w : Space) (hw : ∀ j, ⟪b j, w⟫ = 0) : w = 0 := by
      rw [← b.sum_repr' w]
      exact Finset.sum_eq_zero fun j _ => by rw [hw, zero_smul]
    exact Prod.ext (h' _ fun j => (h j).1) (h' _ fun j => (h j).2)
  refine isInvertible_of_bijective ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (phaseCoords b).toLinearMap) ?_).1 hi⟩
  rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

/-- The inner product of vectors normal to the first vector of the basis. -/
theorem sum_inner_succ_mul {v w : Space} (h : ⟪b 0, v⟫ = 0) :
    ∑ k : Fin 2, ⟪b k.succ, v⟫ * ⟪b k.succ, w⟫ = ⟪v, w⟫ := by
  have h' := b.sum_inner_mul_inner v w
  rw [Fin.sum_univ_succ, real_inner_comm, h, zero_mul, zero_add] at h'
  simpa only [real_inner_comm v] using h'

end Basis

namespace LinkField

variable {K : SpaceKnot} {p : Space} (V : LinkField K p) {J : Phase → Phase →L[ℝ] Phase}
  (b : OrthonormalBasis (Fin 3) ℝ Space)

section Point

variable {x : Phase}

theorem inner_snd_direction (hx : ‖x.2‖ = 1) : ⟪x.2, V.direction x⟫ = 0 := by
  rw [real_inner_comm, V.inner_direction (norm_ne_zero_iff.1 (by simp [hx]))]

/-- The frame on the vector with given coordinates. -/
theorem frame_sum (hx : ‖x.2‖ = 1) (a : Fin 3 → ℝ) :
    V.frame x (fun i => ∑ j, b j i * a j) =
      ((∑ j, ⟪V.direction x, b j⟫ * a j) • V.direction x, ∑ j, a j • b j -
        ((1 + ⟪x.2, V.bend x.1⟫) * ∑ j, ⟪V.direction x, b j⟫ * a j) • V.direction x) := by
  have h₁ : toSpace (fun i => ∑ j, b j i * a j) = ∑ j, a j • b j := by
    ext i
    simp [toSpace, mul_comm]
  have h₂ : ⟪V.direction x, ∑ j, a j • b j⟫ = ∑ j, ⟪V.direction x, b j⟫ * a j := by
    simp [inner_sum, real_inner_smul_right, mul_comm]
  rw [frame, shearFrame_apply, h₁, h₂, hx, one_smul, smul_smul, mul_comm (1 + _)]

/-- The frame on vectors normal to the covector. -/
theorem frame_cons (hx : ‖x.2‖ = 1) (a : Fin 2 → ℝ) :
    V.frame x (fun i => ∑ j, b j i * (Fin.cons 0 a : Fin 3 → ℝ) j) =
      ((∑ j, ⟪V.direction x, b j.succ⟫ * a j) • V.direction x, ∑ j, a j • b j.succ -
        ((1 + ⟪x.2, V.bend x.1⟫) * ∑ j, ⟪V.direction x, b j.succ⟫ * a j) • V.direction x) := by
  rw [V.frame_sum b hx]
  simp [Fin.sum_univ_succ]

/-- The frame takes the vectors normal to the covector to the contact plane. -/
theorem frame_cons_mem (hx : ‖x.2‖ = 1) (hb : b 0 = x.2) (a : Fin 2 → ℝ) :
    V.frame x (fun i => ∑ j, b j i * (Fin.cons 0 a : Fin 3 → ℝ) j) ∈ contactSpace x := by
  rw [V.frame_cons b hx]
  have h : ⟪x.2, ∑ j, a j • b j.succ⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_right, ← hb, b.inner_eq_ite, if_neg (Fin.succ_ne_zero j).symm, mul_zero]
  constructor
  · rw [real_inner_smul_right, V.inner_snd_direction hx, mul_zero]
  · rw [inner_sub_right, h, real_inner_smul_right, V.inner_snd_direction hx, mul_zero, sub_zero]

theorem target_frame_basisMap (ξ : Vec) : (V.target J).frame x (basisMap b ξ) =
    V.frame x (fun i => ∑ j, b j i * (ξ j).re) +
      J x (V.frame x fun i => ∑ j, b j i * (ξ j).im) := by
  refine (complexify_apply _).trans ?_
  simp [basisMap_apply]

/-- The complex frame on the multiples of the covector. -/
theorem target_frame_cons_zero (hJ : IsCylindrical J) (hx : ‖x.2‖ = 1) (hb : b 0 = x.2) (ζ : ℂ) :
    (V.target J).frame x (basisMap b (Fin.cons ζ 0)) = (ζ.im • x.2, ζ.re • x.2) := by
  have h0 : x.2 ≠ 0 := fun h => by simp [h] at hx
  have h (r : ℝ) (a : Fin 3 → ℝ) (ha : a = Fin.cons r 0) :
      V.frame x (fun i => ∑ j, b j i * a j) = r • ((0, x.2) : Phase) := by
    have h1 : ∑ j, ⟪V.direction x, b j⟫ * a j = 0 := by
      rw [Fin.sum_univ_succ, ha, hb, V.inner_direction h0]
      simp
    have h2 : ∑ j, a j • b j = r • x.2 := by
      rw [Fin.sum_univ_succ, ha, hb]
      simp
    rw [V.frame_sum b hx, h1, h2]
    simp
  rw [target_frame_basisMap, h ζ.re _ ?_, h ζ.im _ ?_, map_smul, hJ.apply_radial x h0, hx]
  · simp
  all_goals exact funext fun j => Fin.cases (by simp) (fun k => by simp) j

/-- The complex frame takes the vectors normal to the covector to the contact plane. -/
theorem target_frame_cons_mem (hJ : IsCylindrical J) (hx : ‖x.2‖ = 1) (hb : b 0 = x.2)
    (η : Fin 2 → ℂ) : (V.target J).frame x (basisMap b (Fin.cons 0 η)) ∈ contactSpace x := by
  have h0 : x.2 ≠ 0 := fun h => by simp [h] at hx
  have h (f : ℂ → ℝ) (hf : f 0 = 0) : V.frame x (fun i => ∑ j, b j i *
      f ((Fin.cons 0 η : Vec) j)) ∈ contactSpace x := by
    have h' : (Fin.cons 0 fun k => f (η k) : Fin 3 → ℝ) = fun j => f ((Fin.cons 0 η : Vec) j) :=
      funext fun j => Fin.cases (by simp [hf]) (fun k => by simp) j
    have key := V.frame_cons_mem b hx hb fun k => f (η k)
    rwa [h'] at key
  have h1 := h Complex.re rfl
  have h2 := hJ.mapsTo_contact x h0 _ (h Complex.im rfl)
  rw [target_frame_basisMap]
  exact ⟨(inner_add_right _ _ _).trans (by rw [h1.1, h2.1, add_zero]),
    (inner_add_right _ _ _).trans (by rw [h1.2, h2.2, add_zero])⟩

end Point

variable (c : LinkChord K p)

theorem norm_cylinder_snd (θ : ℝ) : ‖(c.cylinder false (θ * Complex.I)).2‖ = 1 := by
  rw [c.cylinder_mul_I_snd, c.norm_start]

variable (J) in
/-- The frame along a chord, sheared back and read in the plane normal to the covector. -/
def planarFrame (θ : ℝ) : (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
  (tailMap 2).comp ((phaseCoords b).comp (((c.shear θ).comp
    ((V.target J).frame (c.cylinder false (θ * Complex.I)))).comp
      (((basisMap b).restrictScalars ℝ).comp (consZero 2))))

theorem planarFrame_apply (θ : ℝ) (η : Fin 2 → ℂ) (k : Fin 2) : V.planarFrame J b c θ η k =
    phaseCoords b (c.shear θ ((V.target J).frame (c.cylinder false (θ * Complex.I))
      (basisMap b (Fin.cons 0 η)))) k.succ := by
  rw [← consZero_apply]
  rfl

variable {b c} (hb : b 0 = c.start.2)

include hb

/-- The covector of the chord splits off. -/
theorem consTerm_planarFrame (hJ : IsCylindrical J) (θ : ℝ) :
    (phaseCoords b).comp (((c.shear θ).comp
      ((V.target J).frame (c.cylinder false (θ * Complex.I)))).comp
        ((basisMap b).restrictScalars ℝ)) = consTerm 1 (V.planarFrame J b c) θ := by
  have hx := norm_cylinder_snd c θ
  have hs := c.cylinder_mul_I_snd θ
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hξ : ξ = Fin.cons (ξ 0) 0 + Fin.cons 0 (Fin.tail ξ) :=
    funext fun i => Fin.cases (by simp) (fun k => by simp [Fin.tail]) i
  have h₀ := V.target_frame_cons_zero b hJ hx (by rw [hs, hb]) (ξ 0)
  obtain ⟨hB₁, hB₂⟩ := V.target_frame_cons_mem b hJ hx (by rw [hs, hb]) (Fin.tail ξ)
  rw [hs] at h₀ hB₁ hB₂
  have key : (V.target J).frame (c.cylinder false (θ * Complex.I)) (basisMap b ξ) =
      ((ξ 0).im • c.start.2, (ξ 0).re • c.start.2) +
        (V.target J).frame (c.cylinder false (θ * Complex.I))
          (basisMap b (Fin.cons 0 (Fin.tail ξ))) := by
    rw [← h₀, ← map_add, ← map_add, ← hξ]
  have hn : ⟪c.start.2, c.start.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.norm_start, one_pow]
  have hs' : c.shear θ ((ξ 0).im • c.start.2, (ξ 0).re • c.start.2) =
      ((ξ 0).im • c.start.2, (ξ 0).re • c.start.2) := by
    rw [c.shear_apply, real_inner_smul_right, hn]
    simp
  have hk (k : Fin 2) : ⟪b k.succ, c.start.2⟫ = 0 := by
    rw [← hb, b.inner_eq_ite, if_neg (Fin.succ_ne_zero k)]
  have hB := c.shear_apply θ ((V.target J).frame (c.cylinder false (θ * Complex.I))
    (basisMap b (Fin.cons 0 (Fin.tail ξ))))
  rw [hB₂, zero_smul, sub_zero] at hB
  refine (congrArg (fun v => phaseCoords b (c.shear θ v)) key).trans ?_
  rw [map_add, map_add, hs', consTerm_apply, one_smul]
  refine funext fun i => Fin.cases ?_ (fun k => ?_) i
  · rw [Pi.add_apply, phaseCoords_zero, phaseCoords_zero, hB, hb, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hB₁, hB₂, hn]
    simp [mul_comm Complex.I, Complex.re_add_im]
  · rw [Pi.add_apply, phaseCoords_succ, real_inner_smul_right, real_inner_smul_right, hk]
    simp [V.planarFrame_apply]

/-- The frame along the chord on the real vectors. -/
theorem planarFrame_ofReal (θ : ℝ) (a : Fin 2 → ℝ) :
    V.planarFrame J b c θ (fun i => (a i : ℂ)) = conormalFrame (c.length * θ / Real.pi)
      (1 + ⟪c.start.2, V.bend (c.cylinder false (θ * Complex.I)).1⟫)
      (fun j => ⟪V.direction (c.cylinder false (θ * Complex.I)), b j.succ⟫) a := by
  have hs := c.cylinder_mul_I_snd θ
  have he : (V.target J).frame (c.cylinder false (θ * Complex.I)) (basisMap b (Fin.cons 0
      fun i => (a i : ℂ))) = V.frame (c.cylinder false (θ * Complex.I)) (fun i => ∑ j, b j i *
        (Fin.cons 0 a : Fin 3 → ℝ) j) := by
    rw [← complexify_ofReal (J := J)]
    refine congrArg ((V.target J).frame (c.cylinder false (θ * Complex.I))) (funext fun i => ?_)
    simp [basisMap_apply, Fin.sum_univ_succ]
  have hk (k : Fin 2) : ⟪b k.succ, ∑ j, a j • b j.succ⟫ = a k := by
    simp only [inner_sum, real_inner_smul_right, b.inner_eq_ite, Fin.succ_inj, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hn (k : Fin 2) : ⟪b k.succ, c.start.2⟫ = 0 := by
    rw [← hb, b.inner_eq_ite, if_neg (Fin.succ_ne_zero k)]
  funext k
  rw [planarFrame_apply, he, V.frame_cons b (norm_cylinder_snd c θ), c.shear_apply,
    phaseCoords_succ, hs]
  simp only [inner_sub_right, real_inner_smul_right, hk, hn, conormalFrame,
    real_inner_comm (b k.succ)]
  push_cast
  ring

/-- The frame along the chord carries the standard form to `dp ∧ dq` on the contact planes. -/
theorem standardForm_planarFrame (hJ : IsCylindrical J) (θ : ℝ) (η η' : Fin 2 → ℂ) :
    Continuation.standardForm 2 (V.planarFrame J b c θ η) (V.planarFrame J b c θ η') =
      liouvillePairing
        ((V.target J).frame (c.cylinder false (θ * Complex.I)) (basisMap b (Fin.cons 0 η)))
        ((V.target J).frame (c.cylinder false (θ * Complex.I)) (basisMap b (Fin.cons 0 η'))) := by
  have hx := norm_cylinder_snd c θ
  have hb' : b 0 = (c.cylinder false (θ * Complex.I)).2 := by rw [c.cylinder_mul_I_snd, hb]
  have h₁ := (V.target_frame_cons_mem b hJ hx hb' η).2
  have h₂ := (V.target_frame_cons_mem b hJ hx hb' η').2
  rw [← hb'] at h₁ h₂
  have hs {v : Phase} (hv : ⟪b 0, v.2⟫ = 0) :
      c.shear θ v = (v.1 - (c.length / Real.pi * θ) • v.2, v.2) := by
    rw [c.shear_apply, ← hb, hv, zero_smul, sub_zero]
  rw [Continuation.standardForm_apply, liouvillePairing, ← sum_inner_succ_mul b h₁,
    ← sum_inner_succ_mul b h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [planarFrame_apply, planarFrame_apply, hs h₁, hs h₂, phaseCoords_succ, phaseCoords_succ]
  simp [inner_sub_right, real_inner_smul_right]
  ring

/-- The complex structures along the chord are tame. -/
theorem planarFrame_pos (hJ : IsCylindrical J) (θ : ℝ) {η : Fin 2 → ℂ} (hη : η ≠ 0) :
    0 < Continuation.standardForm 2 (V.planarFrame J b c θ η)
      (V.planarFrame J b c θ (Complex.I • η)) := by
  have h0 := (c.isCylinderMap false).2.1 (θ * Complex.I)
  have hT := V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed
  have hI : (Fin.cons 0 (Complex.I • η) : Vec) = Complex.I • (Fin.cons 0 η : Vec) :=
    funext fun i => Fin.cases (by simp) (fun k => by simp) i
  rw [V.standardForm_planarFrame hb hJ, hI, map_smul, hT.map_I_smul _ h0]
  refine hJ.pairing_pos _ h0 _ (V.target_frame_cons_mem b hJ (norm_cylinder_snd c θ)
    (by rw [c.cylinder_mul_I_snd, hb]) η) fun h => hη ?_
  have h₁ := (hT.bijective _ h0).1 (h.trans (map_zero _).symm)
  have h₂ : (Fin.cons 0 η : Vec) = 0 := by rw [← basisInv_basisMap b (Fin.cons 0 η), h₁, map_zero]
  exact funext fun k => congrFun h₂ k.succ

theorem isInvertible_planarFrame (hJ : IsCylindrical J) (θ : ℝ) :
    (V.planarFrame J b c θ).IsInvertible := by
  have hi : Function.Injective (V.planarFrame J b c θ) := by
    refine (injective_iff_map_eq_zero _).2 fun η hη => by_contra fun h => ?_
    have := V.planarFrame_pos hb hJ θ h
    rw [hη, map_zero] at this
    exact lt_irrefl _ this
  exact isInvertible_of_bijective ⟨hi, (LinearMap.injective_iff_surjective
    (f := (V.planarFrame J b c θ).toLinearMap)).1 hi⟩

omit hb in
theorem contDiff_planarFrame (hJ : IsCylindrical J) : ContDiff ℝ ∞ (V.planarFrame J b c) := by
  have hT := V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed
  have h : ContDiff ℝ ∞ fun θ : ℝ => (V.target J).frame (c.cylinder false (θ * Complex.I)) :=
    hT.contDiffOn_frame.comp_contDiff c.contDiff_cylinder_mul_I fun _ => (c.isCylinderMap _).2.1 _
  exact contDiff_const.clm_comp (contDiff_const.clm_comp ((c.contDiff_shear.clm_comp h).clm_comp
    contDiff_const))

omit hb

/-- **The linearised equation along a chord**: in real coordinates whose first vector is the
covector it is the sum of the trivial equation and of one given by frames of Lagrangian planes. -/
theorem exists_planar (hJ : IsCylindrical J) (c : LinkChord K p) :
    ∃ (P Q : Vec →L[ℂ] Vec) (E : ℝ → (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ) (m : ℝ → ℝ) (t : ℝ → Fin 2 → ℝ),
      (∀ v, P (Q v) = v) ∧ (∀ v, Q (P v) = v) ∧
      (∀ a ∈ CR.realSubspace 3, P a ∈ CR.realSubspace 3 ∧ Q a ∈ CR.realSubspace 3) ∧
      ContDiffOn ℝ ∞ m (Icc 0 Real.pi) ∧ ContDiffOn ℝ ∞ t (Icc 0 Real.pi) ∧
      ContDiffOn ℝ ∞ E (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
        0 < Continuation.standardForm 2 (E θ v) (E θ (Complex.I • v))) ∧
      (∀ θ ∈ Icc 0 Real.pi, ∀ a : Fin 2 → ℝ, E θ (fun i => (a i : ℂ)) =
        conormalFrame (c.length * θ / Real.pi) (m θ) (t θ) a) ∧
      (∀ θ ∈ Icc 0 Real.pi, (V.target J).endTerm (c.cylinder false) θ =
        (P.restrictScalars ℝ).comp ((consTerm 0 (twistTerm E) θ).comp (Q.restrictScalars ℝ))) ∧
      (∀ θ θ' : ℝ, ∑ j, t θ j * t θ' j =
        ⟪V.direction (c.cylinder false (θ * Complex.I)),
          V.direction (c.cylinder false (θ' * Complex.I))⟫) ∧
      ∀ θ : ℝ, m θ = 1 + ⟪c.start.2, V.bend (c.cylinder false (θ * Complex.I)).1⟫ := by
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = c.start.2 := by
    have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => c.start.2) :=
      ⟨fun _ => c.norm_start, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨b, hb 0 rfl⟩
  have hT := V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed
  have h0 := (c.isCylinderMap false).2.1
  have hdir : ContDiff ℝ ∞ fun θ : ℝ => V.direction (c.cylinder false (θ * Complex.I)) :=
    V.contDiffOn_direction.comp_contDiff c.contDiff_cylinder_mul_I fun _ => h0 _
  refine ⟨basisMap b, basisInv b, V.planarFrame J b c,
    fun θ => 1 + ⟪c.start.2, V.bend (c.cylinder false (θ * Complex.I)).1⟫,
    fun θ j => ⟪V.direction (c.cylinder false (θ * Complex.I)), b j.succ⟫, basisMap_basisInv b,
    basisInv_basisMap b, fun a ha => ⟨basisMap_mem b ha, basisInv_mem b ha⟩, ?_, ?_,
    (V.contDiff_planarFrame hJ).contDiffOn, fun θ _ v hv => V.planarFrame_pos hb hJ θ hv,
    fun θ _ a => V.planarFrame_ofReal hb θ a, fun θ hθ => ?_, fun θ θ' => ?_, fun θ => rfl⟩
  · exact (contDiff_const.add (contDiff_const.inner ℝ (V.contDiff_bend.comp
      (contDiff_fst.comp c.contDiff_cylinder_mul_I)))).contDiffOn
  · exact (contDiff_pi.2 fun j => hdir.inner ℝ contDiff_const).contDiffOn
  · rw [FramedTarget.endTerm_cylinder hT (V.isInvariant_target hJ) hJ c hθ,
      twistTerm_conj (isInvertible_phaseCoords b) (basisMap_basisInv b) (basisInv_basisMap b) hθ
        (hT.hasDerivAt_shear_comp c θ).differentiableAt.differentiableWithinAt
        ((c.isInvertible_shear θ).comp (hT.isInvertible (h0 _))),
      funext fun s => V.consTerm_planarFrame hb hJ s,
      twistTerm_consTerm hθ ((V.contDiff_planarFrame hJ).differentiable
        (by simp) θ).differentiableWithinAt (V.isInvertible_planarFrame hb hJ θ)]
  · have h : ⟪b 0, V.direction (c.cylinder false (θ * Complex.I))⟫ = 0 := by
      have := V.inner_snd_direction (norm_cylinder_snd c θ)
      rwa [c.cylinder_mul_I_snd, ← hb] at this
    rw [← sum_inner_succ_mul b h]
    simp only [real_inner_comm (b _)]

end LinkField

end KnotContact

end
