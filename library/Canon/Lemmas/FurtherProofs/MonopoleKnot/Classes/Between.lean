/-
Spin-c structures between two data of one class on a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Prescribed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialPath
import Canon.Lemmas.SeibergWitten.FrameChange
import Canon.Lemmas.SeibergWitten.HomologousConjugation

/-!
# Two data of one class

A frame of a closed three-manifold and a vector field without zeros give a spin-c structure on the
cylinder.  Two frames of one orientation and two homologous fields are joined: the cylinder has a
metric and a spin-c structure which is that of the first frame and field for negative times, and
that of the second ones for times greater than one.

The frames differ by positive definite matrices, which are deformed to one, and by rotations.  A
rotation and a homotopy of the fields turn one direction into the other, so the structures of both
fields are isomorphic at late times.

## Main result

* `FurtherProofs.MonopoleKnot.exists_spincBundle_between`.
-/

open scoped Manifold ContDiff Quaternion Matrix MatrixOrder
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (imQ direction)

section Turn

variable {R : Matrix (Fin 3) (Fin 3) ℝ}

private theorem cylinderTurn_mul (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    cylinderTurn R * cylinderTurn Q = cylinderTurn (R * Q) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem cylinderTurn_one : cylinderTurn (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simp [Matrix.one_apply]

private theorem det_cylinderTurn : (cylinderTurn R).det = R.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [cylinderTurn_zero_zero, cylinderTurn_zero_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl

/-- Both spinors are turned alike by a rotation of the slice, and it is a conjugation. -/
private theorem right_eq_left {M : Type*} [TopologicalSpace M] {A : SpinTurn M} {x : M}
    (h : A.matrix x = cylinderTurn R) : A.right x = A.left x ∧
      ∀ n, imQ (R.mulVec n) = A.left x * imQ n * star (A.left x : ℍ[ℝ]) := by
  have h1 (c : ℝ) (n : Fin 3 → ℝ) : (c : ℍ[ℝ]) + imQ (R.mulVec n) =
      A.left x * ((c : ℍ[ℝ]) + imQ n) * star (A.right x : ℍ[ℝ]) := by
    have h2 (m : Fin 3 → ℝ) : toQuaternion (toLp 2 (Fin.cons c m)) = (c : ℍ[ℝ]) + imQ m := by
      ext
      · exact (add_zero c).symm
      all_goals exact (zero_add _).symm
    have h3 : (cylinderTurn R).mulVec (Fin.cons c n) = Fin.cons c (R.mulVec n) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [← h2, ← h2, ← h3, ← h]
    exact A.toQuaternion_mulVec x (toLp 2 (Fin.cons c n))
  have h2 : A.right x = A.left x := by
    have h3 := h1 1 0
    rw [Matrix.mulVec_zero, show imQ 0 = 0 from map_zero SeibergWitten.imQCLM, add_zero,
      Quaternion.coe_one, mul_one] at h3
    refine Subtype.ext ((one_mul _).symm.trans ?_)
    rw [h3, mul_assoc, Unitary.star_mul_self_of_mem (A.right x).2, mul_one]
  refine ⟨h2, fun n => ?_⟩
  have h3 := h1 0 n
  rwa [Quaternion.coe_zero, zero_add, zero_add, h2] at h3

end Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem sum_cylinderTurn_smul {Q : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ × Y}
    (h : ∀ i, e' i p.2 = ∑ j, Q i j • e j p.2) (i : Fin 4) :
    ∑ j, cylinderTurn Q i j • cylinderFrame e j p = cylinderFrame e' i p := by
  rw [sum_smul_cylinderFrame]
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl (h i).symm) i
  show ∑ j, (0 : ℝ) • (e j p.2 : EuclideanSpace ℝ (Fin 3)) = 0
  simp only [zero_smul, Finset.sum_const_zero]

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- Two frames of one orientation differ by positive definite matrices and rotations. -/
private theorem exists_polar
    (ho : ∀ y, (he.toBasisAt (mem_univ y)).orientation = (he'.toBasisAt (mem_univ y)).orientation) :
    ∃ P R : Y → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => P y i j) ∧
      (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => R y i j) ∧ (∀ y, (P y).PosDef) ∧
      (∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      ∀ i y, e' i y = ∑ j, (R y * P y) i j • e j y := by
  set B : Y → Matrix (Fin 3) (Fin 3) ℝ := fun y => Matrix.of fun i j => he.coeff j y (e' i y)
  have hB (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => B y i j := fun y =>
    contMDiffAt_coeff he isOpen_univ (mem_univ y) (he'.contMDiffAt isOpen_univ (mem_univ y) i) j
  have hdet (y : Y) : 0 < (B y).det := by
    have h := (Module.Basis.orientation_eq_iff_det_pos _ _).1 (ho y)
    rw [Module.Basis.det_apply] at h
    have h1 : (he.toBasisAt (mem_univ y)).toMatrix (he'.toBasisAt (mem_univ y)) = (B y)ᵀ := by
      ext i j
      rw [Module.Basis.toMatrix_apply, he'.toBasisAt_coe]
      exact (he.coeff_apply_of_mem (mem_univ y) (e' j) i).symm
    rwa [h1, Matrix.det_transpose] at h
  have hG (y : Y) : ((B y)ᵀ * B y).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self (B y) (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (hdet y).ne'.isUnit))
  set P : Y → Matrix (Fin 3) (Fin 3) ℝ := fun y => CFC.sqrt ((B y)ᵀ * B y)
  have hP (y : Y) : (P y).PosDef := posDef_sqrt (hG y)
  have hPs := contMDiffOn_sqrt (I := 𝓡 3) (s := univ) (P := fun y => (B y)ᵀ * B y) (fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (ContMDiff.sum fun k _ => (hB k i).mul (hB k j)).contMDiffOn) fun y _ => hG y
  have hf := isLocalFrameOn_sum_smul he hPs fun y _ => (hP y).det_pos.ne'
  set R : Y → Matrix (Fin 3) (Fin 3) ℝ := fun y => Matrix.of fun i j => hf.coeff j y (e' i y)
  have hR (i : Fin 3) (y : Y) : e' i y = ∑ j, (R y * P y) i j • e j y :=
    (hf.coeff_sum_eq (e' i) (mem_univ y)).trans
      (sum_mul_smul (R y) (P y) (fun j => e j y) i).symm
  refine ⟨P, R, fun i j => contMDiffOn_univ.1 (hPs i j), fun i j y => contMDiffAt_coeff hf
    isOpen_univ (mem_univ y) (he'.contMDiffAt isOpen_univ (mem_univ y) i) j, hP, fun y => ?_, hR⟩
  have hRP : R y * P y = B y := eq_of_sum_smul_eq (he.linearIndependent (mem_univ y)) fun i =>
    (hR i y).symm.trans (he.coeff_sum_eq (e' i) (mem_univ y))
  have h1 : B y * (P y)⁻¹ = R y := by
    rw [← hRP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hP y).det_pos.ne'.isUnit, mul_one]
  exact h1 ▸ MetricFrame.mul_inv_sqrt_mem (hdet y) (hG y) rfl

variable {u v : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (h0 : ∀ y, u y ≠ 0)
  (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) (hv0 : ∀ y, v y ≠ 0)

variable {he he'} in
include hu h0 hv hv0 in
/-- The directions of two homologous fields in two frames are conjugate, up to the rotations of the
frames. -/
private theorem exists_conjugating [T2Space Y] [CompactSpace Y]
    {P R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hRs : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => R y i j) (hP : ∀ y, (P y).PosDef)
    (hR : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRP : ∀ i y, e' i y = ∑ j, (R y * P y) i j • e j y)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    ∃ g : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ y, Quaternion.normSq (g y) = 1) ∧
      ∀ y, imQ (direction he' v y) = star (g y) * imQ ((R y).mulVec (direction he u y)) * g y := by
  set a : Y → Fin 3 → ℝ := fun y => (R y).mulVec (direction he u y)
  set b : Y → Fin 3 → ℝ := direction he' u
  have ha (y : Y) : a y ⬝ᵥ a y = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      transpose_mul_of_mem (hR y), Matrix.one_mulVec,
      SeibergWitten.dotProduct_direction_self he u (h0 y)]
  have hb (y : Y) : b y ⬝ᵥ b y = 1 := SeibergWitten.dotProduct_direction_self he' u (h0 y)
  have hbs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := SeibergWitten.contMDiff_direction he' u hu h0
  have hns := SeibergWitten.contMDiff_direction he u hu h0
  have has : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := contMDiff_pi_space.2 fun i => by
    show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ∑ j, R y i j * direction he u y j
    exact ContMDiff.sum fun j _ => (hRs i j).mul (contMDiff_pi_space.1 hns j)
  have hab (y : Y) : 0 < a y ⬝ᵥ b y := by
    obtain ⟨c, hc, h1⟩ := SeibergWitten.exists_direction_eq_smul_sum he he' u (h0 y)
    have h2 : direction he u y = c • (P y).mulVec ((R y)ᵀ.mulVec (b y)) := by
      have hPT : (P y)ᵀ = P y := by simpa using (hP y).isHermitian.eq
      refine h1.trans (congrArg (c • ·) (funext fun k => ?_))
      rw [Matrix.mulVec_mulVec, ← hPT, ← Matrix.transpose_mul, Matrix.mulVec_transpose]
      simp only [Finset.sum_apply, Pi.smul_apply, hRP, map_sum, map_smul,
        he.coeff_self (mem_univ y)]
      simp [Matrix.vecMul, dotProduct, b]
    have h3 : (R y)ᵀ.mulVec (b y) ≠ 0 := fun h3 => by
      have h4 := ha y
      simp [a, h2, h3] at h4
    have h4 := (hP y).dotProduct_mulVec_pos h3
    rw [show a y = c • (R y).mulVec _ from (congrArg _ h2).trans (Matrix.mulVec_smul _ _ _),
      smul_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact mul_pos hc h4
  obtain ⟨g₁, hg₁, h1, h1'⟩ := SeibergWitten.exists_conjugating_of_homologous he' hu h0 hv hv0 h
  obtain ⟨g₂, hg₂, h2⟩ := SeibergWitten.exists_conjugating_of_chain (I := 𝓡 3) (W := univ) (m := 1)
    (G := fun i => if i = 0 then a else b) (fun i _ => by
      split_ifs
      · exact ⟨has.contMDiffOn, fun y _ => ha y⟩
      · exact ⟨hbs.contMDiffOn, fun y _ => hb y⟩) (fun i hi y _ => by
      rw [if_pos (Nat.lt_one_iff.1 hi), if_neg (Nat.succ_ne_zero i)]
      linarith [hab y]) 1 le_rfl
  refine ⟨fun y => g₂ y * g₁ y, ?_, fun y => ?_, fun y => ?_⟩
  · exact (contDiff_fst.mul contDiff_snd).comp_contMDiff ((contMDiffOn_univ.1 hg₂).prodMk_space hg₁)
  · rw [map_mul, (h2 y trivial).1, h1, one_mul]
  · rw [h1', star_mul]
    have h3 := (h2 y trivial).2
    simp only [if_true, one_ne_zero, if_false] at h3
    rw [h3]
    simp only [mul_assoc, a]

/-- The cylinder with the metric of one frame at early times and that of another one later. -/
private theorem exists_stretch {P : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hPs : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => P y i j) (hP : ∀ y, (P y).PosDef) :
    ∃ G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch,
      (∀ p, p.1 < 0 → G.toFun p = 1) ∧ ∀ p, 1 / 2 < p.1 → G.toFun p = cylinderTurn (P p.2) := by
  set φ : ℝ × Y → ℝ := fun p => Real.smoothTransition (2 * p.1)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).comp_contMDiff
      contMDiff_fst
  set Q : ℝ × Y → Matrix (Fin 3) (Fin 3) ℝ := fun p => φ p • P p.2 + (1 - φ p) • 1
  have hQ0 {p : ℝ × Y} (hp : 0 = φ p) : Q p = 1 := by
    simp only [Q, ← hp, zero_smul, zero_add, sub_zero, one_smul]
  refine ⟨⟨fun p => cylinderTurn (Q p), fun p => ?_, fun k i j => ?_⟩, fun p hp => ?_,
    fun p hp => congrArg cylinderTurn ?_⟩
  · rw [det_cylinderTurn]
    rcases (Real.smoothTransition.nonneg (2 * p.1)).eq_or_lt with h1 | h1
    · rw [hQ0 h1, Matrix.det_one]
      exact one_pos
    · exact (((hP p.2).smul h1).add_posSemidef (Matrix.PosSemidef.one.smul
        (sub_nonneg.2 (Real.smoothTransition.le_one _)))).det_pos
  · have h1 (p : ℝ × Y) : (sliceCover he hu h0).toMetricFrame.cylinder.turn k p = 1 :=
      (congrArg cylinderTurn (sliceCover_turn he hu h0 k p.2)).trans cylinderTurn_one
    simp only [h1, Matrix.transpose_one, one_mul, mul_one]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact contMDiffOn_const
    · exact contMDiffOn_const
    · exact contMDiffOn_const
    · exact ((hφ.mul ((hPs i j).comp contMDiff_snd)).add
        ((contMDiff_const.sub hφ).mul contMDiff_const)).contMDiffOn
  · exact (congrArg cylinderTurn (hQ0 (Real.smoothTransition.zero_of_nonpos
      (by linarith)).symm)).trans cylinderTurn_one
  · have h1 : φ p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [Q, h1, sub_self, zero_smul, add_zero, one_smul]

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Rotations of the slices at late times. -/
private theorem exists_turn {R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hRc : ∀ i j, Continuous fun y => R y i j)
    (hR : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ∃ A : SpinTurn (ℝ × Y),
      (∀ p, p.1 < 0 → A.matrix p = 1 ∧ A.left p = 1 ∧ A.right p = 1) ∧
        ∀ p, 1 / 2 < p.1 → A.matrix p = cylinderTurn (R p.2) := by
  obtain ⟨A, hA, hA1⟩ := exists_spinTurn (M := ℝ × Y)
    (R := fun p => if 1 / 2 < p.1 then cylinderTurn (R p.2) else 1) (fun p => by
      split_ifs
      · exact cylinderTurn_mem (hR _)
      · exact one_mem _) (fun i j => by
      borelize (ℝ × Y)
      have h1 (p : ℝ × Y) := apply_ite (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j) (1 / 2 < p.1)
        (cylinderTurn (R p.2)) 1
      refine (funext h1 : _ = _) ▸ Measurable.ite (isOpen_lt continuous_const
        continuous_fst).measurableSet (Continuous.measurable ?_) measurable_const
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact (hRc i j).comp continuous_snd)
  have h1 (p : ℝ × Y) (hp : p.1 < 0) : ¬1 / 2 < p.1 := by linarith
  exact ⟨A, fun p hp => ⟨(congrFun hA p).trans (if_neg (h1 p hp)), hA1 p (if_neg (h1 p hp))⟩,
    fun p hp => (congrFun hA p).trans (if_pos hp)⟩

variable {he hu h0 he' hv hv0} in
/-- In turned frames the structures of two fields are isomorphic if their directions are
conjugate. -/
private theorem exists_isIso_regauge {G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch}
    {A : SpinTurn (ℝ × Y)} {O : Set (ℝ × Y)} {hO : IsOpen O}
    (h : (sliceCover he' hv hv0).toMetricFrame.cylinder.IsIdentification
      (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).regauge A.matrix A.mem
        A.measurable_matrix) (.ofSet O hO)) {R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ p ∈ O, A.matrix p = cylinderTurn (R p.2)) {g : Y → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, Quaternion.normSq (g y) = 1)
    (hgR : ∀ y, imQ (direction he' v y) =
      star (g y) * imQ ((R y).mulVec (direction he u y)) * g y) :
    ∃ f, (cylinderSpinors he' hv hv0).IsIso (((cylinderSpinors he hu h0).stretch G).regauge A)
      (.ofSet O hO) f := by
  choose r hr hr1 using exists_toSpinor_eq he hu h0
  choose r' hr' hr1' using exists_toSpinor_eq he' hv hv0
  have hA1 (p : ℝ × Y) : star (A.left p : ℍ[ℝ]) * A.left p = 1 :=
    Unitary.star_mul_self_of_mem (A.left p).2
  have hs (p : ℝ × Y) (hp : p ∈ O) :
      ∃ z : ℂ, star (r p.2 : ℍ[ℝ]) * (star (A.left p : ℍ[ℝ]) * g p.2 * r' p.2) = z := by
    refine exists_star_mul_eq (SeibergWitten.imQ_re _) (hr p.2) ?_
    have hg2 : g p.2 * star (g p.2) = 1 := by
      rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
    rw [mul_assoc, hr', hgR, (right_eq_left (hA p hp)).2, mul_neg]
    refine congrArg Neg.neg ?_
    calc _ = star (A.left p : ℍ[ℝ]) * (g p.2 * star (g p.2)) * A.left p *
          imQ (direction he u p.2) * (star (A.left p : ℍ[ℝ]) * g p.2 * r' p.2) := by
            simp only [mul_assoc]
      _ = _ := by rw [hg2, mul_one, hA1, one_mul]
  choose! f hf using hs
  have hψ {p : ℝ × Y} (hp : p ∈ O) : phase (f p) (A.left p * toSpinor he hu h0 1 p.2) =
      toSpinor he' hv hv0 g p.2 := by
    rw [phase_apply, ← hf p hp, hr1, hr1', Pi.one_apply, one_mul]
    calc _ = A.left p * ((r p.2 : ℍ[ℝ]) * star (r p.2 : ℍ[ℝ])) * star (A.left p : ℍ[ℝ]) *
          (g p.2 * r' p.2) := by simp only [mul_assoc]
      _ = _ := by
        rw [Unitary.mul_star_self_of_mem (r p.2).2, mul_one,
          Unitary.mul_star_self_of_mem (A.left p).2, one_mul]
  have hψ1 (p : ℝ × Y) : ‖(A.left p : ℍ[ℝ]) * toSpinor he hu h0 1 p.2‖ = 1 := by
    rw [norm_mul, CStarRing.norm_coe_unitary, one_mul, norm_toSpinor, Pi.one_apply, norm_one]
  refine ⟨f, SpincBundle.isIso_of_forall h (fun p hp => ?_) fun p hp =>
    ⟨fun q => A.left q * toSpinor he hu h0 1 q.2, ?_, .of_forall hψ1, ?_⟩⟩
  · have h1 := congrArg norm (hψ hp)
    have h2 := hg1 p.2
    rw [norm_phase, hψ1, one_mul, norm_toSpinor] at h1
    rw [Quaternion.normSq_eq_norm_mul_self, ← sq] at h2
    exact h1.trans ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2)
  · have h1 : (cylinderSpinors he hu h0).plus.IsSmoothAt (fun q => toSpinor he hu h0 1 q.2) p :=
      MetricBundle.IsSmooth.contMDiffAt ((isSmooth_cylinder_toSpinor he hu h0 (Φ := 1)).2
        contMDiff_const) (MetricFrame.mem_source_index _ p)
    refine h1.congr_of_eventuallyEq (.of_forall fun q => ?_)
    show star (A.left q : ℍ[ℝ]) * (A.left q * _) = _
    rw [← mul_assoc, hA1, one_mul]
  · have h1 : (cylinderSpinors he' hv hv0).plus.IsSmoothAt (fun q => toSpinor he' hv hv0 g q.2) p :=
      MetricBundle.IsSmooth.contMDiffAt ((isSmooth_cylinder_toSpinor he' hv hv0
        (Φ := fun _ => g)).2 (hg.comp contMDiff_snd)) (MetricFrame.mem_source_index _ p)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hp] with q hq using hψ hq

/-- **Two frames and two fields of one class** are joined by a spin-c structure on the cylinder. -/
theorem exists_spincBundle_between [T2Space Y] [CompactSpace Y]
    (ho : ∀ y, (he.toBasisAt (mem_univ y)).orientation = (he'.toBasisAt (mem_univ y)).orientation)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    ∃ (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4) (S : SpincBundle T),
      let s := OpenPartialHomeomorph.ofSet {p : ℝ × Y | p.1 < 0}
        (isOpen_lt continuous_fst continuous_const)
      let s' := OpenPartialHomeomorph.ofSet {p : ℝ × Y | 1 < p.1}
        (isOpen_lt continuous_const continuous_fst)
      (cylinderSpinors he hu h0).plus.IsIdentification S.plus s ∧
      (cylinderSpinors he hu h0).minus.IsIdentification S.minus s ∧
      (cylinderSpinors he' hv hv0).plus.IsIdentification S.plus s' ∧
      (cylinderSpinors he' hv hv0).minus.IsIdentification S.minus s' := by
  obtain ⟨P, R, hPs, hRs, hP, hR, hRP⟩ := exists_polar he he' ho
  obtain ⟨g, hg, hg1, hgR⟩ := exists_conjugating hu h0 hv hv0 hRs hP hR hRP h
  obtain ⟨G, hG, hG'⟩ := exists_stretch he hu h0 hPs hP
  obtain ⟨A, hA, hA'⟩ := exists_turn (fun i j => (hRs i j).continuous) hR
  have hO : IsOpen {p : ℝ × Y | 1 / 2 < p.1} := isOpen_lt continuous_const continuous_fst
  have hT : (sliceCover he' hv hv0).toMetricFrame.cylinder.IsIdentification
      (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).regauge A.matrix A.mem
        A.measurable_matrix) (.ofSet _ hO) := by
    refine ⟨contMDiffOn_id, contMDiffOn_id, fun i p hp => ?_⟩
    show mfderiv _ _ id p (cylinderFrame e' i p) =
      ∑ l, A.matrix p i l • ∑ q, G.toFun p l q • cylinderFrame e q p
    rw [mfderiv_id, hA' p hp, hG' p hp, ← sum_mul_smul, cylinderTurn_mul]
    exact (sum_cylinderTurn_smul (hRP · p.2) i).symm
  obtain ⟨f, hf⟩ := exists_isIso_regauge hT hA' hg hg1 hgR
  -- make the structure that of the second field at late times
  obtain ⟨S, -, s, hs, D, hD, hC, hjD, -, -, -, h1, h2, h3, h4⟩ := hf.exists_isIdentification
    (C := {p | 1 ≤ p.1}) (isClosed_le continuous_const continuous_fst) fun p (hp : 1 ≤ p.1) =>
      show 1 / 2 < p.1 by linarith
  obtain ⟨h5, h6⟩ := isIdentification_stretch_regauge (S := cylinderSpinors he hu h0)
    (isOpen_lt continuous_fst continuous_const) fun p hp => ⟨hG p hp, hA p hp⟩
  have h7 : OpenPartialHomeomorph.ofSet {p : ℝ × Y | p.1 < 0} (isOpen_lt continuous_fst
      continuous_const) ≈ (OpenPartialHomeomorph.ofSet _ (isOpen_lt continuous_fst
        continuous_const)).trans (.ofSet D hD) :=
    ⟨Set.ext fun p => ⟨fun hp => ⟨hp, hjD fun (h : 1 / 2 < p.1) => by
      linarith [show p.1 < 0 from hp]⟩, And.left⟩, fun _ _ => rfl⟩
  have h8 : OpenPartialHomeomorph.ofSet {p : ℝ × Y | 1 < p.1} (isOpen_lt continuous_const
      continuous_fst) ≈ ((OpenPartialHomeomorph.ofSet _ hO).restrOpen s hs).restrOpen _
        (isOpen_lt continuous_const continuous_fst) :=
    ⟨Set.ext fun p => ⟨fun hp => ⟨hC (le_of_lt (show 1 < p.1 from hp)), hp⟩, And.right⟩,
      fun _ _ => rfl⟩
  exact ⟨_, S, (h5.trans h3).of_eqOnSource h7, (h6.trans h4).of_eqOnSource h7,
    (h1.restrOpen _).of_eqOnSource h8, (h2.restrOpen _).of_eqOnSource h8⟩

end FurtherProofs.MonopoleKnot
