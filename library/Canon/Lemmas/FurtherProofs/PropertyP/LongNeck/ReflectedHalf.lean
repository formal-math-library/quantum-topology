/-
Halves of twisted spaces with the opposite orientation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf

/-!
# Reflected halves

The frame of a half of a twisted space is reflected in the planes orthogonal to a vector field.  So
the half gets the opposite orientation.  If the field is the direction of the time on the neck, a
right half becomes a left half over the same neck, and two halves over one neck which lie on the
same side of it can be joined.

## Main definitions

* `FurtherProofs.PropertyP.reflection p`: the matrix of the reflection.
* `FurtherProofs.PropertyP.TwistedHalf.IsTimeField R p r`: the functions `p` are the coordinates
  of a vector field which is the direction of the time on the neck.
* `FurtherProofs.PropertyP.TwistedHalf.reflect`: the half with the reflected frame.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix NNReal
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Reflections -/

/-- The matrix of the reflection in the plane orthogonal to the unit vector `p`. -/
def reflection (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := 1 - (2 : ℝ) • Matrix.vecMulVec p p

theorem reflection_apply (p : Fin 4 → ℝ) (i j : Fin 4) :
    reflection p i j = (if i = j then 1 else 0) - 2 * (p i * p j) := by
  simp [reflection, Matrix.one_apply, Matrix.vecMulVec_apply]

theorem det_reflection {p : Fin 4 → ℝ} (hp : ∑ k, p k ^ 2 = 1) : (reflection p).det = -1 := by
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((-2 : ℝ) • p) p
  rw [show 1 + Matrix.replicateCol Unit ((-2 : ℝ) • p) * Matrix.replicateRow Unit p =
    reflection p from Matrix.ext fun i j => by
      simp [reflection_apply, Matrix.one_apply, Matrix.mul_apply]
      ring] at h1
  rw [h1, dotProduct_smul, dotProduct, Finset.sum_congr rfl fun k _ => (sq (p k)).symm, hp]
  norm_num

theorem abs_reflection_le {p : Fin 4 → ℝ} (hp : ∑ k, p k ^ 2 = 1) (i j : Fin 4) :
    |reflection p i j| ≤ 3 := by
  have h1 : ∀ k, p k ^ 2 ≤ 1 := fun k =>
    (Finset.single_le_sum (fun l _ => sq_nonneg (p l)) (Finset.mem_univ k)).trans_eq hp
  have h2 := two_mul_le_add_sq (p i) (p j)
  have h3 := two_mul_le_add_sq (p i) (-p j)
  rw [reflection_apply, abs_le]
  split_ifs <;> constructor <;> nlinarith [h1 i, h1 j]

/-- A combination of the rows of the reflection. -/
theorem sum_mul_reflection (p a : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i, a i * reflection p i j = a j - 2 * (∑ i, a i * p i) * p j := by
  simp only [reflection_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_reflection_mul (p a : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, reflection p i j * a j = a i - 2 * (∑ j, p j * a j) * p i := by
  have h := sum_mul_reflection p a i
  simp only [reflection_apply, mul_comm (a _), mul_comm (p _) (p i), eq_comm (b := i)] at h ⊢
  exact h

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The frame `e`, reflected in the planes orthogonal to the field with the coordinates `p`. -/
def reflectedFrame (e : Fin 4 → (x : M) → TangentSpace I x) (p : M → Fin 4 → ℝ) (i : Fin 4)
    (x : M) : TangentSpace I x :=
  ∑ j, reflection (p x) i j • e j x

variable {e : Fin 4 → (x : M) → TangentSpace I x} {p : M → Fin 4 → ℝ}

theorem isLocalFrameOn_reflectedFrame [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hp : ∀ k, ContMDiff I 𝓘(ℝ) ∞ fun x => p x k) (hp1 : ∀ x, ∑ k, p x k ^ 2 = 1) :
    IsLocalFrameOn I E ∞ (reflectedFrame e p) univ := by
  have h1 : ∀ x, IsUnit (reflection (p x)).det := fun x => by
    rw [det_reflection (hp1 x)]
    norm_num
  refine ⟨fun {x} hx => (isLocalFrameOn_matrix_smul he (h1 x)).linearIndependent hx,
    fun {x} hx => (isLocalFrameOn_matrix_smul he (h1 x)).generating hx, fun i =>
      ContMDiffOn.sum_section fun j _ => ContMDiffOn.smul_section ?_ (he.contMDiffOn j)⟩
  simp only [reflection_apply]
  exact (contMDiff_const.sub (contMDiff_const.mul ((hp i).mul (hp j)))).contMDiffOn

theorem IsTwist.reflectedFrame {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (h : IsTwist e q) (hp : ∀ (g : G) x, p (g • x) = p x) :
    IsTwist (reflectedFrame e p) q where
  contMDiff_smul := h.contMDiff_smul
  eq_one_of_smul_eq := h.eq_one_of_smul_eq
  mfderiv_smul g i x := by
    rw [PropertyP.reflectedFrame, map_sum, PropertyP.reflectedFrame, hp]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.mfderiv_smul]
  norm_eq_one := h.norm_eq_one
  mul := h.mul

theorem frameDeriv_reflectedFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 4)
    (w : M → V) (x : M) : frameDeriv (reflectedFrame e p) i w x =
      ∑ j, reflection (p x) i j • frameDeriv e j w x := by
  rw [frameDeriv, reflectedFrame, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

end Frame

/-! ### Halves -/

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The functions `p` are the coordinates of an invariant field of unit vectors which is the
direction of the time on the neck from the time `r` on. -/
structure IsTimeField (R : TwistedHalf f A c) (p : R.toPiece → Fin 4 → ℝ) (r : ℝ≥0) : Prop where
  contMDiff (k : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => p x k
  smul (g : Fin 2 → ℤˣ) (x : R.toPiece) : p (g • x) = p x
  sum_sq (x : R.toPiece) : ∑ k, p x k ^ 2 = 1
  apply_neck (t : ℝ) (y : N) : r < t → p (R.neck (t, y)) = A y 0

/-- **A field without zeros which does not run against the time** on the neck is turned to the
direction of the time. -/
theorem exists_isTimeField (R : TwistedHalf f A c) {a : R.toPiece → Fin 4 → ℝ}
    (ha : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => a x k)
    (haG : ∀ (g : Fin 2 → ℤˣ) x, a (g • x) = a x) (ha0 : ∀ x, 0 < ∑ k, a x k ^ 2)
    (hat : ∀ x, 0 < R.neckTime x →
      0 ≤ ∑ k, a x k * frameDeriv R.toPiece.frame k R.neckTime x) :
    ∃ p, R.IsTimeField p 1 ∧ ∀ x, 0 ≤ ∑ k, a x k * p x k := by
  have hτ := R.isNeckTimeFunction
  let χ : R.toPiece → ℝ := fun x => Real.smoothTransition (R.neckTime x)
  let d : R.toPiece → Fin 4 → ℝ := fun x k => frameDeriv R.toPiece.frame k R.neckTime x
  let q : R.toPiece → Fin 4 → ℝ := fun x k => (1 - χ x) * a x k + χ x * d x k
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ := Real.smoothTransition.contDiff.comp_contMDiff hτ.contMDiff
  have hd : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => d x k := fun k =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (R.toPiece.isLocalFrameOn.contMDiffOn k)) hτ.contMDiff
  have hdG : ∀ (g : Fin 2 → ℤˣ) x, d (g • x) = d x := fun g x => funext fun k => by
    have h1 := (R.toPiece.isTwist.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) k
      (hτ.contMDiff.mdifferentiableAt (by simp))
    rw [show R.neckTime ∘ (R.toPiece.isTwist.homeomorph g).toOpenPartialHomeomorph = R.neckTime
      from funext (hτ.smul g)] at h1
    exact h1.symm
  have hdy : ∀ t y, 0 < t → d (R.neck (t, y)) = A y 0 := fun t y ht => funext fun k =>
    R.isProductEnd.isProductPart.frameDeriv_time (p := (t, y)) ht k
  have hd1 : ∀ x, 0 < R.neckTime x → ∑ k, d x k ^ 2 = 1 := fun x hx => by
    obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq x hx
    rw [← hy, hdy _ y hx]
    simpa [sq] using sum_row_mul_row (R.isProductEnd.turn_mem y) 0 0
  have hq : ∀ x, 0 < ∑ k, q x k ^ 2 ∧ 0 ≤ ∑ k, a x k * q x k := fun x => by
    have h1 : ∑ k, q x k ^ 2 = (1 - χ x) ^ 2 * ∑ k, a x k ^ 2 +
        2 * (χ x * (1 - χ x)) * ∑ k, a x k * d x k + χ x ^ 2 * ∑ k, d x k ^ 2 := by
      simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k, a x k * q x k = (1 - χ x) * ∑ k, a x k ^ 2 + χ x * ∑ k, a x k * d x k := by
      simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : 0 ≤ χ x := Real.smoothTransition.nonneg _
    have h4 : 0 ≤ 1 - χ x := sub_nonneg.2 (Real.smoothTransition.le_one _)
    rw [h1, h2]
    rcases le_or_gt (R.neckTime x) 0 with hx | hx
    · have h5 : χ x = 0 := Real.smoothTransition.zero_of_nonpos hx
      simp only [h5]
      constructor <;> nlinarith [ha0 x]
    · have h5 := hat x hx
      have h6 : 0 ≤ χ x * (1 - χ x) * ∑ k, a x k * d x k := mul_nonneg (mul_nonneg h3 h4) h5
      refine ⟨?_, add_nonneg (mul_nonneg h4 (ha0 x).le) (mul_nonneg h3 h5)⟩
      rw [hd1 x hx]
      rcases h3.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith [ha0 x]
      · nlinarith [mul_nonneg (sq_nonneg (1 - χ x)) (ha0 x).le, pow_pos h7 2]
  let p : R.toPiece → Fin 4 → ℝ := fun x k => q x k / √(∑ k, q x k ^ 2)
  have hqs : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => q x k := fun k =>
    ((contMDiff_const.sub hχ).mul (ha k)).add (hχ.mul (hd k))
  have hn : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => √(∑ k, q x k ^ 2) := fun x =>
    (Real.contDiffAt_sqrt (hq x).1.ne').contMDiffAt.comp x
      (ContMDiff.sum fun k _ => (hqs k).pow 2).contMDiffAt
  have hn0 : ∀ x, 0 < √(∑ k, q x k ^ 2) := fun x => Real.sqrt_pos.2 (hq x).1
  refine ⟨p, ⟨fun k => (hqs k).div₀ hn fun x => (hn0 x).ne', fun g x => ?_, fun x => ?_,
    fun t y ht => ?_⟩, fun x => ?_⟩
  · simp only [p, q, χ, haG, hdG, hτ.smul]
  · simp only [p, div_pow, ← Finset.sum_div, Real.sq_sqrt (hq x).1.le]
    exact div_self (hq x).1.ne'
  · have h0 : 1 < t := ht
    have h1 : χ (R.neck (t, y)) = 1 := Real.smoothTransition.one_of_one_le
      ((R.isProductEnd.height (t, y) (zero_lt_one.trans h0)).symm ▸ h0.le)
    have h2 : q (R.neck (t, y)) = A y 0 := by
      rw [← hdy t y (zero_lt_one.trans h0)]
      funext k
      simp only [q, h1]
      ring
    have h3 := hd1 (R.neck (t, y)) ((R.isProductEnd.height (t, y) (zero_lt_one.trans h0)).symm ▸
      zero_lt_one.trans h0)
    rw [hdy t y (zero_lt_one.trans h0)] at h3
    funext k
    simp only [p, h2, h3, Real.sqrt_one, div_one]
  · simp only [p, mul_div_assoc', ← Finset.sum_div]
    exact div_nonneg (hq x).2 (hn0 x).le

/-- A half without torus ends has no late times. -/
theorem time_nonpos (R : TwistedHalf f A c) (hR : R.card = 0) (x : R.toPiece) : R.time x ≤ 0 := by
  by_contra! h
  obtain ⟨k, -⟩ := R.exists_toFun_eq x h
  exact (Fin.cast hR k).elim0

variable [Nonempty N] (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) (hR : R.card = 0)
  {p : R.toPiece → Fin 4 → ℝ} {r : ℝ≥0} (hp : R.IsTimeField p r)

include hp in
/-- The coordinates of the neck carry the frame of the cylinder to the reflected frame. -/
private theorem mfderiv_later_neck {q : ℝ × N} (hq : 0 < q.1) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) (R.later r).neck q (cylinderFrame f i q) =
      ∑ k, A q.2 i k • reflectedFrame R.toPiece.frame p k ((R.later r).neck q) := by
  have h1 := (R.later r).isProductEnd.mfderiv_eq q i hq
  have h2 : p ((R.later r).neck q) = fun k => -A q.2 0 k := by
    rw [later_neck R r q.1 q.2]
    exact hp.apply_neck _ _ (by linarith)
  have h3 : ∑ k, A q.2 i k * p ((R.later r).neck q) k = -if i = 0 then 1 else 0 := by
    have h4 := sum_row_mul_row (R.isProductEnd.turn_mem q.2) i 0
    simp only [Matrix.neg_apply, neg_mul_neg] at h4
    simp only [h2, mul_neg, Finset.sum_neg_distrib, h4]
  have h4 : ∑ k, A q.2 i k • reflectedFrame R.toPiece.frame p k ((R.later r).neck q) =
      ∑ j, (A q.2 i j + 2 * (if i = 0 then 1 else 0) * p ((R.later r).neck q) j) •
        R.toPiece.frame j ((R.later r).neck q) := by
    simp only [reflectedFrame, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, sum_mul_reflection, h3]
    congr 1
    ring
  rw [h4]
  rw [h2]
  clear h2 h3 h4
  revert h1
  refine Fin.cases (fun h1 => h1.trans ?_) (fun i h1 => ?_) i
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.neg_apply, if_true]
    congr 1
    ring
  · have h2 : cylinderFrame f i.succ q = -cylinderFrame (fun i y => -f i y) i.succ q :=
      Prod.ext (neg_zero (G := ℝ)).symm (neg_neg (f i q.2 : E')).symm
    rw [h2, map_neg, h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp

include hp in
/-- The reflection changes the sign of the derivatives of the time. -/
private theorem frameDeriv_later_neckTime (i : Fin 4) (x : R.toPiece) :
    frameDeriv (reflectedFrame R.toPiece.frame p) i (R.later r).neckTime x =
      -frameDeriv R.toPiece.frame i (R.later r).neckTime x := by
  have h1 : ∀ j, frameDeriv R.toPiece.frame j (R.later r).neckTime x =
      Real.smoothTransition ((R.neckTime x - r) / 2) *
        frameDeriv R.toPiece.frame j R.neckTime x := fun j => by
    have h2 : HasDerivAt (fun t : ℝ => lateTime (t - r))
        (Real.smoothTransition ((R.neckTime x - r) / 2)) (R.neckTime x) :=
      (hasDerivAt_lateTime (R.neckTime x - r)).comp_sub_const (R.neckTime x) r
    refine (frameDeriv_comp_real h2.differentiableAt
      (R.isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp)) j).trans ?_
    rw [h2.deriv]
  rw [frameDeriv_reflectedFrame]
  simp only [h1]
  rcases le_or_gt (R.neckTime x) r with h2 | h2
  · simp [Real.smoothTransition.zero_of_nonpos (x := (R.neckTime x - r) / 2) (by linarith)]
  obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq x (r.2.trans_lt h2)
  have h3 : ∀ j, frameDeriv R.toPiece.frame j R.neckTime x = p x j := fun j => by
    have h4 := R.isProductEnd.isProductPart.frameDeriv_time (p := (R.neckTime x, y))
      (r.2.trans_lt h2) j
    rw [hy] at h4
    rw [h4, ← hp.apply_neck _ y h2, hy]
  have h4 := sum_reflection_mul (p x) (p x) i
  simp only [← sq, hp.sum_sq] at h4
  simp only [h3, smul_eq_mul, mul_left_comm (reflection (p x) i _), ← Finset.mul_sum]
  rw [h4]
  ring

/-- **The half with the reflected frame**, over the same neck. -/
def reflect : TwistedHalf f A c where
  toPiece := R.toPiece.reframe (isLocalFrameOn_reflectedFrame R.toPiece.isLocalFrameOn hp.contMDiff
    hp.sum_sq) (R.toPiece.isTwist.reflectedFrame hp.smul)
  time := R.time
  card := 0
  ends := Fin.elim0
  neckTime := (R.later r).neckTime
  neck := (R.later r).neck
  complexField := R.complexField
  isProductEnd := by
    have h := (R.later r).isProductEnd
    refine ⟨h.source_eq, h.target_eq, h.contMDiffOn, h.contMDiffOn_symm, fun i k => ?_,
      fun y => ?_, fun q i hq => ?_, h.height, h.smul⟩
    · simpa using (h.contMDiff_turn i k).neg
    · simpa using neg_mem_specialOrthogonalGroup (h.turn_mem y)
    · exact R.mfderiv_later_neck hp hq i
  isNeckTimeFunction :=
    { contMDiff := (R.later r).isNeckTimeFunction.contMDiff
      smul := (R.later r).isNeckTimeFunction.smul
      abs_frameDeriv_le := fun i x => by
        refine (congrArg abs (R.frameDeriv_later_neckTime hp i x)).trans_le ?_
        rw [abs_neg]
        exact (R.later r).isNeckTimeFunction.abs_frameDeriv_le i x }
  contMDiff_time := R.contMDiff_time
  time_smul := R.time_smul
  time_toFun k := k.elim0
  exists_toFun_eq x hx := absurd hx (R.time_nonpos hR x).not_gt
  eq_of_toFun_eq k := k.elim0
  time_eq_of_neckTime := (R.later r).time_eq_of_neckTime
  neckTime_eq_of_time := (R.later r).neckTime_eq_of_time
  isCompact_le := (R.later r).isCompact_le
  contMDiff_complexField := R.contMDiff_complexField
  complexField_mul_self := R.complexField_mul_self
  complexField_smul := R.complexField_smul
  complexField_neck := (R.later r).complexField_neck
  exists_bound := by
    obtain ⟨C, hC⟩ := R.exists_bound
    refine ⟨∑ _j : Fin 4, 3 * C, fun i x => ?_⟩
    refine (congrArg norm (frameDeriv_reflectedFrame i R.complexField x)).trans_le
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul]
    exact mul_le_mul (abs_reflection_le (hp.sum_sq x) i j) (hC j x) (norm_nonneg _) (by norm_num)
  exists_leftCommutator_eq_zero := ⟨0, fun x hx => absurd hx (R.time_nonpos hR x).not_gt⟩

end TwistedHalf

end FurtherProofs.PropertyP
