import Canon.Lemmas.FurtherNotions.FredholmK.Group
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sums and negatives of Fredholm families

The direct sum of two Fredholm families, and a family whose class is the negative of that of a given
one.  So every element of the group is the class of a family.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.prod`: the sum of two bundles.
* `FurtherNotions.TwistedHilbertBundle.opposite`: the bundle with the opposite gradation.

## Main results

* `FurtherNotions.FredholmK.mk_eq_of_finiteDimensional`: on a bundle with fibres of finite dimension all
  families have one class.
* `FurtherNotions.FredholmK.mk_surjective`: every element is the class of a family.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

namespace HilbertSum

variable {V V' W W' X : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- Vectors of a sum with equal components are equal. -/
lemma sum_ext {V W : Type*} {v w : WithLp 2 (V × W)} (h₁ : v.fst = w.fst) (h₂ : v.snd = w.snd) :
    v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

variable (V W) in
/-- The inclusion of the first summand. -/
def inl : V →L[ℂ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm.toContinuousLinearMap.comp (.inl ℂ V W)

variable (V W) in
/-- The inclusion of the second summand. -/
def inr : W →L[ℂ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm.toContinuousLinearMap.comp (.inr ℂ V W)

lemma norm_inl (v : V) : ‖inl V W v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
  show ‖v‖ ^ 2 + ‖(0 : W)‖ ^ 2 = _
  simp

/-- The sum of two real-linear maps. -/
def map (A : V →L[ℝ] V') (B : W →L[ℝ] W') : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V' × W') :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ V' W').symm.toContinuousLinearMap.restrictScalars ℝ).comp
    ((A.prodMap B).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℂ V W).toContinuousLinearMap.restrictScalars ℝ))

@[simp]
lemma fst_map (A : V →L[ℝ] V') (B : W →L[ℝ] W') (v : WithLp 2 (V × W)) :
    (map A B v).fst = A v.fst := rfl

@[simp]
lemma snd_map (A : V →L[ℝ] V') (B : W →L[ℝ] W') (v : WithLp 2 (V × W)) :
    (map A B v).snd = B v.snd := rfl

lemma map_inl (A : V →L[ℝ] V') (B : W →L[ℝ] W') (v : V) :
    map A B (inl V W v) = inl V' W' (A v) :=
  sum_ext rfl (map_zero B)

lemma continuous_map {A : X → V →L[ℝ] V'} {B : X → W →L[ℝ] W'} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => map (A x) (B x) :=
  continuous_const.clm_comp ((hA.prod_mapL ℝ hB).clm_comp continuous_const)

/-- The sum of two linear maps. -/
def mapC (A : V →L[ℂ] V') (B : W →L[ℂ] W') : WithLp 2 (V × W) →L[ℂ] WithLp 2 (V' × W') :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V' W').symm.toContinuousLinearMap.comp
    ((A.prodMap B).comp (WithLp.prodContinuousLinearEquiv 2 ℂ V W).toContinuousLinearMap)

@[simp]
lemma fst_mapC (A : V →L[ℂ] V') (B : W →L[ℂ] W') (v : WithLp 2 (V × W)) :
    (mapC A B v).fst = A v.fst := rfl

@[simp]
lemma snd_mapC (A : V →L[ℂ] V') (B : W →L[ℂ] W') (v : WithLp 2 (V × W)) :
    (mapC A B v).snd = B v.snd := rfl

lemma mapC_inl (A : V →L[ℂ] V') (B : W →L[ℂ] W') (v : V) :
    mapC A B (inl V W v) = inl V' W' (A v) :=
  sum_ext rfl (map_zero B)

lemma continuous_mapC {A : X → V →L[ℂ] V'} {B : X → W →L[ℂ] W'} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => mapC (A x) (B x) :=
  continuous_const.clm_comp ((hA.prod_mapL ℂ hB).clm_comp continuous_const)

lemma isSelfAdjoint_mapC [CompleteSpace V] [CompleteSpace W] {A : V →L[ℂ] V} {B : W →L[ℂ] W}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (mapC A B) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w =>
    congrArg₂ (· + ·) (hA.isSymmetric v.fst w.fst) (hB.isSymmetric v.snd w.snd)

lemma isCompactOperator_mapC {A : V →L[ℂ] V'} {B : W →L[ℂ] W'} (hA : IsCompactOperator A)
    (hB : IsCompactOperator B) : IsCompactOperator (mapC A B) := by
  obtain ⟨K, hK, hA⟩ := hA
  obtain ⟨L, hL, hB⟩ := hB
  refine ⟨_, (hK.prod hL).image (WithLp.prodContinuousLinearEquiv 2 ℂ V' W').symm.continuous, ?_⟩
  filter_upwards [(WithLp.fstL 2 ℂ V W).continuous.tendsto' 0 0 (map_zero _) hA,
    (WithLp.sndL 2 ℂ V W).continuous.tendsto' 0 0 (map_zero _) hB] with v h h'
  exact ⟨(A v.fst, B v.snd), ⟨h, h'⟩, rfl⟩

/-- The map to a sum with two given components. -/
def pair (A : V →L[ℂ] W) (B : V →L[ℂ] W') : V →L[ℂ] WithLp 2 (W × W') :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ W W').symm.toContinuousLinearMap ∘L A.prod B

@[simp]
lemma fst_pair (A : V →L[ℂ] W) (B : V →L[ℂ] W') (v : V) : (pair A B v).fst = A v := rfl

@[simp]
lemma snd_pair (A : V →L[ℂ] W) (B : V →L[ℂ] W') (v : V) : (pair A B v).snd = B v := rfl

lemma norm_sq_pair (A : V →L[ℂ] W) (B : V →L[ℂ] W') (v : V) :
    ‖pair A B v‖ ^ 2 = ‖A v‖ ^ 2 + ‖B v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

lemma continuous_pair {A : X → V →L[ℂ] W} {B : X → V →L[ℂ] W'} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => pair (A x) (B x) :=
  continuous_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp (hA.prodMk hB))

lemma adjoint_pair_apply [CompleteSpace V] [CompleteSpace W] [CompleteSpace W'] (A : V →L[ℂ] W)
    (B : V →L[ℂ] W') (v : WithLp 2 (W × W')) :
    (pair A B).adjoint v = A.adjoint v.fst + B.adjoint v.snd := by
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact WithLp.prod_inner_apply _ _

end HilbertSum

open HilbertSum

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle

variable (H H' : TwistedHilbertBundle τ)

/-- The direct sum of two bundles. -/
abbrev prod : TwistedHilbertBundle τ where
  fiber := WithLp 2 (H.fiber × H'.fiber)
  op e := ⟨fun x => map (H.op e x) (H'.op e x),
    continuous_map (H.op e).continuous (H'.op e).continuous⟩
  op_mul e e' x v := sum_ext (H.op_mul e e' x v.fst) (H'.op_mul e e' x v.snd)
  op_inl z x v := sum_ext (H.op_inl z x v.fst) (H'.op_inl z x v.snd)
  op_lift n x v := sum_ext (H.op_lift n x v.fst) (H'.op_lift n x v.snd)
  inner_op e x v w := (congrArg₂ (· + ·) (H.inner_op e x v.fst w.fst)
    (H'.inner_op e x v.snd w.snd)).trans (map_add (signConj _) _ _).symm
  grading := ⟨fun x => mapC (H.grading x) (H'.grading x),
    continuous_mapC H.grading.continuous H'.grading.continuous⟩
  isSelfAdjoint_grading x :=
    isSelfAdjoint_mapC (H.isSelfAdjoint_grading x) (H'.isSelfAdjoint_grading x)
  grading_grading x v := sum_ext (H.grading_grading x v.fst) (H'.grading_grading x v.snd)
  op_grading e x v := sum_ext (H.op_grading e x v.fst) (H'.op_grading e x v.snd)

/-- The direct sum splits. -/
def prodSplitting : (H.prod H').Splitting H H' where
  fst := .const _ (WithLp.fstL 2 ℂ H.fiber H'.fiber)
  snd := .const _ (WithLp.sndL 2 ℂ H.fiber H'.fiber)
  norm_sq _ v := (WithLp.prod_norm_sq_eq_of_L2 v).symm
  surjective _ v w := ⟨WithLp.toLp 2 (v, w), rfl, rfl⟩
  fst_op _ _ _ := rfl
  snd_op _ _ _ := rfl
  fst_grading _ _ := rfl
  snd_grading _ _ := rfl

variable {H H'}

/-- The direct sum of two families. -/
def OddFredholm.prod (F : H.OddFredholm) (F' : H'.OddFredholm) : (H.prod H').OddFredholm where
  toFun := ⟨fun x => mapC (F.toFun x) (F'.toFun x),
    continuous_mapC F.toFun.continuous F'.toFun.continuous⟩
  isSelfAdjoint x := isSelfAdjoint_mapC (F.isSelfAdjoint x) (F'.isSelfAdjoint x)
  odd x v := sum_ext (F.odd x v.fst) (F'.odd x v.snd)
  isCompactOperator x := isCompactOperator_mapC (F.isCompactOperator x) (F'.isCompactOperator x)
  op_toFun e x v := sum_ext (F.op_toFun e x v.fst) (F'.op_toFun e x v.snd)

variable (H)

/-- The bundle with the opposite gradation, the elements with `c = -1` acting by the negatives. -/
abbrev opposite : TwistedHilbertBundle τ where
  fiber := H.fiber
  op e := ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℝ) • H.op e
  op_mul e e' x v := by
    simp [H.op_mul, smul_smul, mul_comm]
  op_inl z x v := by
    simp [H.op_inl]
  op_lift n x v := by
    simp [H.op_lift, τ.rightHom_lift, τ.paritySign_kernel _ n.2]
  inner_op e x v w := by
    rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with h | h <;>
    simp [h, H.inner_op]
  grading := -H.grading
  isSelfAdjoint_grading x := (H.isSelfAdjoint_grading x).neg
  grading_grading x v := by simp [H.grading_grading]
  op_grading e x v := by
    simp [H.op_grading]
    rfl

variable {H} (F : H.OddFredholm)

/-- The negative of a family on the opposite bundle. -/
def OddFredholm.opposite : H.opposite.OddFredholm where
  toFun := -F.toFun
  isSelfAdjoint x := (F.isSelfAdjoint x).neg
  odd x v := by
    simp [F.odd]
  isCompactOperator x := by
    have h := F.isCompactOperator x
    rwa [← neg_mul_neg] at h
  op_toFun e x v := by
    simp [F.op_toFun]
    rfl

end TwistedHilbertBundle

namespace HilbertSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An operator on one copy and its negative on the other, with a multiple of their exchange. -/
def turn (c s : ℝ) (A : V →L[ℂ] V) : WithLp 2 (V × V) →L[ℂ] WithLp 2 (V × V) :=
  (c : ℂ) • mapC A (-A) +
    (s : ℂ) • pair (WithLp.sndL 2 ℂ V V) (WithLp.fstL 2 ℂ V V)

variable (c s : ℝ) (A : V →L[ℂ] V) (v : WithLp 2 (V × V))

@[simp]
lemma fst_turn : (turn c s A v).fst = (c : ℂ) • A v.fst + (s : ℂ) • v.snd := rfl

@[simp]
lemma snd_turn : (turn c s A v).snd = (c : ℂ) • -A v.snd + (s : ℂ) • v.fst := rfl

variable {A}

lemma continuous_turn {X : Type*} [TopologicalSpace X] {c s : X → ℝ} (hc : Continuous c)
    (hs : Continuous s) {A : X → V →L[ℂ] V} (hA : Continuous A) :
    Continuous fun x => turn (c x) (s x) (A x) :=
  ((Complex.continuous_ofReal.comp hc).smul (continuous_mapC hA hA.neg)).add
    ((Complex.continuous_ofReal.comp hs).smul continuous_const)

lemma isSelfAdjoint_turn [CompleteSpace V] (hA : IsSelfAdjoint A) : IsSelfAdjoint (turn c s A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => by
    have h (v w : V) : ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ := hA.isSymmetric v w
    show ⟪(turn c s A v).fst, w.fst⟫_ℂ + ⟪(turn c s A v).snd, w.snd⟫_ℂ =
      ⟪v.fst, (turn c s A w).fst⟫_ℂ + ⟪v.snd, (turn c s A w).snd⟫_ℂ
    simp only [fst_turn, snd_turn, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_neg_left, inner_neg_right, h, Complex.conj_ofReal]
    ring

variable {c s}

/-- The square is one up to a compact operator. -/
lemma isCompactOperator_turn (h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1)
    (hA : IsCompactOperator (A * A - 1 : V →L[ℂ] V)) :
    IsCompactOperator (turn c s A * turn c s A - 1 : WithLp 2 (V × V) →L[ℂ] WithLp 2 (V × V)) := by
  have e : turn c s A * turn c s A - 1 = (c : ℂ) ^ 2 • mapC (A * A - 1) (A * A - 1) := by
    refine ContinuousLinearMap.ext fun v => sum_ext ?_ ?_
    · simp
      linear_combination (norm := module) h • v.fst
    · simp
      linear_combination (norm := module) h • v.snd
  rw [e, FunLike.coe_smul]
  exact (isCompactOperator_mapC hA hA).smul _

end HilbertSum

namespace TwistedHilbertBundle

variable {H : TwistedHilbertBundle τ} (F : H.OddFredholm)

/-- A family and its negative, turned towards the exchange of the two copies. -/
def OddFredholm.cancel {c s : ℝ} (h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1) :
    (H.prod H.opposite).OddFredholm where
  toFun := ⟨fun x => turn c s (F.toFun x),
    continuous_turn continuous_const continuous_const F.toFun.continuous⟩
  isSelfAdjoint x := isSelfAdjoint_turn _ _ (F.isSelfAdjoint x)
  odd x v := sum_ext (by simp [F.odd, add_comm]) (by simp [F.odd, add_comm])
  isCompactOperator x := isCompactOperator_turn h (F.isCompactOperator x)
  op_toFun e x v := by
    rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hc | hc
    · exact sum_ext (by simp [F.op_toFun, hc]) (by simp [F.op_toFun, hc])
    · exact sum_ext (by simp [F.op_toFun, hc, add_comm]) (by simp [F.op_toFun, hc])

end TwistedHilbertBundle

namespace FredholmK

open TwistedHilbertBundle (OddFredholm)

variable {H H' : TwistedHilbertBundle τ}

/-- The class of the sum of two families. -/
lemma mk_prod (F : H.OddFredholm) (F' : H'.OddFredholm) :
    mk ⟨H.prod H', F.prod F'⟩ = mk ⟨H, F⟩ + mk ⟨H', F'⟩ :=
  mk_eq_add (P := ⟨H.prod H', F.prod F'⟩) (Q := ⟨H, F⟩) (R := ⟨H', F'⟩)
    ⟨.const _ (.id ℂ _), fun _ => ⟨fun v => ⟨v, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩

/-- A family and its negative are homotopic to a family of involutions. -/
lemma exists_homotopic_involution (F : H.OddFredholm) : ∃ J : (H.prod H.opposite).OddFredholm,
    (∀ x, J.toFun x * J.toFun x = 1) ∧
      TwistedFredholm.Homotopic ⟨H.prod H.opposite, F.prod F.opposite⟩ ⟨H.prod H.opposite, J⟩ := by
  have h (t : I) : ((Real.cos (Real.pi / 2 * t) : ℝ) : ℂ) ^ 2 +
      ((Real.sin (Real.pi / 2 * t) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  refine ⟨F.cancel (h 1), fun x => ?_, H.prod H.opposite, fun t => F.cancel (h t), ?_, ?_, rfl⟩
  · exact ContinuousLinearMap.ext fun v =>
      sum_ext (by simp [OddFredholm.cancel]) (by simp [OddFredholm.cancel])
  · exact continuous_turn (by fun_prop) (by fun_prop) (F.toFun.continuous.comp continuous_snd)
  · congr 1
    refine OddFredholm.ext fun x => ContinuousLinearMap.ext fun v => ?_
    exact sum_ext (by simp [OddFredholm.prod, OddFredholm.cancel])
      (by simp [OddFredholm.prod, OddFredholm.cancel, OddFredholm.opposite])

/-- The negative of the class of a family. -/
lemma mk_opposite (F : H.OddFredholm) : mk ⟨H.opposite, F.opposite⟩ = -mk ⟨H, F⟩ := by
  obtain ⟨J, hJ, h⟩ := exists_homotopic_involution F
  rw [eq_neg_iff_add_eq_zero, add_comm, ← mk_prod, mk_eq_of_homotopic h, mk_eq_zero hJ]

/-- On fibres of finite dimension all operators are compact. -/
lemma isCompactOperator_of_finiteDimensional [FiniteDimensional ℂ H.fiber]
    (A : H.fiber →L[ℂ] H.fiber) : IsCompactOperator A :=
  have := FiniteDimensional.proper ℂ H.fiber
  isCompactOperator_of_locallyCompactSpace_dom A

/-- On fibres of finite dimension the zero operators are a family. -/
instance [FiniteDimensional ℂ H.fiber] : Zero H.OddFredholm where
  zero :=
    { toFun := 0
      isSelfAdjoint := fun _ => .zero _
      odd := fun _ _ => by simp
      isCompactOperator := fun _ => isCompactOperator_of_finiteDimensional _
      op_toFun := fun _ _ _ => by simp }

/-- On a bundle with fibres of finite dimension all families have one class. -/
theorem mk_eq_of_finiteDimensional [FiniteDimensional ℂ H.fiber] (F : H.OddFredholm) :
    mk ⟨H, F⟩ = mk ⟨H, 0⟩ :=
  mk_eq_of_isCompactOperator_sub F 0 fun _ => isCompactOperator_of_finiteDimensional _

/-- **Every class is the class of a family.** -/
theorem mk_surjective : Function.Surjective (mk : TwistedFredholm τ → FredholmK τ) := fun a => by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  induction a using FreeAbelianGroup.induction_on with
  | zero =>
    have : FiniteDimensional ℂ (TwistedHilbertBundle.trivial τ).fiber :=
      inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ Empty))
    exact ⟨⟨.trivial τ, 0⟩, mk_eq_zero fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim _ _⟩
  | of P => exact ⟨P, rfl⟩
  | neg P h =>
    exact ⟨_, mk_opposite P.operator⟩
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨_, (mk_prod P.operator Q.operator).trans (congrArg₂ (· + ·) hP hQ)⟩

end FredholmK

end FurtherNotions

end
