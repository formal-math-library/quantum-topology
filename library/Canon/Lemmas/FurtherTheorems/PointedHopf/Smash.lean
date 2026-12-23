import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Relations.StringComul
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Structure.Spanning
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Canon.Lemmas.FurtherTheorems.PointedHopf.HopfIdeal
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Coproduct and antipode of Serre elements

For degrees in an abelian group and characters of it there is a universal Hopf algebra with this
group and skew primitive generators on which the group acts by the characters.  In it the Serre
elements are skew primitive.  So when elements of any algebra satisfy the Serre relations, the same
relations hold for their coproducts in the tensor square and for their antipodes in the opposite
algebra.

## Main definitions

* `FurtherTheorems.PointedHopf.SmashAlgebra`: the universal Hopf algebra.

## Main statements

* `FurtherTheorems.PointedHopf.serre_tensor`, `link_tensor`: the Serre and the linking relations for
  the coproducts.
* `FurtherTheorems.PointedHopf.serre_op`, `link_op`: the same for the antipodes.
-/

noncomputable section

open TensorProduct Coalgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {k Γ ι : Type*} [Field k] [CommGroup Γ] (D : Datum k Γ ι)

section Pairs

variable {D} {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A} {x : ι → A}

/-- The squares of the members of a group in a tensor square. -/
def tensorSquare (k : Type*) [Field k] [Algebra k A] (K : Γ →* A) : Γ →* A ⊗[k] A where
  toFun a := K a ⊗ₜ K a
  map_one' := by rw [map_one, Algebra.TensorProduct.one_def]
  map_mul' a b := by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The coproducts of elements on which a group acts by characters. -/
theorem tensorSquare_mul (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) (a : Γ) (i : ι) :
    tensorSquare k K a * (x i ⊗ₜ[k] 1 + K (D.g i) ⊗ₜ x i) =
      (D.χ i a : k) • ((x i ⊗ₜ[k] 1 + K (D.g i) ⊗ₜ x i) * tensorSquare k K a) := by
  change (K a ⊗ₜ[k] K a) * _ = _ • (_ * (K a ⊗ₜ[k] K a))
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, h, mul_one, one_mul,
    ← map_mul, mul_comm a, smul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

/-- The inverses of the members of a group in the opposite algebra. -/
def opInv (K : Γ →* A) : Γ →* Aᵐᵒᵖ where
  toFun a := MulOpposite.op (K a⁻¹)
  map_one' := by rw [inv_one, map_one, MulOpposite.op_one]
  map_mul' a b := by rw [mul_inv_rev, map_mul, MulOpposite.op_mul]

/-- The antipodes of elements on which a group acts by characters. -/
theorem opInv_mul (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) (a : Γ) (i : ι) :
    opInv K a * MulOpposite.op (-(K (D.g i)⁻¹ * x i)) =
      (D.χ i a : k) • (MulOpposite.op (-(K (D.g i)⁻¹ * x i)) * opInv K a) := by
  refine MulOpposite.unop_injective ?_
  change -(K (D.g i)⁻¹ * x i) * K a⁻¹ = (D.χ i a : k) • (K a⁻¹ * -(K (D.g i)⁻¹ * x i))
  rw [mul_neg, ← mul_assoc, ← map_mul, mul_comm a⁻¹, map_mul, mul_assoc (K _) (K a⁻¹), h a⁻¹,
    neg_mul, smul_neg, mul_smul_comm, smul_smul, map_inv (D.χ i), ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul, mul_assoc]

end Pairs

variable [DecidableEq ι]

/-- The linking without relations. -/
def freeLinking : Linking D where
  comp _ := 0
  lam _ _ := 0
  rel := ∅
  edge _ _ h := (h rfl).elim
  linked _ _ h := (h rfl).elim
  rel_comp _ h := h.elim
  rel_scale _ h := h.elim
  rel_zero _ h := h.elim
  rel_leftD _ h := h.elim
  rel_rightD _ h := h.elim

/-- The universal algebra with the group and generators on which it acts by the characters. -/
abbrev SmashAlgebra : Type _ := (freeLinking D).LinkedAlgebra 1

namespace SmashAlgebra

variable {D} {A : Type*} [Ring A] [Algebra k A]

/-- The maps out of the universal algebra. -/
theorem isRealisation {K : Γ →* A} {x : ι → A}
    (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) :
    (freeLinking D).IsRealisation 1 K x where
  K_mul := h
  rel _ h := h.elim
  link _ _ h := (lt_irrefl 0 h).elim
  eq_zero _ h := absurd h (by simp [freeLinking])

/-- Two maps out of the universal algebra agree when they do on the group and the generators. -/
theorem hom_ext {f f' : SmashAlgebra D →ₐ[k] A}
    (hK : ∀ a, f ((freeLinking D).group 1 a) = f' ((freeLinking D).group 1 a))
    (hx : ∀ i, f ((freeLinking D).gen 1 i) = f' ((freeLinking D).gen 1 i)) : f = f' := by
  refine AlgHom.ext fun u => ?_
  induction u using Linking.induction_on with
  | halg r => simp
  | hgroup a => exact hK a
  | hgen i => exact hx i
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- The action of the group on the generators. -/
theorem group_mul_gen (a : Γ) (i : ι) :
    (freeLinking D).group 1 a * (freeLinking D).gen 1 i =
      (D.χ i a : k) • ((freeLinking D).gen 1 i * (freeLinking D).group 1 a) :=
  ((freeLinking D).isRealisation 1).K_mul a i

variable (D)

/-- The coproduct of the universal algebra. -/
def comulHom : SmashAlgebra D →ₐ[k] SmashAlgebra D ⊗[k] SmashAlgebra D :=
  (isRealisation (tensorSquare_mul group_mul_gen)).toHom

/-- The counit of the universal algebra. -/
def counitHom : SmashAlgebra D →ₐ[k] k :=
  (isRealisation (D := D) (K := (1 : Γ →* k)) (x := 0) (by simp)).toHom

/-- The antipode of the universal algebra. -/
def antipodeHom : SmashAlgebra D →ₐ[k] (SmashAlgebra D)ᵐᵒᵖ :=
  (isRealisation (opInv_mul group_mul_gen)).toHom

/-- The coproduct of a member of the group. -/
@[simp]
theorem comulHom_group (a : Γ) : comulHom D ((freeLinking D).group 1 a) =
    (freeLinking D).group 1 a ⊗ₜ (freeLinking D).group 1 a :=
  Linking.IsRealisation.toHom_group _ a

/-- The coproduct of a generator. -/
@[simp]
theorem comulHom_gen (i : ι) : comulHom D ((freeLinking D).gen 1 i) =
    (freeLinking D).gen 1 i ⊗ₜ 1 + (freeLinking D).group 1 (D.g i) ⊗ₜ (freeLinking D).gen 1 i :=
  Linking.IsRealisation.toHom_gen _ i

/-- The counit of a member of the group. -/
@[simp]
theorem counitHom_group (a : Γ) : counitHom D ((freeLinking D).group 1 a) = 1 :=
  Linking.IsRealisation.toHom_group _ a

/-- The counit of a generator. -/
@[simp]
theorem counitHom_gen (i : ι) : counitHom D ((freeLinking D).gen 1 i) = 0 :=
  Linking.IsRealisation.toHom_gen _ i

/-- The antipode of a member of the group. -/
@[simp]
theorem antipodeHom_group (a : Γ) : antipodeHom D ((freeLinking D).group 1 a) =
    MulOpposite.op ((freeLinking D).group 1 a⁻¹) :=
  Linking.IsRealisation.toHom_group _ a

/-- The antipode of a generator. -/
@[simp]
theorem antipodeHom_gen (i : ι) : antipodeHom D ((freeLinking D).gen 1 i) =
    MulOpposite.op (-((freeLinking D).group 1 (D.g i)⁻¹ * (freeLinking D).gen 1 i)) :=
  Linking.IsRealisation.toHom_gen _ i

instance : Bialgebra k (SmashAlgebra D) :=
  Bialgebra.ofAlgHom (comulHom D) (counitHom D)
    (hom_ext (fun a => by simp) fun i => by
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.one_def,
        add_assoc])
    (hom_ext (fun a => by simp) fun i => by simp)
    (hom_ext (fun a => by simp) fun i => by simp)

/-- The coproduct as a map of algebras. -/
theorem comul_eq (u : SmashAlgebra D) : comul (R := k) u = comulHom D u := rfl

/-- The counit as a map of algebras. -/
theorem counit_eq (u : SmashAlgebra D) : counit (R := k) u = counitHom D u := rfl

instance : HopfAlgebra k (SmashAlgebra D) where
  antipode := Hopf.antiHomLinear (antipodeHom D)
  mul_antipode_rTensor_comul := LinearMap.ext fun u => by
    induction u using Linking.induction_on with
    | halg r => exact Hopf.antipode_left_algebraMap (antipodeHom D) (comulHom D) (counitHom D) r
    | hgroup a => simp [comul_eq, counit_eq, ← map_mul]
    | hgen i => simp [comul_eq, counit_eq]
    | hmul a b ha hb =>
      exact Hopf.antipode_left_mul (antipodeHom D) (comulHom D) (counitHom D) ha hb
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  mul_antipode_lTensor_comul := LinearMap.ext fun u => by
    induction u using Linking.induction_on with
    | halg r => exact Hopf.antipode_right_algebraMap (antipodeHom D) (comulHom D) (counitHom D) r
    | hgroup a => simp [comul_eq, counit_eq, ← map_mul]
    | hgen i => simp [comul_eq, counit_eq, ← mul_assoc, ← map_mul]
    | hmul a b ha hb =>
      exact Hopf.antipode_right_mul (antipodeHom D) (comulHom D) (counitHom D) ha hb
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- The group in two by two matrices over its group algebra. -/
def matrixGroup (i : ι) : Γ →* Matrix (Fin 2) (Fin 2) (MonoidAlgebra k Γ) where
  toFun a := Matrix.diagonal
    ![MonoidAlgebra.of k Γ a, ((D.χ i a⁻¹ : kˣ) : k) • MonoidAlgebra.of k Γ a]
  map_one' := by
    ext a b : 2
    fin_cases a <;> fin_cases b <;> simp [MonoidAlgebra.one_def]
  map_mul' a b := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext c : 1
    fin_cases c <;> simp [mul_comm]

/-- The universal algebra in two by two matrices over the group algebra. -/
def matrixHom (i : ι) : SmashAlgebra D →ₐ[k] Matrix (Fin 2) (Fin 2) (MonoidAlgebra k Γ) :=
  (isRealisation (K := matrixGroup D i) (x := Pi.single i (Matrix.single 0 1 1)) fun a j => by
    by_cases h : j = i
    · subst h
      ext b c : 2
      fin_cases b <;> fin_cases c <;> simp [matrixGroup, Matrix.single]
    · simp [h]).toHom

/-- The universal algebra in the group algebra. -/
def groupHom : SmashAlgebra D →ₐ[k] MonoidAlgebra k Γ :=
  (isRealisation (D := D) (K := MonoidAlgebra.of k Γ) (x := 0) (by simp)).toHom

/-- The group and its products with the generators are linearly independent. -/
theorem linearIndependent : LinearIndependent k (Sum.elim ((freeLinking D).group 1)
    fun p : Γ × ι => (freeLinking D).group 1 p.1 * (freeLinking D).gen 1 p.2) := by
  classical
  let c (a : Γ) : MonoidAlgebra k Γ →ₗ[k] k :=
    Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim
    (fun a => c a ∘ₗ (groupHom D).toLinearMap) fun p => c p.1 ∘ₗ
      Matrix.entryLinearMap k (MonoidAlgebra k Γ) (0 : Fin 2) (1 : Fin 2) ∘ₗ
        (matrixHom D p.2).toLinearMap) ?_ ?_
  · rintro (a | ⟨a, i⟩) (b | ⟨b, j⟩) h
    · have hab : b ≠ a := fun e => h (congrArg Sum.inl e.symm)
      simp [groupHom, c, hab]
    · simp [groupHom]
    · simp [matrixHom, matrixGroup]
    · by_cases hij : j = i
      · subst hij
        have hab : b ≠ a := fun e => h (by rw [e])
        simp [matrixHom, matrixGroup, c, hab]
      · simp [matrixHom, hij]
  · rintro (a | ⟨a, i⟩)
    · simp [groupHom, c]
    · simp [matrixHom, matrixGroup, c]

/-- The generators as a family of skew primitive elements. -/
def skewFamily : SkewFamily k (SmashAlgebra D) Γ ι where
  toDatum := D
  group := (freeLinking D).group 1
  isGroupLikeElem a := ⟨counitHom_group D a, comulHom_group D a⟩
  x := (freeLinking D).gen 1
  comul_x := comulHom_gen D
  group_mul_x := group_mul_gen
  linearIndependent := linearIndependent D

end SmashAlgebra

variable {D} {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A} {x : ι → A}

/-- The iterated braided commutators of elements on which a group acts by characters. -/
theorem iterate_eq_lift (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) (i j : ι) (n : ℕ) :
    (fun y => x i * y - K (D.g i) * y * K (D.g i)⁻¹ * x i)^[n] (x j) =
      FreeAlgebra.lift k x (adString D.braiding i j n) := by
  induction n with
  | zero => simp [adString]
  | succ n ih =>
    have hs := (SmashAlgebra.isRealisation h).K_mul_lift (D.g i) (adString D.braiding i j n)
    rw [Function.iterate_succ_apply', ih, hs, mul_assoc _ (K _) (K _), ← map_mul, mul_inv_cancel,
      map_one, mul_one, adString, adL_apply, map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply]
    rfl

/-- **The coproduct of a Serre element.**  The iterated braided commutators of the coproducts of
elements on which a group acts by characters. -/
theorem iterate_tensor (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) {i j : ι} {n : ℕ}
    (hq : D.braiding i i ^ n * (D.braiding i j * D.braiding j i) = 1) {s : A}
    (hs : (fun y => x i * y - K (D.g i) * y * K (D.g i)⁻¹ * x i)^[n + 1] (x j) = s) :
    (fun y => (x i ⊗ₜ[k] 1 + K (D.g i) ⊗ₜ x i) * y - tensorSquare k K (D.g i) * y *
        tensorSquare k K (D.g i)⁻¹ * (x i ⊗ₜ[k] 1 + K (D.g i) ⊗ₜ x i))^[n + 1]
        (x j ⊗ₜ[k] 1 + K (D.g j) ⊗ₜ x j) =
      s ⊗ₜ 1 + K (D.g i ^ (n + 1) * D.g j) ⊗ₜ s := by
  let π := (SmashAlgebra.isRealisation h).toHom
  have hs' : π ((SmashAlgebra.skewFamily D).string i j (n + 1)) = s :=
    (Linking.IsRealisation.toHom_lift_gen _ _).trans ((iterate_eq_lift h i j _).symm.trans hs)
  have hg : ∀ a, π ((SmashAlgebra.skewFamily D).group a) = K a :=
    Linking.IsRealisation.toHom_group _
  have hπ : (SmashAlgebra.isRealisation (tensorSquare_mul h)).toHom =
      (Algebra.TensorProduct.map π π).comp (SmashAlgebra.comulHom D) :=
    SmashAlgebra.hom_ext (fun a => by simp [π, tensorSquare]) fun i => by simp [π]
  refine (iterate_eq_lift (tensorSquare_mul h) i j (n + 1)).trans ?_
  rw [← (SmashAlgebra.isRealisation (tensorSquare_mul h)).toHom_lift_gen, hπ]
  refine (congrArg (Algebra.TensorProduct.map π π)
    ((SmashAlgebra.skewFamily D).comul_string_of_edge hq)).trans ?_
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hs', hg, map_one]
  rfl

/-- **The antipode of a Serre element.**  The iterated braided commutators, in the opposite
algebra, of the antipodes of elements on which a group acts by characters. -/
theorem iterate_op (h : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)) {i j : ι} {n : ℕ}
    (hq : D.braiding i i ^ n * (D.braiding i j * D.braiding j i) = 1) {s : A}
    (hs : (fun y => x i * y - K (D.g i) * y * K (D.g i)⁻¹ * x i)^[n + 1] (x j) = s) :
    (fun y => MulOpposite.op (-(K (D.g i)⁻¹ * x i)) * y - opInv K (D.g i) * y *
        opInv K (D.g i)⁻¹ * MulOpposite.op (-(K (D.g i)⁻¹ * x i)))^[n + 1]
        (MulOpposite.op (-(K (D.g j)⁻¹ * x j))) =
      MulOpposite.op (-(K (D.g i ^ (n + 1) * D.g j)⁻¹ * s)) := by
  let π := (SmashAlgebra.isRealisation h).toHom
  have hs' : π ((SmashAlgebra.skewFamily D).string i j (n + 1)) = s :=
    (Linking.IsRealisation.toHom_lift_gen _ _).trans ((iterate_eq_lift h i j _).symm.trans hs)
  have hπ : (SmashAlgebra.isRealisation (opInv_mul h)).toHom =
      (AlgHom.op π).comp (SmashAlgebra.antipodeHom D) :=
    SmashAlgebra.hom_ext (fun a => by simp [π, opInv]) fun i => by simp [π]
  have hg : ∀ a, π (HopfAlgebra.antipode k ((SmashAlgebra.skewFamily D).group a)) = K a⁻¹ :=
    fun a => (congrArg (π ∘ MulOpposite.unop) (SmashAlgebra.antipodeHom_group D a)).trans
      (Linking.IsRealisation.toHom_group _ _)
  refine (iterate_eq_lift (opInv_mul h) i j (n + 1)).trans ?_
  rw [← (SmashAlgebra.isRealisation (opInv_mul h)).toHom_lift_gen, hπ]
  refine MulOpposite.unop_injective ((congrArg π (counit_and_antipode_of_skewPrimitive
    ((SmashAlgebra.skewFamily D).isGroupLikeElem _)
      ((SmashAlgebra.skewFamily D).comul_string_of_edge hq)).2).trans ?_)
  rw [map_neg, map_mul, hs', hg]
  rfl

section Relations

variable {g : ι → Γ} {χ : ι → Γ →* kˣ} {i j : ι}
  (h : ∀ a i, K a * x i * K a⁻¹ = (χ i a : k) • x i)

omit [DecidableEq ι] in
include h in
/-- The action of a group by characters, with the group on one side. -/
theorem group_mul_of_action (a : Γ) (i : ι) : K a * x i = (χ i a : k) • (x i * K a) := by
  rw [← smul_mul_assoc, ← h, mul_assoc _ (K a⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]

omit [DecidableEq ι] in
include h in
/-- The group acts on the coproducts by the same characters. -/
theorem action_tensor (a : Γ) (i : ι) :
    tensorSquare k K a * (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) * tensorSquare k K a⁻¹ =
      (χ i a : k) • (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) := by
  rw [tensorSquare_mul (D := ⟨g, χ⟩) (group_mul_of_action h), smul_mul_assoc, mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, mul_one]

omit [DecidableEq ι] in
include h in
/-- The group acts on the antipodes by the same characters. -/
theorem action_op (a : Γ) (i : ι) :
    opInv K a * MulOpposite.op (-(K (g i)⁻¹ * x i)) * opInv K a⁻¹ =
      (χ i a : k) • MulOpposite.op (-(K (g i)⁻¹ * x i)) := by
  rw [opInv_mul (D := ⟨g, χ⟩) (group_mul_of_action h), smul_mul_assoc, mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, mul_one]

/-- The Cartan condition in natural powers. -/
theorem pow_mul_eq_one {u v w : kˣ} {a : ℤ} (ha : a ≤ 0) (hc : v * w = u ^ a) :
    (u : k) ^ (-a).toNat * ((v : k) * w) = 1 := by
  rw [← Units.val_mul, hc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    Int.toNat_of_nonneg (by omega), neg_add_cancel, zpow_zero, Units.val_one]

include h in
/-- **The Serre relations hold for the coproducts.** -/
theorem serre_tensor {a : ℤ} (ha : a ≤ 0) (hc : χ j (g i) * χ i (g j) = χ i (g i) ^ a)
    (h0 : (fun y => x i * y - K (g i) * y * K (g i)⁻¹ * x i)^[(1 - a).toNat] (x j) = 0) :
    (fun y => (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) * y - tensorSquare k K (g i) * y *
        tensorSquare k K (g i)⁻¹ * (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i))^[(1 - a).toNat]
        (x j ⊗ₜ[k] 1 + K (g j) ⊗ₜ x j) = 0 := by
  have hn : (1 - a).toNat = (-a).toNat + 1 := by omega
  rw [hn] at h0 ⊢
  refine (iterate_tensor (D := ⟨g, χ⟩) (group_mul_of_action h) (pow_mul_eq_one ha hc) h0).trans ?_
  rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

include h in
/-- **The Serre relations hold for the antipodes.** -/
theorem serre_op {a : ℤ} (ha : a ≤ 0) (hc : χ j (g i) * χ i (g j) = χ i (g i) ^ a)
    (h0 : (fun y => x i * y - K (g i) * y * K (g i)⁻¹ * x i)^[(1 - a).toNat] (x j) = 0) :
    (fun y => MulOpposite.op (-(K (g i)⁻¹ * x i)) * y - opInv K (g i) * y *
        opInv K (g i)⁻¹ * MulOpposite.op (-(K (g i)⁻¹ * x i)))^[(1 - a).toNat]
        (MulOpposite.op (-(K (g j)⁻¹ * x j))) = 0 := by
  have hn : (1 - a).toNat = (-a).toNat + 1 := by omega
  rw [hn] at h0 ⊢
  refine (iterate_op (D := ⟨g, χ⟩) (group_mul_of_action h) (pow_mul_eq_one ha hc) h0).trans ?_
  rw [mul_zero, neg_zero, MulOpposite.op_zero]

include h in
/-- **The linking relations hold for the coproducts.** -/
theorem link_tensor (hc : χ j (g i) * χ i (g j) = 1) {c : k}
    (h0 : x i * x j - K (g i) * x j * K (g i)⁻¹ * x i = c • (1 - K (g i * g j))) :
    (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) * (x j ⊗ₜ[k] 1 + K (g j) ⊗ₜ x j) - tensorSquare k K (g i) *
        (x j ⊗ₜ[k] 1 + K (g j) ⊗ₜ x j) * tensorSquare k K (g i)⁻¹ *
          (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) = c • (1 - tensorSquare k K (g i * g j)) := by
  refine (iterate_tensor (n := 0) (D := ⟨g, χ⟩) (group_mul_of_action h)
    (pow_mul_eq_one le_rfl (hc.trans (zpow_zero _).symm)) h0).trans ?_
  change _ = c • (1 - K (g i * g j) ⊗ₜ[k] K (g i * g j))
  rw [zero_add, pow_one, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← smul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel,
    Algebra.TensorProduct.one_def]

include h in
/-- **The linking relations hold for the antipodes.** -/
theorem link_op (hc : χ j (g i) * χ i (g j) = 1) {c : k}
    (h0 : x i * x j - K (g i) * x j * K (g i)⁻¹ * x i = c • (1 - K (g i * g j))) :
    MulOpposite.op (-(K (g i)⁻¹ * x i)) * MulOpposite.op (-(K (g j)⁻¹ * x j)) - opInv K (g i) *
        MulOpposite.op (-(K (g j)⁻¹ * x j)) * opInv K (g i)⁻¹ *
          MulOpposite.op (-(K (g i)⁻¹ * x i)) = c • (1 - opInv K (g i * g j)) := by
  refine (iterate_op (n := 0) (D := ⟨g, χ⟩) (group_mul_of_action h)
    (pow_mul_eq_one le_rfl (hc.trans (zpow_zero _).symm)) h0).trans (MulOpposite.unop_injective ?_)
  change -(K (g i ^ (0 + 1) * g j)⁻¹ * c • (1 - K (g i * g j))) = c • (1 - K (g i * g j)⁻¹)
  rw [zero_add, pow_one, mul_smul_comm, mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one,
    ← smul_neg, neg_sub]

end Relations

end FurtherTheorems.PointedHopf

end
