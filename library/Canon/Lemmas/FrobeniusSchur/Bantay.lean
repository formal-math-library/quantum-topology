import Canon.Lemmas.FrobeniusSchur.Cabling
import Canon.Lemmas.ModularData.FSExponent
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.TensorCat.TwistPivotal

/-!
# Bantay's formula for the trace of the braid rotation

Let `θ` be a ribbon structure on a modular category `C` over an algebraically closed field `k`.
For an object `V`, the braid rotation `FrobeniusSchur.braidRotation θ V n` of
`V^{⊗(n+1)}` acts on `Hom(𝟙, V^{⊗(n+1)})` by post-composition. This file computes the trace of
that linear map:

* `FrobeniusSchur.twistedMonodromy_pow`: for an object `A` with endomorphism ring `k`, the
  `m`-th power of the twisted double braiding of `A` and `V` is `θ_A^{-m} θ_{A ⊗ V}^m`;
* `FrobeniusSchur.endScalar_ribbonTrace_twistedMonodromy_pow`: its trace is
  `∑_b N_{a,V}^b (θ_b / θ_a)^m d_b` for a class `a` of simple objects;
* `FrobeniusSchur.premodularDim_mul_trace_rightComp_braidRotation`: the formula of Bantay, Ng
  and Schauenburg,
  `dim C * Tr (braidRotation | Hom(𝟙, V^{⊗(n+1)})) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^(n+1)`.

The proof combines the projection to the invariants by the sum of the loops coloured by the
simple objects (`TensorCat.IsModular.premodularDim_mul_trace_rightComp`) with the winding of
the closed strand through such a loop
(`FrobeniusSchur.ribbonTrace_braidRotation_comp_encircle`).

The right-hand sides are then compared with the dimensions:

* `TensorCat.IsPremodular.sum_fusionCoeff_twist_reindex`: the sum above, for a class `z` in
  place of `V`, is `∑_{x,y} N_{x,y}^z d_x d_y (θ_x / θ_y)^m`;
* `TensorCat.IsModular.sum_fusionCoeff_twist_eq_iff`: in characteristic zero,
  `∑_{a,b} N_{a,c}^b d_a d_b (θ_b / θ_a)^m = dim C * d_c` for all classes `c` if and only if
  `θ_a^m = 1` for all classes `a`;
* `FrobeniusSchur.trace_rightComp_braidRotation_of_pow_eq_one`: if `θ_a^(n+1) = 1` for all
  classes `a`, the trace of the braid rotation on `Hom(𝟙, V^{⊗(n+1)})` is the dimension of `V`,
  for every object `V`;
* `TensorCat.IsModular.premodularDim_ne_zero`, `TensorCat.IsPremodular.ribbonScalarDim_smul_id`:
  the dimension of a modular category is not zero, and the dimension of an object is its scalar
  dimension times the identity of the unit object;
* `TensorCat.IsRibbon.dim_twistPivotal`: the dimension for the pivotal structure of a ribbon
  structure `θ` is the dimension with respect to `θ`.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace FrobeniusSchur

open TensorCat

section Pow

variable {C : Type u} [Category.{v} C]

/-- The components of a power of an endomorphism of the identity functor are the powers of its
components. -/
theorem pow_app (τ : End (𝟭 C)) (m : ℕ) (Z : C) :
    (τ ^ m).app Z = (show End Z from τ.app Z) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, NatTrans.comp_app, ih]

end Pow

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- For a twist `θ` and an object `A` whose endomorphism ring is `k`, the `m`-th power of the
twisted double braiding of `A` and `V` is the `m`-th power of `θ_{A ⊗ V}` divided by the `m`-th
power of the scalar of `θ_A`. -/
theorem twistedMonodromy_pow {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {A : C}
    (hA : Function.Bijective (algebraMap k (End A))) (V : C) (m : ℕ) :
    twistedMonodromy θ A V ^ m =
      ((twistScalar k θ A)⁻¹ ^ m) • (show End (A ⊗ V) from θ.hom.app (A ⊗ V)) ^ m := by
  have hinv : (θ.inv.app A : A ⟶ A) = (twistScalar k θ A)⁻¹ • 𝟙 A := by
    have h1 : twistScalar k θ A • (θ.inv.app A : A ⟶ A) = 𝟙 A := by
      have h3 : (θ.hom.app A : A ⟶ A) ≫ θ.inv.app A = 𝟙 A := θ.hom_inv_id_app A
      rw [← twistScalar_smul_id k θ hA, Linear.smul_comp] at h3
      exact ((congrArg (fun f => twistScalar k θ A • f) (Category.id_comp _)).symm.trans h3)
    rw [← h1, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ hA), one_smul]
  have h2 : twistedMonodromy θ A V =
      (twistScalar k θ A)⁻¹ • (show End (A ⊗ V) from θ.hom.app (A ⊗ V)) := by
    rw [twistedMonodromy_eq hθ, hinv]
    simp
  rw [h2, smul_pow]

end Scalar

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The trace of a power of the twisted double braiding.** In a braided fusion category over
an algebraically closed field with a twist `θ`, for a class `a` of simple objects and an object
`V`, the trace of the `m`-th power of the twisted double braiding of `a` and `V` is
`∑_b N_{a,V}^b (θ_b / θ_a)^m d_b`, the sum over the classes `b` of simple objects. -/
theorem endScalar_ribbonTrace_twistedMonodromy_pow [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (a : SimpleClass C) (V : C) (m : ℕ) :
    endScalar k (ribbonTrace θ (twistedMonodromy θ a.out V ^ m)) =
      ∑ b : SimpleClass C, (fusionCoeff k a.out V b.out : k) *
        ((twistScalar k θ b.out / twistScalar k θ a.out) ^ m * ribbonScalarDim k θ b.out) := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hA := IsLocallyFinite.bijective_algebraMap_end k a.out
  have hpow := pow_app (show End (𝟭 C) from θ.hom) m
  rw [twistedMonodromy_pow k hθ hA V m, ribbonTrace_smul, endScalar_smul hU, ← hpow (a.out ⊗ V),
    endScalar_ribbonTrace_app_eq_sum k θ (𝟭 C) ((show End (𝟭 C) from θ.hom) ^ m) (a.out ⊗ V),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := IsLocallyFinite.bijective_algebraMap_end k b.out
  have h1 : ((show End (𝟭 C) from θ.hom) ^ m).app b.out =
      (twistScalar k θ b.out ^ m) • 𝟙 b.out := by
    rw [hpow b.out]
    change (show End b.out from θ.hom.app b.out) ^ m = _
    rw [← twistScalar_smul_id k θ hb, smul_pow]
    congr 1
    exact one_pow m
  rw [h1, ribbonTrace_smul, endScalar_smul hU, div_pow, fusionCoeff]
  change _ * (_ * (_ * ribbonScalarDim k θ b.out)) = _
  rw [inv_pow]
  ring

/-- **Bantay's formula for the braid rotation** (Bantay; Ng–Schauenburg). In a modular
category over an algebraically closed field, the dimension of the category times the trace of
the linear map `f ↦ f ≫ braidRotation θ V n` on `Hom(𝟙, V^{⊗(n+1)})` is
`∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^(n+1)`, the sum over the classes `a`, `b` of simple
objects. -/
theorem premodularDim_mul_trace_rightComp_braidRotation {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (V : C) (n : ℕ) :
    premodularDim k θ * LinearMap.trace k (𝟙_ C ⟶ _)
        (Linear.rightComp k (𝟙_ C) (braidRotation θ V n)) =
      ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out V b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ (n + 1) *
            ribbonScalarDim k θ b.out)) := by
  have := h.1.1
  rw [h.premodularDim_mul_trace_rightComp k]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ribbonTrace_braidRotation_comp_encircle h.1.2.1 a.out V n,
    endScalar_ribbonTrace_twistedMonodromy_pow k h.1.2.1 a V (n + 1), Finset.mul_sum]

/-- In a modular category over an algebraically closed field, if the `(n+1)`-st powers of the
twists of all simple objects are `1`, then for every object `V` the trace of the braid rotation
on `Hom(𝟙, V^{⊗(n+1)})` is the dimension of `V`. -/
theorem trace_rightComp_braidRotation_of_pow_eq_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (n : ℕ)
    (hθ : ∀ a : SimpleClass C, twistScalar k θ a.out ^ (n + 1) = 1) (V : C) :
    LinearMap.trace k (𝟙_ C ⟶ _) (Linear.rightComp k (𝟙_ C) (braidRotation θ V n)) =
      ribbonScalarDim k θ V := by
  have := h.1.1
  have hU := IsTensor.unit_end (k := k) (C := C)
  have hD : premodularDim k θ ≠ 0 :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h).1
  apply mul_left_cancel₀ hD
  rw [premodularDim_mul_trace_rightComp_braidRotation k h V n, h.1.premodularDim_eq_sum k,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b : SimpleClass C, ribbonScalarDim k θ a.out *
      ((fusionCoeff k a.out V b.out : k) *
        ((twistScalar k θ b.out / twistScalar k θ a.out) ^ (n + 1) * ribbonScalarDim k θ b.out)) =
      ribbonScalarDim k θ a.out *
        ((finrank k (b.out ⟶ a.out ⊗ V) : k) * ribbonScalarDim k θ b.out) := by
    intro b
    rw [div_pow, hθ b, hθ a, div_one, one_mul]
    rfl
  rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum,
    ← ribbonScalarDim_eq_sum k θ (a.out ⊗ V), h.1.2.1.ribbonScalarDim_tensor k hU]
  ring

end FrobeniusSchur

namespace TensorCat

section TwistPivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The dimension of an object for the pivotal structure of a ribbon structure `θ` is its
dimension with respect to `θ`. -/
theorem IsRibbon.dim_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    @PivotalCategoryB.dim C _ _ _ (twistPivotal θ h.1) X = ribbonDim θ X := by
  have key : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (Xᘁ : C) ◁ (@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal θ h.1) X).inv =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) :=
    coevaluation_comp_whiskerLeft_inv_of_hom_eq θ _ rfl
  have h₁ : @PivotalCategoryB.dim C _ _ _ (twistPivotal θ h.1) X =
      @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (twistedPairing θ X) (𝟙 X) := by
    change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
      (Xᘁ : C) ◁ ((@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal θ h.1) X).inv ≫ 𝟙 X) ≫
        ε_ X (Xᘁ : C) = _
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc, key,
      Category.assoc]
    rfl
  rw [h₁, leftTrace_twistedPairing_id h.1, ribbonDim_rightDual h]

end TwistPivotal

section Dim

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a pre-modular category the dimension of an object, an endomorphism of the unit object,
is its scalar dimension times the identity. -/
theorem IsPremodular.ribbonScalarDim_smul_id {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) (V : C) :
    ribbonScalarDim k θ V • 𝟙 (𝟙_ C) = ribbonDim θ V :=
  have := hC.1
  endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (ribbonDim θ V)

/-- The dimension of a modular category over an algebraically closed field is not zero. -/
theorem IsModular.premodularDim_ne_zero [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    premodularDim k θ ≠ 0 :=
  have := h.1.1
  ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h).1

end Dim

section Reindex

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The two forms of the indicator sums.** In a pre-modular category over an algebraically
closed field, the sum `∑_{a,b} N_{a,z}^b d_a d_b (θ_b / θ_a)^m` of Bantay's formula is the sum
`∑_{x,y} N_{x,y}^z d_x d_y (θ_x / θ_y)^m` over the pairs of classes whose product contains `z`:
replace `a` by the dual class of `y` and use Frobenius reciprocity. -/
theorem IsPremodular.sum_fusionCoeff_twist_reindex {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (m : ℕ) (z : SimpleClass C) :
    ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out z.out b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ m * ribbonScalarDim k θ b.out)) =
      ∑ x : SimpleClass C, ∑ y : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
        (ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out) *
          (twistScalar k θ x.out / twistScalar k θ y.out) ^ m := by
  have := h.1
  have hr : IsRibbon θ := h.2
  calc
    _ = ∑ y : SimpleClass C, ∑ b : SimpleClass C,
          ribbonScalarDim k θ (SimpleClass.dual k y).out *
            ((fusionCoeff k (SimpleClass.dual k y).out z.out b.out : k) *
              ((twistScalar k θ b.out / twistScalar k θ (SimpleClass.dual k y).out) ^ m *
                ribbonScalarDim k θ b.out)) :=
      (Equiv.sum_comp (SimpleClass.dual_involutive k).toPerm
        (fun a : SimpleClass C => ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
          ((fusionCoeff k a.out z.out b.out : k) *
            ((twistScalar k θ b.out / twistScalar k θ a.out) ^ m *
              ribbonScalarDim k θ b.out)))).symm
    _ = ∑ y : SimpleClass C, ∑ x : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
          (ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out) *
            (twistScalar k θ x.out / twistScalar k θ y.out) ^ m :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
        rw [hr.ribbonScalarDim_dual_out k y, hr.twistScalar_dual_out k y,
          fusionCoeff_comm k (SimpleClass.dual k y).out z.out x.out,
          ← SimpleClass.fusionCoeff_dual_frobenius k x y z]
        ring
    _ = _ := Finset.sum_comm

end Reindex

section CharZero

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The indicator sums of a modular category.** In a modular category over an algebraically
closed field of characteristic zero, the sums `∑_{a,b} N_{a,c}^b d_a d_b (θ_b / θ_a)^m`, which
Bantay's formula gives for `dim C` times the `m`-th Frobenius–Schur indicator of `c`, equal
`dim C * d_c` for all classes `c` of simple objects if and only if `θ_a^m = 1` for all classes
`a`. -/
theorem IsModular.sum_fusionCoeff_twist_eq_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (m : ℕ) :
    (∀ c : SimpleClass C, ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out c.out b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ m * ribbonScalarDim k θ b.out)) =
      premodularDim k θ * ribbonScalarDim k θ c.out) ↔
      ∀ a : SimpleClass C, twistScalar k θ a.out ^ m = 1 := by
  classical
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  have hU := IsTensor.unit_end (k := k) (C := C)
  have hfrob := SimpleClass.fusionCoeff_dual_frobenius k (C := C)
  have hcomm : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out =
      fusionCoeff k y.out x.out z.out := fun x y z => fusionCoeff_comm k x.out y.out z.out
  have hddual := hr.ribbonScalarDim_dual_out k (C := C)
  have hmul : ∀ x y : SimpleClass C, ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) * ribbonScalarDim k θ z.out :=
    fun x y => by
      rw [← hr.1.ribbonScalarDim_tensor k hU, ribbonScalarDim_eq_sum k θ (x.out ⊗ y.out)]
      rfl
  rw [← ModularData.indicatorSum_eq_iff_pow_eq_one
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (SimpleClass.dual_involutive k) hfrob hcomm hmul (fun x => ribbonScalarDim_ne_zero k θ x.out)
    hddual (fun x => h.exists_twistScalar_pow_eq_one k x) (hr.1.twistScalar_unit_out k) m]
  refine forall_congr' fun z => ?_
  rw [h.1.sum_fusionCoeff_twist_reindex k m z, h.1.premodularDim_eq_sum k]

end CharZero

end TensorCat
