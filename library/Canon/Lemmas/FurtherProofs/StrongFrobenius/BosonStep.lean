/-
Dimensions of algebras through the bimodules over a sum of invertible objects.
-/
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.FurtherProofs.StrongFrobenius.FreeRight
import Canon.Lemmas.FurtherProofs.StrongFrobenius.FreeSummand
import Canon.Lemmas.FurtherProofs.StrongFrobenius.FreeWeight
import Canon.Lemmas.FurtherProofs.StrongFrobenius.IntegralWeight
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# Dimensions of algebras through the bimodules over a sum of invertible objects

Let `A` be a separable connected algebra of a fusion category `C` that is the sum of `l` invertible
objects, and let the bimodules over `A` have a faithful grading by a group of order `l` whose
component of degree `1` has integral weights.  Then `FPdim(C)² / FPdim(B)` is an algebraic integer
for every separable connected algebra `B` of `C` (`isIntegral_sq_div_FPdim_of_grading`).

The `A`-`B`-bimodules are a module category over the `A`-bimodules, and a simple bimodule `P` that
is free on `W` as a right module has the weight `FPdim(W)² * FPdim(B) / l` in it.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj Module
  TensorCat

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace FurtherProofs.StrongFrobenius

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- `∑ x, FPdim x * dim Hom(x ⊗ W, Z) = FPdim W * FPdim Z`, the sum over the classes `x` of simple
objects of a fusion category. -/
theorem sum_FPdim_mul_finrank_tensor_hom [Fintype (SimpleClass C)] (W Z : C) :
    ∑ x : SimpleClass C, FPdim x.out * (finrank k (x.out ⊗ W ⟶ Z) : ℝ) = FPdim W * FPdim Z := by
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hW : FPdim (Wᘁ : C) = FPdim W :=
    GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k W Wᘁ
  rw [← hW, mul_comm, ← FrobeniusPerron.FPdim_tensor k, FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
  exact Finset.sum_congr rfl fun x _ => by
    rw [(Semisimple.tensorRightHomLinearEquiv (k := k) x.out W Wᘁ Z).finrank_eq, mul_comm]

include k in
/-- The Frobenius–Perron dimension is additive. -/
theorem FPdim_eq_sum_of_isBilimit {n : ℕ} {S : Fin n → C} {b : Bicone S} (hb : b.IsBilimit) :
    FPdim b.pt = ∑ i, FPdim (S i) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : HasBiproduct S := HasBiproduct.mk ⟨b, hb⟩
  have h : ∀ x : SimpleClass C, finrank k (x.out ⟶ b.pt) = ∑ i, finrank k (x.out ⟶ S i) :=
    fun x => by
    rw [(Linear.homCongr k (Iso.refl x.out) (biproduct.uniqueUpToIso S hb)).finrank_eq,
      (Semisimple.homBiproductEquiv (k := k) S x.out).finrank_eq, Module.finrank_pi_fintype]
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k b.pt]
  simp_rw [h]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (FrobeniusPerron.FPdim_eq_sum_finrank_mul k (S i)).symm

end Sum

section Action

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- The bimodules over an algebra `A` act on the `A`-`B`-bimodules by the tensor product over
`A`. -/
@[instance_reducible]
noncomputable def bimodAction (A B : Mon C) : MonoidalLeftAction (BimodCatB A) (Bimod A B) :=
  homLeftAction (B := Mon C) A B

attribute [local instance] bimodAction

/-- The action of the bimodules over `A` on the `A`-`B`-bimodules is bilinear. -/
theorem bimodAction_actionLinear (A B : Mon C) : ActionLinear k (BimodCatB A) (Bimod A B) :=
  monHom_actionLinear k A B

end Action

section Weight

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type (max u v)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] bimodAction bimodAction_actionLinear

/-- A bimodule `P` over `A` and `B` that is free on `W` as a right module has the weight `w` with
`FPdim(A) * w = FPdim(W)² * FPdim(B)` over the bimodules of `A`. -/
theorem FPdim_mul_moduleWeight_eq {A B : Mon C} [IsFusion k (BimodCatB A)]
    [IsLocallyFinite k (Bimod A B)] (hA : ¬ IsZero A.X) (P : Bimod A B) {W : C}
    (θ : W ⊗ B.X ≅ P.X)
    (hθ : θ.hom ▷ B.X ≫ P.actRight = (α_ W B.X B.X).hom ≫ W ◁ μ[B.X] ≫ θ.hom) :
    FPdim A.X * moduleWeight k (BimodCatB A) P P = FPdim W ^ 2 * FPdim B.X := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := mul_moduleWeight_eq_sum k (C := C) (D := BimodCatB A)
    (F := fun X => (show BimodCatB A from Bimod.free A A X)) (U := fun M => M.X)
    (fun X Y => BimodCatB.nonempty_free_tensor_free_iso A X Y)
    (fun X M => Bimod.finrank_free_hom k A A X M)
    (fun X => by
      change FPdim (A.X ⊗ (X ⊗ A.X)) = FPdim A.X ^ 2 * FPdim X
      rw [FrobeniusPerron.FPdim_tensor k, FrobeniusPerron.FPdim_tensor k]
      ring)
    (BimodCatB.FPdimCat_eq k A) hA P P
  have h1 : ∀ X : C, finrank k ((show BimodCatB A from Bimod.free A A X) ⊙ₗ P ⟶ P) =
      finrank k (X ⊗ W ⟶ P.X) := fun X => by
    obtain ⟨e⟩ := nonempty_free_tensorBimod_iso P θ A X hθ
    rw [← Bimod.finrank_free_hom k A B (X ⊗ W) P]
    exact (Linear.homCongr k e (Iso.refl P)).finrank_eq
  refine h.trans ?_
  simp_rw [h1]
  rw [sum_FPdim_mul_finrank_tensor_hom k W P.X, ← FrobeniusPerron.FPdim_eq_of_iso θ,
    FrobeniusPerron.FPdim_tensor k]
  ring

/-- Let `A` be a separable algebra of a fusion category `C` that is the sum of `l` invertible
objects, and let the bimodules over `A` have a faithful grading by a group of order `l` whose
component of degree `1` has integral weights.  Then `FPdim(C)² / FPdim(B)` is an algebraic integer
for every separable connected algebra `B` of `C`. -/
theorem isIntegral_sq_div_FPdim_of_grading {A B : Mon C} (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) (hB1 : finrank k (𝟙_ C ⟶ B.X) = 1) {l : ℕ} (hl : l ≠ 0)
    {S : Fin l → C} {b : Bicone S} (hb : b.IsBilimit) (e : A.X ≅ b.pt)
    (hS : ∀ i, IsInvertible (S i)) [IsFusion k (BimodCatB A)] {G : Type} [Group G] [Finite G]
    (γ : Grading G (BimodCatB A)) (hγ : γ.IsFaithful) (hG : Nat.card G = l)
    [IsFusion k (γ.component 1).FullSubcategory]
    (h : HasIntegralWeights k (γ.component 1).FullSubcategory) :
    _root_.IsIntegral ℤ (FPdimCat k C ^ 2 / FPdim B.X) := by
  have hss : IsSemisimple (Bimod A B) := Bimod.isSemisimple_of_isSeparableAlgebra k hA hB
  have hfa : IsFiniteAbelian k (Bimod A B) := Bimod.isFiniteAbelian_of_isSeparableAlgebra k hA hB
  have hfin : Finite (SimpleClass (Bimod A B)) := SimpleClass.finite_of_isFiniteAbelian k _
  have hAl : FPdim A.X = l := by
    rw [FrobeniusPerron.FPdim_eq_of_iso e, FPdim_eq_sum_of_isBilimit k hb,
      Finset.sum_congr rfl fun i _ => (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).1 (hS i)]
    simp
  have hA0 : ¬ IsZero A.X := by
    intro h0
    have := (hS ⟨0, Nat.pos_of_ne_zero hl⟩).simple k
    refine id_nonzero (S ⟨0, Nat.pos_of_ne_zero hl⟩) ?_
    rw [← bicone_ι_π_self b, (h0.of_iso e.symm).eq_of_tgt (b.ι _) 0, zero_comp]
  obtain ⟨P, W, θ, hP, hθ⟩ := exists_simple_free_right k hA hB hB1 hb e hS hA0
  have h1 := isIntegral_div_card_mul_moduleWeight k γ hγ h P
  rw [hG, ← hAl, FPdim_mul_moduleWeight_eq k hA0 P θ hθ, BimodCatB.FPdimCat_eq k A] at h1
  have hW0 : ¬ IsZero W := fun h0 => Simple.not_isZero P
    (Bimod.isZero_of_isZero_X P (((tensorRight B.X).map_isZero h0).of_iso θ.symm))
  have hW : FPdim W ≠ 0 := (lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k W hW0)).ne'
  have h2 : FPdimCat k C ^ 2 / FPdim B.X =
      FPdim W ^ 2 * (FPdimCat k C ^ 2 / (FPdim W ^ 2 * FPdim B.X)) := by
    field_simp
  rw [h2]
  exact ((isIntegral_FPdim k W).pow 2).mul h1

end Weight

end FurtherProofs.StrongFrobenius
