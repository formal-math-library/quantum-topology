/-
The weights of the bimodules over an algebra whose part of degree one is the unit object.
-/
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.UnderlyingFrobenius
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ModuleAlgebra
import Canon.Lemmas.FurtherProofs.StrongFrobenius.PointedAlgebra

/-!
# Bimodules over an algebra whose part of degree one is the unit object

Let `C` be a fusion category with a faithful grading by a finite group whose component of degree `1`
has integral weights, and `A` a connected special Frobenius algebra of `C` whose part of degree `1`
is the unit object.  Then the bimodules over `A` have integral weights
(`hasIntegralWeights_bimodCatB_of_proj_one`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module TensorCat

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace FurtherProofs.StrongFrobenius

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}

/-- An element `z` of a bimodule over `A` with `z a = a z` gives the morphism `a ↦ a z` of bimodules
from `A`. -/
def homOfCentral (M : Bimod A A) (z : 𝟙_ C ⟶ M.X)
    (hz : (λ_ A.X).inv ≫ z ▷ A.X ≫ M.actRight = (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft) :
    Bimod.regular A ⟶ M where
  hom := (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft
  left_act_hom := by
    change μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft =
      A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft) ≫ M.actLeft
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, Bimod.left_assoc]
    monoidal
  right_act_hom := by
    change μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft =
      ((ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft) ▷ A.X ≫ M.actRight
    rw [← hz, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Bimod.right_assoc]
    monoidal

theorem one_homOfCentral (M : Bimod A A) (z : 𝟙_ C ⟶ M.X)
    (hz : (λ_ A.X).inv ≫ z ▷ A.X ≫ M.actRight = (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft) :
    η[A.X] ≫ (homOfCentral M z hz).hom = z := by
  change η[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ z ≫ M.actLeft = z
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, Bimod.one_actLeft]
  monoidal

end Central

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type (max u v)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The underlying object of a bimodule `M` over `A` has the dimension `FPdim A * FPdim M`. -/
theorem FPdim_bimodCatB_X {A : Mon C} [IsFusion k (BimodCatB A)] (hA : ¬ IsZero A.X)
    (M : BimodCatB A) : FPdim M.X = FPdim A.X * FPdim M := by
  have hfin : Finite (SimpleClass (BimodCatB A)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (BimodCatB A)) := Fintype.ofFinite _
  have hs := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := BimodCatB A)
  let F : C → BimodCatB A := fun X => Bimod.free A A X
  let U : BimodCatB A → C := fun M => M.X
  have h2 : ∀ (X : C) (M : BimodCatB A), finrank k (F X ⟶ M) = finrank k (X ⟶ U M) :=
    fun X M => Bimod.finrank_free_hom k A A X M
  refine (FPdim_underlying_eq_sum_out k h2 M).trans ?_
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [finrank_hom_symm_of_split k hs]
  have h := FPdim_underlying_out_eq k (F := F) (U := U)
    (fun X Y => BimodCatB.nonempty_free_tensor_free_iso A X Y) h2
    (fun X => by
      change FPdim (A.X ⊗ (X ⊗ A.X)) = FPdim A.X ^ 2 * FPdim X
      rw [FrobeniusPerron.FPdim_tensor k, FrobeniusPerron.FPdim_tensor k]
      ring)
    (BimodCatB.FPdimCat_eq k A) hA m
  rw [h]
  exact mul_left_comm _ _ _

variable [CharZero k]

/-- Let `C` be a fusion category with a faithful grading by a finite group whose component of degree
`1` has integral weights, and `A` a connected special Frobenius algebra of `C` whose part of degree
`1` is the unit object.  Then the bimodules over `A` have integral weights. -/
theorem hasIntegralWeights_bimodCatB_of_proj_one {G : Type} [Group G] [Finite G] [DecidableEq G]
    (γ : Grading G C) (hγ : γ.IsFaithful) [IsFusion k (γ.component 1).FullSubcategory]
    (hC : HasIntegralWeights k (γ.component 1).FullSubcategory) {A : Mon C}
    (hA : IsSpecialFrobenius A.X) (hA1 : finrank k (𝟙_ C ⟶ A.X) = 1) [IsFusion k (BimodCatB A)]
    {ε₀ : A.X ⟶ 𝟙_ C} (hε : η[A.X] ≫ ε₀ = 𝟙 (𝟙_ C)) (h1 : γ.proj 1 A.X = ε₀ ≫ η[A.X]) :
    HasIntegralWeights k (BimodCatB A) := by
  refine hasIntegralWeights_of_forall_algebra k fun B hB hB1 => ?_
  have hBf := isSpecialFrobenius_underlyingMon hA B
    (isSpecialFrobenius_of_isSeparableAlgebra k B hB hB1)
  obtain ⟨ε, b, -, -, hb, hμ⟩ := hA
  have hA0 : ¬ IsZero A.X := fun h0 =>
    Grading.one_ne_zero_of_finrank_eq_one (k := k) A.X hA1 (h0.eq_of_tgt _ _)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := BimodCatB A)
  have hη := Grading.one_ne_zero_of_finrank_eq_one (k := k) B.X hB1
  have hB0 : ¬ IsZero (Bimod.underlyingMon B).X := fun h0 =>
    hη ((Bimod.isZero_of_isZero_X (A := A) (B := A) B.X h0).eq_of_tgt _ _)
  have h := isIntegral_sq_mul_FPdim_div_FPdim k γ hγ hC hA1 hb hμ hε h1 (Bimod.underlyingMonHom B)
    hBf.isSeparableAlgebra hB0 fun z hz => by
      let φ : 𝟙_ (BimodCatB A) ⟶ B.X := homOfCentral (A := A) B.X z (by
        rw [MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_def'_assoc] at hz
        exact ((congrArg (fun x => (λ_ A.X).inv ≫ z ▷ A.X ≫ x)
          (Bimod.whiskerLeft_unitHom_mulHom B)).symm.trans hz).trans
          (congrArg (fun x => (ρ_ A.X).inv ≫ A.X ◁ z ≫ x) (Bimod.unitHom_whiskerRight_mulHom B)))
      have hφ : η[A.X] ≫ φ.hom = z := one_homOfCentral (A := A) B.X z _
      obtain ⟨c, hc⟩ := Grading.exists_eq_smul_one_of_finrank_eq_one B.X hB1 hη φ
      refine ⟨c, ?_⟩
      rw [← hφ, hc]
      exact Linear.comp_smul _ _ _ _ _ _
  have h2 : FPdim (Bimod.underlyingMon B).X = FPdim A.X * FPdim B.X := FPdim_bimodCatB_X k hA0 B.X
  have hA' : FPdim A.X ≠ 0 :=
    (lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k _ hA0)).ne'
  rwa [h2, mul_comm (FPdimCat k C ^ 2), mul_div_mul_left _ _ hA', ← BimodCatB.FPdimCat_eq k A] at h

end FurtherProofs.StrongFrobenius
