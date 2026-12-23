import Canon.Lemmas.FurtherTheory.DirectSumSplitting
import Canon.Lemmas.HigherFusion.Suspension.ParityFusionRules
import Canon.Lemmas.HigherFusion.Suspension.RegularPoint

/-!
# The square of the algebra on a line that braids trivially with itself

Let `z` be an object of a braided category with `z ⊗ z ≅ 𝟙` that braids with itself by `1`. The
product of the algebra `𝟙 ⊕ z` with itself is, through the idempotents that the product of the two
generators gives, two copies of `𝟙 ⊕ z`. So the module category of this product is a direct sum of
two copies of that of `𝟙 ⊕ z`.

## Main results

* `FurtherTheory.SignSquare.exists_decomposition`: the decomposition of the algebra.
* `FurtherTheory.SignSquare.nonempty_equivalence_directSum`: that of the module category.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat CyclicAlgebra BraidRep
open scoped MonObj

noncomputable section

namespace FurtherTheory.SignSquare

section Flip

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [HasFiniteBiproducts C] (z : C) (ψ : tensorPow z 2 ⟶ 𝟙_ C)

/-- The automorphism of `𝟙 ⊕ z` that changes the sign of `z`. -/
def sgn : obj z 1 ⟶ obj z 1 := proj z 1 0 ≫ incl z 1 0 - proj z 1 1 ≫ incl z 1 1

/-- The change of sign fixes the unit. -/
theorem incl_zero_sgn : incl z 1 0 ≫ sgn z = incl z 1 0 := by
  rw [sgn, Preadditive.comp_sub, incl_proj_self_assoc, incl_proj_ne_assoc z 1 (by decide),
    zero_comp, sub_zero]

/-- The change of sign is `-1` on `z`. -/
theorem incl_one_sgn : incl z 1 1 ≫ sgn z = -incl z 1 1 := by
  rw [sgn, Preadditive.comp_sub, incl_proj_self_assoc, incl_proj_ne_assoc z 1 (by decide),
    zero_comp, zero_sub]

/-- Changing the sign twice is the identity. -/
theorem sgn_comp_sgn : sgn z ≫ sgn z = 𝟙 (obj z 1) := by
  refine hom_ext_incl z 1 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [reassoc_of% incl_zero_sgn z, incl_zero_sgn, Category.comp_id]
  · rw [← Category.assoc, incl_one_sgn, Preadditive.neg_comp, incl_one_sgn, neg_neg,
      Category.comp_id]

/-- The change of sign on the products of the generator with the two summands. -/
theorem shiftComp_sgn : shiftComp z 1 ψ 0 ≫ sgn z = -shiftComp z 1 ψ 0 ∧
    shiftComp z 1 ψ 1 ≫ sgn z = shiftComp z 1 ψ 1 := by
  have h₀ : shiftComp z 1 ψ 0 = incl z 1 1 := shiftComp_castSucc z 1 ψ 0
  have h₁ : shiftComp z 1 ψ 1 = ψ ≫ incl z 1 0 := shiftComp_last z 1 ψ
  exact ⟨(congrArg (· ≫ sgn z) h₀).trans ((incl_one_sgn z).trans (congrArg Neg.neg h₀).symm),
    (congrArg (· ≫ sgn z) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (ψ ≫ ·) (incl_zero_sgn z)).trans h₁.symm))⟩

variable [MonoidalPreadditive C]

/-- Multiplying by the generator anticommutes with the change of sign. -/
theorem whiskerLeft_sgn_shift : z ◁ sgn z ≫ shift z 1 ψ = -(shift z 1 ψ ≫ sgn z) := by
  refine hom_ext_whiskerLeft z 1 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, incl_zero_sgn, Preadditive.comp_neg,
      ← Category.assoc, whiskerLeft_incl_shift, (shiftComp_sgn z ψ).1, neg_neg]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, incl_one_sgn, Preadditive.comp_neg,
      ← Category.assoc, whiskerLeft_incl_shift, (shiftComp_sgn z ψ).2,
      ← whiskerLeft_incl_shift, ← Preadditive.neg_comp]
    exact congrArg (· ≫ _) (tensorLeft z).map_neg

/-- Multiplying by the unit commutes with the change of sign, multiplying by `z` anticommutes. -/
theorem act_sgn : act (shift z 1 ψ) 0 ≫ sgn z = tensorPow z 0 ◁ sgn z ≫ act (shift z 1 ψ) 0 ∧
    act (shift z 1 ψ) 1 ≫ sgn z = -(tensorPow z 1 ◁ sgn z ≫ act (shift z 1 ψ) 1) := by
  have h : act (shift z 1 ψ) 0 ≫ sgn z = tensorPow z 0 ◁ sgn z ≫ act (shift z 1 ψ) 0 :=
    (leftUnitor_naturality (sgn z)).symm
  refine ⟨h, ?_⟩
  change ((α_ z (tensorPow z 0) (obj z 1)).hom ≫ z ◁ act (shift z 1 ψ) 0 ≫ shift z 1 ψ) ≫ sgn z =
    -((z ⊗ tensorPow z 0) ◁ sgn z ≫ (α_ z (tensorPow z 0) (obj z 1)).hom ≫
      z ◁ act (shift z 1 ψ) 0 ≫ shift z 1 ψ)
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sgn_shift]
  simp only [Category.assoc, Preadditive.comp_neg, neg_neg]

/-- The change of sign is multiplicative. -/
theorem mul_sgn : mul z 1 ψ ≫ sgn z = (sgn z ⊗ₘ sgn z) ≫ mul z 1 ψ := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  refine hom_ext_whiskerRight z 1 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [← Category.assoc, incl_whiskerRight_mul, ← comp_whiskerRight_assoc, incl_zero_sgn,
      ← whisker_exchange_assoc, incl_whiskerRight_mul]
    exact (act_sgn z ψ).1
  · rw [← Category.assoc, incl_whiskerRight_mul, ← comp_whiskerRight_assoc, incl_one_sgn]
    refine ((act_sgn z ψ).2.trans ?_).trans (congrArg (· ≫ _) (tensorRight _).map_neg.symm)
    rw [Preadditive.neg_comp]
    change _ = -(incl z 1 1 ▷ _ ≫ _)
    rw [← whisker_exchange_assoc, incl_whiskerRight_mul]
    rfl

variable [IsIso ψ]

/-- Dividing by the generator anticommutes with the change of sign. -/
theorem inv_shift_sgn : inv (shift z 1 ψ) ≫ z ◁ sgn z = -(sgn z ≫ inv (shift z 1 ψ)) := by
  rw [IsIso.inv_comp_eq, Preadditive.comp_neg, ← Category.assoc, ← Preadditive.neg_comp,
    ← whiskerLeft_sgn_shift, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The twist `a ⊗ b ↦ a x ⊗ x⁻¹ b` by the generator `x` anticommutes with the change of sign in the
second factor. -/
theorem sgn_twist_sgn : obj z 1 ◁ sgn z ≫ twist z 1 ψ ≫ obj z 1 ◁ sgn z = -twist z 1 ψ := by
  have h : ((α_ (obj z 1) z (obj z 1)).inv ≫ rmul z 1 ψ ▷ obj z 1) ≫ obj z 1 ◁ sgn z =
      obj z 1 ◁ (z ◁ sgn z) ≫ (α_ (obj z 1) z (obj z 1)).inv ≫ rmul z 1 ψ ▷ obj z 1 := by
    rw [Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
  rw [twist, Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, inv_shift_sgn,
    Preadditive.comp_neg, ← Category.assoc (sgn z), sgn_comp_sgn, Category.id_comp,
    ← Preadditive.neg_comp]
  exact congrArg (· ≫ _) (tensorLeft _).map_neg

end Flip

section Decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C] {k : Type w} [Field k] [Linear k C]

/-- The average over the twist is half the sum of the identity and the twist. -/
theorem avg_eq {z : C} (ψ : tensorPow z 2 ⟶ 𝟙_ C) [IsIso ψ] :
    avg z 1 ψ k = (2 : k)⁻¹ • (𝟙 (obj z 1 ⊗ obj z 1) + twist z 1 ψ) := by
  have h : twistPow z 1 ψ 1 = twist z 1 ψ := Category.comp_id _
  rw [avg, Finset.sum_range_succ, Finset.sum_range_one, h]
  norm_num
  rfl

/-- The average over the twist and its conjugate by the change of sign are complementary. -/
theorem avg_add_flipped {z : C} (ψ : tensorPow z 2 ⟶ 𝟙_ C) [IsIso ψ] (h2 : (2 : k) ≠ 0) :
    avg z 1 ψ k + obj z 1 ◁ sgn z ≫ avg z 1 ψ k ≫ obj z 1 ◁ sgn z = 𝟙 (obj z 1 ⊗ obj z 1) := by
  have h : obj z 1 ◁ sgn z ≫ obj z 1 ◁ sgn z = 𝟙 (obj z 1 ⊗ obj z 1) := by
    rw [← MonoidalCategory.whiskerLeft_comp, sgn_comp_sgn, MonoidalCategory.whiskerLeft_id]
  rw [avg_eq]
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, h, sgn_twist_sgn]
  rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul k, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

variable [MonoidalLinear k C] [BraidedCategory C] {z : C} (φ : z ⊗ z ≅ 𝟙_ C)
  (hφ : φ.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom)

/-- **When the line braids with itself by `1`, the square of the algebra `𝟙 ⊕ z` is two copies of
it.** -/
theorem exists_decomposition (h2 : (2 : k) ≠ 0) (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) :
    let P := HigherFusion.parityMonad φ hφ h2
    let Q := HigherFusion.tensorMonad P P
    ∃ (q : Bool → ((Q.p : C) ⟶ (P.p : C))) (i : Bool → ((P.p : C) ⟶ (Q.p : C))),
      (∀ j, i j ≫ q j = 𝟙 (P.p : C)) ∧ (∀ j j', j ≠ j' → i j ≫ q j' = 0) ∧
      ∑ j, q j ≫ i j = 𝟙 (Q.p : C) ∧
      ∀ j, (Bicategory.monadMul Q.p : (Q.p : C) ⊗ (Q.p : C) ⟶ (Q.p : C)) ≫ q j =
        (q j ⊗ₘ q j) ≫ (Bicategory.monadMul P.p : (P.p : C) ⊗ (P.p : C) ⟶ (P.p : C)) := by
  intro P Q
  obtain ⟨e, -, he⟩ := HigherFusion.exists_iso_tensorMonad P P
  let ψ := squareMap z φ.hom
  have : IsIso ψ := (whiskerLeftIso z (ρ_ z) ≪≫ φ).isIso_hom
  have hψ := squareMap_central hφ
  let _ := HigherFusion.monadAlgebra Q
  let _ := CyclicAlgebra.monObj z 1 ψ hψ
  let A := obj z 1
  have : IsCommMonObj A := isCommMonObj z 1 ψ hβ hψ
  let e' : (Q.p : C) ≅ A ⊗ A := e
  let f : Bool → (A ⟶ A) := fun j => cond j (sgn z) (𝟙 A)
  have hff : ∀ j, f j ≫ f j = 𝟙 A := by
    rintro (_ | _)
    · exact Category.comp_id _
    · exact sgn_comp_sgn z
  have hfmul : ∀ j, μ[A] ≫ f j = (f j ⊗ₘ f j) ≫ μ[A] := by
    rintro (_ | _)
    · change μ[A] ≫ 𝟙 A = (𝟙 A ⊗ₘ 𝟙 A) ≫ μ[A]
      simp
    · exact mul_sgn z ψ
  let σ : A ⟶ A ⊗ A := sec z 1 ψ k
  have hσ : σ ≫ μ[A] = 𝟙 A := sec_mul z 1 ψ k hψ (by exact_mod_cast h2)
  let q : Bool → ((Q.p : C) ⟶ A) := fun j => e'.hom ≫ A ◁ f j ≫ μ[A]
  let i : Bool → (A ⟶ (Q.p : C)) := fun j => σ ≫ A ◁ f j ≫ e'.inv
  have hself : ∀ j, i j ≫ q j = 𝟙 A := by
    intro j
    simp only [i, q, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hff, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, hσ]
  have hsum : ∑ j, q j ≫ i j = 𝟙 (Q.p : C) := by
    have h : ∀ j, q j ≫ i j = e'.hom ≫ (A ◁ f j ≫ avg z 1 ψ k ≫ A ◁ f j) ≫ e'.inv := by
      intro j
      simp only [i, q, Category.assoc]
      rw [← mul_sec z 1 ψ k hψ]
      simp only [Category.assoc]
      rfl
    rw [Fintype.sum_bool, h, h, ← Preadditive.comp_add, ← Preadditive.add_comp]
    have h' : A ◁ f true ≫ avg z 1 ψ k ≫ A ◁ f true + A ◁ f false ≫ avg z 1 ψ k ≫ A ◁ f false =
        𝟙 (A ⊗ A) := by
      rw [add_comm, ← avg_add_flipped ψ h2]
      have h₀ : A ◁ f false = 𝟙 (A ⊗ A) := MonoidalCategory.whiskerLeft_id _ _
      rw [h₀]
      exact congrArg (· + _) ((Category.id_comp _).trans (Category.comp_id _))
    rw [h', Category.id_comp, Iso.hom_inv_id]
  have hne : ∀ j, i j ≫ q (!j) = 0 := by
    intro j
    have h : i j ≫ q (!j) ≫ i (!j) = 0 := by
      have h' : i j ≫ (q j ≫ i j + q (!j) ≫ i (!j)) = i j := by
        have h'' : q j ≫ i j + q (!j) ≫ i (!j) = 𝟙 (Q.p : C) := by
          rw [← hsum, Fintype.sum_bool]
          cases j
          · exact add_comm _ _
          · rfl
        rw [h'', Category.comp_id]
      rw [Preadditive.comp_add, reassoc_of% hself j] at h'
      exact left_eq_add.1 h'.symm
    have h' := congrArg (· ≫ q (!j)) h
    simpa only [Category.assoc, hself, Category.comp_id, zero_comp] using h'
  refine ⟨q, i, hself, fun j j' hj => ?_, hsum, fun j => ?_⟩
  · rw [show j' = !j by cases j <;> cases j' <;> simp_all]
    exact hne j
  · have hnat : tensorδ A A A A ≫ ((𝟙 A ⊗ₘ 𝟙 A) ⊗ₘ (f j ⊗ₘ f j)) =
        ((𝟙 A ⊗ₘ f j) ⊗ₘ (𝟙 A ⊗ₘ f j)) ≫ tensorδ A A A A := by
      have h := tensorδ A A A A ≫= tensorμ_natural (𝟙 A) (𝟙 A) (f j) (f j) =≫ tensorδ A A A A
      simpa only [Category.assoc, tensorμ_tensorδ, Category.comp_id, tensorδ_tensorμ_assoc] using h
    have hμ : μ[(Q.p : C)] ≫ e'.hom = (e'.hom ⊗ₘ e'.hom) ≫ tensorδ A A A A ≫ (μ[A] ⊗ₘ μ[A]) := he
    have hf : (μ[A] ⊗ₘ μ[A]) ≫ A ◁ f j = ((𝟙 A ⊗ₘ 𝟙 A) ⊗ₘ (f j ⊗ₘ f j)) ≫ (μ[A] ⊗ₘ μ[A]) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hfmul,
        Category.comp_id, id_tensorHom_id, Category.id_comp]
    change μ[(Q.p : C)] ≫ e'.hom ≫ A ◁ f j ≫ μ[A] = (q j ⊗ₘ q j) ≫ μ[A]
    rw [reassoc_of% hμ, reassoc_of% hf, reassoc_of% hnat, MonObj.mul_mul_mul_comm']
    simp only [q, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]

end Decomposition

section ModuleCategories

open HigherFusion Bicategory

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [BraidedCategory B] [HasFiniteBiproducts B] [TensorCat.IsFusion k B]
  [∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)] [IsIdempotentComplete Bᴹᵒᵖ]
  [∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]
  [HasCoequalizers Bᴹᵒᵖ] [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {z : B} (φ : z ⊗ z ≅ 𝟙_ B)
  (hφ : φ.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom)

/-- **The module category of the square is a direct sum of two copies of that of `𝟙 ⊕ z`.** -/
theorem nonempty_equivalence_directSum (h2 : (2 : k) ≠ 0) (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) :
    let P := parityMonad φ hφ h2
    ∀ S : BinaryDirectSum ((Suspension.completion.{w, v, u} k B).obj P)
        ((Suspension.completion.{w, v, u} k B).obj P),
      Nonempty (Bicategory.Equivalence
        ((Suspension.completion.{w, v, u} k B).obj (tensorMonad P P)) S.pt) := by
  intro P S
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k) (A := Bᴹᵒᵖ)
  let Q := tensorMonad P P
  let F := Suspension.inclusion k B
  obtain ⟨q, i, hself, hne, hsum, hmul⟩ := exists_decomposition φ hφ h2 hβ
  let pt := MonoidalSingleObj.star B
  let p : pt ⟶ pt := P.p
  let t : pt ⟶ pt := Q.p
  let q' (j : Bool) : t ⟶ p := q j
  let i' (j : Bool) : p ⟶ t := i j
  have := hf.hasFiniteDirectSums.toIsLocallyAdditive
  have hadd : ∀ {x y : pt ⟶ pt} (f g : (x : B) ⟶ y),
      F.map₂ (show x ⟶ y from f + g) = F.map₂ f + F.map₂ g := fun f g =>
    TensorCat.Suspension.regularHom_ext
      (MonoidalPreadditive.add_whiskerRight (Quiver.Hom.mop f) (Quiver.Hom.mop g))
  have hzero : ∀ x y : pt ⟶ pt, F.map₂ (show x ⟶ y from (0 : (x : B) ⟶ y)) = 0 := fun x y => by
    have h := hadd (x := x) (y := y) 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have key : SplitsThrough (F.map t) (mapMul F (monadMul Q.p)) S.pt := by
    refine splitsThrough_sum (familyDirectSum S) (s := fun _ => F.map p)
      (n := fun _ => mapMul F (monadMul P.p))
      (fun _ => splitsThrough_completion.{w, v, u} k B P) (fun j => F.map₂ (q' j))
      (fun j => F.map₂ (i' j)) (fun j => ?_) (fun j j' hj => ?_) ?_ fun j => ?_
    · exact (F.map₂_comp _ _).symm.trans ((congrArg F.map₂ (hself j)).trans (F.map₂_id _))
    · exact (F.map₂_comp _ _).symm.trans ((congrArg F.map₂ (hne j j' hj)).trans (hzero p p))
    · have h : ∀ j, F.map₂ (q' j) ≫ F.map₂ (i' j) = F.map₂ (show t ⟶ t from q j ≫ i j) :=
        fun j => (F.map₂_comp _ _).symm
      rw [Fintype.sum_bool] at hsum ⊢
      rw [h, h, ← hadd, hsum]
      exact F.map₂_id _
    · refine mapMul_comp_map₂ F (q' j) ((hmul j).trans ?_)
      exact (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _)).trans (Category.assoc _ _ _)
  exact SplitsThrough.nonempty_equivalence hf.isFiniteSemisimple
    (splitsThrough_completion.{w, v, u} k B Q) key

end ModuleCategories

end FurtherTheory.SignSquare
