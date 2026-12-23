import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.Lemmas.Bimod.PointAction
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The delooping of a fusion category is not idempotent complete

A central point of a split monad is the unit of the monad with an endomorphism of the identity
1-morphism of the splitting object inserted. In the delooping of a monoidal category whose unit
has only scalars as endomorphisms such a point is a multiple of the unit. The algebra `𝟙 ⊞ 𝟙` is
separable and has two central idempotent points that are no such multiples, so it is a separable
monad of the delooping that does not split.

## Main results

* `HigherFusion.exists_central_point_eq`: central points of split monads.
* `HigherFusion.not_separableMonadsSplit_singleObj`: the delooping of a linear monoidal category
  with scalar endomorphisms of a nonzero unit has a separable monad that does not split.
* `HigherFusion.not_isEquivalence_inclusion_singleObj`: so its inclusion into the idempotent
  completion is no equivalence.
* `HigherFusion.not_separableMonadsSplit_of_isFusion`: in particular for fusion categories.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

section Central

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {p : a ⟶ a} [MonObj p] {l : a ⟶ b}
  {r : b ⟶ a}

/-- A point of a split monad that commutes with the monad is the unit with an endomorphism of the
identity of the splitting object inserted. -/
theorem exists_central_point_eq (S : MonadSplitting p l r) {s : 𝟙 b ⟶ r ≫ l}
    (hs : s ≫ S.adj.counit = 𝟙 (𝟙 b)) (e : 𝟙 a ⟶ p)
    (he : (λ_ p).inv ≫ e ▷ p ≫ monadMul p = (ρ_ p).inv ≫ p ◁ e ≫ monadMul p) :
    ∃ z : 𝟙 b ⟶ 𝟙 b,
      e = S.adj.unit ≫ l ◁ ((λ_ r).inv ≫ z ▷ r ≫ (λ_ r).hom) ≫ S.ψ.hom := by
  let eh : 𝟙 a ⟶ l ≫ r := e ≫ S.ψ.inv
  have he_eq : eh ≫ S.ψ.hom = e := by simp [eh]
  let u : l ⟶ l := (λ_ l).inv ≫ eh ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom
  let v : r ⟶ r := (ρ_ r).inv ≫ r ◁ eh ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom
  have hmul : adjunctionMul S.adj ≫ S.ψ.hom =
      S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p := by
    simpa [adjunctionMul] using S.mul_ψ
  have huv : u ▷ r = l ◁ v := by
    have hL : (λ_ (l ≫ r)).inv ≫ eh ▷ (l ≫ r) ≫ adjunctionMul S.adj =
        S.ψ.hom ≫ ((λ_ p).inv ≫ e ▷ p ≫ monadMul p) ≫ S.ψ.inv := by
      rw [← cancel_mono S.ψ.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hmul]
      rw [← comp_whiskerRight_assoc eh, he_eq, leftUnitor_inv_naturality_assoc,
        whisker_exchange_assoc]
    have hR : (ρ_ (l ≫ r)).inv ≫ (l ≫ r) ◁ eh ≫ adjunctionMul S.adj =
        S.ψ.hom ≫ ((ρ_ p).inv ≫ p ◁ e ≫ monadMul p) ≫ S.ψ.inv := by
      rw [← cancel_mono S.ψ.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hmul]
      rw [whisker_exchange_assoc S.ψ.hom, ← Bicategory.whiskerLeft_comp_assoc p eh, he_eq,
        rightUnitor_inv_naturality_assoc]
    calc u ▷ r = (λ_ (l ≫ r)).inv ≫ eh ▷ (l ≫ r) ≫ adjunctionMul S.adj := by
          simp only [u, adjunctionMul]; bicategory
      _ = (ρ_ (l ≫ r)).inv ≫ (l ≫ r) ◁ eh ≫ adjunctionMul S.adj := by rw [hL, hR, he]
      _ = l ◁ v := by simp only [v, adjunctionMul]; bicategory
  let z : 𝟙 b ⟶ 𝟙 b := s ≫ v ▷ l ≫ S.adj.counit
  have hu : u = (ρ_ l).inv ≫ l ◁ z ≫ (ρ_ l).hom := by
    calc u = 𝟙 _ ⊗≫ (u ▷ 𝟙 b ≫ l ◁ (s ≫ S.adj.counit)) ⊗≫ 𝟙 _ := by
          rw [hs]; bicategory
      _ = 𝟙 _ ⊗≫ (l ◁ s ≫ u ▷ (r ≫ l) ≫ l ◁ S.adj.counit) ⊗≫ 𝟙 _ := by
          rw [Bicategory.whiskerLeft_comp, ← whisker_exchange_assoc]
      _ = 𝟙 _ ⊗≫ l ◁ s ⊗≫ (u ▷ r) ▷ l ⊗≫ l ◁ S.adj.counit ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [huv]; simp only [z]; bicategory
  refine ⟨z, ?_⟩
  have heh : eh = S.adj.unit ≫ u ▷ r := by
    calc eh = eh ≫ (ρ_ (l ≫ r)).inv ≫ (ρ_ (l ≫ r)).hom := by simp
      _ = eh ≫ (ρ_ (l ≫ r)).inv ≫ (l ≫ r) ◁ S.adj.unit ≫ adjunctionMul S.adj := by
          rw [adjunctionMul_one]
      _ = S.adj.unit ≫ (λ_ (l ≫ r)).inv ≫ eh ▷ (l ≫ r) ≫ adjunctionMul S.adj := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            leftUnitor_inv_naturality_assoc, unitors_inv_equal]
      _ = _ := by simp only [u, adjunctionMul]; bicategory
  rw [← he_eq, heh, hu]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  bicategory

end Central

section Delooping

open Limits MonoidalCategory
open scoped MonObj

variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C]

/-- The algebra of two orthogonal idempotents on the sum of two copies of the unit object. -/
noncomputable def twoPointMul :
    (⨁ fun _ : Fin 2 => 𝟙_ C) ⊗ (⨁ fun _ : Fin 2 => 𝟙_ C) ⟶ ⨁ fun _ : Fin 2 => 𝟙_ C :=
  ∑ i, (biproduct.π (fun _ : Fin 2 => 𝟙_ C) i ⊗ₘ biproduct.π (fun _ : Fin 2 => 𝟙_ C) i) ≫ (MonoidalCategoryStruct.leftUnitor (𝟙_ C)).hom ≫
    biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i

/-- The two points multiply as orthogonal idempotents. -/
theorem point_tensor_point_twoPointMul (i j : Fin 2) :
    (biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i ⊗ₘ biproduct.ι (fun _ : Fin 2 => 𝟙_ C) j) ≫ twoPointMul C =
      if i = j then (MonoidalCategoryStruct.leftUnitor (𝟙_ C)).hom ≫ biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i else 0 := by
  unfold twoPointMul
  rw [Preadditive.comp_sum]
  fin_cases i <;> fin_cases j <;> simp [tensorHom_comp_tensorHom_assoc]

/-- The sum of two copies of the unit object as an algebra. -/
noncomputable def twoPointAlgebra : Mon C where
  X := ⨁ fun _ : Fin 2 => 𝟙_ C
  mon :=
    { one := ∑ i, biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i
      mul := twoPointMul C
      one_mul := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        refine (cancel_epi (MonoidalCategoryStruct.leftUnitor _).inv).1 ?_
        rw [Iso.inv_hom_id, Preadditive.comp_sum]
        refine Bimod.hom_ext_of_points biproduct.total fun j => ?_
        rw [Category.comp_id, Preadditive.comp_sum]
        exact (Finset.sum_congr rfl fun i _ =>
          Bimod.comp_leftPoint_mul (point_tensor_point_twoPointMul C) j i).trans (by simp)
      mul_one := by
        rw [whiskerLeft_sum, Preadditive.sum_comp]
        refine (cancel_epi (MonoidalCategoryStruct.rightUnitor _).inv).1 ?_
        rw [Iso.inv_hom_id, Preadditive.comp_sum]
        refine Bimod.hom_ext_of_points biproduct.total fun j => ?_
        rw [Category.comp_id, Preadditive.comp_sum]
        exact (Finset.sum_congr rfl fun i _ =>
          Bimod.comp_rightPoint_mul (point_tensor_point_twoPointMul C) j i).trans (by simp)
      mul_assoc := by
        unfold twoPointMul
        simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        fin_cases i <;> fin_cases j <;>
          simp [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
        all_goals monoidal }

/-- The sum of two copies of the unit object is a separable algebra. -/
theorem exists_twoPointSection :
    ∃ s : (twoPointAlgebra C).X ⟶ (twoPointAlgebra C).X ⊗ (twoPointAlgebra C).X,
      s ≫ μ[(twoPointAlgebra C).X] = 𝟙 _ ∧
      _ ◁ s ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫ μ[(twoPointAlgebra C).X] ▷ _ =
        μ[(twoPointAlgebra C).X] ≫ s ∧
      s ▷ _ ≫ (MonoidalCategoryStruct.associator _ _ _).hom ≫ _ ◁ μ[(twoPointAlgebra C).X] =
        μ[(twoPointAlgebra C).X] ≫ s := by
  let s : (⨁ fun _ : Fin 2 => 𝟙_ C) ⟶ (⨁ fun _ : Fin 2 => 𝟙_ C) ⊗ (⨁ fun _ : Fin 2 => 𝟙_ C) :=
    biproduct.desc fun i => (MonoidalCategoryStruct.leftUnitor (𝟙_ C)).inv ≫
      (biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i ⊗ₘ biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i)
  have hs : ∀ j, biproduct.ι (fun _ : Fin 2 => 𝟙_ C) j ≫ s =
      (MonoidalCategoryStruct.leftUnitor (𝟙_ C)).inv ≫ (biproduct.ι (fun _ : Fin 2 => 𝟙_ C) j ⊗ₘ biproduct.ι (fun _ : Fin 2 => 𝟙_ C) j) :=
    fun j => biproduct.ι_desc _ j
  exact ⟨s, Bimod.diagonal_comp_mul biproduct.total (point_tensor_point_twoPointMul C) hs,
    Bimod.whiskerLeft_diagonal_comp biproduct.total (point_tensor_point_twoPointMul C) hs,
    Bimod.diagonal_whiskerRight_comp biproduct.total (point_tensor_point_twoPointMul C) hs⟩

variable {k}

/-- **A delooping is not idempotent complete.** If every endomorphism of the unit object is a
scalar and the identity of the unit is not zero, some separable monad of the delooping does not
split. -/
theorem not_separableMonadsSplit_singleObj
    (hend : ∀ z : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, z = c • 𝟙 (𝟙_ C)) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ SeparableMonadsSplit (MonoidalSingleObj C) := by
  intro h
  let A := twoPointAlgebra C
  let o : MonoidalSingleObj C := MonoidalSingleObj.star C
  let p : o ⟶ o := A.X
  let one' := η[A.X]
  let mul' := μ[A.X]
  have one_mul' := MonObj.one_mul A.X
  have mul_one' := MonObj.mul_one A.X
  have mul_assoc' := MonObj.mul_assoc A.X
  let i : @MonObj (o ⟶ o) (instCategoryEndMonoidal o) (instMonoidalCategoryHom o) p :=
    @MonObj.mk (o ⟶ o) (instCategoryEndMonoidal o) (instMonoidalCategoryHom o) p one' mul'
      one_mul' mul_one' mul_assoc'
  obtain ⟨s₀, h₁, h₂, h₃⟩ := exists_twoPointSection C
  obtain ⟨b, l, r, S, ⟨⟨se⟩⟩⟩ := @h o p i ⟨s₀, h₂.symm, h₃.symm, h₁⟩
  let e : 𝟙 o ⟶ p := biproduct.ι (fun _ : Fin 2 => 𝟙_ C) 0
  have he : (Bicategory.leftUnitor p).inv ≫ Bicategory.whiskerRight e p ≫ monadMul p =
      (Bicategory.rightUnitor p).inv ≫ Bicategory.whiskerLeft p e ≫ monadMul p :=
    Bimod.leftPoint_mul_eq_rightPoint_mul biproduct.total (point_tensor_point_twoPointMul C) 0
  obtain ⟨z, hz⟩ := exists_central_point_eq S se.id e he
  obtain ⟨c, hc⟩ := hend z
  let e' : 𝟙_ C ⟶ A.X := biproduct.ι (fun _ : Fin 2 => 𝟙_ C) 0
  have hz' : e' = c • η[A.X] := by
    let l' : C := l
    let r' : C := r
    let u' : 𝟙_ C ⟶ l' ⊗ r' := S.adj.unit
    let ψ' : l' ⊗ r' ⟶ A.X := S.ψ.hom
    let z' : 𝟙_ C ⟶ 𝟙_ C := z
    have h₀ : u' ≫ ψ' = η[A.X] := S.unit_ψ
    have hz₁ : z' = c • 𝟙 (𝟙_ C) := hc
    have h' : e' = u' ≫ MonoidalCategoryStruct.whiskerLeft l'
        ((MonoidalCategoryStruct.leftUnitor r').inv ≫
          MonoidalCategoryStruct.whiskerRight z' r' ≫
            (MonoidalCategoryStruct.leftUnitor r').hom) ≫ ψ' := hz
    rw [h', hz₁, ← h₀]
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  have hz'' : biproduct.ι (fun _ : Fin 2 => 𝟙_ C) 0 =
      c • ∑ i, biproduct.ι (fun _ : Fin 2 => 𝟙_ C) i := hz'
  have h0 := congrArg (· ≫ biproduct.π (fun _ : Fin 2 => 𝟙_ C) 0) hz''
  have h1 := congrArg (· ≫ biproduct.π (fun _ : Fin 2 => 𝟙_ C) 1) hz''
  simp [Fin.sum_univ_two] at h0 h1
  exact hne (h0.trans h1.symm)

/-- The inclusion of such a delooping into its idempotent completion is not an equivalence. -/
theorem not_isEquivalence_inclusion_singleObj
    [∀ a b : MonoidalSingleObj C, CategoryTheory.IsIdempotentComplete (a ⟶ b)]
    (hend : ∀ z : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, z = c • 𝟙 (𝟙_ C)) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ (IdempotentCompletion.inclusion (MonoidalSingleObj C)).IsEquivalence := fun h =>
  not_separableMonadsSplit_singleObj C hend hne (separableMonadsSplit_of_isEquivalence_inclusion h)

omit [HasFiniteBiproducts C] in
/-- The delooping of a fusion category has a separable monad that does not split. -/
theorem not_separableMonadsSplit_of_isFusion (k : Type w) [Field k] [Linear k C]
    [MonoidalLinear k C] [hC : TensorCat.IsFusion k C] :
    ¬ SeparableMonadsSplit (MonoidalSingleObj C) := by
  have hA : TensorCat.IsLocallyFinite k C := inferInstance
  obtain ⟨_, rfl⟩ := hA.abelian
  have hb := hC.unit_end
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine not_separableMonadsSplit_singleObj (k := k) C (fun z => ?_) fun h0 => ?_
  · obtain ⟨c, hc⟩ := hb.2 z
    exact ⟨c, hc.symm⟩
  · exact one_ne_zero (hb.1 (a₁ := (1 : k)) (a₂ := 0) (by
      rw [map_one, map_zero]; exact h0))

omit [HasFiniteBiproducts C] in
/-- The inclusion of the delooping of a fusion category into its idempotent completion is not an
equivalence. -/
theorem not_isEquivalence_inclusion_of_isFusion (k : Type w) [Field k] [Linear k C]
    [MonoidalLinear k C] [TensorCat.IsFusion k C]
    [∀ a b : MonoidalSingleObj C, CategoryTheory.IsIdempotentComplete (a ⟶ b)] :
    ¬ (IdempotentCompletion.inclusion (MonoidalSingleObj C)).IsEquivalence := fun h =>
  not_separableMonadsSplit_of_isFusion C k (separableMonadsSplit_of_isEquivalence_inclusion h)

end Delooping

end HigherFusion
