import Canon.Lemmas.FurtherTheory.AGS.LoopUnit

/-!
# The loops of a gluing pattern generate its algebra

In the product of a gluing pattern an element of the first factors times one of the last factor is
their tensor product.  Hence a map of algebras out of the algebra of any pattern is determined by
the matrices of the loops.

## Main results

* `FurtherTheory.AGS.algebra_hom_ext`: maps of algebras that agree on the loops are equal.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

section Passing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T F : C} {ηT : 𝟙_ C ⟶ T}
  {μT : T ⊗ T ⟶ T} {ηF : 𝟙_ C ⟶ F} {μF : F ⊗ F ⟶ F} {τ : F ⊗ T ⟶ T ⊗ F}

/-- In the product along a passing map, an element of the first factor times one of the second is
their tensor product. -/
theorem incl_mul_incl (h : IsPassing ηT μT ηF μF τ) (hT : T ◁ ηT ≫ μT = (ρ_ T).hom)
    (hF : ηF ▷ F ≫ μF = (λ_ F).hom) :
    ((ρ_ T).inv ≫ T ◁ ηF ⊗ₘ (λ_ F).inv ≫ ηT ▷ F) ≫ passingMul μT μF τ = 𝟙 (T ⊗ F) := by
  calc
    _ = 𝟙 _ ⊗≫ T ◁ ηF ▷ F ⊗≫ T ◁ (F ◁ ηT ≫ τ) ▷ F ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
      simp only [passingMul, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ ηF ▷ F ⊗≫ (T ◁ ηT ≫ μT) ▷ (F ⊗ F) ⊗≫ T ◁ μF := by
      rw [h.one_right]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (ηF ▷ F ≫ μF) ⊗≫ 𝟙 _ := by
      rw [hT]; monoidal
    _ = _ := by rw [hF]; monoidal

end Passing

section Pattern

open GluingPattern

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps out of a tensor power that are multiplicative for the product along passing crossings are
equal as soon as they agree on every factor. -/
theorem tensorPow_hom_ext {F B : C} [MonObj B] {u : 𝟙_ C ⟶ F} {p : F ⊗ F ⟶ F}
    (hη : u ▷ F ≫ p = (λ_ F).hom) (hη' : F ◁ u ≫ p = (ρ_ F).hom)
    (hμ : p ▷ F ≫ p = (α_ F F F).hom ≫ F ◁ p ≫ p) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing u p u p (c i j)) →
      (∀ i j l, i < j → j < l → l < k → IsBraided (c i j) (c i l) (c j l)) →
      ∀ f f' : tensorPow F k ⟶ B, tensorPowUnit u k ≫ f = η[B] → tensorPowUnit u k ≫ f' = η[B] →
        tensorPowMul (fun _ => p) c k ≫ f = (f ⊗ₘ f) ≫ μ[B] →
        tensorPowMul (fun _ => p) c k ≫ f' = (f' ⊗ₘ f') ≫ μ[B] →
        (∀ i, factorIncl u k i ≫ f = factorIncl u k i ≫ f') → f = f'
  | 0, _, _, f, f', h1, h1', _, _, _ => by
    rw [← Category.id_comp f, ← Category.id_comp f']
    exact h1.trans h1'.symm
  | k + 1, hc, hb, f, f', h1, h1', hm, hm', h => by
    have hc' := fun i j hij hj => hc i j hij (Nat.lt_succ_of_lt hj)
    have hb' := fun i j l hij hjl hl => hb i j l hij hjl (Nat.lt_succ_of_lt hl)
    obtain ⟨-, hT, -⟩ := tensorPowMul_laws hη hη' hμ c k hc' hb'
    have hp := isPassing_passAcross c k k (fun i hi => hc i k hi (Nat.lt_succ_self k))
      fun i l hil hl => hb i l k hil hl (Nat.lt_succ_self k)
    let a : tensorPow F k ⟶ tensorPow F (k + 1) := (ρ_ _).inv ≫ tensorPow F k ◁ u
    let b : F ⟶ tensorPow F (k + 1) := (λ_ F).inv ≫ tensorPowUnit u k ▷ F
    have hab : (a ⊗ₘ b) ≫ tensorPowMul (fun _ => p) c (k + 1) = 𝟙 _ := incl_mul_incl hp hT hη
    have haa : (a ⊗ₘ a) ≫ tensorPowMul (fun _ => p) c (k + 1) =
        tensorPowMul (fun _ => p) c k ≫ a := passingMul_left hp hη
    have hb1 : b ≫ f = b ≫ f' := by
      simpa only [factorIncl, Fin.lastCases_last] using h (Fin.last k)
    have hincl : ∀ {X : C} (j : X ⟶ tensorPow F k), j ≫ a = (ρ_ X).inv ≫ (j ⊗ₘ u) := fun j => by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality,
        Category.assoc]
      rfl
    have ha1 : tensorPowUnit u k ≫ a = tensorPowUnit u (k + 1) := by
      rw [hincl, ← unitors_inv_equal]
      rfl
    have key : ∀ g : tensorPow F (k + 1) ⟶ B,
        tensorPowMul (fun _ => p) c (k + 1) ≫ g = (g ⊗ₘ g) ≫ μ[B] →
        g = (a ≫ g ⊗ₘ b ≫ g) ≫ μ[B] := fun g hg => by
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← hg, ← Category.assoc, hab]
      exact (Category.id_comp g).symm
    have ha : a ≫ f = a ≫ f' := by
      refine tensorPow_hom_ext hη hη' hμ c k hc' hb' _ _ ?_ ?_ ?_ ?_ fun i => ?_
      · rw [← Category.assoc, ha1, h1]
      · rw [← Category.assoc, ha1, h1']
      · rw [← Category.assoc, ← haa, Category.assoc, hm, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
      · rw [← Category.assoc, ← haa, Category.assoc, hm', ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
      · have hi := h i.castSucc
        simp only [factorIncl, Fin.lastCases_castSucc] at hi
        rw [← Category.assoc, ← Category.assoc, hincl]
        exact hi
    rw [key f hm, key f' hm', ha, hb1]

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ}

/-- **The loops generate the algebra of a gluing pattern**: maps of algebras that agree on the
matrices of the loops are equal. -/
theorem algebra_hom_ext [RightRigidCategory C] (P : GluingPattern n) (F : CoendAlgebra C) {B : C}
    [MonObj B] {f f' : (GluingPattern.algebra P F).X ⟶ B} [IsMonHom f] [IsMonHom f']
    (h : ∀ i V, generator P F i V ≫ f = generator P F i V ≫ f') : f = f' := by
  refine tensorPow_hom_ext F.one_mul F.mul_one F.mul_assoc
    (P.crossing F.linkedCrossing F.nestedCrossing) n
    (fun i j hij hj => isPassing_crossing F P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    (fun i j l hij hjl hl => isBraided_crossing F P (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne]) (by simp [Fin.ext_iff, (hij.trans hjl).ne])
      (by simp [Fin.ext_iff, hjl.ne])) f f' (IsMonHom.one_hom f) (IsMonHom.one_hom f')
    (IsMonHom.mul_hom f) (IsMonHom.mul_hom f') fun i => F.hom_ext fun V d => ?_
  have hd := @CoendAlgebra.dinatural C _ _ _ F V V (RightRigidCategory.rightDual V) d (𝟙 V)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hd
  rw [← hd, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans (h i V)).trans (Category.assoc _ _ _)

end Pattern

end FurtherTheory.AGS
