/-
A map out of the algebra of a gluing pattern as a product of maps out of its factors.
-/
import Canon.Lemmas.FurtherTheory.AGS.GeneratorExt

/-!
# Maps of algebras out of a tensor power as products of their restrictions to the factors

On a tensor power of an algebra whose factors multiply past each other by crossings, a
multiplicative map is the product of its restrictions to the factors, in their order.

## Main results

* `FurtherTheory.AGS.exists_hom_init`
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory GluingPattern MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F B : C} [MonObj B] {e : 𝟙_ C ⟶ F}
  {p : F ⊗ F ⟶ F}

/-- A multiplicative map on the `k + 1`-st tensor power is the product of a multiplicative map on
the `k`-th and its restriction to the last factor. -/
theorem exists_hom_init (hη : e ▷ F ≫ p = (λ_ F).hom) (hη' : F ◁ e ≫ p = (ρ_ F).hom)
    (hμ : p ▷ F ≫ p = (α_ F F F).hom ≫ F ◁ p ≫ p) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k : ℕ)
    (hc : ∀ i j, i < j → j < k + 1 → IsPassing e p e p (c i j))
    (hb : ∀ i j l, i < j → j < l → l < k + 1 → IsBraided (c i j) (c i l) (c j l))
    (f : tensorPow F (k + 1) ⟶ B) (h : tensorPowUnit e (k + 1) ≫ f = η[B])
    (hm : tensorPowMul (fun _ => p) c (k + 1) ≫ f = (f ⊗ₘ f) ≫ μ[B]) :
    ∃ f' : tensorPow F k ⟶ B, tensorPowUnit e k ≫ f' = η[B] ∧
      tensorPowMul (fun _ => p) c k ≫ f' = (f' ⊗ₘ f') ≫ μ[B] ∧
      (∀ i, factorIncl e k i ≫ f' = factorIncl e (k + 1) i.castSucc ≫ f) ∧
      f = (f' ⊗ₘ factorIncl e (k + 1) (Fin.last k) ≫ f) ≫ μ[B] := by
  have hc' := fun i j hij hj => hc i j hij (Nat.lt_succ_of_lt hj)
  have hb' := fun i j l hij hjl hl => hb i j l hij hjl (Nat.lt_succ_of_lt hl)
  obtain ⟨-, hT, -⟩ := tensorPowMul_laws hη hη' hμ c k hc' hb'
  have hp := isPassing_passAcross c k k (fun i hi => hc i k hi (Nat.lt_succ_self k))
    fun i l hil hl => hb i l k hil hl (Nat.lt_succ_self k)
  let a : tensorPow F k ⟶ tensorPow F (k + 1) := (ρ_ _).inv ≫ tensorPow F k ◁ e
  have hincl {X : C} (j : X ⟶ tensorPow F k) : j ≫ a = (ρ_ X).inv ≫ (j ⊗ₘ e) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality,
      Category.assoc]
    rfl
  refine ⟨a ≫ f, ?_, ?_, fun i => ?_, ?_⟩
  · rw [← Category.assoc, hincl, ← unitors_inv_equal]
    exact h
  · have ha : (a ⊗ₘ a) ≫ tensorPowMul (fun _ => p) c (k + 1) = tensorPowMul (fun _ => p) c k ≫ a :=
      passingMul_left hp hη
    rw [← Category.assoc, ← ha, Category.assoc, hm, ← Category.assoc, tensorHom_comp_tensorHom]
  · rw [← Category.assoc, hincl]
    simp only [factorIncl, Fin.lastCases_castSucc]
    rfl
  · rw [← tensorHom_comp_tensorHom, Category.assoc, ← hm, ← Category.assoc]
    refine (Category.id_comp f).symm.trans (congrArg (· ≫ f) ?_)
    simp only [factorIncl, Fin.lastCases_last]
    exact (incl_mul_incl hp hT hη).symm

end FurtherTheory.AGS
