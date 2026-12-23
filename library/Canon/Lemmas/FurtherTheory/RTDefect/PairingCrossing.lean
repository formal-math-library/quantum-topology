/-
Strands that cross a factor of the pairing of a symmetric Frobenius algebra.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.FrobeniusPairing

/-!
# Crossings at a pairing

The pairing of a symmetric Frobenius algebra does not change when one factor goes around the other
and makes a full turn.  So a strand that begins and ends at the two factors of the pairing
multiplies it by the average of the turns that are left over.

## Main results

* `FurtherTheory.RTDefect.sideTurn_pairing`: the turn that undoes going around a factor.
* `FurtherTheory.RTDefect.average_of_pairing`: a strand that does not change the pairing.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {A : B}

/-- A morphism passes a crossing. -/
theorem strandCrossing_naturality (g : A ⟶ A) (behind : Bool) :
    A ◁ g ≫ strandCrossing behind A A = strandCrossing behind A A ≫ g ▷ A := by
  cases behind
  exacts [BraidedCategory.braiding_naturality_right _ _,
    BraidedCategory.braiding_inv_naturality_right _ _]

/-- So does a morphism of the other strand. -/
theorem strandCrossing_naturality_left (g : A ⟶ A) (behind : Bool) :
    g ▷ A ≫ strandCrossing behind A A = strandCrossing behind A A ≫ A ◁ g := by
  cases behind
  exacts [BraidedCategory.braiding_naturality_left _ _,
    BraidedCategory.braiding_inv_naturality_left _ _]

/-- The turn that undoes going around a factor. -/
abbrev sideTurn (θ : 𝟭 B ≅ 𝟭 B) (behind : Bool) (A : B) : A ⟶ A :=
  if behind then θ.inv.app A else θ.hom.app A

/-- Multiplication of the unit from the right leaves the turns of the strand. -/
theorem one_regularAct [MonObj A] (θ : 𝟭 B ≅ 𝟭 B) (first : Bool) (t : A ⟶ A) :
    A ◁ η[A] ≫ t ▷ A ≫ regularAct θ first (-1) ⟨A⟩ =
      (ρ_ A).hom ≫ t ≫ if first then θ.inv.app A else 𝟙 A := by
  have h : A ◁ η[A] ≫ strandCrossing first A A ≫ μ[A] = (ρ_ A).hom := by
    cases first
    · change A ◁ η[A] ≫ (β_ A A).hom ≫ μ[A] = _
      rw [BraidedCategory.braiding_naturality_right_assoc, MonObj.one_mul, braiding_leftUnitor]
    · change A ◁ η[A] ≫ (β_ A A).inv ≫ μ[A] = _
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, MonObj.one_mul]
      simp
  have key (r : A ⟶ A) : A ◁ η[A] ≫ r ▷ A ≫ strandCrossing first A A ≫ μ[A] = (ρ_ A).hom ≫ r := by
    rw [whisker_exchange_assoc, h, rightUnitor_naturality]
  exact (congrArg _ (comp_whiskerRight_assoc _ _ _ _).symm).trans (key _)

variable [FrobeniusObj A]

/-- A symmetric pairing does not change when the first factor goes around the second with a turn. -/
theorem sideTurn_pairing {θ : 𝟭 B ≅ 𝟭 B}
    (h₁ : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
    (h₂ : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) (behind : Bool) :
    sideTurn θ behind A ▷ A ≫ strandCrossing behind A A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  cases behind
  · exact h₁
  · change θ.inv.app A ▷ A ≫ (β_ A A).inv ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]
    rw [← (Iso.eq_inv_comp _).2 h₂, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    exact (id_whiskerRight A A).symm ▸ Category.id_comp _

/-- Let a strand that starts at `s` be joined to the first factor of the pairing, go around it and
be joined to the second factor.  If this does not change the pairing, the turns `t` of the strand
that do not undo going around the factor have the average `1`. -/
theorem average_of_pairing {s : 𝟙_ B ⟶ A ⊗ A} {t u : A ⟶ A} {c : Bool} {a : A ⊗ A ⟶ A}
    (ha : A ◁ η[A] ≫ a = (ρ_ A).hom ≫ t ≫ u)
    (hu : u ▷ A ≫ strandCrossing c A A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
    (h : ((λ_ (A ⊗ A ⊗ 𝟙_ B)).inv ≫ s ▷ (A ⊗ A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ B)).hom ≫
        A ◁ ((α_ A A (A ⊗ 𝟙_ B)).inv ≫ μ[A] ▷ (A ⊗ 𝟙_ B)) ≫ (α_ A A (A ⊗ 𝟙_ B)).inv ≫
          strandCrossing c A A ▷ (A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
            A ◁ ((α_ A A (𝟙_ B)).inv ≫ a ▷ 𝟙_ B)) ≫ pairingWith (𝟙 A) = pairingWith (𝟙 A)) :
    s ≫ t ▷ A ≫ μ[A] = η[A] := by
  let j : A ⟶ A ⊗ A ⊗ 𝟙_ B := (ρ_ A).inv ≫ A ◁ (η[A] ≫ (ρ_ A).inv)
  let f : A ⟶ A ⊗ A := (λ_ A).inv ≫ s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ strandCrossing c A A
  have h₀ : j ≫ pairingWith (𝟙 A) = ε[A] := by
    calc _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A] ≫ ε[A] := by simp only [j, pairingWith]; monoidal
      _ = ε[A] := by rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  refine pairing_injective ((cancel_epi (λ_ A).inv).1 ?_)
  trans ε[A]
  · refine Eq.trans (Eq.symm ?_) ((congrArg (j ≫ ·) h).trans h₀)
    calc _ = (ρ_ A).inv ≫ (A ◁ (η[A] ≫ (ρ_ A).inv) ≫ f ▷ (A ⊗ 𝟙_ B)) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
          A ◁ ((α_ A A (𝟙_ B)).inv ≫ a ▷ 𝟙_ B) ≫ pairingWith (𝟙 A) := by
            simp only [j, f]; monoidal
      _ = f ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ a) ≫ μ[A] ≫ ε[A] := by
        rw [whisker_exchange]; simp only [pairingWith]; monoidal
      _ = (λ_ A).inv ≫ s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ (t ≫ u) ▷ A ≫ strandCrossing c A A ≫
          μ[A] ≫ ε[A] := by
        rw [ha, Iso.inv_hom_id_assoc, reassoc_of% strandCrossing_naturality_left]
        simp only [f, Category.assoc]
      _ = (λ_ A).inv ≫ s ▷ A ≫ (α_ A A A).hom ≫ (A ◁ μ[A] ≫ t ▷ A) ≫ μ[A] ≫ ε[A] := by
        rw [comp_whiskerRight_assoc, hu, Category.assoc]
      _ = (λ_ A).inv ≫ (s ≫ t ▷ A) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] ≫ ε[A] := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [← MonObj.mul_assoc_assoc]; monoidal
  · rw [MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The same for a strand that multiplies the first factor from the left and the second one from the
right after the turn `T`. -/
theorem average_of_regularAct {θ : 𝟭 B ≅ 𝟭 B}
    (hA : ∀ behind,
      sideTurn θ behind A ▷ A ≫ strandCrossing behind A A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
    {s : 𝟙_ B ⟶ A ⊗ A} {first c : Bool} {T t : 𝟭 B ⟶ 𝟭 B}
    (hT : T ≫ (if first then θ.inv else 𝟙 _) = t ≫ if c then θ.inv else θ.hom)
    (h : ((λ_ (A ⊗ A ⊗ 𝟙_ B)).inv ≫ s ▷ (A ⊗ A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ B)).hom ≫
        A ◁ ((α_ A A (A ⊗ 𝟙_ B)).inv ≫ μ[A] ▷ (A ⊗ 𝟙_ B)) ≫ T.app A ▷ (A ⊗ A ⊗ 𝟙_ B) ≫
          (α_ A A (A ⊗ 𝟙_ B)).inv ≫ strandCrossing c A A ▷ (A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
            A ◁ ((α_ A A (𝟙_ B)).inv ≫ regularAct θ first (-1) ⟨A⟩ ▷ 𝟙_ B)) ≫
          pairingWith (𝟙 A) = pairingWith (𝟙 A)) :
    s ≫ t.app A ▷ A ≫ μ[A] = η[A] := by
  have key (g : A ⟶ A) (a : A ⊗ A ⟶ A) : g ▷ (A ⊗ A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).inv ≫
      strandCrossing c A A ▷ (A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
        A ◁ ((α_ A A (𝟙_ B)).inv ≫ a ▷ 𝟙_ B) = (α_ A A (A ⊗ 𝟙_ B)).inv ≫
      strandCrossing c A A ▷ (A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
        A ◁ ((α_ A A (𝟙_ B)).inv ≫ (g ▷ A ≫ a) ▷ 𝟙_ B) := by
    calc _ = (α_ A A (A ⊗ 𝟙_ B)).inv ≫ (g ▷ A ≫ strandCrossing c A A) ▷ (A ⊗ 𝟙_ B) ≫
          (α_ A A (A ⊗ 𝟙_ B)).hom ≫ A ◁ ((α_ A A (𝟙_ B)).inv ≫ a ▷ 𝟙_ B) := by monoidal
      _ = _ := by rw [strandCrossing_naturality_left]; monoidal
  refine average_of_pairing (u := sideTurn θ c A) ?_ (hA c) (key (T.app A) _ ▸ h)
  refine (one_regularAct θ first _).trans (congrArg _ ?_)
  have h' := congrArg (fun f => f.app A) hT
  cases first <;> cases c <;> exact h'

end FurtherTheory.RTDefect
