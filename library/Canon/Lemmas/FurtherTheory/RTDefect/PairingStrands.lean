/-
Strands of a symmetric Frobenius algebra at its pairing and its copairing.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.PairingCrossing
import Canon.Lemmas.FurtherTheory.RTDefect.StrandEnds

/-!
# Strands at a pairing

For a symmetric Frobenius algebra in a braided category with a twist, a strand beside the pairing or
the copairing may be joined to either factor, from the left to the one and from the right to the
other.  If it has to go once around a factor, it makes a full turn.

## Main results

* `FurtherTheory.RTDefect.passAlong_copairing_iff`, `FurtherTheory.RTDefect.passAlong_pairing_iff`:
  both ends of a piece of wall give the same exactly when the endomorphism commutes with the
  multiplication on that side.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {A : B}
  [FrobeniusObj A]

omit [FrobeniusObj A] in
/-- A strand joined to the first of two factors. -/
theorem passAlong_zero (behind : Bool) (c : 𝟙_ B ⟶ A ⊗ A) (m : A ⊗ A ⟶ A) :
    A ◁ (c ≫ A ◁ (ρ_ A).inv) ≫ passAlong behind (fun _ : Fin 2 => A) 0 m =
      (A ◁ c ≫ (α_ A A A).inv ≫ m ▷ A) ≫ A ◁ (ρ_ A).inv := by
  change A ◁ (c ≫ A ◁ (ρ_ A).inv) ≫ (α_ A A (A ⊗ 𝟙_ B)).inv ≫ m ▷ (A ⊗ 𝟙_ B) = _
  monoidal

omit [FrobeniusObj A] in
/-- A strand joined to the second of two factors. -/
theorem passAlong_one (behind : Bool) (c : 𝟙_ B ⟶ A ⊗ A) (m : A ⊗ A ⟶ A) :
    A ◁ (c ≫ A ◁ (ρ_ A).inv) ≫ passAlong behind (fun _ : Fin 2 => A) 1 m =
      (A ◁ c ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ m) ≫
        A ◁ (ρ_ A).inv := by
  change A ◁ (c ≫ A ◁ (ρ_ A).inv) ≫ (α_ A A (A ⊗ 𝟙_ B)).inv ≫
    strandCrossing behind A A ▷ (A ⊗ 𝟙_ B) ≫ (α_ A A (A ⊗ 𝟙_ B)).hom ≫
      A ◁ ((α_ A A (𝟙_ B)).inv ≫ m ▷ 𝟙_ B) = _
  monoidal

/-- At a positive end the algebra multiplies from the left, without a turn. -/
theorem strandTurn_regularAct_pos (θ : 𝟭 B ≅ 𝟭 B) (behind r : Bool) (i i' : ℕ) :
    strandTurn θ behind 1 r r i i' A ▷ A ≫ regularAct θ behind 1 ⟨A⟩ = μ[A] := by
  simp [strandTurn, regularAct]

/-- At a negative end it multiplies from the right, after a turn at one of the two places. -/
theorem strandTurn_regularAct_neg (θ : 𝟭 B ≅ 𝟭 B) (behind r : Bool) (i i' : ℕ) :
    strandTurn θ behind (-1) r r i i' A ▷ A ≫ regularAct θ behind (-1) ⟨A⟩ =
      (if i' < i ↔ r = true then 𝟙 A else sideTurn θ behind A) ▷ A ≫
        strandCrossing behind A A ≫ μ[A] := by
  by_cases h : i' < i <;> cases behind <;> cases r <;> simp [strandTurn, regularAct, sideTurn, h]

variable {θ : 𝟭 B ≅ 𝟭 B}
  (hA : ∀ behind, sideTurn θ behind A ▷ A ≫ strandCrossing behind A A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
include hA

/-- With an endomorphism on the first factor of the copairing, both ends of a piece of wall give the
same exactly when it commutes with the multiplication on that side. -/
theorem passAlong_copairing_iff (g : A ⟶ A) (behind : Bool) (s : ℤˣ) :
    A ◁ copairingWith g ≫ passAlong behind (fun _ : Fin 2 => A) 0
        (strandTurn θ behind s true true 0 1 A ▷ A ≫ regularAct θ behind s ⟨A⟩) =
      A ◁ copairingWith g ≫ passAlong behind (fun _ : Fin 2 => A) 1
        (strandTurn θ behind (-s) true true 1 0 A ▷ A ≫ regularAct θ behind (-s) ⟨A⟩) ↔
      if s = 1 then A ◁ g ≫ μ[A] = μ[A] ≫ g else g ▷ A ≫ μ[A] = μ[A] ≫ g := by
  have h₀ (m : A ⊗ A ⟶ A) : A ◁ (η[A] ≫ Δ[A] ≫ g ▷ A) ≫ (α_ A A A).inv ≫ m ▷ A =
      A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (A ◁ g ≫ m) ▷ A := by monoidal
  have h₁ (m : A ⊗ A ⟶ A) : A ◁ (η[A] ≫ Δ[A] ≫ g ▷ A) ≫ (α_ A A A).inv ≫
      strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ m =
        (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫
          (α_ A A A).hom ≫ A ◁ m) ≫ g ▷ A := by
    calc _ = A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (A ◁ g ≫ strandCrossing behind A A) ▷ A ≫
          (α_ A A A).hom ≫ A ◁ m := by monoidal
      _ = A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫
          g ▷ (A ⊗ A) ≫ A ◁ m := by rw [strandCrossing_naturality]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have h₂ {m m' : A ⊗ A ⟶ A} : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ m ▷ A =
      (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ m' ▷ A) ≫ g ▷ A ↔ m = m' ≫ g := by
    simp only [Category.assoc, ← comp_whiskerRight]
    exact ⟨copairing_injective, fun h => by rw [h]⟩
  rw [passAlong_zero, passAlong_one]
  refine (cancel_mono (A ◁ (ρ_ A).inv)).trans ?_
  rw [h₀, h₁]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [strandTurn_regularAct_pos, strandTurn_regularAct_neg, if_pos (by decide), id_whiskerRight,
      Category.id_comp, if_pos rfl]
    have h : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
        A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (strandCrossing behind A A ≫ μ[A]) := by
      cases behind
      exacts [copairing_slide, @copairing_slide _ _ _ _ _ (reverseBraiding B)]
    rw [← h]
    exact h₂
  · rw [neg_neg, strandTurn_regularAct_pos, strandTurn_regularAct_neg, if_neg (by decide),
      if_neg (by decide)]
    have h : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫
        (sideTurn θ behind A ▷ A ≫ strandCrossing behind A A ≫ μ[A]) ▷ A =
        A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫
          A ◁ μ[A] := by
      cases behind
      exacts [copairing_rotate (hA false),
        @copairing_rotate _ _ _ _ _ (reverseBraiding B) _ (hA true)]
    rw [← h]
    refine h₂.trans ?_
    have : IsIso (sideTurn θ behind A) := by unfold sideTurn; split <;> infer_instance
    have : IsIso (strandCrossing behind A A) := by unfold strandCrossing; split <;> infer_instance
    rw [whisker_exchange_assoc, reassoc_of% (strandCrossing_naturality g behind)]
    simp only [Category.assoc, cancel_epi]

/-- With an endomorphism before the first factor of the pairing, both ends of a piece of wall give
the same exactly when it commutes with the multiplication on that side. -/
theorem passAlong_pairing_iff (g : A ⟶ A) (behind : Bool) (s : ℤˣ) :
    passAlong behind (fun _ : Fin 2 => A) 0
        (strandTurn θ behind s false false 0 1 A ▷ A ≫ regularAct θ behind s ⟨A⟩) ≫ pairingWith g =
      passAlong behind (fun _ : Fin 2 => A) 1
        (strandTurn θ behind (-s) false false 1 0 A ▷ A ≫ regularAct θ behind (-s) ⟨A⟩) ≫
          pairingWith g ↔
      if s = 1 then A ◁ g ≫ μ[A] = μ[A] ≫ g else g ▷ A ≫ μ[A] = μ[A] ≫ g := by
  have h₀ (m : A ⊗ A ⟶ A) : passAlong behind (fun _ : Fin 2 => A) 0 m ≫ pairingWith g =
      A ◁ A ◁ (ρ_ A).hom ≫ (α_ A A A).inv ≫ (m ≫ g) ▷ A ≫ μ[A] ≫ ε[A] := by
    change ((α_ A A (A ⊗ 𝟙_ B)).inv ≫ m ▷ (A ⊗ 𝟙_ B)) ≫ A ◁ (ρ_ A).hom ≫ g ▷ A ≫ μ[A] ≫ ε[A] = _
    rw [Category.assoc, ← whisker_exchange_assoc]
    monoidal
  have h₁ (m : A ⊗ A ⟶ A) : passAlong behind (fun _ : Fin 2 => A) 1 m ≫ pairingWith g =
      A ◁ A ◁ (ρ_ A).hom ≫ (α_ A A A).inv ≫ (A ◁ g ≫ strandCrossing behind A A) ▷ A ≫
        (α_ A A A).hom ≫ A ◁ m ≫ μ[A] ≫ ε[A] := by
    change ((α_ A A (A ⊗ 𝟙_ B)).inv ≫ strandCrossing behind A A ▷ (A ⊗ 𝟙_ B) ≫
      (α_ A A (A ⊗ 𝟙_ B)).hom ≫ A ◁ ((α_ A A (𝟙_ B)).inv ≫ m ▷ 𝟙_ B)) ≫ A ◁ (ρ_ A).hom ≫ g ▷ A ≫
        μ[A] ≫ ε[A] = _
    calc _ = A ◁ A ◁ (ρ_ A).hom ≫ (α_ A A A).inv ≫ strandCrossing behind A A ▷ A ≫
          (α_ A A A).hom ≫ (A ◁ m ≫ g ▷ A) ≫ μ[A] ≫ ε[A] := by monoidal
      _ = _ := by rw [whisker_exchange, strandCrossing_naturality]; monoidal
  have h₂ {m m' : A ⊗ A ⟶ A} : A ◁ A ◁ (ρ_ A).hom ≫ (α_ A A A).inv ≫ m ▷ A ≫ μ[A] ≫ ε[A] =
      A ◁ A ◁ (ρ_ A).hom ≫ (α_ A A A).inv ≫ m' ▷ A ≫ μ[A] ≫ ε[A] ↔ m = m' := by
    rw [cancel_epi, cancel_epi]
    exact ⟨pairing_injective, fun h => by rw [h]⟩
  rw [h₀, h₁]
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h : μ[A] ▷ A ≫ μ[A] ≫ ε[A] = strandCrossing behind A A ▷ A ≫ (α_ A A A).hom ≫
        A ◁ (sideTurn θ behind A ▷ A ≫ strandCrossing behind A A ≫ μ[A]) ≫ μ[A] ≫ ε[A] := by
      cases behind
      exacts [(cancel_epi _).1 (pairing_rotate (hA false)),
        (cancel_epi _).1 (@pairing_rotate _ _ _ _ _ (reverseBraiding B) _ (hA true))]
    rw [strandTurn_regularAct_pos, strandTurn_regularAct_neg, if_neg (by decide), if_pos rfl,
      comp_whiskerRight_assoc (A ◁ g), ← h, ← comp_whiskerRight_assoc]
    exact h₂.trans eq_comm
  · have : IsIso (strandCrossing behind A A) := by unfold strandCrossing; split <;> infer_instance
    rw [neg_neg, strandTurn_regularAct_pos, strandTurn_regularAct_neg, if_pos (by decide),
      id_whiskerRight, Category.id_comp, if_neg (by decide), ← MonObj.mul_assoc_assoc,
      ← comp_whiskerRight_assoc]
    refine h₂.trans ?_
    rw [strandCrossing_naturality]
    simp only [Category.assoc, cancel_epi]
    exact eq_comm

end FurtherTheory.RTDefect
