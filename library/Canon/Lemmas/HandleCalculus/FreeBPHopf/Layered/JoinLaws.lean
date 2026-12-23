/-
The identities of joined chords of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.DoublingLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Square
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Joins

/-!
# Joining three chords, and joined chords flipped or closed

In the normal form of a joining the turn of a joined chord cancels the turn back before it, so two
joinings are one product of three factors.  A joined chord flips as the product turns back, or,
with the other chord over, after two exchanges, which put the product between the legs of the
copairing.

## Main results

* `RibbonData.merge_flip_left`, `merge_flip_right`.
* `RibbonData.merge_assoc_right_left`, `merge_assoc_left_right`.
* `RibbonData.merge_close_same`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X]

/-- Four factors multiplied from the left are multiplied from the right. -/
theorem mul_mul_mul_left : (μ[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X] =
    𝟙 _ ⊗≫ X ◁ (X ◁ μ[X] ≫ μ[X]) ≫ μ[X] := by
  calc _ = 𝟙 _ ⊗≫ (X ◁ μ[X]) ▷ X ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        conv_lhs => arg 1; rw [MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) ≫ μ[X] := by
        conv_lhs => rw [MonObj.mul_assoc]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- A chord crossed away from one of its ends keeps this end. -/
theorem relabel_keep {k q : ℕ} {u : Chord} (hu : Has u q) (h : q ≠ k) (h' : q ≠ k + 1) :
    u ≠ (k, k + 1) ∧ Has (relabel k u) q ∧ ((relabel k u).1 = q ↔ u.1 = q) ∧
      ((relabel k u).2 = q ↔ u.2 = q) := by
  refine ⟨?_, (has_relabel_of_ne u h h').2 hu, ?_, ?_⟩
  · rintro rfl
    simp only [Has] at hu
    omega
  all_goals rw [relabel, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne h h']

namespace RibbonData

variable (K : RibbonData X)

/-- A joining whose product a further joining turns again from the left. -/
theorem turnBack_cancel_left (p q r : X ⟶ X) (t : Bool) :
    (α_ X X X).inv ≫ ((p ⊗ₘ q) ≫ μ[X] ≫ K.turnBack t) ▷ X ≫ (K.turn t ⊗ₘ r) ≫ μ[X] =
      (p ⊗ₘ (q ⊗ₘ r)) ≫ X ◁ μ[X] ≫ μ[X] := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
    Category.assoc, K.turnBack_turn, Category.comp_id, ← Category.comp_id r,
    ← tensorHom_comp_tensorHom_assoc, tensorHom_id, ← associator_inv_naturality_assoc,
    MonObj.mul_assoc, Iso.inv_hom_id_assoc, Category.comp_id]

/-- A joining whose product a further joining turns again from the right. -/
theorem turnBack_cancel_right (p q r : X ⟶ X) (t : Bool) :
    X ◁ ((q ⊗ₘ r) ≫ μ[X] ≫ K.turnBack t) ≫ (p ⊗ₘ K.turn t) ≫ μ[X] =
      (p ⊗ₘ (q ⊗ₘ r)) ≫ X ◁ μ[X] ≫ μ[X] := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
    Category.assoc, K.turnBack_turn, Category.comp_id, ← Category.comp_id p,
    ← tensorHom_comp_tensorHom_assoc, id_tensorHom, Category.comp_id]

/-- Joining three chords, the middle one the right one at `i`. -/
theorem merge_assoc_right_left {i j : ℕ} {a b e : Chord} (hab : IsPair a b) (hae : IsPair a e)
    (hbe : IsPair b e) (hij : i + 2 ≤ j) (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b j)
    (he : Has e (j + 1)) :
    (α_ X X X).inv ≫ K.mergeMap i a b ▷ X ≫ K.mergeMap j (joinChord i a b) e =
      X ◁ K.mergeMap j b e ≫ K.mergeMap i a (joinChord j b e) := by
  have f₁ : farEnd b (i + 1) = j := farEnd_eq hb hb' (by omega)
  have f₂ : farEnd b j = i + 1 := farEnd_eq hb' hb (by omega)
  have hJ : Has (joinChord i a b) j := f₁ ▸ (has_joinChord i a b).2
  have hJ' : Has (joinChord j b e) (i + 1) := f₂ ▸ (has_joinChord j b e).1
  have g₁ := (farEnd_join hab ha hb).2
  have g₂ := (farEnd_join hbe hb' he).1
  rw [f₁] at g₁
  rw [f₂] at g₂
  obtain ⟨-, -, n₁, n₂, -⟩ := OpsData.farEnd_spec hab ha hb
  obtain ⟨-, -, m₁, -, m₂⟩ := OpsData.farEnd_spec hbe hb' he
  rw [K.mergeMap_eq hab ha hb, K.mergeMap_eq hbe hb' he,
    K.mergeMap_eq (isPair_join hab ha hb hae hbe) hJ he,
    K.mergeMap_eq (isPair_join hbe hb' he hab.symm hae.symm).symm ha hJ', g₁, g₂, f₂, f₁,
    show decide ((joinChord i a b).1 = j) = decide (j < farEnd a i) from
      decide_eq_decide.2 (by simp only [joinChord, f₁]; omega),
    show decide ((joinChord j b e).2 = i + 1) = decide (farEnd e (j + 1) < i + 1) from
      decide_eq_decide.2 (by simp only [joinChord, f₂]; omega),
    show decide (b.2 = i + 1) = decide (b.1 = j) from
      decide_eq_decide.2 (by obtain ⟨-, lb, -⟩ := hab; unfold Has at hb hb'; omega),
    reassoc_of% (K.turnBack_cancel_left), reassoc_of% (K.turnBack_cancel_right)]

/-- Joining three chords, the middle one the left one at `i`. -/
theorem merge_assoc_left_right {i j : ℕ} {a b c : Chord} (hab : IsPair a b) (hca : IsPair c a)
    (hcb : IsPair c b) (hij : i + 2 ≤ j) (ha : Has a i) (hb : Has b (i + 1)) (hc : Has c j)
    (ha' : Has a (j + 1)) :
    X ◁ K.mergeMap i a b ≫ K.mergeMap j c (joinChord i a b) =
      (α_ X X X).inv ≫ K.mergeMap j c a ▷ X ≫ K.mergeMap i (joinChord j c a) b := by
  have f₁ : farEnd a i = j + 1 := farEnd_eq ha ha' (by omega)
  have f₂ : farEnd a (j + 1) = i := farEnd_eq ha' ha (by omega)
  have hJ : Has (joinChord i a b) (j + 1) := f₁ ▸ (has_joinChord i a b).1
  have hJ' : Has (joinChord j c a) i := f₂ ▸ (has_joinChord j c a).2
  have g₁ := (farEnd_join hab ha hb).1
  have g₂ := (farEnd_join hca hc ha').2
  rw [f₁] at g₁
  rw [f₂] at g₂
  obtain ⟨-, -, n₁, n₂, -⟩ := OpsData.farEnd_spec hab ha hb
  obtain ⟨-, -, m₁, -, m₂⟩ := OpsData.farEnd_spec hca hc ha'
  rw [K.mergeMap_eq hab ha hb, K.mergeMap_eq hca hc ha',
    K.mergeMap_eq (isPair_join hab ha hb hca.symm hcb.symm).symm hc hJ,
    K.mergeMap_eq (isPair_join hca hc ha' hcb hab) hJ' hb, g₁, g₂, f₂, f₁,
    show decide ((joinChord i a b).2 = j + 1) = decide (farEnd b (i + 1) < j + 1) from
      decide_eq_decide.2 (by simp only [joinChord, f₁]; omega),
    show decide ((joinChord j c a).1 = i) = decide (i < farEnd c j) from
      decide_eq_decide.2 (by simp only [joinChord, f₂]; omega),
    show decide (a.1 = i) = decide (a.2 = j + 1) from
      decide_eq_decide.2 (by obtain ⟨la, -, -⟩ := hab; unfold Has at ha ha'; omega),
    reassoc_of% (K.turnBack_cancel_left), reassoc_of% (K.turnBack_cancel_right)]

/-- Two chords joined at `i` and crossed at `k`, the one at `i` over. -/
theorem merge_flip_left {o : Bool} {i k : ℕ} {a b : Chord} (hab : IsPair a b)
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (ha : Has a i) (hb : Has b (i + 1)) (ha' : Has a (upper o k))
    (hb' : Has b (lower o k)) :
    K.mergeMap i a b ≫ K.flipMap o = K.mergeMap i (relabel k a) (relabel k b) := by
  have hne : upper o k ≠ i ∧ lower o k ≠ i + 1 := by
    simp only [upper, lower]
    cases o <;> simp <;> omega
  have f₁ : farEnd a i = upper o k := farEnd_eq ha ha' hne.1.symm
  have f₂ : farEnd b (i + 1) = lower o k := farEnd_eq hb hb' hne.2.symm
  obtain ⟨hak, hAi, hA₁, -⟩ := relabel_keep (k := k) ha (by omega) (by omega)
  obtain ⟨hbk, hBi, -, hB₂⟩ := relabel_keep (k := k) hb (by omega) (by omega)
  have hA : Has (relabel k a) i ∧ Has (relabel k a) (lower o k) := by
    refine ⟨hAi, ?_⟩
    cases o <;> simpa [upper, lower, has_relabel_left, has_relabel_right] using ha'
  have hB : Has (relabel k b) (i + 1) ∧ Has (relabel k b) (upper o k) := by
    refine ⟨hBi, ?_⟩
    cases o <;> simpa [upper, lower, has_relabel_left, has_relabel_right] using hb'
  have hp : IsPair (relabel k a) (relabel k b) ∧ ((relabel k a).1 = i ↔ a.1 = i) ∧
      ((relabel k b).2 = i + 1 ↔ b.2 = i + 1) :=
    ⟨isPair_relabel hab hak hbk, hA₁, hB₂⟩
  have hne' : i ≠ lower o k ∧ i + 1 ≠ upper o k := by
    simp only [upper, lower]
    cases o <;> simp <;> omega
  rw [K.mergeMap_eq hab ha hb, K.mergeMap_eq hp.1 hA.1 hB.1, farEnd_eq hA.1 hA.2 hne'.1,
    farEnd_eq hB.1 hB.2 hne'.2, f₁, f₂, decide_eq_decide.2 hp.2.1, decide_eq_decide.2 hp.2.2,
    Category.assoc, Category.assoc]
  congr 2
  cases o
  · simp only [upper, lower, Bool.false_eq_true, if_false, turnBack]
    rw [decide_eq_true (Nat.lt_succ_self k), decide_eq_false (by omega)]
    exact K.flipMap_not true
  · simp only [upper, lower, if_true, turnBack]
    rw [decide_eq_false (by omega), decide_eq_true (Nat.lt_succ_self k)]
    exact Category.id_comp _

/-- The flip of the upper sense, twice. -/
theorem flipMap_true_twice : K.flipMap true ≫ K.flipMap true =
    𝒮[X] ≫ 𝒮[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  simp [flipMap, reassoc_of% K.ribbonInv_antipode]

/-- The inverse copairing turned, through the antipode on the first leg. -/
theorem wInv_braiding_antipode_left : (K.wInv ≫ (β_ X X).hom) ≫ 𝒮[X] ▷ X = K.w := by
  rw [← K.w_antiInv, Category.assoc, ← comp_whiskerRight, K.antiInv_antipode, id_whiskerRight,
    Category.comp_id]

/-- The inverse copairing turned, through the antipode on the second leg. -/
theorem wInv_braiding_antipode_right : (K.wInv ≫ (β_ X X).hom) ≫ X ◁ 𝒮[X] = K.w := by
  conv_rhs => rw [← K.w_reversal]
  rw [wInv, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_left,
    tensorHom_def', Category.assoc]

/-- A right multiplication by the inverse copairing before a turned product. -/
theorem rightMul_antipode_mul :
    rightMul (K.wInv ≫ (β_ X X).hom) ≫ 𝒮[X] ▷ X ≫ μ[X] =
      𝒮[X] ▷ X ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true := by
  set u := K.wInv ≫ (β_ X X).hom with hu
  have n := BraidedCategory.braiding_naturality_left μ[X] X
  rw [BraidedCategory.braiding_tensor_left_hom] at n
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  rw [K.flipMap_true_twice, ← K.mul_between, ← K.wInv_braiding_antipode_left, ← hu]
  simp only [rightMul, MonObj.tensorObj.mul_def, tensorμ, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ u ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        (X ◁ μ[X] ≫ 𝒮[X] ▷ X) ≫ μ[X] := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ u ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [whisker_exchange, ← HopfObj.mul_antipode]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ u ⊗≫ (X ◁ (β_ X X).hom ≫ 𝒮[X] ▷ (X ⊗ X)) ▷ X ⊗≫
        X ◁ 𝒮[X] ▷ (X ⊗ X) ⊗≫ ((β_ X X).hom ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ u ≫ (𝒮[X] ▷ X) ▷ (X ⊗ X)) ⊗≫
        X ◁ ((β_ X X).hom ≫ 𝒮[X] ▷ X) ▷ X ⊗≫
        ((β_ X X).hom ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ 𝒮[X] ▷ X ⊗≫ (X ⊗ X) ◁ (u ≫ 𝒮[X] ▷ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (β_ X X).hom ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [whisker_exchange, ← BraidedCategory.braiding_naturality_right]
        monoidal
    _ = 𝟙 _ ⊗≫ 𝒮[X] ▷ X ⊗≫ (X ⊗ X) ◁ (u ≫ 𝒮[X] ▷ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (β_ X X).hom ▷ (X ⊗ X) ⊗≫ ((μ[X] ▷ X ≫ μ[X]) ▷ X) ≫ μ[X] := by
        rw [m]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        symm
        calc _ = 𝟙 _ ⊗≫ 𝒮[X] ▷ X ⊗≫ (μ[X] ▷ 𝟙_ C ≫ X ◁ (u ≫ 𝒮[X] ▷ X)) ⊗≫
              ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X] := by monoidal
          _ = 𝟙 _ ⊗≫ 𝒮[X] ▷ X ⊗≫ (X ⊗ X) ◁ (u ≫ 𝒮[X] ▷ X) ⊗≫
              (μ[X] ▷ X ≫ (β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X] := by
              rw [← whisker_exchange]
              monoidal
          _ = _ := by
              rw [reassoc_of% n]
              monoidal

/-- An action of the inverse copairing before a product through the antipode. -/
theorem elemAct_antipode_mul :
    elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] ≫ X ◁ 𝒮[X] ≫ μ[X] =
      X ◁ 𝒮[X] ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true := by
  set u := K.wInv ≫ (β_ X X).hom with hu
  have n := BraidedCategory.braiding_naturality_right X μ[X]
  rw [BraidedCategory.braiding_tensor_right_hom] at n
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  rw [K.flipMap_true_twice, ← K.mul_between']
  have e := insert_left_braiding K.w X
  have he : (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).inv ≫ μ[X]) ▷ X ≫ μ[X] =
      𝟙 _ ⊗≫ K.w ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ μ[X]) ⊗≫ μ[X] := by
    symm
    calc _ = ((λ_ X).inv ≫ K.w ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom) ≫
          (X ◁ μ[X] ≫ μ[X]) := by monoidal
      _ = _ := by
          rw [e, m]
          monoidal
  rw [he, ← K.wInv_braiding_antipode_right, ← hu]
  simp only [elemAct, pairAct, tensorμ]
  calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X]) ≫ μ[X] := by
        rw [← HopfObj.mul_antipode, tensorHom_def μ[X] μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ ((β_ X X).hom ≫ X ◁ 𝒮[X]) ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ (X ◁ 𝒮[X])) ⊗≫ X ◁ ((β_ X X).hom ≫ μ[X]) ≫ μ[X] := by
        rw [tensorHom_def 𝒮[X] 𝒮[X]]
        calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝒮[X] ▷ X)) ⊗≫
              X ◁ (X ◁ 𝒮[X]) ⊗≫ X ◁ ((β_ X X).hom ≫ μ[X]) ≫ μ[X] := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ (u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫
        (X ◁ (β_ X X).hom ▷ X ≫ X ◁ ((X ⊗ X) ◁ 𝒮[X])) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ ((β_ X X).hom ≫ μ[X]) ≫ μ[X] := by
        rw [← whisker_exchange, ← BraidedCategory.braiding_naturality_left]
        monoidal
    _ = 𝟙 _ ⊗≫ ((u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (X ◁ 𝒮[X])) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ ((β_ X X).hom ≫ μ[X]) ≫ μ[X] := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ 𝒮[X] ⊗≫ (u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).hom) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ 𝒮[X] ⊗≫ (u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (X ◁ (β_ X X).hom) ⊗≫ (μ[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X] := by
        rw [← whisker_exchange, m]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ 𝒮[X] ⊗≫ (u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (X ◁ (β_ X X).hom) ⊗≫ X ◁ (X ◁ μ[X] ≫ μ[X]) ≫ μ[X] := by
        rw [mul_mul_mul_left]
        monoidal
    _ = _ := by
        symm
        calc _ = 𝟙 _ ⊗≫ X ◁ 𝒮[X] ⊗≫ (𝟙_ C ◁ μ[X] ≫ (u ≫ X ◁ 𝒮[X]) ▷ X) ⊗≫
              X ◁ ((β_ X X).hom ≫ μ[X]) ≫ μ[X] := by monoidal
          _ = 𝟙 _ ⊗≫ X ◁ 𝒮[X] ⊗≫ (u ≫ X ◁ 𝒮[X]) ▷ (X ⊗ X) ⊗≫
              X ◁ (X ◁ μ[X] ≫ (β_ X X).hom ≫ μ[X]) ≫ μ[X] := by
              rw [whisker_exchange]
              monoidal
          _ = _ := by
              rw [reassoc_of% n, MonObj.mul_assoc]
              monoidal

/-- The two crossings of chords joined at their left ends, before the joining. -/
theorem wind_rightAct_flip :
    wind K.w (rightAct X) ≫ K.flipMap false ▷ X ≫ μ[X] =
      K.flipMap false ▷ X ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true := by
  have hq : K.flipMap false ▷ X ≫ μ[X] ≫ K.flipMap true =
      (β_ X X).hom ≫ 𝒮[X] ▷ X ≫ μ[X] := by
    rw [K.flip_mul_left_back, antipode_braiding_mul]
  have hw : wind K.w (rightAct X) ≫ (β_ X X).hom =
      (β_ X X).hom ≫ rightMul (K.wInv ≫ (β_ X X).hom) := by
    rw [← K.cross_rightAct, cross, Category.assoc, Iso.hom_inv_id_assoc]
  have h := congrArg (· ≫ K.flipMap false)
    (show wind K.w (rightAct X) ≫ K.flipMap false ▷ X ≫ μ[X] ≫ K.flipMap true =
      K.flipMap false ▷ X ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true ≫ K.flipMap true by
    rw [hq, reassoc_of% hw, K.rightMul_antipode_mul, ← reassoc_of% hq])
  simpa only [Category.assoc, show K.flipMap true ≫ K.flipMap false = 𝟙 X from
    K.flipMap_not true, Category.comp_id] using h

/-- The two crossings of chords joined at their right ends, before the joining. -/
theorem elemAct_flip :
    (β_ X X).hom ≫ elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] ≫ (β_ X X).inv ≫
        X ◁ K.flipMap false ≫ μ[X] =
      X ◁ K.flipMap false ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true := by
  have h := congrArg (· ≫ K.flipMap false)
    (show (β_ X X).hom ≫ elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] ≫ (β_ X X).inv ≫
        X ◁ K.flipMap false ≫ μ[X] ≫ K.flipMap true =
      X ◁ K.flipMap false ≫ μ[X] ≫ K.flipMap true ≫ K.flipMap true ≫ K.flipMap true by
    rw [K.flip_mul_right_back, rightAct, Iso.inv_hom_id_assoc, K.elemAct_antipode_mul,
      reassoc_of% K.flip_mul_right_back]
    simp [rightAct])
  simpa only [Category.assoc, show K.flipMap true ≫ K.flipMap false = 𝟙 X from
    K.flipMap_not true, Category.comp_id] using h

/-- Two inverse crossings past the algebra and the adjoint module, in either order. -/
theorem crossInv_adjoint_crossInv_mul :
    K.crossInv (adjointAct X) ≫ K.crossInv μ[X] =
      elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] := by
  have h : K.cross (adjointAct X) ≫ K.cross μ[X] ≫
      elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] = 𝟙 _ := by
    rw [reassoc_of% K.cross_adjoint_cross, elemAct_elemAct IsModule.mul IsModule.mul,
      K.wInv_braiding_mul_w, elemAct_one IsModule.mul IsModule.mul]
  have comm : K.cross μ[X] ≫ K.cross (adjointAct X) =
      K.cross (adjointAct X) ≫ K.cross μ[X] := by
    rw [K.cross_adjoint, Category.assoc, ← reassoc_of% K.rightMul_cross]
  calc _ = (K.crossInv (adjointAct X) ≫ K.crossInv μ[X]) ≫
        (K.cross (adjointAct X) ≫ K.cross μ[X] ≫
          elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X]) := by rw [h, Category.comp_id]
    _ = _ := by
        rw [← reassoc_of% comm]
        simp [reassoc_of% (K.crossInv_cross (IsModule.mul (X := X))),
          reassoc_of% (K.crossInv_cross (IsModule.adjoint (X := X)))]

/-- Two chords joined at `i` and crossed at `k`, the one at `i + 1` over. -/
theorem merge_flip_right_over {i k : ℕ} {a b : Chord} (hab : IsPair a b)
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b k)
    (ha' : Has a (k + 1)) :
    K.mergeMap i a b ≫ K.flipMap true = K.exch a b ≫ K.exch (relabel k b) (relabel k a) ≫
      K.mergeMap i (relabel k a) (relabel k b) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, -⟩ := id hab
  simp only [Has] at ha hb ha' hb' la lb
  rcases hik with hik | hik
  · obtain rfl : a₁ = i := by omega
    obtain rfl : a₂ = k + 1 := by omega
    obtain rfl : b₁ = a₁ + 1 := by omega
    obtain rfl : b₂ = k := by omega
    have r₁ : relabel b₂ (a₁, b₂ + 1) = (a₁, b₂) := by
      simp only [relabel, swap_succ_apply, Prod.mk.injEq]
      constructor <;> split_ifs <;> omega
    have r₂ : relabel b₂ (a₁ + 1, b₂) = (a₁ + 1, b₂ + 1) := by
      simp only [relabel, swap_succ_apply, Prod.mk.injEq]
      constructor <;> split_ifs <;> omega
    rw [r₁, r₂, K.exch_of_lt (by simp), K.exch_of_gt (by
        constructor <;> simp [ChordApart] <;> omega) (by simp),
      prefixAct_both (by simp only; omega) (by simp),
      prefixAct_left (by simp only; omega) (by simp)]
    simp only [mergeMap, if_true, show ¬ b₂ + 1 < b₂ by omega, if_false,
      show b₂ < b₂ + 1 by omega, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← K.flip_mul_left, adjointAct, K.wind_compAct, Category.assoc,
      ← Category.assoc (wind K.w μ[X]), wind_wind IsModule.mul, K.w_wInv, wind_one IsModule.mul,
      Category.id_comp, K.wind_rightAct_flip, ← reassoc_of% K.flip_mul_left_back]
  · obtain rfl : a₂ = i := by omega
    obtain rfl : a₁ = k + 1 := by omega
    obtain rfl : b₂ = a₂ + 1 := by omega
    obtain rfl : b₁ = k := by omega
    have r₁ : relabel b₁ (b₁ + 1, a₂) = (b₁, a₂) := by
      simp only [relabel, swap_succ_apply, Prod.mk.injEq]
      constructor <;> split_ifs <;> omega
    have r₂ : relabel b₁ (b₁, a₂ + 1) = (b₁ + 1, a₂ + 1) := by
      simp only [relabel, swap_succ_apply, Prod.mk.injEq]
      constructor <;> split_ifs <;> omega
    have hp : IsPair (b₁ + 1, a₂ + 1) (b₁, a₂) := by
      constructor <;> simp [ChordApart] <;> omega
    rw [r₁, r₂, K.exch_of_gt hab (by simp), K.exch_of_gt hp (by simp),
      prefixAct_both (by simp only; omega) (by simp),
      prefixAct_left (by simp only; omega) (by simp)]
    simp only [mergeMap, show ¬ b₁ + 1 = a₂ by omega, show ¬ b₁ = a₂ + 1 by omega,
      show ¬ b₁ + 1 < b₁ by omega, show ¬ b₁ = a₂ by omega,
      show ¬ b₁ + 1 = a₂ + 1 by omega, if_false, show b₁ < b₁ + 1 by omega, if_true,
      Category.assoc]
    rw [← K.flip_mul_right, ← K.flip_mul_right_back, Category.assoc, Category.assoc,
      ← K.elemAct_flip, ← K.crossInv_adjoint_crossInv_mul]
    simp [crossInv]

/-- Two chords joined at `i` and crossed at `k`, the one at `i + 1` over. -/
theorem merge_flip_right {o : Bool} {i k : ℕ} {a b : Chord} (hab : IsPair a b)
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b (upper o k))
    (ha' : Has a (lower o k)) :
    K.mergeMap i a b ≫ K.flipMap o = K.exch a b ≫ K.exch (relabel k b) (relabel k a) ≫
      K.mergeMap i (relabel k a) (relabel k b) := by
  cases o
  · -- the lower sense undoes the upper one of the crossed chords
    simp only [upper, lower, Bool.false_eq_true, if_false] at hb' ha'
    obtain ⟨hak, hA, -⟩ := relabel_keep (k := k) ha (by omega) (by omega)
    obtain ⟨hbk, hB, -⟩ := relabel_keep (k := k) hb (by omega) (by omega)
    have hp := isPair_relabel hab hak hbk
    have hB' : Has (relabel k b) k := (has_relabel_left k b).2 hb'
    have hA' : Has (relabel k a) (k + 1) := (has_relabel_right k a).2 ha'
    have h := K.merge_flip_right_over hp hik hA hB hB' hA'
    rw [relabel_relabel, relabel_relabel] at h
    have h' := congrArg (· ≫ K.flipMap false) h
    simp only [Category.assoc, show K.flipMap true ≫ K.flipMap false = 𝟙 X from
      K.flipMap_not true, Category.comp_id] at h'
    rw [h', reassoc_of% (K.exch_exch hp.symm), reassoc_of% (K.exch_exch hab)]
  · exact K.merge_flip_right_over hab hik ha hb hb' ha'

/-- Two chords joined into a closed one, the same chord on the left twice. -/
theorem merge_close_same {i j : ℕ} {a b : Chord} (hab : IsPair a b) (hij : i + 2 ≤ j)
    (ha : Has a i) (hb : Has b (i + 1)) (ha' : Has a j) (hb' : Has b (j + 1)) :
    K.mergeMap i a b ≫ K.lam = K.mergeMap j a b ≫ K.lam := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, -⟩ := hab
  simp only [Has] at ha hb ha' hb' la lb
  obtain rfl : a₁ = i := by omega
  obtain rfl : a₂ = j := by omega
  obtain rfl : b₁ = a₁ + 1 := by omega
  obtain rfl : b₂ = a₂ + 1 := by omega
  simp only [mergeMap, if_true, show a₂ < a₂ + 1 by omega, show ¬ a₁ = a₂ by omega,
    show ¬ a₁ + 1 = a₂ + 1 by omega, show a₁ < a₁ + 1 by omega, if_false]
  have hl : μ[X] ≫ K.lam = (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] ≫ K.lam := by
    rw [← reassoc_of% (HopfObj.mul_antipode X), K.antipode_lam]
  simp only [Category.assoc]
  rw [← reassoc_of% K.flip_mul_left, ← reassoc_of% K.flip_mul_right, K.mul_lam]
  conv_rhs => rw [← K.mul_lam, hl]
  simp only [rightAct, flipMap, cond_false, Category.assoc]
  rw [← comp_whiskerRight_assoc, Category.assoc, K.antiInv_antipode, Category.comp_id,
    BraidedCategory.braiding_naturality_left_assoc, ← id_tensorHom X (K.ribbon.hom ≫ K.antiInv),
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc, K.antiInv_antipode,
    Category.comp_id, BraidedCategory.braiding_naturality_assoc, tensorHom_def', Category.assoc,
    reassoc_of% K.ribbon_mul, ← MonoidalCategory.whiskerLeft_comp_assoc, K.ribbon_antipode,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% K.mul_ribbon]

end RibbonData

end HandleCalculus.FreeBP
