/-
The associativity of joinings through an exchange.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinUnits
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Joins

/-!
# Joining three chords, one of them twice at one side

In lowest-first order both sides are composites of linear maps, so they are compared on three
units.  The exchanged units are the unit pair, the copairing or its inverse.

## Main results

* `RibbonData.merge_assoc_left`: one chord on the left twice.
* `RibbonData.merge_assoc_right`: one chord on the right twice.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The half twist of three factors carries an exchanged last pair to an exchanged first pair. -/
theorem halfTwist_exch (S : X ⊗ X ⟶ X ⊗ X) :
    X ◁ ((β_ X X).hom ≫ S ≫ (β_ X X).inv) ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom ≫
        X ◁ (β_ X X).hom =
      (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom ≫ X ◁ (β_ X X).hom ≫ frontTwo S := by
  have n := BraidedCategory.braiding_naturality_right X S
  simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc] at n
  simp only [BraidedCategory.braiding_tensor_left_hom, frontTwo, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  congr 1
  have e := congrArg (· ≫ (α_ X X X).hom) n
  simpa using e

/-- Two joinings in lowest-first order. -/
theorem halfTwist_join (m m' : X ⊗ X ⟶ X) :
    (α_ X X X).inv ≫ m ▷ X ≫ m' =
      (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom ≫ X ◁ (β_ X X).hom ≫ X ◁ ((β_ X X).inv ≫ m) ≫
        (β_ X X).inv ≫ m' := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc]

/-- The half twist of three factors carries an exchanged first pair to an exchanged last pair. -/
theorem halfTwist_exch' (S : X ⊗ X ⟶ X ⊗ X) :
    frontTwo ((β_ X X).hom ≫ S ≫ (β_ X X).inv) ≫ X ◁ (β_ X X).hom ≫
        (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom =
      X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ X ◁ S := by
  have yb : X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom =
      frontTwo (β_ X X).hom ≫ X ◁ (β_ X X).hom ≫ frontTwo (β_ X X).hom := by
    have e := BraidedCategory.yang_baxter X X X
    simp only [frontTwo, BraidedCategory.braiding_tensor_right_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact e.symm
  have n := BraidedCategory.braiding_naturality_left S X
  simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc] at n
  rw [yb, reassoc_of% yb]
  simp only [frontTwo, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc]
  rw [n]

/-- Two joinings in lowest-first order, the second one acting on the first pair. -/
theorem halfTwist_join' (m m' : X ⊗ X ⟶ X) :
    X ◁ m ≫ m' = X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ (α_ X X X).inv ≫
      ((β_ X X).inv ≫ m) ▷ X ≫ (β_ X X).inv ≫ m' := by
  rw [Iso.hom_inv_id_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
    Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]

variable [HopfObj X]

namespace RibbonData

variable (K : RibbonData X)

/-- Two joinings, lower first, the second joined chord lower. -/
theorem mergeRight_linear {i j : ℕ} {a b e : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) (hje : IsPair (joinChord i a b) e) (hj : Has (joinChord i a b) j)
    (he : Has e (j + 1)) {p : ℕ} (hp : p ≠ i ∧ p ≠ j) :
    IsLinear (tensorAct (prefixAct X p e) (tensorAct (prefixAct X p b) (prefixAct X p a)))
      (prefixAct X p (joinChord j (joinChord i a b) e))
      (X ◁ ((β_ X X).inv ≫ K.mergeMap i a b) ≫ (β_ X X).inv ≫
        K.mergeMap j (joinChord i a b) e) := by
  rw [← id_tensorHom]
  exact ((IsLinear.id _).tensor (K.merge_linear_of_ne hab ha hb hp.1)).comp
    (K.merge_linear_of_ne hje hj he hp.2)

/-- Two joinings after an exchange of the lower two. -/
theorem mergeSwap_linear {i j : ℕ} {a b e : Chord} (hbe : IsPair b e) (hae : IsPair a e)
    (ha : Has a j) (he : Has e (j + 1)) (hjb : IsPair (joinChord j a e) b)
    (hi : Has (joinChord j a e) i) (hb : Has b (i + 1)) {p : ℕ} (hp : p ≠ i ∧ p ≠ j) :
    IsLinear (tensorAct (prefixAct X p e) (tensorAct (prefixAct X p b) (prefixAct X p a)))
      (prefixAct X p (joinChord i (joinChord j a e) b))
      (frontTwo (K.swap e b) ≫ X ◁ ((β_ X X).inv ≫ K.mergeMap j a e) ≫ (β_ X X).inv ≫
        K.mergeMap i (joinChord j a e) b) := by
  refine IsLinear.comp (b := tensorAct (prefixAct X p b)
    (tensorAct (prefixAct X p e) (prefixAct X p a))) ?_ ?_
  · refine (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
      (IsLinear.comp ?_ associator_linear)
    rw [← tensorHom_id]
    exact (K.swap_linear hbe.symm p).tensor (IsLinear.id _)
  · rw [← id_tensorHom]
    exact ((IsLinear.id _).tensor (K.merge_linear_of_ne hae ha he hp.2)).comp
      (K.merge_linear_of_ne hjb hi hb hp.1)

/-- Both sides of the law for one chord on the left twice agree once they agree on units. -/
theorem merge_assoc_left_of_units {i j : ℕ} {a b e : Chord} (hab : IsPair a b) (hae : IsPair a e)
    (hbe : IsPair b e) (hij : i < j) (hai : Has a i) (hb : Has b (i + 1)) (haj : Has a j)
    (he : Has e (j + 1))
    (hext : ∀ {T : ℕ → (X ⊗ X ⟶ X)} {f g : X ⊗ (X ⊗ X) ⟶ X},
      (∀ p, p ≠ i ∧ p ≠ j → IsLinear
        (tensorAct (prefixAct X p e) (tensorAct (prefixAct X p b) (prefixAct X p a))) (T p) f) →
      (∀ p, p ≠ i ∧ p ≠ j → IsLinear
        (tensorAct (prefixAct X p e) (tensorAct (prefixAct X p b) (prefixAct X p a))) (T p) g) →
      (T = fun p => prefixAct X p (joinChord j (joinChord i a b) e)) →
      η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) ≫ f =
        η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) ≫ g → f = g)
    (hval : η[X] ≫ unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap i a b ≫
          unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap j (joinChord i a b) e =
      η[X] ≫ unitNext X X ≫ K.swap e b ≫
          X ◁ (nextUnit X X ≫ (β_ X X).inv ≫ K.mergeMap j a e) ≫
            (β_ X X).inv ≫ K.mergeMap i (joinChord j a e) b) :
    (α_ X X X).inv ≫ K.mergeMap i a b ▷ X ≫ K.mergeMap j (joinChord i a b) e =
      X ◁ K.exch b e ≫ (α_ X X X).inv ≫ K.mergeMap j a e ▷ X ≫
        K.mergeMap i (joinChord j a e) b := by
  rw [halfTwist_join, halfTwist_join, exch, reassoc_of% (halfTwist_exch (K.swap e b))]
  congr 1
  congr 1
  congr 1
  have fj : farEnd a i = j := farEnd_eq hai haj hij.ne
  have fi : farEnd a j = i := farEnd_eq haj hai hij.ne'
  have r : joinChord j (joinChord i a b) e = joinChord i (joinChord j a e) b := by
    have e₁ : farEnd (joinChord i a b) j = farEnd b (i + 1) := fj ▸ (farEnd_join hab hai hb).1
    have e₂ : farEnd (joinChord j a e) i = farEnd e (j + 1) := fi ▸ (farEnd_join hae haj he).1
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂, min_comm, max_comm]
  refine hext (T := fun p => prefixAct X p (joinChord j (joinChord i a b) e))
    (fun p hp => K.mergeRight_linear hab hai hb (isPair_join hab hai hb hae hbe)
      (fj ▸ (has_joinChord i a b).1) he hp)
    (fun p hp => by
      rw [r]
      exact K.mergeSwap_linear hbe hae haj he (isPair_join hae haj he hab hbe.symm)
        (fi ▸ (has_joinChord j a e).1) hb hp)
    rfl ?_
  rw [reassoc_of% (units_frontTwo (X := X) (K.swap e b)),
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (unitNext_natural ((β_ X X).inv ≫ K.mergeMap i a b))]
  exact hval

/-- The two sides of the law for one chord on the left twice, on three units. -/
theorem merge_assoc_left_units {i j : ℕ} {a b e : Chord} (hab : IsPair a b) (hae : IsPair a e)
    (hbe : IsPair b e) (hij : i + 2 ≤ j) (hai : Has a i) (hb : Has b (i + 1)) (haj : Has a j)
    (he : Has e (j + 1)) :
    η[X] ≫ unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap i a b ≫
        unitNext X X ≫ (β_ X X).inv ≫
          K.mergeMap j (joinChord i a b) e =
      η[X] ≫ unitNext X X ≫ K.swap e b ≫
          X ◁ (nextUnit X X ≫ (β_ X X).inv ≫ K.mergeMap j a e) ≫
            (β_ X X).inv ≫ K.mergeMap i (joinChord j a e) b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := id hab
  obtain ⟨-, le, x₁, x₂, x₃, x₄⟩ := id hae
  obtain ⟨-, -, c₁, c₂, c₃, c₄⟩ := id hbe
  simp only [Has] at hai haj hb he
  obtain rfl : a₁ = i := by omega
  obtain rfl : a₂ = j := by omega
  have fS : η[X] ≫ 𝒮[X] = η[X] := HopfObj.one_antipode X
  have fA : η[X] ≫ K.antiInv = η[X] := Integrals.one_antiInv _
  have uS := unitNext_whiskerRight fS
  have vA := K.ribbon_antiInv
  have vS := K.ribbon_antipode
  dsimp only at *
  rcases hb with rfl | rfl <;> rcases he with rfl | rfl
  rcases Nat.lt_or_gt_of_ne d₄ with g | g <;> rcases Nat.lt_or_gt_of_ne c₄ with g' | g'
  rotate_left 4
  rcases Nat.lt_or_gt_of_ne d₄ with g | g <;> rcases Nat.lt_or_gt_of_ne x₁ with k | k <;>
    rcases Nat.lt_or_gt_of_ne c₃ with g' | g'
  rotate_left 9
  rcases Nat.lt_or_gt_of_ne x₁ with k | k <;> rcases Nat.lt_or_gt_of_ne c₁ with g' | g'
  all_goals try (exfalso; omega)
  all_goals simp (disch := omega) [joinChord, farEnd, mergeMap, if_pos, if_neg, rightAct,
    reassoc_of% (K.one_swap_of_not_linked hbe.symm),
    reassoc_of% (fun h₁ h₂ h₃ => K.one_swap_of_linked_lt hbe.symm h₁ h₂ h₃),
    reassoc_of% (fun h₁ h₂ h₃ => K.one_swap_of_linked_gt (e := (_, _)) (b := (_, _)) h₁ h₂ h₃),
    unitNext_braidingInv_assoc, nextUnit_braidingInv_assoc, unitNext_product,
    unitNext_product_assoc, nextUnit_product, nextUnit_product_assoc, nextUnit_whiskerRight_assoc,
    reassoc_of% uS, reassoc_of% (unitNext_natural (X := X) (Y := X) (Z := X)), reassoc_of% vA,
    reassoc_of% fA, reassoc_of% fS, K.w_antipode_mul, K.w_mul_antipode, K.wInv_mul,
    reassoc_of% (nextUnit_whiskerLeft fS), reassoc_of% (nextUnit_whiskerLeft fA), vS, fS,
    K.w_turn_twice]

/-- Joining three chords, one of them on the left twice. -/
theorem merge_assoc_left {i j : ℕ} {a b e : Chord} (hab : IsPair a b) (hae : IsPair a e)
    (hbe : IsPair b e) (hij : i + 2 ≤ j) (hai : Has a i) (hb : Has b (i + 1)) (haj : Has a j)
    (he : Has e (j + 1)) :
    (α_ X X X).inv ≫ K.mergeMap i a b ▷ X ≫ K.mergeMap j (joinChord i a b) e =
      X ◁ K.exch b e ≫ (α_ X X X).inv ≫ K.mergeMap j a e ▷ X ≫
        K.mergeMap i (joinChord j a e) b := by
  have hval := K.merge_assoc_left_units hab hae hbe hij hai hb haj he
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := id hab
  obtain ⟨-, le, x₁, x₂, x₃, x₄⟩ := id hae
  obtain ⟨-, -, c₁, c₂, c₃, c₄⟩ := id hbe
  simp only [Has] at hai haj hb he
  obtain rfl : a₁ = i := by omega
  obtain rfl : a₂ = j := by omega
  have reduce := fun hext => K.merge_assoc_left_of_units hab hae hbe (by omega)
    (by simp [Has]) (by simpa [Has] using hb) (by simp [Has]) (by simpa [Has] using he) hext hval
  have main := fun p q t hp hq ht hord => reduce fun hf hg _ h =>
    eq_of_units K.toIntegrals hf hg h le lb la p q t hp hq ht hord
  dsimp only at *
  rcases hb with rfl | rfl <;> rcases he with rfl | rfl
  · rcases Nat.lt_or_gt_of_ne d₄ with g | g
    · rcases Nat.lt_or_gt_of_ne c₄ with g' | g'
      · exact main (a₁ + 1) (a₂ + 1) b₂ (by omega) (by omega) (by omega)
          (by right; right; right; right; right; omega)
      · exact main (a₁ + 1) (a₂ + 1) e₂ (by omega) (by omega) (by omega)
          (by right; right; right; right; left; omega)
    · exact main (a₁ + 1) (a₂ - 1) (a₂ + 1) (by omega) (by omega) (by omega)
        (by right; right; right; left; omega)
  · rcases Nat.lt_or_gt_of_ne x₁ with k | k
    · rcases Nat.lt_or_gt_of_ne d₄ with g | g
      · exact main e₁ (a₁ + 1) (a₂ + 1) (by omega) (by omega) (by omega)
          (by right; left; omega)
      · rcases Nat.lt_or_gt_of_ne c₃ with g' | g'
        · exact main (a₁ + 1) e₁ b₂ (by omega) (by omega) (by omega)
            (by right; right; left; omega)
        · refine reduce fun {T} {f g} hf hg hT h => ?_
          subst hT
          have A₀ : prefixAct X (a₁ + 1) (e₁, a₂ + 1) = trivialAct X X := prefixAct_none (by omega)
          have A₁ : prefixAct X (a₁ + 1) (a₁ + 1, b₂) = μ[X] := prefixAct_left le_rfl (by omega)
          have A₂ : prefixAct X (a₁ + 1) (a₁, a₂) = μ[X] := prefixAct_left (by simp) (by omega)
          have B₀ : prefixAct X e₁ (e₁, a₂ + 1) = μ[X] := prefixAct_left le_rfl (by omega)
          have B₁ : prefixAct X e₁ (a₁ + 1, b₂) = μ[X] := prefixAct_left (by omega) (by omega)
          have B₂ : prefixAct X e₁ (a₁, a₂) = μ[X] := prefixAct_left (by omega) (by omega)
          have C₀ : prefixAct X b₂ (e₁, a₂ + 1) = μ[X] := prefixAct_left (by omega) (by omega)
          have C₁ : prefixAct X b₂ (a₁ + 1, b₂) = adjointAct X :=
            prefixAct_both (by omega) le_rfl
          have C₂ : prefixAct X b₂ (a₁, a₂) = μ[X] := prefixAct_left (by omega) (by omega)
          have r : joinChord a₂ (joinChord a₁ (a₁, a₂) (a₁ + 1, b₂)) (e₁, a₂ + 1) = (e₁, b₂) := by
            simp (disch := omega) [joinChord, farEnd, if_neg]
          have P : a₁ + 1 ≠ a₁ ∧ a₁ + 1 ≠ a₂ := by omega
          have Q : e₁ ≠ a₁ ∧ e₁ ≠ a₂ := by omega
          have R : b₂ ≠ a₁ ∧ b₂ ≠ a₂ := by omega
          have f₀ := hf _ P
          have f₁ := hf _ Q
          have f₂ := hf _ R
          have g₀ := hg _ P
          have g₁ := hg _ Q
          have g₂ := hg _ R
          simp only [A₀, A₁, A₂, B₀, B₁, B₂, C₀, C₁, C₂, r] at f₀ f₁ f₂ g₀ g₁ g₂
          rw [prefixAct_none (a := (e₁, b₂)) (by omega)] at f₀ g₀
          rw [prefixAct_left (a := (e₁, b₂)) le_rfl (by simpa using g')] at f₁ g₁
          rw [prefixAct_both (a := (e₁, b₂)) (le_of_lt g') le_rfl] at f₂ g₂
          exact eq_of_units_linked f₀ f₁ f₂ g₀ g₁ g₂ h
    · rcases Nat.lt_or_gt_of_ne d₄ with g | g
      · exact main (a₁ + 1) (a₂ + 1) e₁ (by omega) (by omega) (by omega)
          (by right; right; right; right; right; omega)
      · exact main (a₁ + 1) (a₂ - 1) e₁ (by omega) (by omega) (by omega)
          (by right; right; right; left; omega)
  · exact main (a₁ + 1) b₁ (a₂ + 1) (by omega) (by omega) (by omega)
      (by right; right; right; right; right; omega)
  · rcases Nat.lt_or_gt_of_ne x₁ with k | k
    · exact main e₁ (a₁ + 1) b₁ (by omega) (by omega) (by omega)
        (by right; left; omega)
    · rcases Nat.lt_or_gt_of_ne c₁ with g | g
      · exact main (a₁ + 1) e₁ b₁ (by omega) (by omega) (by omega)
          (by right; right; right; right; left; omega)
      · exact main (a₁ + 1) b₁ e₁ (by omega) (by omega) (by omega)
          (by right; right; right; right; right; omega)

/-- Two joinings, lower first, the second joined chord higher. -/
theorem mergeLeft_linear {i j : ℕ} {a b c : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) (hcj : IsPair c (joinChord i a b)) (hc : Has c j)
    (hj : Has (joinChord i a b) (j + 1)) {p : ℕ} (hp : p ≠ i ∧ p ≠ j) :
    IsLinear (tensorAct (prefixAct X p b) (tensorAct (prefixAct X p a) (prefixAct X p c)))
      (prefixAct X p (joinChord j c (joinChord i a b)))
      ((α_ X X X).inv ≫ ((β_ X X).inv ≫ K.mergeMap i a b) ▷ X ≫ (β_ X X).inv ≫
        K.mergeMap j c (joinChord i a b)) := by
  refine (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp (IsLinear.comp ?_
    (K.merge_linear_of_ne hcj hc hj hp.2))
  rw [← tensorHom_id]
  exact (K.merge_linear_of_ne hab ha hb hp.1).tensor (IsLinear.id _)

/-- Two joinings after an exchange of the upper two. -/
theorem swapMerge_linear {i j : ℕ} {a b c : Chord} (hca : IsPair c a) (hcb : IsPair c b)
    (hc : Has c j) (hb : Has b (j + 1)) (haj : IsPair a (joinChord j c b)) (ha : Has a i)
    (hi : Has (joinChord j c b) (i + 1)) {p : ℕ} (hp : p ≠ i ∧ p ≠ j) :
    IsLinear (tensorAct (prefixAct X p b) (tensorAct (prefixAct X p a) (prefixAct X p c)))
      (prefixAct X p (joinChord i a (joinChord j c b)))
      (X ◁ K.swap a c ≫ (α_ X X X).inv ≫ ((β_ X X).inv ≫ K.mergeMap j c b) ▷ X ≫
        (β_ X X).inv ≫ K.mergeMap i a (joinChord j c b)) := by
  refine IsLinear.comp (b := tensorAct (prefixAct X p b)
    (tensorAct (prefixAct X p c) (prefixAct X p a))) ?_ ?_
  · rw [← id_tensorHom]
    exact (IsLinear.id _).tensor (K.swap_linear hca.symm p)
  · refine (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp (IsLinear.comp ?_
      (K.merge_linear_of_ne haj ha hi hp.1))
    rw [← tensorHom_id]
    exact (K.merge_linear_of_ne hcb hc hb hp.2).tensor (IsLinear.id _)

/-- Both sides of the law for one chord on the right twice agree once they agree on units. -/
theorem merge_assoc_right_of_units {i j : ℕ} {a b c : Chord} (hab : IsPair a b) (hca : IsPair c a)
    (hcb : IsPair c b) (hij : i < j) (ha : Has a i) (hbi : Has b (i + 1)) (hc : Has c j)
    (hbj : Has b (j + 1))
    (hext : ∀ {T : ℕ → (X ⊗ X ⟶ X)} {f g : X ⊗ (X ⊗ X) ⟶ X},
      (∀ p, p ≠ i ∧ p ≠ j → IsLinear
        (tensorAct (prefixAct X p b) (tensorAct (prefixAct X p a) (prefixAct X p c))) (T p) f) →
      (∀ p, p ≠ i ∧ p ≠ j → IsLinear
        (tensorAct (prefixAct X p b) (tensorAct (prefixAct X p a) (prefixAct X p c))) (T p) g) →
      η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) ≫ f =
        η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) ≫ g → f = g)
    (hval : η[X] ≫ unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap i a b ≫
          nextUnit X X ≫ (β_ X X).inv ≫ K.mergeMap j c (joinChord i a b) =
      η[X] ≫ unitNext X X ≫ K.swap a c ≫
          (unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap j c b) ▷ X ≫
            (β_ X X).inv ≫ K.mergeMap i a (joinChord j c b)) :
    X ◁ K.mergeMap i a b ≫ K.mergeMap j c (joinChord i a b) =
      frontTwo (K.exch c a) ≫ X ◁ K.mergeMap j c b ≫ K.mergeMap i a (joinChord j c b) := by
  rw [halfTwist_join', halfTwist_join', exch, reassoc_of% (halfTwist_exch' (K.swap a c))]
  congr 1
  congr 1
  congr 1
  have fb : farEnd b (i + 1) = j + 1 := farEnd_eq hbi hbj (by omega)
  have fb' : farEnd b (j + 1) = i + 1 := farEnd_eq hbj hbi (by omega)
  have r : joinChord j c (joinChord i a b) = joinChord i a (joinChord j c b) := by
    have e₁ : farEnd (joinChord i a b) (j + 1) = farEnd a i := fb ▸ (farEnd_join hab ha hbi).2
    have e₂ : farEnd (joinChord j c b) (i + 1) = farEnd c j := fb' ▸ (farEnd_join hcb hc hbj).2
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂, min_comm, max_comm]
  refine hext (T := fun p => prefixAct X p (joinChord j c (joinChord i a b)))
    (fun p hp => K.mergeLeft_linear hab ha hbi (isPair_join hab ha hbi hca.symm hcb.symm).symm hc
      (fb ▸ (has_joinChord i a b).2) hp)
    (fun p hp => by
      rw [r]
      exact K.swapMerge_linear hca hcb hc hbj (isPair_join hcb hc hbj hca hab.symm).symm ha
        (fb' ▸ (has_joinChord j c b).2) hp) ?_
  have u : η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) =
      η[X] ≫ unitNext X X ≫ X ◁ nextUnit X X := by
    rw [unitNext_natural, reassoc_of% (one_nextUnit (X := X))]
  have back : ∀ n : X ⊗ X ⟶ X, unitNext X (X ⊗ X) ≫ (α_ X X X).inv ≫ n ▷ X =
      (unitNext X X ≫ n) ▷ X := fun n => by simp [unitNext]
  have front : ∀ n : X ⊗ X ⟶ X, X ◁ nextUnit X X ≫ (α_ X X X).inv ≫ n ▷ X =
      n ≫ nextUnit X X := fun n => by
    simp only [nextUnit]
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ η[X] ≫ n ▷ X) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  conv_lhs => rw [reassoc_of% u, reassoc_of% (front ((β_ X X).inv ≫ K.mergeMap i a b))]
  conv_rhs => rw [reassoc_of% (unitNext_natural (K.swap a c)), reassoc_of% back]
  simpa using hval

/-- The two sides of the law for one chord on the right twice, on three units. -/
theorem merge_assoc_right_units {i j : ℕ} {a b c : Chord} (hab : IsPair a b) (hca : IsPair c a)
    (hcb : IsPair c b) (hij : i + 2 ≤ j) (ha : Has a i) (hbi : Has b (i + 1)) (hc : Has c j)
    (hbj : Has b (j + 1)) :
    η[X] ≫ unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap i a b ≫
          nextUnit X X ≫ (β_ X X).inv ≫ K.mergeMap j c (joinChord i a b) =
      η[X] ≫ unitNext X X ≫ K.swap a c ≫
          (unitNext X X ≫ (β_ X X).inv ≫ K.mergeMap j c b) ▷ X ≫
            (β_ X X).inv ≫ K.mergeMap i a (joinChord j c b) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := id hab
  obtain ⟨lc, -, x₁, x₂, x₃, x₄⟩ := id hca
  obtain ⟨-, -, e₁, e₂, e₃, e₄⟩ := id hcb
  simp only [Has] at ha hbi hc hbj
  obtain rfl : b₁ = i + 1 := by omega
  obtain rfl : b₂ = j + 1 := by omega
  have fS : η[X] ≫ 𝒮[X] = η[X] := HopfObj.one_antipode X
  have fA : η[X] ≫ K.antiInv = η[X] := Integrals.one_antiInv _
  have uS := unitNext_whiskerRight fS
  have vA := K.ribbon_antiInv
  have vS := K.ribbon_antipode
  have vA' : X ◁ K.ribbon.hom ≫ X ◁ K.antiInv = X ◁ K.antiInv ≫ X ◁ K.ribbon.hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, vA, MonoidalCategory.whiskerLeft_comp]
  dsimp only at *
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
  rcases Nat.lt_or_gt_of_ne x₄ with g | g <;> rcases Nat.lt_or_gt_of_ne x₂ with g' | g'
  rotate_left 4
  rcases Nat.lt_or_gt_of_ne x₂ with g | g <;> rcases Nat.lt_or_gt_of_ne e₁ with k | k <;>
    rcases Nat.lt_or_gt_of_ne d₄ with g' | g'
  rotate_left 9
  rcases Nat.lt_or_gt_of_ne x₁ with g | g <;> rcases Nat.lt_or_gt_of_ne e₁ with g' | g'
  all_goals try (exfalso; omega)
  all_goals simp (disch := omega) [joinChord, farEnd, mergeMap, if_pos, if_neg, rightAct,
    reassoc_of% (K.one_swap_of_not_linked hca.symm),
    reassoc_of% (fun h₁ h₂ h₃ => K.one_swap_of_linked_lt hca.symm h₁ h₂ h₃),
    reassoc_of% (fun h₁ h₂ h₃ => K.one_swap_of_linked_gt (e := (_, _)) (b := (_, _)) h₁ h₂ h₃),
    unitNext_braidingInv_assoc, nextUnit_braidingInv_assoc, unitNext_product,
    unitNext_product_assoc, nextUnit_product, nextUnit_product_assoc, nextUnit_whiskerRight_assoc,
    reassoc_of% uS, reassoc_of% (unitNext_natural (X := X) (Y := X) (Z := X)), reassoc_of% vA,
    reassoc_of% fA, reassoc_of% fS, K.w_antipode_mul,
    reassoc_of% (nextUnit_whiskerLeft fS), reassoc_of% (nextUnit_whiskerLeft fA), vS, fS,
    reassoc_of% (one_unitNext_whiskerRight (X := X)),
    reassoc_of% K.mul_ribbon, reassoc_of% K.ribbon_mul,
    reassoc_of% (whisker_exchange K.antiInv K.ribbon.hom),
    reassoc_of% vA', K.mul_ribbon, reassoc_of% K.wInv_antiInv_mul,
    reassoc_of% K.wInv_antiInv_mul', reassoc_of% K.w_mul, reassoc_of% K.wInv_braiding_antipode_left]

/-- Joining three chords, one of them on the right twice. -/
theorem merge_assoc_right {i j : ℕ} {a b c : Chord} (hab : IsPair a b) (hca : IsPair c a)
    (hcb : IsPair c b) (hij : i + 2 ≤ j) (ha : Has a i) (hbi : Has b (i + 1)) (hc : Has c j)
    (hbj : Has b (j + 1)) :
    X ◁ K.mergeMap i a b ≫ K.mergeMap j c (joinChord i a b) =
      frontTwo (K.exch c a) ≫ X ◁ K.mergeMap j c b ≫ K.mergeMap i a (joinChord j c b) := by
  have hval := K.merge_assoc_right_units hab hca hcb hij ha hbi hc hbj
  have reduce := fun hext => K.merge_assoc_right_of_units hab hca hcb (by omega) ha hbi hc hbj
    hext hval
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := id hab
  obtain ⟨lc, -, x₁, x₂, x₃, x₄⟩ := id hca
  obtain ⟨-, -, e₁, e₂, e₃, e₄⟩ := id hcb
  simp only [Has] at ha hbi hc hbj
  obtain rfl : b₁ = i + 1 := by omega
  obtain rfl : b₂ = j + 1 := by omega
  have main := fun p q t hp hq ht hord => reduce fun hf hg h =>
    eq_of_units K.toIntegrals hf hg h lb la lc p q t hp hq ht hord
  dsimp only at *
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
  · rcases Nat.lt_or_gt_of_ne d₄ with g | g
    · exact main (a₁ + 1) a₂ (c₁ + 1) (by omega) (by omega) (by omega)
        (by right; right; left; omega)
    · rcases Nat.lt_or_gt_of_ne x₄ with g' | g'
      · exact main (a₁ + 1) (c₁ + 1) c₂ (by omega) (by omega) (by omega)
          (by right; left; omega)
      · exact main (a₁ + 1) (c₁ + 1) a₂ (by omega) (by omega) (by omega)
          (by left; omega)
  · rcases Nat.lt_or_gt_of_ne d₄ with g | g
    · rcases Nat.lt_or_gt_of_ne e₁ with k | k
      · exact main (a₁ + 1) a₂ c₁ (by omega) (by omega) (by omega)
          (by right; right; left; omega)
      · rcases Nat.lt_or_gt_of_ne x₂ with g' | g'
        · refine reduce fun {T} {f g} hf hg h => ?_
          have P : a₁ + 1 ≠ a₁ ∧ a₁ + 1 ≠ c₂ := by omega
          have Q : c₁ ≠ a₁ ∧ c₁ ≠ c₂ := by omega
          have R : a₂ ≠ a₁ ∧ a₂ ≠ c₂ := by omega
          have f₀ := hf _ P
          have f₁ := hf _ Q
          have f₂ := hf _ R
          have g₀ := hg _ P
          have g₁ := hg _ Q
          have g₂ := hg _ R
          rw [prefixAct_left (a := (a₁ + 1, c₂ + 1)) le_rfl (by omega),
            prefixAct_left (a := (a₁, a₂)) (by omega) (by omega),
            prefixAct_none (a := (c₁, c₂)) (by omega)] at f₀ g₀
          rw [prefixAct_left (a := (a₁ + 1, c₂ + 1)) (by omega) (by omega),
            prefixAct_left (a := (a₁, a₂)) (by omega) (by omega),
            prefixAct_left (a := (c₁, c₂)) le_rfl (by omega)] at f₁ g₁
          rw [prefixAct_left (a := (a₁ + 1, c₂ + 1)) (by omega) (by omega),
            prefixAct_both (a := (a₁, a₂)) (by omega) le_rfl,
            prefixAct_left (a := (c₁, c₂)) (by omega) (by omega)] at f₂ g₂
          exact eq_of_units_linked_last K.toIntegrals f₀ f₁ f₂ g₀ g₁ g₂ h
        · exact main (a₁ + 1) c₁ a₂ (by omega) (by omega) (by omega)
            (by right; right; right; left; omega)
    · rcases Nat.lt_or_gt_of_ne e₁ with k | k
      · exact main (a₁ + 1) (c₂ + 1) c₁ (by omega) (by omega) (by omega)
          (by left; omega)
      · exact main c₁ (a₁ + 1) (c₂ + 1) (by omega) (by omega) (by omega)
          (by right; right; right; right; left; omega)
  · exact main (a₂ + 1) a₁ (c₁ + 1) (by omega) (by omega) (by omega)
      (by left; omega)
  · rcases Nat.lt_or_gt_of_ne e₁ with k | k
    · rcases Nat.lt_or_gt_of_ne x₁ with g' | g'
      · exact main (a₂ + 1) a₁ c₁ (by omega) (by omega) (by omega)
          (by left; omega)
      · exact main (a₂ + 1) c₁ a₁ (by omega) (by omega) (by omega)
          (by right; left; omega)
    · exact main c₁ (a₂ + 1) a₁ (by omega) (by omega) (by omega)
        (by right; right; right; right; left; omega)

end RibbonData

end HandleCalculus.FreeBP
