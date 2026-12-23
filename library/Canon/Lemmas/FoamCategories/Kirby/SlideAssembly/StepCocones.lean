/-
Maps out of the stages of the Kirby colour, and cups in front of them.
-/
import Canon.Lemmas.FoamCategories.Kirby.OuterCup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StrideStages

/-!
# Cups in front of compatible maps from the stages

Maps from all the tensor powers `q^(-n) cⁿ` that commute with the symmetrised dotted cups absorb
the symmetrisers.  So they kill every cup, and a cup with a dot on either end, at any place, takes
one to the one before.  Conversely a map that kills the cups absorbs the symmetriser.

## Main definitions

* `FoamCat.IsStepCocone`: compatible maps from all stages.

## Main results

* `FoamCat.IsStepCocone.cup_comp`: cups are killed.
* `FoamCat.IsStepCocone.cup_dot_comp`: dotted cups are steps.
* `FoamCat.symmetrizer_comp_of_cup_comp`: absorption of the symmetriser.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

namespace DottedTL

variable {k : Type} [CommRing k] {Z : DottedTL k}

/-- A cup moved one place to the right, its left end dotted, is the cup with its right end dotted,
before a map that kills cups. -/
theorem cup_dot_succ {n m : ℕ} (g : obj k m ⟶ Z)
    (hg : ∀ (a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n)
      (h₂ : a + DottedTLGen.cup.cod + b = m), gen .cup a b h₁ h₂ ≫ g = 0)
    (a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + (b + 1) = n)
    (h₂ : a + DottedTLGen.cup.cod + (b + 1) = m) (h₃ : a + 1 + DottedTLGen.cup.dom + b = n)
    (h₄ : a + 1 + DottedTLGen.cup.cod + b = m) (h₅ : a + 1 + DottedTLGen.dot.dom + (b + 1) = m)
    (h₆ : a + 1 + DottedTLGen.dot.cod + (b + 1) = m) :
    gen .cup (a + 1) b h₃ h₄ ≫ gen .dot (a + 1) (b + 1) h₅ h₆ ≫ g =
      gen .cup a (b + 1) h₁ h₂ ≫ gen .dot (a + 1) (b + 1) h₅ h₆ ≫ g := by
  have e₁ : a + (b + 1) = n := by simpa [DottedTLGen.dom] using h₁
  have e₂ : a + 2 + (b + 1) = m := by simpa [DottedTLGen.cod] using h₂
  have zig : gen .cup (a + 1) b h₃ h₄ = gen (k := k) .cup a (b + 1) h₁ h₂ ≫
      gen (m := n) .cap (a + 1) b (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) ≫ gen .cup (a + 1) b h₃ h₄ := by
    rw [← Category.assoc, cup_cap_left rfl rfl, Category.id_comp]
  rw [zig, Category.assoc, Category.assoc]
  have neck := congrArg (· ≫ g) (neck_cut (k := k) (n := m) (m := n) (a := a + 1) (b := b)
    (a₁ := a + 1) (b₁ := b + 1) (a₂ := a + 2) (b₂ := b) rfl rfl rfl rfl h₅ h₆
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) h₃ h₄)
  simp only [Preadditive.add_comp, Category.assoc, hg, Limits.comp_zero, zero_add] at neck
  rw [← neck, Preadditive.comp_add, add_eq_left]
  rw [reassoc_of% gen_interchange (k := k) (m' := n) .cup .dot (a := a) (b := b + 1)
      (a' := a + 2) (c := a) (d := b) (c' := a) (d' := b + 1) (b' := b) 0 b
      (by simp [DottedTLGen.dom]; omega) rfl rfl rfl rfl rfl (by simp [DottedTLGen.cod]; omega)
      h₁ h₂ _ _ (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) h₁ h₂,
    hg, Limits.comp_zero]

/-- Before a map that kills cups every cup with a dot on its right end is the outer one. -/
theorem cup_dot_eq_outer {n m : ℕ} (g : obj k m ⟶ Z)
    (hg : ∀ (a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n)
      (h₂ : a + DottedTLGen.cup.cod + b = m), gen .cup a b h₁ h₂ ≫ g = 0) :
    ∀ (b a : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n) (h₂ : a + DottedTLGen.cup.cod + b = m)
      (h₃ : a + 1 + DottedTLGen.dot.dom + b = m) (h₄ : a + 1 + DottedTLGen.dot.cod + b = m),
      gen .cup a b h₁ h₂ ≫ gen .dot (a + 1) b h₃ h₄ ≫ g =
        gen .cup n 0 (show n + DottedTLGen.cup.dom + 0 = n from rfl)
            (show n + DottedTLGen.cup.cod + 0 = m by
              simp only [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂ ⊢; omega) ≫
          gen .dot (n + 1) 0
            (show n + 1 + DottedTLGen.dot.dom + 0 = m by
              simp only [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂ ⊢; omega)
            (show n + 1 + DottedTLGen.dot.cod + 0 = m by
              simp only [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂ ⊢; omega) ≫ g
  | 0, a, h₁, _, _, _ => by
    obtain rfl : a = n := by simpa [DottedTLGen.dom] using h₁
    rfl
  | b + 1, a, h₁, h₂, h₃, h₄ => by
    have e₁ : a + (b + 1) = n := by simpa [DottedTLGen.dom] using h₁
    have e₂ : a + 2 + (b + 1) = m := by simpa [DottedTLGen.cod] using h₂
    rw [← cup_dot_succ g hg a b h₁ h₂ (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) h₃ h₄,
      reassoc_of% dot_slide_cup (k := k) (a := a + 1) (b := b) (a₁ := a + 1) (b₁ := b + 1)
        (a₂ := a + 1 + 1) (b₂ := b) rfl rfl rfl rfl h₃ h₄
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)]
    exact cup_dot_eq_outer g hg b (a + 1) _ _ _ _

/-- A cup passes the outer cup with its dot. -/
theorem cup_outer_cup_dot {l n : ℕ} (a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
    (hn : a + DottedTLGen.cup.cod + b = n) :
    gen (k := k) .cup a b hl hn ≫
        gen (m := n + 2) .cup n 0 (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]) ≫
        gen (m := n + 2) .dot (n + 1) 0 (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]) =
      (gen (n := l) (m := l + 2) .cup l 0 (by simp [DottedTLGen.dom])
            (by simp [DottedTLGen.cod]) ≫
          gen (m := l + 2) .dot (l + 1) 0 (by simp [DottedTLGen.dom])
            (by simp [DottedTLGen.cod])) ≫
        gen (m := n + 2) .cup a (b + 2)
          (by simp [DottedTLGen.dom] at hl ⊢; omega)
          (by simp [DottedTLGen.cod] at hn ⊢; omega) := by
  have e₁ : a + b = l := by simpa [DottedTLGen.dom] using hl
  have e₂ : a + 2 + b = n := by simpa [DottedTLGen.cod] using hn
  rw [reassoc_of% gen_interchange (k := k) (m' := l + 2) .cup .cup (a := a) (b := b)
      (a' := n) (b' := 0) (c := l) (d := 0) (c' := a) (d' := b + 2) b 0
      (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]; omega) rfl
      (by simp [DottedTLGen.dom]; omega) rfl rfl (by simp [DottedTLGen.cod]) hl hn _ _
      (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod])
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega),
    Category.assoc]
  congr 1
  exact gen_interchange .cup .dot (b + 1) 0 (by simp [DottedTLGen.dom])
    (by simp [DottedTLGen.cod]; omega) rfl (by simp [DottedTLGen.dom]; omega) rfl rfl
    (by simp [DottedTLGen.cod]) _ _ _ _ _ _ _ _

end DottedTL

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {E : Type*} [Category E]

/-- The symmetriser kills a cup in front of it. -/
theorem cup_comp_dottedSymmetrizer (t : ℤ) {n m a b : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m) :
    gen (k := k) (t := t) (s := t) .cup a b hn hm (sub_self t).symm ≫ dottedSymmetrizer k t m =
      0 := by
  have e₁ : a + b = n := by simpa [DottedTLGen.dom] using hn
  have e₂ : a + 2 + b = m := by simpa [DottedTLGen.cod] using hm
  obtain rfl : m = n + 1 + 1 := by omega
  have he := (tlTwo_turnback (k := k) t (n := n + 1)).symmetrizer_mul_e k ⟨a, by omega⟩
  rw [End.mul_def] at he
  have circle : gen (k := k) (t := t) (s := t) .cup a b hn hm (sub_self t).symm ≫
      turnback t ⟨a, by omega⟩ =
        (2 : k) • gen .cup a b hn hm (sub_self t).symm := Subtype.ext <| by
    change DottedTL.gen _ a b hn hm ≫ DottedTL.turnback _ = (2 : k) • DottedTL.gen _ a b hn hm
    rw [DottedTL.turnback_eq (m := n) ⟨a, by omega⟩ (a := a) (b := b) rfl (by simp; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega),
      ← Category.assoc, DottedTL.cup_cap_self rfl rfl, Linear.smul_comp, Category.id_comp]
  have key := congrArg (gen (k := k) (t := t) (s := t) .cup a b hn hm (sub_self t).symm ≫ ·) he
  simp only [Limits.comp_zero, ← Category.assoc, circle, Linear.smul_comp] at key
  exact (smul_eq_zero.1 key).resolve_left two_ne_zero

/-- Maps from all the stages that commute with the steps. -/
def IsStepCocone (F : ShiftedDottedTL k ⥤ E) {Z : E}
    (h : ∀ n, F.obj (strandPower k n) ⟶ Z) : Prop :=
  ∀ n, F.map (strandStep k n) ≫ h (n + 2) = h n

/-- A map that kills the cups absorbs the symmetriser. -/
theorem symmetrizer_comp_of_cup_comp [Preadditive E] [Linear k E] (F : ShiftedDottedTL k ⥤ E)
    [F.Additive] [F.Linear k] (t : ℤ) :
    ∀ (n : ℕ) {Z : E} (g : F.obj (ShiftedDottedTL.obj k t n) ⟶ Z),
      (∀ (l a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
        (hn : a + DottedTLGen.cup.cod + b = n),
        F.map (gen (s := t) .cup a b hl hn (sub_self t).symm) ≫ g = 0) →
      F.map (dottedSymmetrizer k t n) ≫ g = g
  | 0, _, g, _ => by
    rw [show dottedSymmetrizer k t 0 = 𝟙 _ from rfl, F.map_id, Category.id_comp]
  | n + 1, _, g, hg => by
    have he := tlTwo_turnback (k := k) t (n := n)
    have fix : ∀ w, F.map (he.permHom w) ≫ g = g := fun w => by
      have hw : w ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top w
      induction hw using Submonoid.closure_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        have hi := i.isLt
        have e : F.map (turnback (k := k) t i) ≫ g = 0 := by
          have hc : turnback (k := k) t i =
              gen (t := t) (s := t) (m := n - 1) .cap i (n - 1 - i)
                  (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
                  (sub_self t).symm ≫
                gen .cup i (n - 1 - i) (by simp [DottedTLGen.dom]; omega)
                  (by simp [DottedTLGen.cod]; omega) (sub_self t).symm := Subtype.ext rfl
          rw [hc, F.map_comp, Category.assoc, hg, Limits.comp_zero]
        rw [he.permHom_swap]
        let x : ShiftedDottedTL.obj k t (n + 1) ⟶ ShiftedDottedTL.obj k t (n + 1) := turnback t i
        change F.map (𝟙 _ - x) ≫ g = g
        rw [F.map_sub, F.map_id, Preadditive.sub_comp, Category.id_comp, e, sub_zero]
      | one =>
        rw [map_one, End.one_def, F.map_id, Category.id_comp]
      | mul u v _ _ hu hv =>
        rw [map_mul, End.mul_def, F.map_comp, Category.assoc, hu, hv]
    have hne : (Nat.factorial (n + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    change F.map (((Nat.factorial (n + 1) : k)⁻¹) • ∑ w, he.permHom w) ≫ g = g
    rw [F.map_smul, F.map_sum, Linear.smul_comp, Preadditive.sum_comp,
      Finset.sum_congr rfl fun w _ => fix w, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hne, one_smul]

namespace IsStepCocone

variable [Preadditive E] [Linear k E] {F : ShiftedDottedTL k ⥤ E} [F.Additive] [F.Linear k]
  {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F h)

include hh

omit [Preadditive E] [Linear k E] [F.Additive] [F.Linear k] in
/-- Compatible maps absorb the symmetrisers. -/
theorem symmetrizer_comp (n : ℕ) : F.map (dottedSymmetrizer k _ n) ≫ h n = h n := by
  have idem : dottedSymmetrizer k (-(n : ℤ)) n ≫ strandStep k n = strandStep k n := by
    rw [strandStep, ← Category.assoc]
    exact congrArg (· ≫ _) (isIdempotentElem_dottedSymmetrizer k _ _)
  rw [← hh n, ← F.map_comp_assoc, idem]

omit [Linear k E] [F.Linear k] in
/-- Compatible maps kill cups. -/
theorem cup_comp {n m a b : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m) :
    F.map (gen (t := -(m : ℤ)) .cup a b hn hm (sub_self _).symm) ≫ h m = 0 := by
  rw [← hh.symmetrizer_comp m, ← F.map_comp_assoc, cup_comp_dottedSymmetrizer, F.map_zero,
    Limits.zero_comp]

/-- A cup with a dot on its right end, at any place, is a step. -/
theorem cup_dot_comp {n a b : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = n + 2) (hd : a + 1 + DottedTLGen.dot.dom + b = n + 2)
    (hd' : a + 1 + DottedTLGen.dot.cod + b = n + 2) :
    F.map (gen (t := -(n : ℤ)) (s := -(n : ℤ)) .cup a b hn hm (sub_self _).symm ≫
      gen .dot (a + 1) b hd hd' (by simp [DottedTLGen.degree])) ≫ h (n + 2) = h n := by
  have any : gen (k := k) (t := -(n : ℤ)) (s := -(n : ℤ)) .cup a b hn hm (sub_self _).symm ≫
        gen .dot (a + 1) b hd hd' (by simp [DottedTLGen.degree]) ≫
          dottedSymmetrizer k (-((n + 2 : ℕ) : ℤ)) (n + 2) =
      ShiftedDottedTL.dottedCup n (by push_cast; ring) ≫ dottedSymmetrizer k _ (n + 2) := by
    rw [ShiftedDottedTL.dottedCup, Category.assoc]
    refine Subtype.ext ?_
    exact DottedTL.cup_dot_eq_outer _ (fun a b h₁ h₂ => congrArg Subtype.val
      (cup_comp_dottedSymmetrizer (k := k) (-((n + 2 : ℕ) : ℤ)) h₁ h₂)) b a hn hm hd hd'
  rw [← hh.symmetrizer_comp (n + 2), ← F.map_comp_assoc, Category.assoc, any, ← hh n, strandStep,
    F.map_comp_assoc, F.map_comp_assoc (dottedSymmetrizer k _ n)]
  rw [← F.map_comp_assoc]
  refine (symmetrizer_comp_of_cup_comp F _ n _ fun l a b hl hn' => ?_).symm
  have e₁ : a + b = l := by simpa [DottedTLGen.dom] using hl
  have e₂ : a + 2 + b = n := by simpa [DottedTLGen.cod] using hn'
  -- the cup on the left passes the dotted cup on the right
  have pass : gen (k := k) (t := -(n : ℤ)) (s := -(n : ℤ)) .cup a b hl hn' (sub_self _).symm ≫
      ShiftedDottedTL.dottedCup n (s := -((n + 2 : ℕ) : ℤ)) (by push_cast; ring) =
      (gen (k := k) (t := -(n : ℤ)) (s := -(n : ℤ)) (n := l) (m := l + 2) .cup l 0 rfl rfl
          (sub_self _).symm ≫
          gen (m := l + 2) (s := -((n + 2 : ℕ) : ℤ)) .dot (l + 1) 0 rfl rfl
            (by simp [DottedTLGen.degree])) ≫
        gen (m := n + 2) .cup a (b + 2) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega)
          (sub_self _).symm := Subtype.ext <| by
    exact DottedTL.cup_outer_cup_dot a b hl hn'
  rw [← F.map_comp_assoc, ← Category.assoc, pass, F.map_comp_assoc, hh.symmetrizer_comp,
    F.map_comp_assoc, hh.cup_comp, Limits.comp_zero]

end IsStepCocone

end FoamCat
