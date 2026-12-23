/-
Steps of the vectors of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Steps

In a step from one slice of a thin knot to the next one the chords from a point, or to it, keep
their strands up to units, but for the outer strand of a letter, which also has a multiple of the
inner one.

## Main definitions

* `KnotContact.Thin.IsStep g ρ e a w w'`: the vectors `w` and `w'` before and after a step.
* `KnotContact.Thin.IsMove g ρ e a w w'`: the same for several steps in a row.
* `KnotContact.Thin.signed τ`: classes of the torus with signs, as units.
* `KnotContact.Thin.opClasses τ`: classes of the torus, as they act on right modules.

## Main results

* `KnotContact.Thin.exists_isStep_iff`: relations between vectors as steps.
* `KnotContact.Thin.exists_isStep_range`: several steps are one step.
-/

open Multiplicative MulOpposite

noncomputable section

namespace KnotContact.Thin

variable {R H : Type} [Ring R] [AddCommGroup H] [Module R H]
  {n : ℕ} {g : Option (Fin (n - 1) × Bool)} {ρ : Equiv.Perm (Fin n)} {e e' : Fin n → Rˣ}
  {a a' : Fin (n - 1) × Bool → R} {w w' w'' : Fin n → H}

theorem zsmul_zsmul_self (x : ℤˣ) (y : H) : (x : ℤ) • (x : ℤ) • y = y := by
  rw [smul_smul, Int.units_coe_mul_self, one_smul]

/-- The vectors `w` are multiples of the vectors `w'`, but for the outer strand of a letter, which
also has a multiple of the inner one. -/
def IsStep (g : Option (Fin (n - 1) × Bool)) (ρ : Equiv.Perm (Fin n)) (e : Fin n → Rˣ)
    (a : Fin (n - 1) × Bool → R) (w w' : Fin n → H) : Prop :=
  ∀ i, w i = e i • w' (ρ i) + g.elim 0 fun g => if i = outer g then a g • w (inner g) else 0

/-- The same for several steps in a row, with the multiple of the inner strand after them. -/
def IsMove (g : Option (Fin (n - 1) × Bool)) (ρ : Equiv.Perm (Fin n)) (e : Fin n → Rˣ)
    (a : Fin (n - 1) × Bool → R) (w w' : Fin n → H) : Prop :=
  ∀ i, w i = e i • (w' (ρ i) + g.elim 0 fun g => if i = outer g then a g • w' (ρ (inner g)) else 0)

namespace IsStep

variable (g ρ e a w) in
theorem exists_right : ∃ w', IsStep g ρ e a w w' := by
  refine ⟨fun j => (e (ρ.symm j))⁻¹ • (w (ρ.symm j) -
    g.elim 0 fun g => if ρ.symm j = outer g then a g • w (inner g) else 0), fun i => ?_⟩
  beta_reduce
  rw [ρ.symm_apply_apply, smul_inv_smul, sub_add_cancel]

theorem right_unique (h : IsStep g ρ e a w w') (h' : IsStep g ρ e a w w'') : w' = w'' := by
  funext j
  obtain ⟨i, rfl⟩ := ρ.surjective j
  exact smul_left_cancel (e i) (add_right_cancel ((h i).symm.trans (h' i)))

variable (g ρ e a) in
/-- A step is a bijection of the vectors before it and after it. -/
theorem exists_equiv (H : Type) [AddCommGroup H] [Module R H] :
    ∃ f : (Fin n → H) ≃ (Fin n → H), ∀ w w', IsStep g ρ e a w w' ↔ f w = w' := by
  choose f hf using fun w : Fin n → H => exists_right g ρ e a w
  refine ⟨.ofBijective f ⟨fun w w' hw => ?_, fun w' => ?_⟩, fun w w' =>
    ⟨(hf w).right_unique, fun h => h ▸ hf w⟩⟩
  · have h1 (i) := (hf w i).trans (congrArg (fun x => e i • x (ρ i) + _) hw)
    have h2 (hi : ∀ g' ∈ g, w (inner g') = w' (inner g')) : w = w' := funext fun i => by
      rw [h1, hf w' i]
      cases g with
      | none => rfl
      | some g => rw [Option.elim_some, Option.elim_some, hi g rfl]
    refine h2 fun g' hg' => ?_
    rw [h1, hf w', Option.mem_def.1 hg']
    simp [(outer_ne_inner g').symm]
  · refine ⟨fun i => e i • w' (ρ i) + g.elim 0 fun g =>
      if i = outer g then a g • e (inner g) • w' (ρ (inner g)) else 0,
      (hf _).right_unique fun i => ?_⟩
    cases g with
    | none => rfl
    | some g => simp [(outer_ne_inner g).symm]

theorem congr (h : IsStep g ρ e a w w') (he : ∀ i, e i = e' i) (ha : ∀ g' ∈ g, a g' = a' g') :
    IsStep g ρ e' a' w w' := fun i => by
  rw [h i, he]
  cases g with
  | none => rfl
  | some g => rw [Option.elim_some, Option.elim_some, ha g rfl]

theorem trans (h : IsStep g 1 e a w w') (h' : IsStep g ρ e' a' w' w'') :
    IsStep g ρ (fun i => e i * e' i)
      (fun g => a g + e (outer g) * a' g * ((e (inner g))⁻¹ : Rˣ)) w w'' := fun i => by
  have h1 := h i
  rw [Equiv.Perm.one_apply, h' i, smul_add, smul_smul, add_assoc] at h1
  rw [h1, add_right_inj]
  cases g with
  | none => simp
  | some g =>
    have h2 := h (inner g)
    simp only [Option.elim_some, (outer_ne_inner g).symm, if_false, add_zero,
      Equiv.Perm.one_apply] at h2
    by_cases hi : i = outer g
    · subst hi
      simp only [Option.elim_some, if_true]
      rw [add_comm, add_smul, h2, add_right_inj]
      simp only [Units.smul_def, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    · simp [hi]

end IsStep

theorem relation_eq_zero_iff {x : Bool → ℤˣ} {u : Bool → H} {c : H} :
    ∑ b, (x b : ℤ) • u b + c = 0 ↔
      u false = ((-(x false * x true) : ℤˣ) : ℤ) • u true + (-(x false) : ℤ) • c := by
  have h2 : ∑ b, (x b : ℤ) • u b + c = (x false : ℤ) • (u false -
      (((-(x false * x true) : ℤˣ) : ℤ) • u true + (-(x false) : ℤ) • c)) := by
    simp only [Fintype.sum_bool, Units.val_neg, Units.val_mul, smul_sub, smul_add, smul_smul,
      neg_smul, smul_neg, ← mul_assoc, Int.units_coe_mul_self, one_mul, one_smul]
    abel
  rw [h2, ← Units.smul_def, smul_eq_zero_iff_eq, sub_eq_zero]

/-- Relations between the vectors before a step and after it. -/
theorem exists_isStep_iff (g : Option (Fin (n - 1) × Bool)) (x : Fin n → Bool → ℤˣ)
    (ν : Bool → Bool → ℤ) (y : Bool → ℤˣ) :
    ∃ N : ℤ, ∀ {R H F : Type} [Ring R] [AddCommGroup H] [Module R H] [AddCommGroup F] {E : F →+ H}
      {ρ : Equiv.Perm (Fin n)} {p : Fin n → R} {e : Fin n → Rˣ} {r : Fin (n - 1) × Bool → Bool → R}
      {t : Fin (n - 1) × Bool → Bool → F → F} {w w' : Fin n → H} {u : Fin n → Bool → F}
      {v : Fin n → F},
      (∀ i, (e i : R) = ((-(x i false * x i true) : ℤˣ) : ℤ) • p i) →
      (∀ g' ∈ g, ∑ b, (y b : ℤ) • r g' b = 0) →
      (∀ i, E (u i false) = w i ∧ E (u i true) = p i • w' (ρ i)) →
      (∀ g i b c, E (t g b (u i c)) = r g b • E (u i c)) →
      (∀ i, v i = ∑ b, (x i b : ℤ) • u i b + g.elim 0 fun g =>
        if i = outer g then ∑ b, ∑ c, ν b c • t g b (u (inner g) c) else 0) →
      ((∀ i, E (v i) = 0) ↔ IsStep g ρ e (fun g => N • r g false) w w') := by
  cases g with
  | none =>
    refine ⟨0, fun {R H F} _ _ _ _ {E ρ p e r t w w' u v} he _ hu _ hv => forall_congr' fun i => ?_⟩
    rw [hv i, map_add, map_sum]
    simp only [map_zsmul]
    rw [relation_eq_zero_iff, (hu i).1, (hu i).2, Units.smul_def, he, smul_assoc, Option.elim_none,
      Option.elim_none, map_zero, smul_zero]
  | some g =>
    let z : ℤˣ := -(x (inner g) false * x (inner g) true)
    let z' : ℤˣ := -(y false * y true)
    let N : ℤ := -(x (outer g) false) * (ν false false + ν false true * z +
      (ν true false + ν true true * z) * z')
    refine ⟨N, fun {R H F} _ _ _ _ {E ρ p e r t w w' u v} he hr hu ht hv => ?_⟩
    have h1 : r g true = (z' : ℤ) • r g false := by
      have h := (relation_eq_zero_iff (c := 0)).1 ((add_zero _).trans (hr g rfl))
      rw [smul_zero, add_zero] at h
      rw [h, zsmul_zsmul_self]
    have h2 (h : w (inner g) = (z : ℤ) • p (inner g) • w' (ρ (inner g))) :
        p (inner g) • w' (ρ (inner g)) = (z : ℤ) • w (inner g) := by
      rw [h, zsmul_zsmul_self]
    have h3 (i) : E (v i) = 0 ↔ w i = e i • w' (ρ i) + (-(x i false) : ℤ) • if i = outer g then
        ∑ b, ∑ c, ν b c • r g b • E (u (inner g) c) else 0 := by
      rw [hv i, map_add, map_sum]
      simp only [map_zsmul]
      rw [relation_eq_zero_iff, (hu i).1, (hu i).2, Units.smul_def, he, smul_assoc,
        Option.elim_some]
      simp only [apply_ite E, map_sum, map_zsmul, ht, map_zero]
    have h4 (h : w (inner g) = (z : ℤ) • p (inner g) • w' (ρ (inner g))) :
        (-(x (outer g) false) : ℤ) • ∑ b, ∑ c, ν b c • r g b • E (u (inner g) c) =
          (N • r g false) • w (inner g) := by
      simp only [Fintype.sum_bool, (hu _).1, (hu _).2, h1, h2 h, smul_assoc,
        smul_comm (r g false) (_ : ℤ), N]
      generalize r g false • w (inner g) = c
      module
    have hk := (outer_ne_inner g).symm
    have h5 (h : w (inner g) = e (inner g) • w' (ρ (inner g))) (i) : E (v i) = 0 ↔
        w i = e i • w' (ρ i) + if i = outer g then (N • r g false) • w (inner g) else 0 := by
      rw [h3]
      by_cases hi : i = outer g
      · subst hi
        rw [if_pos rfl, if_pos rfl, h4 (by rwa [← smul_assoc, ← he, ← Units.smul_def])]
      · rw [if_neg hi, if_neg hi, smul_zero]
    refine ⟨fun h i => (h5 ?_ i).1 (h i), fun h i => (h5 ?_ i).2 (h i)⟩
    · have h6 := (h3 (inner g)).1 (h (inner g))
      rwa [if_neg hk, smul_zero, add_zero] at h6
    · have h6 := h (inner g)
      rwa [Option.elim_some, if_neg hk, add_zero] at h6

/-- The classes of the torus as products of powers. -/
def powers {G : Type} [CommGroup G] (x y : G) : Multiplicative (ℤ × ℤ) →* G :=
  .mk' (fun γ => x ^ γ.toAdd.1 * y ^ γ.toAdd.2) fun γ δ => by
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_mul_mul_comm]

/-- Classes of the torus with signs, as units. -/
def signed (τ : Multiplicative (ℤ × ℤ) →* R) : ℤˣ × Multiplicative (ℤ × ℤ) →* Rˣ :=
  (Units.map (Int.castRingHom R).toMonoidHom).noncommCoprod τ.toHomUnits fun x γ =>
    Units.ext (Int.cast_commute (x : ℤ) (τ γ))

theorem coe_signed (τ : Multiplicative (ℤ × ℤ) →* R) (c : ℤˣ × Multiplicative (ℤ × ℤ)) :
    (signed τ c : R) = (c.1 : ℤ) • τ c.2 :=
  (zsmul_eq_mul _ _).symm

theorem coe_signed_inv (τ : Multiplicative (ℤ × ℤ) →* R) (c : ℤˣ × Multiplicative (ℤ × ℤ)) :
    ((signed τ c)⁻¹ : Rˣ) = (c.1 : ℤ) • τ c.2⁻¹ := by
  rw [← map_inv, coe_signed, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self]

/-- The action of the classes of the torus on right modules. -/
def opClasses (τ : Multiplicative (ℤ × ℤ) →* R) : Multiplicative (ℤ × ℤ) →* Rᵐᵒᵖ where
  toFun γ := op (τ γ⁻¹)
  map_one' := by simp
  map_mul' γ δ := by rw [← op_mul, ← map_mul, mul_inv_rev]

/-- **Several steps in a row**, if the multiples of the inner strand are given by elements that are
the same up to units. -/
theorem exists_isStep_range (g : Option (Fin (n - 1) × Bool)) (σ : Equiv.Perm (Fin n))
    (x : ℕ → Fin n → ℤˣ × Multiplicative (ℤ × ℤ)) (ν : ℕ → ℤ) (ζ : ℕ → ℤˣ) {q : ℕ} (hq : 0 < q) :
    ∃ (N : ℤ) (z : ℤˣ), ∀ {R : Type} [Ring R] {θ : Multiplicative (ℤ × ℤ) →* R}
      {a : ℕ → Fin (n - 1) × Bool → R}, (∀ g' ∈ g, ∀ l < q, a l g' =
        (ζ l : ℤ) • (θ (x l (outer g')).2 * a (l + 1) g' * θ (x l (inner g')).2⁻¹)) →
      (∀ g' ∈ g, a 0 g' = (z : ℤ) • (θ (∏ l ∈ Finset.range q, x l (outer g')).2 * a q g' *
        θ (∏ l ∈ Finset.range q, x l (inner g')).2⁻¹)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module R H] {w : ℕ → Fin n → H},
        (∀ l < q, IsStep g (if l + 1 = q then σ else 1) (fun i => signed θ (x l i))
          (fun g => ν l • a l g) (w l) (w (l + 1))) →
        IsMove g σ (fun i => signed θ (∏ l ∈ Finset.range q, x l i)) (fun g => N • a q g)
          (w 0) (w q) := by
  have key (j : ℕ) (hj : j ≤ q) : ∃ (N : ℤ) (z : ℤˣ), ∀ {R : Type} [Ring R]
      {θ : Multiplicative (ℤ × ℤ) →* R} {a : ℕ → Fin (n - 1) × Bool → R},
      (∀ g' ∈ g, ∀ l < q, a l g' =
        (ζ l : ℤ) • (θ (x l (outer g')).2 * a (l + 1) g' * θ (x l (inner g')).2⁻¹)) →
      (∀ g' ∈ g, a 0 g' = (z : ℤ) • (θ (∏ l ∈ Finset.range j, x l (outer g')).2 * a j g' *
        θ (∏ l ∈ Finset.range j, x l (inner g')).2⁻¹)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module R H] {w : ℕ → Fin n → H},
        (∀ l < q, IsStep g (if l + 1 = q then σ else 1) (fun i => signed θ (x l i))
          (fun g => ν l • a l g) (w l) (w (l + 1))) →
        IsStep g (if j = q then σ else 1) (fun i => signed θ (∏ l ∈ Finset.range j, x l i))
          (fun g => N • a 0 g) (w 0) (w j) := by
    induction j with
    | zero =>
      refine ⟨0, 1, fun {R} _ {θ a} _ => ⟨by simp, fun {H} _ _ {w} _ i => ?_⟩⟩
      rw [if_neg hq.ne]
      cases g <;> simp
    | succ j ih =>
      obtain ⟨N, z, h⟩ := ih (by omega)
      refine ⟨N + g.elim 0 fun g => ν j * z * ((∏ l ∈ Finset.range j, x l (outer g)).1 *
        (∏ l ∈ Finset.range j, x l (inner g)).1 : ℤˣ), z * ζ j, fun {R} _ {θ a} h1 => ?_⟩
      obtain ⟨h3, h4⟩ := h h1
      refine ⟨fun g' hg' => ?_, fun {H} _ _ {w} h2 => ?_⟩
      · rw [h3 g' hg', h1 g' hg' j (by omega), Finset.prod_range_succ, Finset.prod_range_succ]
        simp only [Prod.snd_mul, mul_inv_rev, map_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
          Units.val_mul, mul_assoc]
      · replace h4 := h4 h2
        rw [if_neg (by omega)] at h4
        refine (h4.trans (h2 j (by omega))).congr (fun i => ?_) fun g' hg' => ?_
        · rw [Finset.prod_range_succ, map_mul]
        · have h5 : θ (∏ l ∈ Finset.range j, x l (outer g')).2 * a j g' *
              θ (∏ l ∈ Finset.range j, x l (inner g')).2⁻¹ = (z : ℤ) • a 0 g' := by
            rw [h3 g' hg', zsmul_zsmul_self]
          rw [coe_signed, coe_signed_inv, Option.mem_def.1 hg', Option.elim_some, add_smul,
            add_right_inj]
          simp only [mul_smul_comm, smul_mul_assoc, h5, smul_smul, Units.val_mul]
          congr 1
          ring
  obtain ⟨N, z, h⟩ := key q le_rfl
  refine ⟨N * z * g.elim 1 fun g => ((∏ l ∈ Finset.range q, x l (outer g)).1 *
    (∏ l ∈ Finset.range q, x l (inner g)).1 : ℤˣ), z, fun {R} _ {θ a} h1 => ?_⟩
  obtain ⟨h3, h4⟩ := h h1
  refine ⟨h3, fun {H} _ _ {w} h2 i => ?_⟩
  replace h4 := h4 h2
  rw [if_pos rfl] at h4
  rw [h4 i, smul_add, add_right_inj]
  cases g with
  | none => rw [Option.elim_none, Option.elim_none, smul_zero]
  | some g =>
    rw [Option.elim_some, Option.elim_some, Option.elim_some]
    split_ifs with hi
    · have h5 := h4 (inner g)
      rw [Option.elim_some, if_neg (outer_ne_inner g).symm, add_zero] at h5
      rw [hi, h5]
      beta_reduce
      rw [h3 g rfl, Units.smul_def, Units.smul_def, smul_smul, smul_smul, coe_signed, coe_signed]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, mul_one, Units.val_mul]
      congr 2
      linear_combination -(N * z * (∏ l ∈ Finset.range q, x l (inner g)).1 : ℤ) *
        Int.units_coe_mul_self (∏ l ∈ Finset.range q, x l (outer g)).1
    · rw [smul_zero]

end KnotContact.Thin

end
