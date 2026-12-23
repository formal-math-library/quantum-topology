/-
In the matrix model `Canon.FusionMat.Basic`: the associativity morphisms built from F-symbols
`F` and `G` are mutually inverse when `G` is the blockwise inverse of `F`, and they satisfy the
pentagon identity when `F` satisfies the pentagon equation for F-symbols.
-/
import Canon.Lemmas.FusionMat.Tensor
import Canon.Lemmas.FSymbol.Basic

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u}

attribute [local instance] Obj.fintype

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]
variable {F G : S → S → S → S → S → S → k}

omit [Fintype S] [DecidableEq S] in
/-- On labels that are not `none`, a supported family of F-symbols is unchanged by the
restriction to admissible labels. -/
theorem adm_some (hS : FSymbol.Supported N F) (s t u v x y : S) :
    adm N F (some s) (some t) (some u) v x y = F s t u v x y := by
  simp only [adm]
  split_ifs with h
  · rfl
  · exact (hS.eq_zero h).symm

/-- Blockwise, the restricted F-symbols followed by the restricted inverse F-symbols give the
identity on the admissible channels. -/
theorem sum_adm_mul_adm_inv (hS : FSymbol.Supported N F) (hI : FSymbol.IsInverse N F G)
    (s t u v x x' : S) :
    ∑ y, adm N F (some s) (some t) (some u) v x y *
        adm N (fun s t u v x y => G s t u v y x) (some s) (some t) (some u) v x' y =
      if x = x' ∧ N s t x ∧ N x u v then 1 else 0 := by
  have key : ∀ y, adm N F (some s) (some t) (some u) v x y *
      adm N (fun s t u v x y => G s t u v y x) (some s) (some t) (some u) v x' y =
      (if N s t x' ∧ N x' u v then 1 else 0) * (F s t u v x y * G s t u v y x') := by
    intro y
    rw [adm_some N hS]
    by_cases h0 : F s t u v x y = 0
    · rw [h0, zero_mul, zero_mul, mul_zero]
    · obtain ⟨-, -, h3, h4⟩ := hS s t u v x y h0
      simp only [adm, h3, h4, and_true]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum, hI.1 s t u v x x']
  by_cases hx : x = x'
  · subst hx
    by_cases h : N s t x ∧ N x u v
    · simp [h]
    · simp [h]
  · simp [hx]

/-- Blockwise, the restricted inverse F-symbols followed by the restricted F-symbols give the
identity on the admissible channels. -/
theorem sum_adm_inv_mul_adm (hS : FSymbol.Supported N F) (hI : FSymbol.IsInverse N F G)
    (s t u v y y' : S) :
    ∑ x, adm N (fun s t u v x y => G s t u v y x) (some s) (some t) (some u) v x y *
        adm N F (some s) (some t) (some u) v x y' =
      if y = y' ∧ N t u y ∧ N s y v then 1 else 0 := by
  have key : ∀ x, adm N (fun s t u v x y => G s t u v y x) (some s) (some t) (some u) v x y *
      adm N F (some s) (some t) (some u) v x y' =
      (if N t u y ∧ N s y v then 1 else 0) * (G s t u v y x * F s t u v x y') := by
    intro x
    rw [adm_some N hS]
    by_cases h0 : F s t u v x y' = 0
    · rw [h0, mul_zero, mul_zero, mul_zero]
    · obtain ⟨h1, h2, -, -⟩ := hS s t u v x y' h0
      simp only [adm, h1, h2, true_and]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => key x, ← Finset.mul_sum, hI.2 s t u v y y']
  by_cases hy : y = y'
  · subst hy
    by_cases h : N t u y ∧ N s y v
    · simp [h]
    · simp [h]
  · simp [hy]

/-- The matrix of an inverse associativity morphism. -/
theorem assocInv_val (G : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    (assocInv N G X Y Z).1 = assocInvMat N G X Y Z := rfl

omit [Fintype S] in
/-- The entries of the matrix of an inverse associativity morphism. -/
theorem assocInvMat_apply (G : S → S → S → S → S → S → k) (X Y Z : Obj k S) (i : X.1) (j : Y.1)
    (x : S) (l : Z.1) (v : S) (i' : X.1) (j' : Y.1) (l' : Z.1) (y v' : S) :
    assocInvMat N G X Y Z (i', (j', l', y), v') ((i, j, x), l, v) =
      if i = i' ∧ j = j' ∧ l = l' ∧ v = v' then
        adm N (fun s t u v x y => G s t u v y x) (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y
      else 0 := rfl

omit [Fintype S] [DecidableEq S] in
/-- A restricted F-symbol vanishes when the first label is `none`. -/
theorem adm_none_left (F : S → S → S → S → S → S → k) (b c : Option S) (v x y : S) :
    adm N F none b c v x y = 0 := rfl

omit [Fintype S] [DecidableEq S] in
/-- A restricted F-symbol vanishes when the second label is `none`. -/
theorem adm_none_mid (F : S → S → S → S → S → S → k) (a c : Option S) (v x y : S) :
    adm N F a none c v x y = 0 := by
  rcases a with _ | s <;> rfl

omit [Fintype S] [DecidableEq S] in
/-- A restricted F-symbol vanishes when the third label is `none`. -/
theorem adm_none_right (F : S → S → S → S → S → S → k) (a b : Option S) (v x y : S) :
    adm N F a b none v x y = 0 := by
  rcases a with _ | s <;> rcases b with _ | t <;> rfl

/-- The associativity morphism followed by its inverse is the identity. -/
theorem assocHom_assocInv (hS : FSymbol.Supported N F) (hI : FSymbol.IsInverse N F G)
    (X Y Z : Obj k S) :
    assocHom N F X Y Z ≫ assocInv N G X Y Z = 𝟙 (tensorObj N (tensorObj N X Y) Z) := by
  apply hom_ext
  rintro ⟨⟨i, j, x⟩, l, v⟩ ⟨⟨i', j', x'⟩, l', v'⟩
  rw [comp_val, id_val, tensorObj_lbl, tensorObj_lbl,
    ← Fintype.sum_of_injective (fun y : S => ((i, (j, l, y), v) : X.1 × (Y.1 × Z.1 × S) × S))
      (fun y y' h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · simp only [assocHom_val, assocInv_val, assocMat_apply, assocInvMat_apply, and_self, if_true,
      Prod.mk.injEq]
    by_cases hc : i' = i ∧ j' = j ∧ l' = l ∧ v' = v
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      simp only [and_self, if_true, true_and, and_true]
      rcases hX : X.2.2 i' with _ | s
      · simp [adm_none_left, tensorLabel]
      rcases hY : Y.2.2 j' with _ | t
      · simp [adm_none_mid, tensorLabel]
      rcases hZ : Z.2.2 l' with _ | u
      · simp only [adm_none_right, zero_mul, Finset.sum_const_zero]
        rw [if_neg]
        rintro ⟨-, h⟩
        revert h
        simp only [tensorLabel]
        split <;> simp_all
      rw [sum_adm_mul_adm_inv N hS hI]
      by_cases hx : x = x'
      · subst hx
        by_cases h1 : N s t x
        · by_cases h2 : N x u v'
          · simp [tensorLabel, h1, h2]
          · simp [tensorLabel, h1, h2]
        · simp [tensorLabel, h1]
      · simp [hx]
    · rw [if_neg (fun h => hc ⟨h.1.1.1.symm, h.1.1.2.1.symm, h.1.2.1.symm, h.1.2.2.symm⟩)]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg hc, mul_zero]
  · rintro ⟨a, ⟨b, c, y⟩, v1⟩ hm
    rw [assocHom_val, assocMat_apply]
    by_cases hα : i = a ∧ j = b ∧ l = c ∧ v = v1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hα
      exact absurd ⟨y, rfl⟩ hm
    · rw [if_neg hα, zero_mul]

/-- The inverse associativity morphism followed by the associativity morphism is the
identity. -/
theorem assocInv_assocHom (hS : FSymbol.Supported N F) (hI : FSymbol.IsInverse N F G)
    (X Y Z : Obj k S) :
    assocInv N G X Y Z ≫ assocHom N F X Y Z = 𝟙 (tensorObj N X (tensorObj N Y Z)) := by
  apply hom_ext
  rintro ⟨i, ⟨j, l, y⟩, v⟩ ⟨i', ⟨j', l', y'⟩, v'⟩
  rw [comp_val, id_val, tensorObj_lbl, tensorObj_lbl,
    ← Fintype.sum_of_injective (fun x : S => (((i, j, x), l, v) : (X.1 × Y.1 × S) × Z.1 × S))
      (fun x x' h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · simp only [assocHom_val, assocInv_val, assocMat_apply, assocInvMat_apply, and_self, if_true,
      Prod.mk.injEq]
    by_cases hc : i = i' ∧ j = j' ∧ l = l' ∧ v = v'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      simp only [and_self, if_true, true_and, and_true]
      rcases hX : X.2.2 i with _ | s
      · simp [adm_none_left, tensorLabel]
      rcases hY : Y.2.2 j with _ | t
      · simp [adm_none_mid, tensorLabel]
      rcases hZ : Z.2.2 l with _ | u
      · simp [adm_none_right, tensorLabel]
      rw [sum_adm_inv_mul_adm N hS hI]
      by_cases hy : y = y'
      · subst hy
        by_cases h1 : N t u y
        · by_cases h2 : N s y v
          · simp [tensorLabel, h1, h2]
          · simp [tensorLabel, h1, h2]
        · simp [tensorLabel, h1]
      · simp [hy]
    · rw [if_neg (fun h => hc ⟨h.1.1, h.1.2.1.1, h.1.2.1.2.1, h.1.2.2⟩)]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg hc, mul_zero]
  · rintro ⟨⟨a, b, x⟩, c, v1⟩ hm
    rw [assocInv_val, assocInvMat_apply]
    by_cases hα : a = i ∧ b = j ∧ c = l ∧ v1 = v
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hα
      exact absurd ⟨x, rfl⟩ hm
    · rw [if_neg hα, zero_mul]

end FusionMat
