/-
The degree of the sign of a union of two four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitSigns

/-!
# The degree of the sign of a union

Some ends of two four-orbifolds are joined in a neck.  If a limit on the neck or at another end
changes, the signs on the two halves and on the whole change by known factors.  So the sign in the
union law must change by their product.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsUnionDegree`: functions of the limits which change in
  this way.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsUnionDegree.mul_joined`,
  `FurtherProofs.Orbifold.LongNeck.IsUnionDegree.mul_left`,
  `FurtherProofs.Orbifold.LongNeck.IsUnionDegree.mul_right`: the changes are those of the
  signs on the halves and on the whole.
-/

open scoped Manifold ContDiff
open Function Manifold
open FurtherProofs.InstantonKnot (laterSum neg_one_pow_val_mul)

noncomputable section

namespace FurtherProofs.Orbifold

private theorem laterSum_congr {κ : Type*} {ε : κ → ℝ} {r : κ → ℕ} {v w : κ → ZMod 2} {k : κ}
    (h : ∀ j ≠ k, v j = w j) : laterSum ε r v k = laterSum ε r w k :=
  finsum_congr fun j => finsum_congr_Prop rfl fun hj => h j fun h => (h ▸ hj.2).false

namespace LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} [DecidableEq η]
  [DecidableEq κ] [DecidableEq κ']

/-- The function `q` of the limits `z` on the neck and of the limits `x` and `y` at the outer ends
of the halves changes with each limit like the signs on the halves and on the whole. -/
structure IsUnionDegree (ε : κ → ℝ) (ε' : κ' → ℝ) (r₁ : η ⊕ κ → ℕ) (r₂ : η ⊕ κ' → ℕ)
    (r : κ ⊕ κ' → ℕ) (dK : ∀ k, (K k).CriticalClass → ZMod 2)
    (dN : ∀ k, (N k).CriticalClass → ZMod 2) (dN' : ∀ k, (N' k).CriticalClass → ZMod 2)
    (a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2)
    (a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2)
    (q : (∀ k, (K k).CriticalClass) → (∀ k, (N k).CriticalClass) →
      (∀ k, (N' k).CriticalClass) → ZMod 2) : Prop where
  joined (z : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) (k : η) (t : (K k).CriticalClass) :
    q (update z k t) x y + q z x y = (dK k (z k) + dK k t) *
      (laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim (fun j => dK j (z j)) fun j => dN j (x j))
          (.inl k) +
        laterSum (Sum.elim (fun _ => -1) ε') r₂
          (Sum.elim (fun j => dK j (z j)) fun j => dN' j (y j)) (.inl k) +
        a' (Sum.rec z x) + a'' (Sum.rec z y) + (dK k (z k) + dK k t))
  left (z : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) (k : κ) (t : (N k).CriticalClass) :
    q z (update x k t) y + q z x y = (dN k (x k) + dN k t) *
      (laterSum (Sum.elim ε ε') r (Sum.elim (fun j => dN j (x j)) fun j => dN' j (y j)) (.inl k) +
        laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim (fun j => dK j (z j)) fun j => dN j (x j))
          (.inr k) +
        if ε k = 1 then 0 else a'' (Sum.rec z y))
  right (z : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) (k : κ') (t : (N' k).CriticalClass) :
    q z x (update y k t) + q z x y = (dN' k (y k) + dN' k t) *
      (laterSum (Sum.elim ε ε') r (Sum.elim (fun j => dN j (x j)) fun j => dN' j (y j)) (.inr k) +
        laterSum (Sum.elim (fun _ => -1) ε') r₂
          (Sum.elim (fun j => dK j (z j)) fun j => dN' j (y j)) (.inr k) +
        if ε' k = 1 then a' (Sum.rec z x) else 0)

omit [DecidableEq η] [DecidableEq κ] in
private theorem rec_eq (x : ∀ k, (Sum.elim K N k).CriticalClass) :
    (Sum.rec (fun j => x (.inl j)) (fun j => x (.inr j)) :
      ∀ k, (Sum.elim K N k).CriticalClass) = x :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

variable {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
  {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
  {dN' : ∀ k, (N' k).CriticalClass → ZMod 2}

omit [DecidableEq η] [DecidableEq κ] in
private theorem laterSum_rec (ε : η ⊕ κ → ℝ) (k : η ⊕ κ)
    (x : ∀ k, (Sum.elim K N k).CriticalClass) :
    laterSum ε r₁ (Sum.elim (fun j => dK j (x (.inl j))) fun j => dN j (x (.inr j))) k = laterSum ε
      r₁ (fun j => (Sum.rec dK dN : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2) j (x j)) k :=
  congrArg (laterSum ε r₁ · k) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

variable {a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2}
  {a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2}
  {a : (∀ k, (Sum.elim N N' k).CriticalClass) → ZMod 2}
  {q : (∀ k, (K k).CriticalClass) → (∀ k, (N k).CriticalClass) →
    (∀ k, (N' k).CriticalClass) → ZMod 2}
  (h : IsUnionDegree ε ε' r₁ r₂ r dK dN dN' a' a'' q)

section Classes

variable {x : ∀ k, (Sum.elim K N k).CriticalClass} {y : ∀ k, (Sum.elim K N' k).CriticalClass}
  {w : ∀ k, (Sum.elim N N' k).CriticalClass} (hxy : ∀ k, y (.inl k) = x (.inl k))
include h hxy

/-- A limit on the neck changes. -/
private theorem IsUnionDegree.update_joined (k : η) (t : (K k).CriticalClass)
    {x' : ∀ k, (Sum.elim K N k).CriticalClass} (hx' : x' = update x (.inl k) t)
    {y' : ∀ k, (Sum.elim K N' k).CriticalClass} (hy' : y' = update y (.inl k) t)
    (ha : a'' y' = a'' y + (dK k (x (.inl k)) + dK k t)) :
    q (fun j => x' (.inl j)) (fun j => x' (.inr j)) (fun j => y' (.inr j)) +
      q (fun j => x (.inl j)) (fun j => x (.inr j)) (fun j => y (.inr j)) =
        changeDegree (Sum.elim (fun _ => 1) ε) r₁ (Sum.rec dK dN) a' x (.inl k) t +
          (a'' y' * (dK k (x (.inl k)) + dK k t) + changeDegree (Sum.elim (fun _ => -1) ε') r₂
            (Sum.rec dK dN') a'' y' (.inl k) (y (.inl k))) := by
  subst hx' hy'
  have e1 : (fun j => update x (.inl k) t (.inl j)) = update (fun j => x (.inl j)) k t :=
    update_comp_eq_of_injective' x Sum.inl_injective k t
  have e2 : (fun j => update x (.inl k) t (.inr j)) = fun j => x (.inr j) :=
    update_comp_eq_of_forall_ne' x (i := .inl k) t fun _ => Sum.inr_ne_inl
  have e3 : (fun j => update y (.inl k) t (.inr j)) = fun j => y (.inr j) :=
    update_comp_eq_of_forall_ne' y (i := .inl k) t fun _ => Sum.inr_ne_inl
  have e4 : (Sum.rec (fun j => x (.inl j)) (fun j => y (.inr j)) :
      ∀ k, (Sum.elim K N' k).CriticalClass) = y :=
    funext (Sum.rec (fun j => (hxy j).symm) fun _ => rfl)
  have e5 : laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim (fun j => dK j (x (.inl j)))
      fun j => dN' j (y (.inr j))) (.inl k) =
        laterSum (Sum.elim (fun _ => -1) ε') r₂
          (Sum.elim (fun j => dK j (update y (.inl k) t (.inl j)))
            fun j => dN' j (update y (.inl k) t (.inr j))) (.inl k) := by
    refine laterSum_congr fun j hj => ?_
    rcases j with j | j
    · exact congrArg (dK j) ((hxy j).symm.trans (update_of_ne hj t y).symm)
    · exact congrArg (dN' j) (update_of_ne hj t y).symm
  have e6 : update y (.inl k) t (.inl k) = t :=
    update_self (β := fun k => (Sum.elim K N' k).CriticalClass) _ _ _
  unfold changeDegree
  rw [e1, e2, e3]
  refine (h.joined _ _ _ k t).trans ?_
  rw [e4, rec_eq x, laterSum_rec _ _ x, e5, laterSum_rec _ _ (update y (.inl k) t), ha]
  have key : ∀ u L L' a b : ZMod 2,
      u * (L + L' + a + b + u) = u * (L + a) + ((b + u) * u + u * (L' + 0)) := by decide
  refine (key _ _ _ _ _).trans (congrArg₂ (· + ·) (congrArg _ (congrArg _ (if_pos rfl).symm))
    (congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_))
      (congrArg _ (if_neg ?_).symm))))
  · exact congrArg (dK k) e6.symm
  · exact congrArg (dK k) (hxy k).symm
  · show ¬(-1 : ℝ) = 1
    norm_num

variable (hwx : ∀ k, w (.inl k) = x (.inr k)) (hwy : ∀ k, w (.inr k) = y (.inr k))
  (ha : a w = a' x + a'' y)
include hwx hwy ha

/-- A limit of the left half changes. -/
private theorem IsUnionDegree.update_left (k : κ) (t : (N k).CriticalClass)
    {x' : ∀ k, (Sum.elim K N k).CriticalClass} (hx' : x' = update x (.inr k) t) :
    q (fun j => x' (.inl j)) (fun j => x' (.inr j)) (fun j => y (.inr j)) +
      q (fun j => x (.inl j)) (fun j => x (.inr j)) (fun j => y (.inr j)) =
        changeDegree (Sum.elim ε ε') r (Sum.rec dN dN') a w (.inl k) t +
          ((dN k (x (.inr k)) + dN k t) * a'' y +
            changeDegree (Sum.elim (fun _ => 1) ε) r₁ (Sum.rec dK dN) a' x (.inr k) t) := by
  subst hx'
  have e1 : (fun j => update x (.inr k) t (.inr j)) = update (fun j => x (.inr j)) k t :=
    update_comp_eq_of_injective' x Sum.inr_injective k t
  have e2 : (fun j => update x (.inr k) t (.inl j)) = fun j => x (.inl j) :=
    update_comp_eq_of_forall_ne' x (i := .inr k) t fun _ => Sum.inl_ne_inr
  have e3 : (Sum.rec (fun j => x (.inl j)) (fun j => y (.inr j)) :
      ∀ k, (Sum.elim K N' k).CriticalClass) = y :=
    funext (Sum.rec (fun j => (hxy j).symm) fun _ => rfl)
  have e4 := laterSum_rec (dK := dN) (dN := dN') (r₁ := r) (Sum.elim ε ε') (.inl k) w
  simp only [hwx, hwy] at e4
  unfold changeDegree
  rw [e1, e2]
  refine (h.left _ _ _ k t).trans ?_
  rw [e3, laterSum_rec _ _ x, e4, ha]
  have key : ∀ u L L' a b : ZMod 2, ∀ p : Prop, [Decidable p] →
      u * (L + L' + if p then 0 else b) =
        u * (L + if p then a + b else 0) + (u * b + u * (L' + if p then a else 0)) := by
    intro u L L' a b p _
    split_ifs <;> revert u L L' a b <;> decide
  exact (key _ _ _ _ _ _).trans (congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg₂ (· + ·)
    (congrArg (dN k) (hwx k).symm) rfl) rfl) rfl)

/-- A limit of the right half changes. -/
private theorem IsUnionDegree.update_right (k : κ') (t : (N' k).CriticalClass)
    {y' : ∀ k, (Sum.elim K N' k).CriticalClass} (hy' : y' = update y (.inr k) t) :
    q (fun j => x (.inl j)) (fun j => x (.inr j)) (fun j => y' (.inr j)) +
      q (fun j => x (.inl j)) (fun j => x (.inr j)) (fun j => y (.inr j)) =
        changeDegree (Sum.elim ε ε') r (Sum.rec dN dN') a w (.inr k) t +
          changeDegree (Sum.elim (fun _ => -1) ε') r₂ (Sum.rec dK dN') a'' y (.inr k) t := by
  subst hy'
  have e1 : (fun j => update y (.inr k) t (.inr j)) = update (fun j => y (.inr j)) k t :=
    update_comp_eq_of_injective' y Sum.inr_injective k t
  have e2 := laterSum_rec (dK := dK) (dN := dN') (r₁ := r₂) (Sum.elim (fun _ => -1) ε') (.inr k) y
  have e3 := laterSum_rec (dK := dN) (dN := dN') (r₁ := r) (Sum.elim ε ε') (.inr k) w
  simp only [hxy] at e2
  simp only [hwx, hwy] at e3
  unfold changeDegree
  rw [e1]
  refine (h.right _ _ _ k t).trans ?_
  rw [rec_eq x, e2, e3, ha]
  have key : ∀ u L L' a b : ZMod 2, ∀ p : Prop, [Decidable p] →
      u * (L + L' + if p then a else 0) =
        u * (L + if p then a + b else 0) + u * (L' + if p then b else 0) := by
    intro u L L' a b p _
    split_ifs <;> revert u L L' a b <;> decide
  exact (key _ _ _ _ _ _).trans (congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg₂ (· + ·)
    (congrArg (dN' k) (hwy k).symm) rfl) rfl) rfl)

end Classes

/-- The classes of limits, if one of them changes. -/
private theorem mk_update (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ)
    (t : {B // (N k).term.IsCritical B}) : (fun j => (⟦update B k t j⟧ : (N j).CriticalClass)) =
      update (fun j => ⟦B j⟧) k ⟦t⟧ :=
  funext fun j => apply_update
    (fun j (B : {B // (N j).term.IsCritical B}) => (⟦B⟧ : (N j).CriticalClass)) B k t j

variable {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}}
  {C : ∀ k, {B // (Sum.elim N N' k).term.IsCritical B}} (hB : ∀ k, B' (.inl k) = B (.inl k))
include h hB

/-- **A limit on the neck** changes. -/
theorem IsUnionDegree.mul_joined (k : η) (t : {B // (K k).term.IsCritical B})
    (h' : (a' fun j => ⟦update B (.inl k) t j⟧) + (a' fun j => ⟦B j⟧) =
      dK k ⟦B (.inl k)⟧ + dK k ⟦t⟧)
    (h'' : (a'' fun j => ⟦update B' (.inl k) t j⟧) + (a'' fun j => ⟦B' j⟧) =
      dK k ⟦B' (.inl k)⟧ + dK k ⟦t⟧) :
    (-1 : ℤ) ^ (q (fun j => ⟦update B (.inl k) t (.inl j)⟧)
        (fun j => ⟦update B (.inl k) t (.inr j)⟧) fun j => ⟦update B' (.inl k) t (.inr j)⟧).val *
      (-1) ^ (q (fun j => ⟦B (.inl j)⟧) (fun j => ⟦B (.inr j)⟧) fun j => ⟦B' (.inr j)⟧).val =
        (-1) ^ (changeDegree (Sum.elim (fun _ => 1) ε) r₁ (Sum.rec dK dN) a' (fun j => ⟦B j⟧)
          (.inl k) ⟦t⟧).val *
        ((-1) ^ ((a'' fun j => ⟦update B' (.inl k) t j⟧) *
          ((a' fun j => ⟦update B (.inl k) t j⟧) + a' fun j => ⟦B j⟧)).val *
          (-1) ^ (changeDegree (Sum.elim (fun _ => -1) ε') r₂ (Sum.rec dK dN') a''
            (fun j => ⟦update B' (.inl k) t j⟧) (.inl k) ⟦B' (.inl k)⟧).val) := by
  rw [neg_one_pow_val_mul, neg_one_pow_val_mul, neg_one_pow_val_mul, h']
  refine congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (h.update_joined
    (x := fun j => ⟦B j⟧) (y := fun j => ⟦B' j⟧) (fun k => congrArg _ (hB k)) k ⟦t⟧
      (mk_update B (.inl k) t) (mk_update B' (.inl k) t) ?_)
  have key : ∀ a b c : ZMod 2, a + b = c → a = b + c := by decide
  exact key _ _ _ (h''.trans (congrArg (fun B => dK k ⟦B⟧ + dK k ⟦t⟧) (hB k)))

variable {a : (∀ k, (Sum.elim N N' k).CriticalClass) → ZMod 2}
  (hl : ∀ k, C (.inl k) = B (.inr k)) (hr : ∀ k, C (.inr k) = B' (.inr k))
  (ha : (a fun j => ⟦C j⟧) = (a' fun j => ⟦B j⟧) + a'' fun j => ⟦B' j⟧)
include hl hr ha

/-- **A limit of the left half** changes. -/
theorem IsUnionDegree.mul_left (k : κ) (t : {B // (N k).term.IsCritical B})
    (h' : (a' fun j => ⟦update B (.inr k) t j⟧) + (a' fun j => ⟦B j⟧) =
      dN k ⟦B (.inr k)⟧ + dN k ⟦t⟧) :
    (-1 : ℤ) ^ (q (fun j => ⟦update B (.inr k) t (.inl j)⟧)
        (fun j => ⟦update B (.inr k) t (.inr j)⟧) fun j => ⟦B' (.inr j)⟧).val *
      (-1) ^ (q (fun j => ⟦B (.inl j)⟧) (fun j => ⟦B (.inr j)⟧) fun j => ⟦B' (.inr j)⟧).val =
        (-1) ^ (changeDegree (Sum.elim ε ε') r (Sum.rec dN dN') a (fun j => ⟦C j⟧) (.inl k)
          ⟦t⟧).val *
        ((-1) ^ (((a' fun j => ⟦update B (.inr k) t j⟧) + a' fun j => ⟦B j⟧) *
            a'' fun j => ⟦B' j⟧).val *
          (-1) ^ (changeDegree (Sum.elim (fun _ => 1) ε) r₁ (Sum.rec dK dN) a' (fun j => ⟦B j⟧)
            (.inr k) ⟦t⟧).val) := by
  rw [neg_one_pow_val_mul, neg_one_pow_val_mul, neg_one_pow_val_mul, h']
  exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (h.update_left (x := fun j => ⟦B j⟧)
    (y := fun j => ⟦B' j⟧) (w := fun j => ⟦C j⟧) (fun k => congrArg _ (hB k))
      (fun k => congrArg _ (hl k)) (fun k => congrArg _ (hr k)) ha k ⟦t⟧ (mk_update B (.inr k) t))

/-- **A limit of the right half** changes. -/
theorem IsUnionDegree.mul_right (k : κ') (t : {B // (N' k).term.IsCritical B}) :
    (-1 : ℤ) ^ (q (fun j => ⟦B (.inl j)⟧) (fun j => ⟦B (.inr j)⟧)
        fun j => ⟦update B' (.inr k) t (.inr j)⟧).val *
      (-1) ^ (q (fun j => ⟦B (.inl j)⟧) (fun j => ⟦B (.inr j)⟧) fun j => ⟦B' (.inr j)⟧).val =
        (-1) ^ (changeDegree (Sum.elim ε ε') r (Sum.rec dN dN') a (fun j => ⟦C j⟧) (.inr k)
          ⟦t⟧).val *
          (-1) ^ (changeDegree (Sum.elim (fun _ => -1) ε') r₂ (Sum.rec dK dN') a''
            (fun j => ⟦B' j⟧) (.inr k) ⟦t⟧).val := by
  rw [neg_one_pow_val_mul, neg_one_pow_val_mul]
  exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (h.update_right (x := fun j => ⟦B j⟧)
    (y := fun j => ⟦B' j⟧) (w := fun j => ⟦C j⟧) (fun k => congrArg _ (hB k))
      (fun k => congrArg _ (hl k)) (fun k => congrArg _ (hr k)) ha k ⟦t⟧ (mk_update B' (.inr k) t))

end LongNeck

end FurtherProofs.Orbifold
