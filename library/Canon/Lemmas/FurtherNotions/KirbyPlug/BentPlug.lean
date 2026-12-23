/-
A lower leg of the coupon of a foot is turned up.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Standing
import Canon.Lemmas.FurtherNotions.KirbyPlug.PassedFeet

/-!
# Coupons of feet with one lower leg turned up

All strands at the coupon of a foot run through the handle, those below as well as those above.  So
a strand below may be turned up round the side of the coupon: the coupon is the one with one strand
less below and one strand more above, which is bent down by a maximum.  The leftmost strand of the
first foot is the rightmost one of the second foot.

## Main results

* `FurtherNotions.KirbyPlug.plug_false_succ`: the leftmost lower leg of the coupon of the first foot is
  turned up.
* `FurtherNotions.KirbyPlug.plug_true_succ`: the rightmost lower leg of the coupon of the second foot is
  turned up.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

noncomputable section

namespace FurtherNotions.KirbyPlug

open KirbyHandles

/-- The nested maxima of two bundles: those of the second bundle lie inside. -/
theorem capAt_tensor_heq (n m : ℕ) : HEq (capAt (KirbyTangleCat.mk (n + m)))
    (KirbyTangleCat.mk n ◁ (capAt (KirbyTangleCat.mk m) ▷ KirbyTangleCat.mk n ≫
      (λ_ (KirbyTangleCat.mk n)).hom) ≫ capAt (KirbyTangleCat.mk n)) := by
  induction m with
  | zero =>
    have e : capAt (KirbyTangleCat.mk 0) ▷ KirbyTangleCat.mk n = 𝟙 _ :=
      id_whiskerRight (𝟙_ KirbyTangleCat) (KirbyTangleCat.mk n)
    rw [e, leftUnitor_eq, eqToIso.hom, Category.id_comp, whiskerLeft_eqToHom]
    exact (CategoryTheory.eqToHom_comp_heq _ _).symm
  | succ m ih =>
    change HEq (capAt (KirbyTangleCat.mk (n + m + 1))) _
    rw [capAt_succ, capAt_succ]
    refine (CategoryTheory.eqToHom_comp_heq _ _).trans ?_
    rw [comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight, Category.assoc, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]
    refine HEq.trans ?_ (CategoryTheory.eqToHom_comp_heq _ _).symm
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have e : n + m + (n + m) = n + (m + m + n) := by omega
    have e' : n + m + 2 + (n + m) = n + (m + 2 + m + n) := by omega
    exact comp_heq_comp (congrArg mk e') (congrArg mk e) rfl (whisker_add_heq n m capOne) ih

/-- Maxima of `k` strands, with `n` more strands on the right. -/
def capLeft (k n : ℕ) : KirbyTangleCat.mk k ⊗ (KirbyTangleCat.mk k ⊗ KirbyTangleCat.mk n) ⟶
    KirbyTangleCat.mk n :=
  (α_ _ _ _).inv ≫ capAt (KirbyTangleCat.mk k) ▷ KirbyTangleCat.mk n ≫ (λ_ _).hom

/-- Maxima of `k` strands beside `n` strands on the right, up to the brackets of the objects. -/
theorem capLeft_heq (k n : ℕ) :
    HEq (capLeft k n) (capAt (KirbyTangleCat.mk k) ▷ KirbyTangleCat.mk n) := by
  rw [capLeft, associator_eq, eqToIso.inv, leftUnitor_eq, eqToIso.hom]
  exact (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)

/-- Of `1 + m` maxima the outer one may be put in last. -/
theorem capLeft_add (m n : ℕ) : HEq (capLeft (1 + m) n)
    (strand ◁ capLeft m (1 + n) ≫ capLeft 1 n) := by
  have e₁ : 1 + m + (1 + m) = 1 + (m + m + 1) := by omega
  have e₂ : 1 + (m + m + 1) + n = 1 + (m + (m + (1 + n))) := by omega
  refine (capLeft_heq _ _).trans ((whiskerRight_heq rfl (congrArg mk e₁) rfl
    (capAt_tensor_heq 1 m)).trans ?_)
  rw [comp_whiskerRight]
  refine comp_heq_comp (congrArg mk e₂) (congrArg mk (Nat.add_assoc 1 1 n))
    (congrArg mk (Nat.zero_add n)) ?_ (capLeft_heq 1 n).symm
  refine (whisker_assoc_heq strand (KirbyTangleCat.mk n) _).trans
    (KirbyTangleCat.whiskerLeft_heq rfl
      (congrArg mk (show m + m + 1 + n = m + (m + (1 + n)) by omega)) rfl ?_)
  rw [comp_whiskerRight, leftUnitor_eq, eqToIso.hom, eqToHom_whiskerRight]
  exact (CategoryTheory.comp_eqToHom_heq _ _).trans
    ((whiskerRight_tensor_heq strand (KirbyTangleCat.mk n) _).symm.trans (capLeft_heq m _).symm)

/-- Maxima of `k` strands, with `n` more strands on the left. -/
def capRight (n k : ℕ) : (KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk k) ⊗ KirbyTangleCat.mk k ⟶
    KirbyTangleCat.mk n :=
  (α_ _ _ _).hom ≫ KirbyTangleCat.mk n ◁ capAt (KirbyTangleCat.mk k) ≫ (ρ_ _).hom

/-- Maxima of `k` strands beside `n` strands on the left, up to the brackets of the objects. -/
theorem capRight_heq (n k : ℕ) :
    HEq (capRight n k) (KirbyTangleCat.mk n ◁ capAt (KirbyTangleCat.mk k)) := by
  rw [capRight, associator_eq, eqToIso.hom, rightUnitor_eq, eqToIso.hom]
  exact (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)

/-- Of `m + 1` nested maxima the outer one may be put in last. -/
theorem capAt_succ_heq (m : ℕ) : HEq (capAt (KirbyTangleCat.mk (m + 1)))
    (strand ◁ (capAt (KirbyTangleCat.mk m) ▷ strand ≫ (λ_ strand).hom) ≫ capAt strand) := by
  have h (k : ℕ) (hk : k = 1 + m) : HEq (capAt (KirbyTangleCat.mk k))
      (capAt (KirbyTangleCat.mk (1 + m))) := by
    subst hk
    rfl
  exact (h _ (Nat.add_comm m 1)).trans (capAt_tensor_heq 1 m)

/-- Of `m + 1` maxima with `n` strands on the left the outer one may be put in last. -/
theorem capRight_add (n m : ℕ) : HEq (capRight n (m + 1))
    (capRight (n + 1) m ▷ strand ≫ capRight n 1) := by
  have e₁ : m + 1 + (m + 1) = 1 + (m + m + 1) := by omega
  have e₂ : n + (1 + (m + m + 1)) = n + 1 + m + m + 1 := by omega
  refine (capRight_heq _ _).trans ((KirbyTangleCat.whiskerLeft_heq rfl (congrArg mk e₁) rfl
    (capAt_succ_heq m)).trans ?_)
  rw [MonoidalCategory.whiskerLeft_comp]
  refine comp_heq_comp (congrArg mk e₂) (congrArg mk (Nat.add_assoc n 1 1).symm) rfl ?_
    (capRight_heq n 1).symm
  refine (tensor_whiskerLeft_heq (KirbyTangleCat.mk n) strand _).symm.trans ?_
  refine HEq.trans ?_ (whiskerRight_heq rfl (congrArg mk (Nat.add_assoc (n + 1) m m).symm) rfl
    (capRight_heq (n + 1) m).symm)
  refine HEq.trans ?_ (whisker_assoc_heq (KirbyTangleCat.mk (n + 1)) strand _).symm
  rw [MonoidalCategory.whiskerLeft_comp, leftUnitor_eq, eqToIso.hom, whiskerLeft_eqToHom]
  exact CategoryTheory.comp_eqToHom_heq _ _

/-- Strands on the left of a foot that is put in on the right, with the brackets moved. -/
theorem whiskerLeft_foot {D : Type*} [Category D] [MonoidalCategory D] {P M F F' G H : D}
    (x : 𝟙_ D ⟶ F) (e : F ⟶ F') (c : M ⊗ F' ⟶ G) (r : P ⊗ G ⟶ H) :
    P ◁ ((ρ_ M).inv ≫ M ◁ (x ≫ e) ≫ c) ≫ r = (ρ_ (P ⊗ M)).inv ≫ (P ⊗ M) ◁ x ≫
      (P ⊗ M) ◁ e ≫ (α_ P M F').hom ≫ P ◁ c ≫ r := by
  monoidal

/-- Strands on the right of a foot that is put in on the left, with the brackets moved. -/
theorem foot_whiskerRight {D : Type*} [Category D] [MonoidalCategory D] {P M F G H : D}
    (x : 𝟙_ D ⟶ F) (c : F ⊗ M ⟶ G) (r : G ⊗ P ⟶ H) :
    ((λ_ M).inv ≫ x ▷ M ≫ c) ▷ P ≫ r = (λ_ (M ⊗ P)).inv ≫ x ▷ (M ⊗ P) ≫
      (α_ F M P).inv ≫ c ▷ P ≫ r := by
  monoidal

section

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ} (j : Fin N)

open Enlargement

/-- The evaluation of `k` strands beside `n` strands on the right is `capLeft k n`. -/
theorem evaluation_capLeft (k n : ℕ) :
    (α_ (KirbyTangleCat.mk k)ᘁ (KirbyTangleCat.mk k) (KirbyTangleCat.mk n)).inv ≫
      ε_ (KirbyTangleCat.mk k) (KirbyTangleCat.mk k)ᘁ ▷ KirbyTangleCat.mk n ≫ (λ_ _).hom =
        capLeft k n := by
  have h : ε_ (KirbyTangleCat.mk k) (KirbyTangleCat.mk k)ᘁ = capAt (KirbyTangleCat.mk k) :=
    bundlePairing_evaluation _
  rw [h]
  rfl

/-- The first foot for two equal bundles of strands. -/
theorem firstFoot_congr {A B : KirbyTangleCat} (h : A = B) :
    (firstFoot A j : 𝟙_ (KirbyFeet N) ⟶ ⟨A⟩) ≫ (incl (eqToHom h) : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩) =
      firstFoot B j := by
  subst h
  exact Category.comp_id _

omit j in
/-- Maxima of `m` strands and then of one more strand are maxima of `1 + m` strands. -/
theorem capLeft_succ (m n : ℕ) (h : KirbyTangleCat.mk (1 + m) ⊗ KirbyTangleCat.mk n =
    KirbyTangleCat.mk m ⊗ KirbyTangleCat.mk (1 + n)) :
    (strand ⊗ KirbyTangleCat.mk m) ◁ eqToHom h ≫ (α_ _ _ _).hom ≫ strand ◁ capLeft m (1 + n) ≫
      capLeft 1 n = capLeft (1 + m) n := by
  rw [whiskerLeft_eqToHom, associator_eq, eqToIso.hom, eqToHom_trans_assoc]
  exact eq_of_heq ((CategoryTheory.eqToHom_comp_heq _ _).trans (capLeft_add m n).symm)

/-- The leftmost lower leg of the coupon of the first foot of a handle may be turned up round the
left side. -/
theorem plug_false_succ (m n : ℕ) : (plug j false (1 + m) n : (strands (1 + m) : KirbyFeet N) ⟶ _) =
    strands 1 ◁ plug j false m (1 + n) ≫ (α_ (strands 1) (strands 1) (strands n)).inv ≫
      (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ▷ strands n ≫
        (λ_ (strands n)).hom := by
  have h : KirbyTangleCat.mk (1 + m) ⊗ KirbyTangleCat.mk n =
      KirbyTangleCat.mk m ⊗ KirbyTangleCat.mk (1 + n) :=
    congrArg KirbyTangleCat.mk (show 1 + m + n = m + (1 + n) by omega)
  change firstPlug j (KirbyTangleCat.mk (1 + m)) (KirbyTangleCat.mk n) = strands 1 ◁
    firstPlug j (KirbyTangleCat.mk m) (KirbyTangleCat.mk (1 + n)) ≫ _
  rw [firstPlug, firstPlug, evaluation_capLeft, evaluation_capLeft, ← firstFoot_congr j h]
  refine Eq.trans ?_ (whiskerLeft_foot (P := (strands 1 : KirbyFeet N))
    (M := ⟨(KirbyTangleCat.mk m)ᘁ⟩) (firstFoot _ j) (incl (eqToHom h)) (incl (capLeft m (1 + n)))
    ((α_ (strands 1) (strands 1) (strands n)).inv ≫
      (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ▷ strands n ≫
        (λ_ (strands n)).hom)).symm
  have key : (incl (capLeft (1 + m) n) : (⟨(KirbyTangleCat.mk (1 + m))ᘁ⟩ ⊗
      ⟨KirbyTangleCat.mk (1 + m) ⊗ KirbyTangleCat.mk n⟩ : KirbyFeet N) ⟶ ⟨KirbyTangleCat.mk n⟩) =
      ((strands 1 : KirbyFeet N) ⊗ ⟨(KirbyTangleCat.mk m)ᘁ⟩) ◁ incl (eqToHom h) ≫
        (α_ _ _ _).hom ≫ strands 1 ◁ incl (capLeft m (1 + n)) ≫
          (α_ (strands 1) (strands 1) (strands n)).inv ≫
      (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ▷ strands n ≫
        (λ_ (strands n)).hom := by
    rw [← capLeft_succ m n h, Enlargement.associator_hom, Enlargement.associator_inv]
    have e : (λ_ (strands n : KirbyFeet N)).hom = incl (λ_ (KirbyTangleCat.mk n)).hom := rfl
    rw [e]
    erw [incl_whiskerRight, whiskerLeft_incl, whiskerLeft_incl, incl_comp, incl_comp, incl_comp,
      incl_comp, incl_comp]
    have e' : capLeft 1 n = (α_ strand strand (KirbyTangleCat.mk n)).inv ≫
        capOne ▷ KirbyTangleCat.mk n ≫ (λ_ _).hom := by
      rw [← nestedCap_strand]
      rfl
    rw [e']
    rfl
  rw [← key]
  rfl

/-- The evaluation of `k` strands beside `n` strands on the left is `capRight n k`. -/
theorem evaluation_capRight (n k : ℕ) :
    (α_ (KirbyTangleCat.mk n)ᘁ (KirbyTangleCat.mk k)ᘁ (KirbyTangleCat.mk k)).hom ≫
      (KirbyTangleCat.mk n)ᘁ ◁ ε_ (KirbyTangleCat.mk k) (KirbyTangleCat.mk k)ᘁ ≫ (ρ_ _).hom =
        capRight n k := by
  have h : ε_ (KirbyTangleCat.mk k) (KirbyTangleCat.mk k)ᘁ = capAt (KirbyTangleCat.mk k) :=
    bundlePairing_evaluation _
  rw [h]
  rfl

omit j in
/-- Maxima of `m` strands and then of one more strand are maxima of `m + 1` strands. -/
theorem capRight_succ (m n : ℕ) (h : KirbyTangleCat.mk (n + 1) ⊗ KirbyTangleCat.mk m =
    KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk (m + 1)) :
    eqToHom h ▷ KirbyTangleCat.mk (m + 1) ≫ capRight n (m + 1) =
      (α_ _ (KirbyTangleCat.mk m) strand).inv ≫ capRight (n + 1) m ▷ strand ≫ capRight n 1 := by
  rw [eqToHom_whiskerRight, associator_eq, eqToIso.inv]
  exact eq_of_heq ((CategoryTheory.eqToHom_comp_heq _ _).trans ((capRight_add n m).trans
    (CategoryTheory.eqToHom_comp_heq _ _).symm))

/-- The second foot for two equal bundles of strands. -/
theorem secondFoot_congr {A B P : KirbyTangleCat} (h : A = B) (hA : A = P) (hB : B = P) :
    (secondFoot A j : 𝟙_ (KirbyFeet N) ⟶ ⟨A⟩) ≫ (incl (eqToHom hA) : (⟨A⟩ : KirbyFeet N) ⟶ ⟨P⟩) =
      secondFoot B j ≫ (incl (eqToHom hB) : (⟨B⟩ : KirbyFeet N) ⟶ ⟨P⟩) := by
  subst h
  rfl

/-- The rightmost lower leg of the coupon of the second foot of a handle may be turned up round the
right side. -/
theorem plug_true_succ (m n : ℕ) : (plug j true (m + 1) n : (strands (m + 1) : KirbyFeet N) ⟶ _) =
    plug j true m (n + 1) ▷ strands 1 ≫ (α_ (strands n) (strands 1) (strands 1)).hom ≫
      strands n ◁ (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ≫
        (ρ_ (strands n)).hom := by
  have h : KirbyTangleCat.mk (n + 1) ⊗ KirbyTangleCat.mk m =
      KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk (m + 1) :=
    congrArg KirbyTangleCat.mk (show n + 1 + m = n + (m + 1) by omega)
  have h₁ : KirbyTangleCat.mk (m + 1) ⊗ KirbyTangleCat.mk n =
      KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk (m + 1) :=
    congrArg KirbyTangleCat.mk (Nat.add_comm _ _)
  have h₂ : KirbyTangleCat.mk m ⊗ KirbyTangleCat.mk (n + 1) =
      KirbyTangleCat.mk (n + 1) ⊗ KirbyTangleCat.mk m :=
    congrArg KirbyTangleCat.mk (Nat.add_comm _ _)
  change secondPlug j (KirbyTangleCat.mk (m + 1)) (KirbyTangleCat.mk n) =
    secondPlug j (KirbyTangleCat.mk m) (KirbyTangleCat.mk (n + 1)) ▷ strands 1 ≫ _
  have hf := secondFoot_congr (N := N) j (h₁.trans (h.symm.trans h₂.symm)) h₁ (h₂.trans h)
  rw [secondPlug, secondPlug, evaluation_capRight, evaluation_capRight, dualTensor_eq _ _ h₁,
    dualTensor_eq _ _ h₂]
  refine Eq.trans ?_ (foot_whiskerRight (P := (strands 1 : KirbyFeet N))
    (M := ⟨KirbyTangleCat.mk m⟩) (secondFoot _ j ≫ incl (eqToHom h₂)) (incl (capRight (n + 1) m))
    ((α_ (strands n) (strands 1) (strands 1)).hom ≫
      strands n ◁ (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ≫
        (ρ_ (strands n)).hom)).symm
  have key : (incl (eqToHom h) : (⟨KirbyTangleCat.mk (n + 1) ⊗ KirbyTangleCat.mk m⟩ :
      KirbyFeet N) ⟶ ⟨KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk (m + 1)⟩) ▷ strands (m + 1) ≫
        (incl (capRight n (m + 1)) : _ ⟶ strands n) =
      (α_ (⟨KirbyTangleCat.mk (n + 1) ⊗ KirbyTangleCat.mk m⟩ : KirbyFeet N) (strands m)
        (strands 1)).inv ≫ (incl (capRight (n + 1) m) : _ ⟶ strands (n + 1)) ▷ strands 1 ≫
          (α_ (strands n) (strands 1) (strands 1)).hom ≫
      strands n ◁ (incl capOne : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ _) ≫
        (ρ_ (strands n)).hom := by
    have e : (ρ_ (strands n : KirbyFeet N)).hom = incl (ρ_ (KirbyTangleCat.mk n)).hom := rfl
    have e' : capRight n 1 = (α_ (KirbyTangleCat.mk n) strand strand).hom ≫
        KirbyTangleCat.mk n ◁ capOne ≫ (ρ_ _).hom := by
      rw [← nestedCap_strand]
      rfl
    rw [e, Enlargement.associator_hom, Enlargement.associator_inv]
    erw [incl_whiskerRight, incl_whiskerRight, whiskerLeft_incl, incl_comp, incl_comp, incl_comp,
      incl_comp, incl_comp]
    exact congrArg incl ((capRight_succ m n h).trans (by rw [e']; rfl))
  have hf' : secondFoot (KirbyTangleCat.mk (m + 1) ⊗ KirbyTangleCat.mk n) j ≫
      (incl (eqToHom h₁) : (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) =
    (secondFoot (KirbyTangleCat.mk m ⊗ KirbyTangleCat.mk (n + 1)) j ≫
      (incl (eqToHom h₂) : (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩)) ≫ incl (eqToHom h) := by
    rw [hf, Category.assoc, incl_comp, eqToHom_trans]
  rw [hf', comp_whiskerRight _ (incl (eqToHom h)), Category.assoc]
  exact congrArg (fun z => (λ_ (strands (m + 1) : KirbyFeet N)).inv ≫
    ((secondFoot (KirbyTangleCat.mk m ⊗ KirbyTangleCat.mk (n + 1)) j ≫
      (incl (eqToHom h₂) : (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩)) ▷ strands (m + 1)) ≫ z) key

end

end FurtherNotions.KirbyPlug

end
