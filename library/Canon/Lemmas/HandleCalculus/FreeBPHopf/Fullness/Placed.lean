/-
Tangles placed between parallel strands.
-/
import Canon.Lemmas.Kirby.Handlebody.Bundle

/-!
# Tangles placed between parallel strands

A tangle from `a` to `b` ends, with `L` strands to its left and `R` to its right, read between
any numbers of ends equal to the totals, so that composites need no coherence morphisms.

## Main definitions

* `HandleCalculus.Strands.place`: the tangle between parallel strands.
* `HandleCalculus.Strands.xing`, `xingInv`: the crossings of two bundles.

## Main results

* `HandleCalculus.Strands.place_comm`: tangles placed apart commute.
* `HandleCalculus.Strands.xing_natural_left`, `xing_natural_right`: tangles pass crossings.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

namespace HandleCalculus.Strands

/-- The classes of tangles between two numbers of ends. -/
abbrev Tang (a b : ℕ) := (KirbyTangleCat.mk a) ⟶ ⟨b⟩

/-- Parallel strands between equal numbers of ends. -/
abbrev castEnds {a b : ℕ} (h : a = b) : Tang a b :=
  eqToHom (congrArg KirbyTangleCat.mk h)

/-- A tangle with `L` strands to its left and `R` strands to its right. -/
def place (L R : ℕ) {a b N N' : ℕ} (f : Tang a b) (h : L + a + R = N) (h' : L + b + R = N') :
    Tang N N' :=
  castEnds h.symm ≫ ((KirbyTangleCat.mk L) ◁ f) ▷ (KirbyTangleCat.mk R) ≫ castEnds h'

variable {a b c d L R L' R' N N' N'' : ℕ}

@[simp]
theorem castEnds_self (h : a = a) : castEnds h = 𝟙 (KirbyTangleCat.mk a) :=
  eqToHom_refl _ _

theorem place_heq (f : Tang a b) (h : L + a + R = N) (h' : L + b + R = N') :
    HEq (place L R f h h') (((KirbyTangleCat.mk L) ◁ f) ▷ (KirbyTangleCat.mk R)) := by
  rw [place, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem place_left_heq (f : Tang a b) (h : 0 + a + R = N) (h' : 0 + b + R = N') :
    HEq (place 0 R f h h') (f ▷ (KirbyTangleCat.mk R)) :=
  (place_heq f h h').trans
    (whiskerRight_heq rfl (congrArg mk (Nat.zero_add a)) (congrArg mk (Nat.zero_add b))
      (unit_whiskerLeft_heq f))

theorem place_right_heq (f : Tang a b) (h : L + a + 0 = N) (h' : L + b + 0 = N') :
    HEq (place L 0 f h h') ((KirbyTangleCat.mk L) ◁ f) :=
  (place_heq f h h').trans (whiskerRight_unit_heq _)

theorem place_congr {f : Tang a b} {g : Tang c d} (hL : L = L') (hR : R = R') (ha : a = c)
    (hb : b = d) (hf : HEq f g) (h : L + a + R = N) (h' : L + b + R = N') :
    place L R f h h' =
      place L' R' g (by subst_vars; rfl) (by subst_vars; rfl) := by
  subst hL hR ha hb hf
  rfl

theorem place_comp {M : ℕ} (f : Tang a b) (g : Tang b c) (h : L + a + R = N) (h' : L + b + R = M)
    (h'' : L + c + R = N') :
    place L R f h h' ≫ place L R g h' h'' = place L R (f ≫ g) h h'' := by
  subst h h' h''
  refine eq_of_heq ((comp_heq_comp rfl rfl rfl (place_heq f _ _) (place_heq g _ _)).trans ?_)
  refine HEq.trans ?_ (place_heq _ _ _).symm
  rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]

theorem place_id (h : L + a + R = N) (h' : L + a + R = N') :
    place L R (𝟙 (KirbyTangleCat.mk a)) h h' = castEnds (h.symm.trans h') := by
  subst h h'
  refine eq_of_heq ((place_heq _ _ _).trans ?_)
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  rfl

theorem place_castEnds (e : a = b) (h : L + a + R = N) (h' : L + b + R = N') :
    place L R (castEnds e) h h' = castEnds (h.symm.trans (by rw [e]; exact h')) := by
  subst e
  exact place_id h h'

@[simp]
theorem castEnds_comp_place {M : ℕ} (e : M = N) (f : Tang a b) (h : L + a + R = N)
    (h' : L + b + R = N') :
    castEnds e ≫ place L R f h h' = place L R f (h.trans e.symm) h' := by
  subst e
  simp

theorem place_zero (f : Tang a b) (h : 0 + a + 0 = N) (h' : 0 + b + 0 = N') :
    place 0 0 f h h' = castEnds (by omega) ≫ f ≫ castEnds (by omega) := by
  refine eq_of_heq ?_
  refine ((place_left_heq f h h').trans (whiskerRight_unit_heq f)).trans ?_
  rw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

theorem place_place {a' b' : ℕ} (f : Tang a b) (h : L' + a + R' = a') (h' : L' + b + R' = b')
    (H : L + a' + R = N) (H' : L + b' + R = N') :
    place L R (place L' R' f h h') H H' =
      place (L + L') (R' + R) f (by omega) (by omega) := by
  subst h h'
  refine eq_of_heq ((place_heq _ H H').trans (HEq.trans ?_ (place_heq _ _ _).symm))
  refine (whiskerRight_heq rfl rfl rfl (whiskerLeft_heq rfl rfl rfl
    (place_heq f rfl rfl))).trans ?_
  refine (whiskerRight_heq rfl ?_ ?_ (whisker_assoc_heq _ _ _).symm).trans ?_
  · exact congrArg mk (show L + (L' + a + R') = L + (L' + a) + R' by omega)
  · exact congrArg mk (show L + (L' + b + R') = L + (L' + b) + R' by omega)
  refine (whiskerRight_tensor_heq _ _ _).symm.trans (whiskerRight_heq rfl ?_ ?_
    (tensor_whiskerLeft_heq _ _ f).symm)
  · exact congrArg mk (show L + (L' + a) = L + L' + a by omega)
  · exact congrArg mk (show L + (L' + b) = L + L' + b by omega)

theorem place_comm_aux (f : Tang a b) (g : Tang c d) (M : ℕ) :
    place 0 (M + c) f (N := a + M + c) (N' := b + M + c) (by omega) (by omega) ≫
        place (b + M) 0 g (N' := b + M + d) rfl rfl =
      place (a + M) 0 g (N := a + M + c) rfl rfl ≫
        place 0 (M + d) f (N' := b + M + d) (by omega) (by omega) := by
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq
    (whisker_exchange f ((KirbyTangleCat.mk M) ◁ g)).symm).trans (HEq.symm ?_)))
  · exact comp_heq_comp (congrArg mk (Nat.add_assoc a M c)) (congrArg mk (Nat.add_assoc b M c))
      (congrArg mk (Nat.add_assoc b M d)) (place_left_heq f _ _)
      ((place_right_heq g _ _).trans (tensor_whiskerLeft_heq ⟨b⟩ ⟨M⟩ g))
  · exact comp_heq_comp (congrArg mk (Nat.add_assoc a M c)) (congrArg mk (Nat.add_assoc a M d))
      (congrArg mk (Nat.add_assoc b M d))
      ((place_right_heq g _ _).trans (tensor_whiskerLeft_heq ⟨a⟩ ⟨M⟩ g)) (place_left_heq f _ _)

/-- Tangles placed apart commute. -/
theorem place_comm {L'' R'' N₁ N₂ : ℕ} (f : Tang a b) (g : Tang c d) (M : ℕ)
    (hL' : L' = L + b + M) (hL'' : L'' = L + a + M) (hR : R = M + c + R')
    (hR'' : R'' = M + d + R') (h : L + a + R = N) (h₁ : L + b + R = N₁)
    (h₁' : L' + c + R' = N₁) (h' : L' + d + R' = N') (h₂ : L'' + d + R' = N₂) :
    place L R f h h₁ ≫ place L' R' g h₁' h' =
      place L'' R' g (by omega) h₂ ≫ place L R'' f (by omega) (by omega) := by
  subst hL' hL'' hR hR''
  have e := congrArg (fun t => place L R' t (N := N) (N' := N') (by omega) (by omega))
    (place_comm_aux f g M)
  rw [← place_comp (M := N₁) _ _ _ (by omega), ← place_comp (M := N₂) _ _ _ (by omega),
    place_place, place_place, place_place, place_place] at e
  simp only [Nat.add_zero, Nat.zero_add, ← Nat.add_assoc] at e
  exact e

/-- The crossing of `a` strands over `b` strands, moving right. -/
abbrev xing (a b : ℕ) : Tang (a + b) (b + a) :=
  (β_ (KirbyTangleCat.mk a) ⟨b⟩).hom

/-- The inverse of `xing`. -/
abbrev xingInv (a b : ℕ) : Tang (b + a) (a + b) :=
  (β_ (KirbyTangleCat.mk a) ⟨b⟩).inv

theorem xing_comp_xingInv (a b : ℕ) : xing a b ≫ xingInv a b = 𝟙 _ :=
  (β_ _ _).hom_inv_id

theorem xingInv_comp_xing (a b : ℕ) : xingInv a b ≫ xing a b = 𝟙 _ :=
  (β_ _ _).inv_hom_id

theorem xing_natural_left (f : Tang a b) (c : ℕ) :
    place 0 c f (N := a + c) (N' := b + c) (by omega) (by omega) ≫ xing b c =
      xing a c ≫ place c 0 f rfl rfl := by
  rw [eq_of_heq (place_left_heq f _ _), eq_of_heq (place_right_heq f _ _)]
  exact BraidedCategory.braiding_naturality_left f _

theorem xing_natural_right (g : Tang a b) (c : ℕ) :
    place c 0 g (N := c + a) (N' := c + b) rfl rfl ≫ xing c b =
      xing c a ≫ place 0 c g (by omega) (by omega) := by
  rw [eq_of_heq (place_left_heq g _ _), eq_of_heq (place_right_heq g _ _)]
  exact BraidedCategory.braiding_naturality_right _ g

theorem xingInv_natural_left (f : Tang a b) (c : ℕ) :
    place c 0 f (N := c + a) (N' := c + b) rfl rfl ≫ xingInv b c =
      xingInv a c ≫ place 0 c f (by omega) (by omega) := by
  rw [eq_of_heq (place_left_heq f _ _), eq_of_heq (place_right_heq f _ _)]
  exact BraidedCategory.braiding_inv_naturality_right _ f

theorem xing_add_right (a b c : ℕ) :
    xing a (b + c) = place 0 c (xing a b) (N' := b + a + c) (by omega) (by omega) ≫
      place b 0 (xing a c) (by omega) (by omega) := by
  have h := BraidedCategory.braiding_tensor_right_hom (KirbyTangleCat.mk a) ⟨b⟩ ⟨c⟩
  simp only [associator_eq, eqToIso.hom, eqToIso.inv] at h
  refine h.trans (eq_of_heq ?_)
  rw [eqToHom_comp_heq_iff]
  refine comp_heq_comp (congrArg mk (show a + b + c = a + (b + c) by omega)) rfl rfl
    (place_left_heq _ _ _).symm ?_
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (place_right_heq _ _ _).symm

theorem xing_add_left (a b c : ℕ) :
    xing (a + b) c = place a 0 (xing b c) (N' := a + c + b) (by omega) (by omega) ≫
      place 0 b (xing a c) (by omega) (by omega) := by
  have h := BraidedCategory.braiding_tensor_left_hom (KirbyTangleCat.mk a) ⟨b⟩ ⟨c⟩
  simp only [associator_eq, eqToIso.hom, eqToIso.inv] at h
  refine h.trans (eq_of_heq ?_)
  rw [eqToHom_comp_heq_iff]
  refine comp_heq_comp (congrArg mk (show a + (b + c) = a + b + c by omega))
    (congrArg mk (show a + (c + b) = a + c + b by omega)) rfl (place_right_heq _ _ _).symm ?_
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (place_left_heq _ _ _).symm

theorem xing_zero_right (a : ℕ) : xing a 0 = castEnds (by omega) := by
  change (β_ (KirbyTangleCat.mk a) (𝟙_ KirbyTangleCat)).hom = _
  rw [braiding_tensorUnit_right, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

theorem xing_zero_left (a : ℕ) : xing 0 a = castEnds (by omega) := by
  change (β_ (𝟙_ KirbyTangleCat) (KirbyTangleCat.mk a)).hom = _
  rw [braiding_tensorUnit_left, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

theorem xingInv_zero_left (a : ℕ) : xingInv 0 a = castEnds (by omega) := by
  rw [← Category.comp_id (xingInv 0 a)]
  exact (Iso.inv_comp_eq (β_ (KirbyTangleCat.mk 0) ⟨a⟩)).2
    (by rw [show (β_ (KirbyTangleCat.mk 0) ⟨a⟩).hom = _ from xing_zero_left a]; simp; rfl)

theorem xingInv_add_left (a b c : ℕ) :
    xingInv (a + b) c = place 0 b (xingInv a c) (N' := a + c + b) (by omega) (by omega) ≫
      place a 0 (xingInv b c) (by omega) (by omega) := by
  rw [← Category.comp_id (xingInv (a + b) c), ← Category.id_comp (place 0 b _ _ _ ≫ _)]
  refine (Iso.inv_comp_eq _).2 ?_
  rw [show (β_ (KirbyTangleCat.mk (a + b)) ⟨c⟩).hom = _ from xing_add_left a b c, Category.id_comp,
    Category.assoc, ← Category.assoc (place 0 b _ _ _), place_comp, xing_comp_xingInv, place_id,
    castEnds_self, Category.id_comp, place_comp, xing_comp_xingInv, place_id, castEnds_self]

end HandleCalculus.Strands
