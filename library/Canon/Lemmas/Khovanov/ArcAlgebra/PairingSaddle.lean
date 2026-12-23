import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A saddle between two-coloured pairings is a merge or a split

Two fixed-point-free involutions of a finite set, each exchanging the two colours of a two-colouring,
make the set into circles.  Re-pairing two pairs of one of them, respecting the colours, merges two
circles or splits one.  For crossingless matchings on a line the colour is the parity of the
position, so every saddle of a contraction cobordism is a merge or a split.
-/

namespace PairingSaddle

/-- Two points on one circle of two pairings. -/
def SameCircle {Z : Type*} (P Q : Z → Z) (x y : Z) : Prop :=
  Relation.EqvGen (fun x y => P x = y ∨ Q x = y) x y

/-- The pairing in which the pairs of `u` and `v` are exchanged for `{u, Q v}` and `{v, Q u}`. -/
def repair {Z : Type*} [DecidableEq Z] (Q : Z → Z) (u v : Z) : Z → Z :=
  fun z => if z = u then Q v else if z = v then Q u else if z = Q u then v
    else if z = Q v then u else Q z

section Cycle

variable {W : Type*} [Finite W] [DecidableEq W] (π : Equiv.Perm W) {u v : W}

open Equiv

omit [Finite W] in
/-- As long as the orbit of `u` meets neither `u` nor `v` again, composing with the transposition
makes `v` follow it. -/
theorem pow_mul_swap_apply {k : ℕ} (hk : ∀ i, 0 < i → i < k → (π ^ i) u ≠ u ∧ (π ^ i) u ≠ v) :
    ∀ i, 0 < i → i ≤ k → ((π * swap u v) ^ i) v = (π ^ i) u := by
  intro i hi hik
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne (hk i hi (by omega)).1 (hk i hi (by omega)).2]

/-- Composing with a transposition splits the cycle through both points. -/
theorem not_sameCycle_mul_swap (huv : u ≠ v) (h : π.SameCycle u v) :
    ¬(π * swap u v).SameCycle u v := by
  classical
  have hex : ∃ k, 0 < k ∧ (π ^ k) u = v := by
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, Nat.pos_of_ne_zero fun h0 => huv (by simpa [h0] using hk), hk⟩
  set k := Nat.find hex with hkdef
  obtain ⟨hk0, hkv⟩ := Nat.find_spec hex
  have hstep : ∀ i, 0 < i → i < k → (π ^ i) u ≠ u ∧ (π ^ i) u ≠ v := by
    refine fun i hi hik => ⟨fun e => ?_, fun e => Nat.find_min hex hik ⟨hi, e⟩⟩
    refine Nat.find_min hex (show k - i < k by omega) ⟨by omega, ?_⟩
    have := congrArg (π ^ (k - i)) e
    rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hik.le] at this
    exact this.symm.trans hkv
  have horb := pow_mul_swap_apply π hstep
  intro hc
  obtain ⟨j, hj⟩ := hc.symm.exists_nat_pow_eq
  have hper : ((π * swap u v) ^ k) v = v := (horb k hk0 le_rfl).trans hkv
  have hmul : ∀ q, ((π * swap u v) ^ (k * q)) v = v := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  rw [← Nat.mod_add_div j k, pow_add, Perm.mul_apply, hmul] at hj
  rcases Nat.eq_zero_or_pos (j % k) with h0 | h0
  · exact huv (by simpa [h0] using hj.symm)
  · exact (hstep _ h0 (Nat.mod_lt _ hk0)).1 ((horb _ h0 (Nat.mod_lt _ hk0).le).symm.trans hj)

/-- Composing with a transposition joins the cycles of the two points. -/
theorem sameCycle_mul_swap (h : ¬π.SameCycle u v) : (π * swap u v).SameCycle u v := by
  classical
  have hex : ∃ k, 0 < k ∧ (π ^ k) u = u := by
    refine ⟨orderOf π, orderOf_pos π, ?_⟩
    simp [pow_orderOf_eq_one]
  obtain ⟨hk0, hku⟩ := Nat.find_spec hex
  have hstep : ∀ i, 0 < i → i < Nat.find hex → (π ^ i) u ≠ u ∧ (π ^ i) u ≠ v := fun i hi hik =>
    ⟨fun e => Nat.find_min hex hik ⟨hi, e⟩, fun e => h ⟨i, by simpa using e⟩⟩
  exact Perm.SameCycle.symm ⟨(Nat.find hex : ℤ),
    by simpa using (pow_mul_swap_apply π hstep _ hk0 le_rfl).trans hku⟩

end Cycle

variable {Z : Type*} [DecidableEq Z] {χ : Z → Bool} {P Q : Z → Z} {u v : Z}

/-- The hypotheses on the pairings: both are involutions that exchange the colours, and the two
re-paired points have one colour. -/
structure IsColoured (χ : Z → Bool) (P Q : Z → Z) (u v : Z) : Prop where
  invol_left : Function.Involutive P
  invol_right : Function.Involutive Q
  flip_left : ∀ z, χ (P z) = !χ z
  flip_right : ∀ z, χ (Q z) = !χ z
  colour_eq : χ u = χ v
  ne : u ≠ v

/-- The values of the re-paired involution at the four points that it changes, and elsewhere. -/
theorem repair_apply (h : IsColoured χ P Q u v) :
    repair Q u v u = Q v ∧ repair Q u v v = Q u ∧ repair Q u v (Q u) = v ∧
      repair Q u v (Q v) = u ∧
      ∀ z, z ≠ u → z ≠ v → z ≠ Q u → z ≠ Q v → repair Q u v z = Q z := by
  have hQu : Q u ≠ u := fun e => by simpa [e] using h.flip_right u
  have hQv : Q v ≠ v := fun e => by simpa [e] using h.flip_right v
  have hu : Q u ≠ v := fun e => by simpa [e, h.colour_eq] using h.flip_right u
  have hv : Q v ≠ u := fun e => by simpa [e, h.colour_eq] using h.flip_right v
  have huv : Q v ≠ Q u := fun e => h.ne (h.invol_right.injective e).symm
  refine ⟨if_pos rfl, ?_, ?_, ?_, fun z h₁ h₂ h₃ h₄ => ?_⟩
  · simp only [repair, if_neg h.ne.symm, if_true]
  · simp only [repair, if_neg hQu, if_neg hu, if_true]
  · simp only [repair, if_neg hv, if_neg hQv, if_neg huv, if_true]
  · simp only [repair, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄]

/-- The re-paired involution again exchanges the colours. -/
theorem IsColoured.repair (h : IsColoured χ P Q u v) :
    IsColoured χ P (repair Q u v) u v where
  invol_left := h.invol_left
  flip_left := h.flip_left
  colour_eq := h.colour_eq
  ne := h.ne
  flip_right z := by
    simp only [PairingSaddle.repair]
    split_ifs <;> simp_all [h.flip_right, h.colour_eq]
  invol_right z := by
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := repair_apply h
    have hi := h.invol_right
    by_cases h₁ : z = u
    · subst h₁; rw [e₁, e₄]
    by_cases h₂ : z = v
    · subst h₂; rw [e₂, e₃]
    by_cases h₃ : z = Q u
    · subst h₃; rw [e₃, e₂]
    by_cases h₄ : z = Q v
    · subst h₄; rw [e₄, e₁]
    rw [e₅ z h₁ h₂ h₃ h₄, e₅ (Q z) (fun e => h₃ (e ▸ (hi z).symm))
      (fun e => h₄ (e ▸ (hi z).symm)) (fun e => h₁ (hi.injective e))
      (fun e => h₂ (hi.injective e)), hi z]

/-- Re-pairing twice gives back the pairing. -/
theorem repair_repair (h : IsColoured χ P Q u v) :
    PairingSaddle.repair (PairingSaddle.repair Q u v) u v = Q := by
  funext z
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := repair_apply h
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := repair_apply h.repair
  rw [e₁] at f₃
  rw [e₂] at f₄
  by_cases h₁ : z = u
  · subst h₁; rw [f₁, e₂]
  by_cases h₂ : z = v
  · subst h₂; rw [f₂, e₁]
  by_cases h₃ : z = Q u
  · subst h₃; rw [f₄, h.invol_right u]
  by_cases h₄ : z = Q v
  · subst h₄; rw [f₃, h.invol_right v]
  rw [f₅ z h₁ h₂ (e₁ ▸ h₄) (e₂ ▸ h₃), e₅ z h₁ h₂ h₃ h₄]

omit [DecidableEq Z] in
/-- The composite of the two pairings on the points of one colour. -/
def monodromy (hP : Function.Involutive P) (hQ : Function.Involutive Q)
    (fP : ∀ z, χ (P z) = !χ z) (fQ : ∀ z, χ (Q z) = !χ z) (c : Bool) :
    Equiv.Perm {z // χ z = c} where
  toFun z := ⟨P (Q z), by rw [fP, fQ, Bool.not_not, z.2]⟩
  invFun z := ⟨Q (P z), by rw [fQ, fP, Bool.not_not, z.2]⟩
  left_inv z := Subtype.ext (by simp [hP _, hQ _])
  right_inv z := Subtype.ext (by simp [hP _, hQ _])

omit [DecidableEq Z] in
/-- Two points of one colour are on one circle exactly when the monodromy joins them. -/
theorem sameCircle_iff_sameCycle [Finite Z] (hP : Function.Involutive P)
    (hQ : Function.Involutive Q) (fP : ∀ z, χ (P z) = !χ z) (fQ : ∀ z, χ (Q z) = !χ z)
    {c : Bool} (x y : {z // χ z = c}) :
    SameCircle P Q x y ↔ (monodromy hP hQ fP fQ c).SameCycle x y := by
  set π := monodromy hP hQ fP fQ c
  constructor
  · intro h
    let fold : Z → {z // χ z = c} := fun z =>
      if hz : χ z = c then ⟨z, hz⟩
      else ⟨P z, by rw [fP]; cases hc : χ z <;> cases c <;> simp_all⟩
    have hfold : ∀ z : {z // χ z = c}, fold z = z := fun z => by
      simp only [fold, dif_pos z.2]
    have key : ∀ a b, SameCircle P Q a b → π.SameCycle (fold a) (fold b) := fun a b hab => by
      induction hab with
      | rel a b h =>
        by_cases ha : χ a = c
        · have hb : χ b ≠ c := by
            rcases h with rfl | rfl <;> simp [fP, fQ, ha]
          simp only [fold, dif_pos ha, dif_neg hb]
          rcases h with rfl | rfl
          · exact ⟨0, Subtype.ext (hP a).symm⟩
          · exact ⟨1, Subtype.ext (by simp [π, monodromy])⟩
        · have hb : χ b = c := by
            rcases h with rfl | rfl <;> simp [fP, fQ] <;> cases hc : χ a <;> cases c <;> simp_all
          simp only [fold, dif_pos hb, dif_neg ha]
          rcases h with rfl | rfl
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact Equiv.Perm.SameCycle.symm ⟨1, Subtype.ext (by simp [π, monodromy, hQ _])⟩
      | refl a => exact Equiv.Perm.SameCycle.refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    simpa [hfold] using key _ _ h
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans _ _ _ ((Relation.EqvGen.rel _ _ (.inr rfl)).trans _ _ _
        (.rel _ _ (.inl rfl)))

/-- Re-pairing turns the monodromy by a transposition. -/
theorem monodromy_repair (h : IsColoured χ P Q u v) :
    monodromy h.invol_left h.repair.invol_right h.flip_left h.repair.flip_right (χ u) =
      monodromy h.invol_left h.invol_right h.flip_left h.flip_right (χ u) *
        Equiv.swap ⟨u, rfl⟩ ⟨v, h.colour_eq.symm⟩ := by
  ext ⟨z, hz⟩
  have hzu : z ≠ Q u := fun e => by simp [e, h.flip_right] at hz
  have hzv : z ≠ Q v := fun e => by simp [e, h.flip_right, h.colour_eq] at hz
  simp only [monodromy, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, repair, Equiv.swap_apply_def,
    Subtype.mk.injEq, if_neg hzu, if_neg hzv]
  split_ifs <;> simp_all

/-- Re-pairing separates two points on one circle. -/
theorem not_sameCircle_repair [Finite Z] (h : IsColoured χ P Q u v) (hs : SameCircle P Q u v) :
    ¬SameCircle P (repair Q u v) u v := by
  intro hs'
  refine not_sameCycle_mul_swap _ (fun e => h.ne (congrArg Subtype.val e))
    ((sameCircle_iff_sameCycle h.invol_left h.invol_right h.flip_left h.flip_right
      ⟨u, rfl⟩ ⟨v, h.colour_eq.symm⟩).1 hs) ?_
  rw [← monodromy_repair h]
  exact (sameCircle_iff_sameCycle h.invol_left h.repair.invol_right h.flip_left h.repair.flip_right
    ⟨u, rfl⟩ ⟨v, h.colour_eq.symm⟩).1 hs'

/-- Re-pairing joins two points on different circles. -/
theorem sameCircle_repair [Finite Z] (h : IsColoured χ P Q u v) (hs : ¬SameCircle P Q u v) :
    SameCircle P (repair Q u v) u v := by
  refine (sameCircle_iff_sameCycle h.invol_left h.repair.invol_right h.flip_left
    h.repair.flip_right ⟨u, rfl⟩ ⟨v, h.colour_eq.symm⟩).2 ?_
  rw [monodromy_repair h]
  exact sameCycle_mul_swap _ fun hc => hs ((sameCircle_iff_sameCycle h.invol_left h.invol_right
    h.flip_left h.flip_right ⟨u, rfl⟩ ⟨v, h.colour_eq.symm⟩).2 hc)

/-- A circle after re-pairing lies in a circle before it, with those of `u` and `v` joined. -/
theorem sameCircle_or_of_repair (_h : IsColoured χ P Q u v) {x y : Z}
    (hxy : SameCircle P (repair Q u v) x y) :
    SameCircle P Q x y ∨ ((SameCircle P Q x u ∨ SameCircle P Q x v) ∧
      (SameCircle P Q y u ∨ SameCircle P Q y v)) := by
  have hQ : ∀ z, SameCircle P Q (Q z) z := fun z =>
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have tr : ∀ {a b c}, SameCircle P Q a b → SameCircle P Q b c → SameCircle P Q a c :=
    fun h₁ h₂ => h₁.trans _ _ _ h₂
  induction hxy with
  | rel a b hab =>
    rcases hab with hab | hab
    · exact .inl (.rel _ _ (.inl hab))
    · simp only [repair] at hab
      split_ifs at hab with h1 h2 h3 h4 <;> subst hab
      · exact .inr ⟨.inl (h1 ▸ .refl _), .inr (hQ v)⟩
      · exact .inr ⟨.inr (h2 ▸ .refl _), .inl (hQ u)⟩
      · exact .inr ⟨.inl (h3 ▸ hQ u), .inr (.refl _)⟩
      · exact .inr ⟨.inr (h4 ▸ hQ v), .inl (.refl _)⟩
      · exact .inl (.rel _ _ (.inr rfl))
  | refl a => exact .inl (.refl _)
  | symm a b _ ih => exact ih.imp (fun e => e.symm _ _) And.symm
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with e₁ | ⟨ha, hb⟩ <;> rcases ih₂ with e₂ | ⟨hb', hc⟩
    · exact .inl (tr e₁ e₂)
    · exact .inr ⟨hb'.imp (tr e₁) (tr e₁), hc⟩
    · exact .inr ⟨ha, hb.imp (tr (e₂.symm _ _)) (tr (e₂.symm _ _))⟩
    · exact .inr ⟨ha, hc⟩

/-- When re-pairing joins `u` and `v`, its circles are the old ones with those two joined. -/
theorem sameCircle_repair_iff [Finite Z] (h : IsColoured χ P Q u v) (hs : ¬SameCircle P Q u v)
    (x y : Z) :
    SameCircle P (repair Q u v) x y ↔
      SameCircle P Q x y ∨ ((SameCircle P Q x u ∨ SameCircle P Q x v) ∧
        (SameCircle P Q y u ∨ SameCircle P Q y v)) := by
  refine ⟨sameCircle_or_of_repair h, ?_⟩
  have hj := sameCircle_repair h hs
  have key : ∀ {a b}, SameCircle P Q a b → SameCircle P (repair Q u v) a b := fun {a b} hab => by
    have := sameCircle_or_of_repair h.repair (x := a) (y := b) (by rwa [repair_repair h])
    rcases this with e | ⟨ha, hb⟩
    · exact e
    · exact (ha.elim id fun e => e.trans _ _ _ (hj.symm _ _)).trans _ _ _
        ((hb.elim id fun e => e.trans _ _ _ (hj.symm _ _)).symm _ _)
  rintro (e | ⟨ha, hb⟩)
  · exact key e
  · exact (ha.elim key fun e => (key e).trans _ _ _ (hj.symm _ _)).trans _ _ _
      ((hb.elim key fun e => (key e).trans _ _ _ (hj.symm _ _)).symm _ _)

/-- A saddle between coloured pairings merges two circles or splits one. -/
theorem mergeOrSplit [Finite Z] {A B : Type*} (f : Z → A) (g : Z → B)
    (h : IsColoured χ P Q u v) (hf : ∀ x y, f x = f y ↔ SameCircle P Q x y)
    (hg : ∀ x y, g x = g y ↔ SameCircle P (repair Q u v) x y) :
    KhovanovB.CubeCommutes.MergeOrSplit f g u v := by
  by_cases hs : SameCircle P Q u v
  · have hn := not_sameCircle_repair h hs
    refine .inr ⟨fun e => hn ((hg u v).1 e), (hf u v).2 hs, fun x y => ?_⟩
    have := sameCircle_repair_iff h.repair hn x y
    rw [repair_repair h] at this
    simpa only [hf, hg] using this
  · refine .inl ⟨fun e => hs ((hf u v).1 e), (hg u v).2 (sameCircle_repair h hs), fun x y => ?_⟩
    simpa only [hf, hg] using sameCircle_repair_iff h hs x y

end PairingSaddle
