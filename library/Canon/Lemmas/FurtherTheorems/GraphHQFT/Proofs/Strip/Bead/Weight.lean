/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcFlip
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Dress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.States

/-!
# The weight of a graph with an inserted coupon

It is a combination of local sums over the states at the coupon.

## Main results

* `FurtherTheory.GraphHQFT.Dress.IsBead.exists_openWeight_eq`: the weights of both graphs.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function

universe w v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} {J : Γ.Insertion Γ'}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {ι : Type} {tip : ι → Fin Γ.arcs × Bool} {tip' : ι → Fin Γ'.arcs × Bool}

namespace Dress

/-- The weights of the coupons and of the ends on the boundary, for states of the ends of arcs. -/
def outerWeight (d : Dress F Γ tip) (out : ι → Bool) (b : ι → ℕ)
    (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C) (n : Γ.Leg ⊕ ι → ℕ) : k :=
  (∏ c, d.stateWeight ob n c) *
    ∏ᶠ a, d.endWeight out a (ob (.inr a) true true 1) (ob (.inr a) true false 1) (b a) (n (.inr a))

/-- The weight of a graph, with those of the coupons and ends apart. -/
theorem openWeight_eq_half [Fintype ι] (d : Dress F Γ tip) (ρ : Γ.Flank → Bool) (out : ι → Bool)
    (b : ι → ℕ) (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C) (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) :
    d.openWeight (k := k) ρ out b ob s = ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg ⊕ ι → ℕ),
      (∏ h, d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h) (m (endOf tip h).1) (n h)) *
        d.outerWeight out b ob n :=
  finsum_congr fun m => finsum_congr fun n => by
    rw [finprod_eq_prod_of_fintype]
    exact mul_assoc _ _ _

namespace IsBead

variable {d : Dress F Γ tip} {d' : Dress F Γ' tip'} {V U : D}
  {κ : ∀ (e : Bool) (A : C), A ⊗ F.obj (signed e V) ⟶ F.obj (signed e U) ⊗ A}
  (B : d.IsBead J d' V U κ) {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
  {ob' : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C}

include B

/-- The weights of the coupons and of the ends. -/
theorem outerWeight_eq (hU : ∀ {L R : C} (x : L ⟶ F.obj (signed (true != false) U) ⊗ R)
      (y : R ⟶ F.obj (signed (false != false) U) ⊗ L),
      StateSum.sphericalTrace k R (y ≫ asOutput F U true x) =
        StateSum.sphericalTrace k L (x ≫ asOutput F U false y))
    (hob : ∀ h o, ob' (J.endOld h) true o 1 = ob h true o 1)
    (hin : ∀ e, ob' (.inl (J.inner e)) true true 1 = ob' (.inl (J.inner !e)) true false 1)
    (out : ι → Bool) (b : ι → ℕ) (n : Γ'.Leg ⊕ ι → ℕ) :
    d'.outerWeight (k := k) out b ob' n = d.outerWeight out b ob (fun h => n (J.endOld h)) *
      StateSum.sphericalTrace k (ob' (.inl (J.inner true)) true true 1)
        (vec k _ (F.obj (signed (true != false) U) ⊗ ob' (.inl (J.inner true)) true false 1)
            (n (.inl (J.inner true))) ≫
          asOutput F U false (vec k _ _ (n (.inl (J.inner false))))) := by
  rw [outerWeight, ← J.coupon.prod_comp, Fintype.prod_option, B.stateWeight_inner hU hin]
  rw [mul_comm, mul_comm (StateSum.sphericalTrace k _ _), ← mul_assoc]
  refine congrArg (· * _) ((mul_comm _ _).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun c _ => B.stateWeight_old hob n c) (finprod_congr fun a => ?_)))
  refine (B.endWeight_eq out a _ _ _ _).trans ?_
  exact congrArg₂ (d.endWeight out a · · _ _) (hob (.inr a) true) (hob (.inr a) false)

variable {s : Γ.Leg ⊕ ι → Bool → Bool → ℕ} {s' : Γ'.Leg ⊕ ι → Bool → Bool → ℕ}
  {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool} (hρ : ∀ a o, ρ' (J.half a, o) = ρ (a, o))
  {h₂ : Γ.Leg ⊕ ι} (h₂' : endOf tip h₂ = (J.whole, true))

include h₂' in
/-- The half of an arc behind the new coupon. -/
theorem half_behind (m : Fin Γ'.arcs → ℕ) (q : ℕ) :
    d'.half (k := k) (J.endOld h₂) (fun o => ρ' (endOf tip' (J.endOld h₂), !o)) (ob' (J.endOld h₂))
      (s' (J.endOld h₂)) (m (endOf tip' (J.endOld h₂)).1) q =
        halfArc F (fun o => ρ' ((J.piece false, true), !o)) true (κ (true != false))
          (ob' (J.endOld h₂)) (s' (J.endOld h₂)) (m (J.piece false)) q := by
  refine (B.half_old h₂ _ _ _ _ q).trans ((B.half_end h₂' _ _ _ _ q).trans ?_)
  rw [B.endOf_old, h₂', J.half_whole, Bool.not_true]

/-- The half of an arc at the new coupon. -/
theorem half_inner' (e : Bool) (m : Fin Γ'.arcs → ℕ) (q : ℕ) :
    d'.half (k := k) (.inl (J.inner e)) (fun o => ρ' (endOf tip' (.inl (J.inner e)), !o))
      (ob' (.inl (J.inner e))) (s' (.inl (J.inner e))) (m (endOf tip' (.inl (J.inner e))).1) q =
        halfArc F (fun o => ρ' ((J.piece e, e), !o)) e (κ (e != false)) (ob' (.inl (J.inner e)))
          (s' (.inl (J.inner e))) (m (J.piece e)) q := by
  refine (B.half_inner e _ _ _ _ q).trans ?_
  rw [show endOf tip' (.inl (J.inner e)) = (J.piece e, e) from J.tip_inner e]

include hρ h₂' in
/-- The other halves of old arcs. -/
theorem half_other (ht : Function.Injective (endOf tip)) {h : Γ.Leg ⊕ ι} (hh : h ≠ h₂)
    (hob : ob' (J.endOld h) = ob h ∧ s' (J.endOld h) = s h) (m : Fin Γ'.arcs → ℕ) (q : ℕ) :
    d'.half (k := k) (J.endOld h) (fun o => ρ' (endOf tip' (J.endOld h), !o)) (ob' (J.endOld h))
      (s' (J.endOld h)) (m (endOf tip' (J.endOld h)).1) q =
        d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h) (m (J.arcOld (endOf tip h).1)) q := by
  refine (B.half_old h _ _ _ _ q).trans ?_
  rw [hob.1, hob.2, B.endOf_old]
  simp only [hρ]
  rw [J.half_eq fun h' => hh (ht (h'.trans h₂'.symm))]

include hρ h₂' in
open scoped Classical in
/-- The product of the weights of all halves of arcs. -/
theorem prod_half [Fintype ι] (ht : Function.Injective (endOf tip))
    (hob : ∀ h ≠ h₂, ob' (J.endOld h) = ob h ∧ s' (J.endOld h) = s h) (m : Fin Γ'.arcs → ℕ)
    (n : Γ'.Leg ⊕ ι → ℕ) :
    ∏ h, d'.half (k := k) h (fun o => ρ' (endOf tip' h, !o)) (ob' h) (s' h) (m (endOf tip' h).1)
        (n h) =
      (∏ h ∈ Finset.univ.erase h₂, d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h)
          (m (J.arcOld (endOf tip h).1)) (n (J.endOld h))) *
        (halfArc F (fun o => ρ' ((J.piece true, true), !o)) true (κ (true != false))
            (ob' (.inl (J.inner true))) (s' (.inl (J.inner true))) (m (J.piece true))
              (n (.inl (J.inner true))) *
          halfArc F (fun o => ρ' ((J.piece false, false), !o)) false (κ (false != false))
            (ob' (.inl (J.inner false))) (s' (.inl (J.inner false))) (m (J.piece false))
              (n (.inl (J.inner false))) *
          halfArc F (fun o => ρ' ((J.piece false, true), !o)) true (κ (true != false))
            (ob' (J.endOld h₂)) (s' (J.endOld h₂)) (m (J.piece false)) (n (J.endOld h₂))) := by
  rw [← (Equiv.ofBijective _ (J.bijective_end ι)).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_bool, ← Finset.prod_erase_mul _ _ (Finset.mem_univ h₂)]
  refine ((mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))).trans ?_
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun h hh =>
    B.half_other hρ h₂' ht (Finset.ne_of_mem_erase hh) (hob h (Finset.ne_of_mem_erase hh)) m _)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (B.half_inner' true m _) (B.half_inner' false m _))
        (B.half_behind h₂' m _))

end IsBead

/-- There are finitely many states of the halves of all arcs. -/
theorem exists_half_eq_zero [Finite ι] (d : Dress F Γ tip) (ρ : Γ.Leg ⊕ ι → Bool → Bool)
    (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C) (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) :
    ∃ N, ∀ h p q, N ≤ p ∨ N ≤ q → d.half (k := k) h (ρ h) (ob h) (s h) p q = 0 := by
  classical
  have := Fintype.ofFinite ι
  choose N hN using fun h => exists_halfArc_eq_zero (k := k) (F := F) (e := (endOf tip h).2)
    (κ := d.pass h) (s := s h) (ρ h) (ob h)
  have h₁ : ∀ h, N h ≤ Finset.univ.sup N := fun h => Finset.le_sup (Finset.mem_univ h)
  exact ⟨_, fun h p q hp => hN h p q (hp.imp (h₁ h).trans (h₁ h).trans)⟩

namespace IsBead

variable {d : Dress F Γ tip} {d' : Dress F Γ' tip'} {V U : D}
  {κ : ∀ (e : Bool) (A : C), A ⊗ F.obj (signed e V) ⟶ F.obj (signed e U) ⊗ A}
  (B : d.IsBead J d' V U κ) {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool} {h₂ : Γ.Leg ⊕ ι}
  (h₂' : endOf tip h₂ = (J.whole, true)) (out : ι → Bool) (b : ι → ℕ)

variable (J F κ) in
/-- The weight of the three halves of arcs beside the new coupon and of this coupon. -/
def innerWeight (ρ' : Γ'.Flank → Bool) (h₂ : Γ.Leg ⊕ ι) (ob' : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C)
    (s' : Γ'.Leg ⊕ ι → Bool → Bool → ℕ) (p q m₂ n₁ n₂ : ℕ) : k :=
  halfArc F (fun o => ρ' ((J.piece true, true), !o)) true (κ (true != false))
      (ob' (.inl (J.inner true))) (s' (.inl (J.inner true))) p n₁ *
    halfArc F (fun o => ρ' ((J.piece false, false), !o)) false (κ (false != false))
      (ob' (.inl (J.inner false))) (s' (.inl (J.inner false))) m₂ n₂ *
    halfArc F (fun o => ρ' ((J.piece false, true), !o)) true (κ (true != false))
      (ob' (J.endOld h₂)) (s' (J.endOld h₂)) m₂ q *
    StateSum.sphericalTrace k (ob' (.inl (J.inner true)) true true 1)
      (vec k _ (F.obj (signed (true != false) U) ⊗ ob' (.inl (J.inner true)) true false 1) n₁ ≫
        asOutput F U false (vec k _ _ n₂))

include B h₂'

open scoped Classical in
/-- The weight of the graph without the coupon. -/
theorem openWeight_old [Fintype ι] (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C)
    (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) :
    d.openWeight (k := k) ρ out b ob s = ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg ⊕ ι → ℕ),
      (∏ h ∈ Finset.univ.erase h₂, d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h)
        (m (endOf tip h).1) (n h)) * d.outerWeight out b ob n *
          halfArc F (fun o => ρ ((J.whole, true), !o)) true (κ (true != false)) (ob h₂) (s h₂)
            (m (endOf tip h₂).1) (n h₂) := by
  refine (d.openWeight_eq_half ρ out b ob s).trans (finsum_congr fun m => finsum_congr fun n => ?_)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ h₂), mul_right_comm]
  refine congrArg _ ((B.half_end h₂' _ _ _ _ _).trans ?_)
  rw [h₂']

open scoped Classical in
/-- The weight of the graph with the coupon. -/
theorem openWeight_new [Fintype ι] (ht : Bijective (endOf tip))
    (hU : ∀ {L R : C} (x : L ⟶ F.obj (signed (true != false) U) ⊗ R)
      (y : R ⟶ F.obj (signed (false != false) U) ⊗ L),
      StateSum.sphericalTrace k R (y ≫ asOutput F U true x) =
        StateSum.sphericalTrace k L (x ≫ asOutput F U false y))
    (hρ : ∀ a o, ρ' (J.half a, o) = ρ (a, o)) {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
    {s : Γ.Leg ⊕ ι → Bool → Bool → ℕ} {ob' : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
    {s' : Γ'.Leg ⊕ ι → Bool → Bool → ℕ}
    (hob : ∀ h ≠ h₂, ob' (J.endOld h) = ob h ∧ s' (J.endOld h) = s h)
    (hob₂ : ∀ o, ob' (J.endOld h₂) true o 1 = ob h₂ true o 1)
    (hin : ∀ e, ob' (.inl (J.inner e)) true true 1 = ob' (.inl (J.inner !e)) true false 1) :
    d'.openWeight (k := k) ρ' out b ob' s' = ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg ⊕ ι → ℕ),
      (∏ h ∈ Finset.univ.erase h₂, d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h)
        (m (endOf tip h).1) (n h)) * d.outerWeight out b ob n *
          ∑ᶠ (m₂ : ℕ) (n₁ : ℕ) (n₂ : ℕ), innerWeight J F κ ρ' h₂ ob' s' (m (endOf tip h₂).1) (n h₂)
            m₂ n₁ n₂ := by
  refine (d'.openWeight_eq_half ρ' out b ob' s').trans ?_
  obtain ⟨N, hN⟩ := d'.exists_half_eq_zero (k := k) (fun h o => ρ' (endOf tip' h, !o)) ob' s'
  have hob' : ∀ h o, ob' (J.endOld h) true o 1 = ob h true o 1 := fun h o => by
    by_cases hh : h = h₂
    · exact hh ▸ hob₂ o
    · rw [(hob h hh).1]
  refine (finsum_option_sum (Equiv.ofBijective _ J.bijective_arc)
    (Equiv.ofBijective _ (J.bijective_end ι)) N ?_ (g := fun m n m₂ n₁ n₂ =>
      (∏ h ∈ Finset.univ.erase h₂, d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h)
        (m (endOf tip h).1) (n h)) * d.outerWeight out b ob n *
          innerWeight J F κ ρ' h₂ ob' s' (m (endOf tip h₂).1) (n h₂) m₂ n₁ n₂) ?_).trans ?_
  · have key : ∀ a, ∃ h, (endOf tip' h).1 = a := fun a => by
      obtain ⟨_ | r, rfl⟩ := J.bijective_arc.2 a
      · exact ⟨.inl (J.inner false), congrArg Prod.fst (J.tip_inner false)⟩
      · obtain ⟨h, hh⟩ := ht.2 (r, false)
        exact ⟨J.endOld h, congrArg Prod.fst ((B.endOf_old h).trans (congrArg J.half hh))⟩
    intro m n hm
    obtain ⟨h, hh⟩ : ∃ h, N ≤ m (endOf tip' h).1 ∨ N ≤ n h := by
      rcases hm with ⟨a, ha⟩ | ⟨h, hh⟩
      · obtain ⟨h, rfl⟩ := key a
        exact ⟨h, .inl ha⟩
      · exact ⟨h, .inr hh⟩
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ h) (hN h _ _ hh)) _
  · intro m n
    rw [B.prod_half hρ h₂' ht.1 hob, B.outerWeight_eq hU hob' hin, mul_mul_mul_comm]
    refine congrArg _ (congrArg (· * _) (congrArg (· * _) (congrArg (· * _) ?_)))
    refine congrArg (fun r => halfArc F _ true (κ (true != false)) _ _ (m r) _) ?_
    exact (congrArg Prod.fst (J.half_whole false)).symm.trans
      (congrArg (fun a : Fin Γ.arcs × Bool => J.arcOld a.1) h₂'.symm)
  · simp only [← mul_finsum]

end IsBead

/-- WEIGHT: **the weights of both graphs** are the same combination of weights of one half of the
divided arc and of local sums at the new coupon. -/
theorem IsBead.exists_openWeight_eq {d : Dress F Γ tip} {d' : Dress F Γ' tip'} {V U : D}
    {κ : ∀ (e : Bool) (A : C), A ⊗ F.obj (signed e V) ⟶ F.obj (signed e U) ⊗ A}
    (B : d.IsBead J d' V U κ)
    (hU : ∀ {L R : C} (x : L ⟶ F.obj (signed (true != false) U) ⊗ R)
      (y : R ⟶ F.obj (signed (false != false) U) ⊗ L),
      StateSum.sphericalTrace k R (y ≫ asOutput F U true x) =
        StateSum.sphericalTrace k L (x ≫ asOutput F U false y))
    (ht : Function.Bijective (endOf tip)) [Finite ι] {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool}
    (hρ : ∀ a o, ρ' (J.half a, o) = ρ (a, o)) (out : ι → Bool) (b : ι → ℕ) {h₂ : Γ.Leg ⊕ ι}
    (h₂' : endOf tip h₂ = (J.whole, true)) (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C)
    (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) : ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k),
      d.openWeight ρ out b ob s = ∑ x ∈ S, c x * halfArc F (fun o => ρ ((J.whole, true), !o)) true
        (κ (true != false)) (ob h₂) (s h₂) x.1 x.2 ∧
      ∀ (ob' : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C) (s' : Γ'.Leg ⊕ ι → Bool → Bool → ℕ),
        (∀ h ≠ h₂, ob' (J.endOld h) = ob h ∧ s' (J.endOld h) = s h) →
        (∀ o, ob' (J.endOld h₂) true o 1 = ob h₂ true o 1) →
        (∀ e, ob' (.inl (J.inner e)) true true 1 = ob' (.inl (J.inner !e)) true false 1) →
        d'.openWeight ρ' out b ob' s' = ∑ x ∈ S, c x * ∑ᶠ (m₂ : ℕ) (n₁ : ℕ) (n₂ : ℕ),
          halfArc F (fun o => ρ' ((J.piece true, true), !o)) true (κ (true != false))
              (ob' (.inl (J.inner true))) (s' (.inl (J.inner true))) x.1 n₁ *
            halfArc F (fun o => ρ' ((J.piece false, false), !o)) false (κ (false != false))
              (ob' (.inl (J.inner false))) (s' (.inl (J.inner false))) m₂ n₂ *
            halfArc F (fun o => ρ' ((J.piece false, true), !o)) true (κ (true != false))
              (ob' (J.endOld h₂)) (s' (J.endOld h₂)) m₂ x.2 *
            StateSum.sphericalTrace k (ob' (.inl (J.inner true)) true true 1)
              (vec k _ (F.obj (signed (true != false) U) ⊗ ob' (.inl (J.inner true)) true false 1)
                n₁ ≫ asOutput F U false (vec k _ _ n₂)) := by
  classical
  have := Fintype.ofFinite ι
  have hr : ∀ r, ∃ h ≠ h₂, (endOf tip h).1 = r := fun r => by
    obtain ⟨h, hh⟩ := ht.2 (r, false)
    refine ⟨h, fun h' => ?_, congrArg Prod.fst hh⟩
    subst h'
    exact Bool.false_ne_true (congrArg Prod.snd (hh.symm.trans h₂'))
  obtain ⟨N, hN⟩ := d.exists_half_eq_zero (k := k) (fun h o => ρ (endOf tip h, !o)) ob s
  obtain ⟨S, c, hS⟩ := exists_finsum_eq_sum (fun h => (endOf tip h).1) h₂ hr
    (T := fun h => d.half h (fun o => ρ (endOf tip h, !o)) (ob h) (s h)) (fun h => ⟨N, hN h⟩)
    (d.outerWeight out b ob)
    (Module.finrank k (ob h₂ true true 1 ⟶ F.obj (signed (true != false) U) ⊗ ob h₂ true false 1))
  refine ⟨S, c, (B.openWeight_old h₂' out b ob s).trans (hS _ fun p q hq => ?_),
    fun ob' s' hob hob₂ hin => (B.openWeight_new h₂' out b ht hU hρ hob hob₂ hin).trans
      (hS (fun p q => ∑ᶠ (m₂ : ℕ) (n₁ : ℕ) (n₂ : ℕ),
        IsBead.innerWeight J F κ ρ' h₂ ob' s' p q m₂ n₁ n₂) fun p q hq => ?_)⟩
  · rw [halfArc, covec_eq_zero hq, Limits.comp_zero, map_zero]
  · have h₁ : ∀ m₂, halfArc (k := k) F (fun o => ρ' ((J.piece false, true), !o)) true
        (κ (true != false)) (ob' (J.endOld h₂)) (s' (J.endOld h₂)) m₂ q = 0 := fun m₂ => by
      rw [halfArc, covec_eq_zero ?_, Limits.comp_zero, map_zero]
      rwa [hob₂, hob₂]
    refine finsum_eq_zero_of_forall_eq_zero fun m₂ => finsum_eq_zero_of_forall_eq_zero fun n₁ =>
      finsum_eq_zero_of_forall_eq_zero fun n₂ => ?_
    rw [IsBead.innerWeight, h₁, mul_zero, zero_mul]

end Dress

end FurtherTheory.GraphHQFT

end
