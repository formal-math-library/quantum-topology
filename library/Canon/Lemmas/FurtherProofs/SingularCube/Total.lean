/-
Differential groups made of finitely many groups and maps between them.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Complexes made of finitely many groups

Let groups `M v` and maps `f v w` between them be given.  On the product of the groups with index in
a finite set `S` the sum of the maps is an endomorphism.  If its square is zero, it has a homology.

If all maps go down in an order and the parts at single places of the order have no homology, then
the whole has none.  If a complex without homology consists of a lower and an upper part, then both
parts have the same homology.

## Main definitions

* `FurtherProofs.SingularCube.total f S x w`: the sum of the maps into `M w`.
* `FurtherProofs.SingularCube.IsExactOn f S`: the part `S` has no homology.
* `FurtherProofs.SingularCube.Homology f S`: the homology of the part `S`.

## Main results

* `FurtherProofs.SingularCube.isExactOn_of_fibres`: from single places to the whole.
* `FurtherProofs.SingularCube.nonempty_homology_equiv`: both parts of an exact complex.
-/

open Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {V : Type*} {M : V → Type*} [∀ v, AddCommGroup (M v)] (f : ∀ v w, M v →+ M w)
  (S : Finset V)

/-- The sum of the maps `f` from the groups with index in `S`. -/
def total (x : ∀ v, M v) (w : V) : M w := ∑ v ∈ S, f v w (x v)

/-- Two of the maps after one another add up to zero on `S`. -/
def IsComplexOn : Prop := ∀ v ∈ S, ∀ w ∈ S, ∀ c : M v, ∑ u ∈ S, f u w (f v u c) = 0

/-- On the part `S` the kernel of the sum of the maps is the image. -/
def IsExactOn : Prop :=
  ∀ x, (∀ w ∈ S, total f S x w = 0) → ∃ y, ∀ w ∈ S, total f S y w = x w

variable {f S}

theorem total_add (x y : ∀ v, M v) (w : V) :
    total f S (x + y) w = total f S x w + total f S y w := by
  simp only [total, Pi.add_apply, map_add, sum_add_distrib]

theorem total_sub (x y : ∀ v, M v) (w : V) :
    total f S (x - y) w = total f S x w - total f S y w := by
  simp only [total, Pi.sub_apply, map_sub, sum_sub_distrib]

theorem total_congr {x y : ∀ v, M v} (h : ∀ v ∈ S, x v = y v) (w : V) :
    total f S x w = total f S y w := sum_congr rfl fun v hv => by rw [h v hv]

theorem total_eq_zero {x : ∀ v, M v} (h : ∀ v ∈ S, x v = 0) (w : V) : total f S x w = 0 :=
  sum_eq_zero fun v hv => by rw [h v hv, map_zero]

theorem total_zero (w : V) : total f S 0 w = 0 := total_eq_zero (fun _ _ => rfl) w

theorem IsComplexOn.total_total (h : IsComplexOn f S) (x : ∀ v, M v) {w : V} (hw : w ∈ S) :
    total f S (total f S x) w = 0 := by
  simp only [total, map_sum]
  rw [sum_comm]
  exact sum_eq_zero fun v hv => h v hv w hw (x v)

variable {Λ : Type*} [PartialOrder Λ] [DecidableEq Λ]

/-- **From single places to the whole.**  If the maps go down along `p` and the parts at single
places have no homology, then the whole has none. -/
theorem isExactOn_of_fibres (p : V → Λ) (hp : ∀ v ∈ S, ∀ w ∈ S, ¬p w ≤ p v → f v w = 0)
    (hS : IsComplexOn f S) (h : ∀ l, IsExactOn f (S.filter (p · = l))) : IsExactOn f S := by
  classical
  suffices H : ∀ L : Finset Λ, (∀ l ∈ L, ∀ v ∈ S, p v ≤ l → p v ∈ L) → ∀ x : ∀ v, M v,
      (∀ w ∈ S, total f S x w = 0) → (∀ v ∈ S, p v ∉ L → x v = 0) →
        ∃ y, ∀ w ∈ S, total f S y w = x w from fun x hx =>
    H (S.image p) (fun _ _ v hv _ => mem_image_of_mem p hv) x hx fun v hv h =>
      absurd (mem_image_of_mem p hv) h
  intro L
  induction L using Finset.strongInduction with
  | H L ih =>
    intro hL x hx h0
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun w hw => by simp [total, h0 w hw (notMem_empty _)]⟩
    obtain ⟨l, hl, hmax⟩ := L.exists_maximal hne
    have hmax' {k : Λ} (hk : k ∈ L) (h : l ≤ k) : k = l := (hmax hk h).antisymm h
    have h1 (w) (hw : w ∈ S.filter (p · = l)) : total f (S.filter (p · = l)) x w = 0 := by
      obtain ⟨hwS, hwl⟩ := mem_filter.1 hw
      refine Eq.trans (sum_subset (filter_subset _ _) fun v hv hv' => ?_) (hx w hwS)
      by_cases hvL : p v ∈ L
      · rw [hp v hv w hwS fun h => hv' (mem_filter.2 ⟨hv, hmax' hvL (hwl ▸ h)⟩)]
        rfl
      · rw [h0 v hv hvL, map_zero]
    obtain ⟨y, hy⟩ := h l x h1
    let z (v : V) : M v := if v ∈ S ∧ p v = l then y v else 0
    have hz (w : V) : total f S z w = total f (S.filter (p · = l)) y w := by
      rw [total, total, sum_filter]
      refine sum_congr rfl fun v hv => ?_
      by_cases hvl : p v = l
      · simp [z, hv, hvl]
      · simp [z, hvl]
    have hz0 {w : V} (hw : w ∈ S) (hwl : ¬p w ≤ l) : total f S z w = 0 := by
      rw [hz]
      refine sum_eq_zero fun v hv => ?_
      obtain ⟨hvS, rfl⟩ := mem_filter.1 hv
      rw [hp v hvS w hw hwl]
      rfl
    obtain ⟨y', hy'⟩ := ih (L.erase l) (erase_ssubset hl)
      (fun k hk v hv hvk => mem_erase.2 ⟨fun h => (mem_erase.1 hk).1
        (hmax' (mem_erase.1 hk).2 (h ▸ hvk)), hL k (mem_erase.1 hk).2 v hv hvk⟩)
      (x - total f S z)
      (fun w hw => by rw [total_sub, hx w hw, hS.total_total z hw, sub_zero]) fun w hw hwL => by
        rw [Pi.sub_apply, sub_eq_zero]
        by_cases hwl : p w = l
        · rw [hz, hy w (mem_filter.2 ⟨hw, hwl⟩)]
        · have h2 : p w ∉ L := fun h => hwL (mem_erase.2 ⟨hwl, h⟩)
          rw [h0 w hw h2, hz0 hw fun h => h2 (hL l hl w hw h)]
    exact ⟨y' + z, fun w hw => by rw [total_add, hy' w hw, Pi.sub_apply, sub_add_cancel]⟩

variable (f S)

/-- The elements of the part `S` in the kernel of the sum of the maps. -/
def cycles : AddSubgroup (∀ v, M v) where
  carrier := {x | (∀ v ∉ S, x v = 0) ∧ ∀ w ∈ S, total f S x w = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun w _ => by simp [total]⟩
  add_mem' hx hy := ⟨fun v hv => by rw [Pi.add_apply, hx.1 v hv, hy.1 v hv, add_zero],
    fun w hw => by rw [total_add, hx.2 w hw, hy.2 w hw, add_zero]⟩
  neg_mem' {x} hx := ⟨fun v hv => by rw [Pi.neg_apply, hx.1 v hv, neg_zero], fun w hw => by
    rw [← zero_sub x, total_sub, hx.2 w hw, sub_zero]
    simp [total]⟩

/-- The elements of the part `S` in the image of the sum of the maps. -/
def boundaries : AddSubgroup (∀ v, M v) where
  carrier := {x | (∀ v ∉ S, x v = 0) ∧ ∃ y, ∀ w ∈ S, total f S y w = x w}
  zero_mem' := ⟨fun _ _ => rfl, 0, fun w _ => by simp [total]⟩
  add_mem' := by
    rintro x x' ⟨hx, y, hy⟩ ⟨hx', y', hy'⟩
    exact ⟨fun v hv => by rw [Pi.add_apply, hx v hv, hx' v hv, add_zero], y + y', fun w hw => by
      rw [total_add, hy w hw, hy' w hw, Pi.add_apply]⟩
  neg_mem' := by
    rintro x ⟨hx, y, hy⟩
    refine ⟨fun v hv => by rw [Pi.neg_apply, hx v hv, neg_zero], 0 - y, fun w hw => ?_⟩
    rw [total_sub, hy w hw, Pi.neg_apply, sub_eq_neg_self]
    simp [total]

/-- The homology of the part `S`. -/
abbrev Homology : Type _ := cycles f S ⧸ (boundaries f S).addSubgroupOf (cycles f S)

variable {f} [DecidableEq V] {A B : Finset V}

/-- The maps from `A` to `B`. -/
def connect (f : ∀ v w, M v →+ M w) (A B : Finset V) : (∀ v, M v) →+ ∀ v, M v where
  toFun x w := if w ∈ B then total f A x w else 0
  map_zero' := funext fun w => by simp [total]
  map_add' x y := funext fun w => by
    rw [Pi.add_apply, total_add]
    split_ifs
    · rfl
    · rw [add_zero]

theorem connect_apply_of_mem (x : ∀ v, M v) {w : V} (hw : w ∈ B) :
    connect f A B x w = total f A x w := if_pos hw

theorem connect_apply_of_notMem (x : ∀ v, M v) {w : V} (hw : w ∉ B) :
    connect f A B x w = 0 := if_neg hw

theorem total_union (hAB : Disjoint A B) (x : ∀ v, M v) (w : V) :
    total f (A ∪ B) x w = total f A x w + total f B x w := sum_union hAB

/-- **The lower and the upper part** of a complex without homology have the same homology. -/
theorem nonempty_homology_equiv (hAB : Disjoint A B) (h0 : ∀ v ∈ B, ∀ w ∈ A, f v w = 0)
    (hS : IsComplexOn f (A ∪ B)) (h : IsExactOn f (A ∪ B)) :
    Nonempty (Homology f A ≃+ Homology f B) := by
  have h1 (x : ∀ v, M v) {w : V} (hw : w ∈ A) : total f (A ∪ B) x w = total f A x w := by
    rw [total_union hAB, total, total, sum_eq_zero (s := B) fun v hv => by
      rw [h0 v hv w hw, AddMonoidHom.zero_apply], add_zero]
  have hB {w : V} (hw : w ∈ B) : w ∉ A := fun h => disjoint_left.1 hAB h hw
  have h2 {x : ∀ v, M v} (hx : x ∈ cycles f A) {w : V} (hw : w ∈ B) :
      total f B (connect f A B x) w = 0 := by
    have h3 := hS.total_total x (mem_union_right A hw)
    rw [total_union hAB, total_eq_zero (fun v hv => by rw [h1 x hv, hx.2 v hv]), zero_add] at h3
    refine (total_congr (fun v hv => ?_) w).trans h3
    rw [connect_apply_of_mem x hv, total_union hAB,
      total_eq_zero (S := B) fun v hv => hx.1 v (hB hv), add_zero]
  let δ : cycles f A →+ cycles f B :=
    ((connect f A B).comp (cycles f A).subtype).codRestrict (cycles f B) fun x =>
      ⟨fun v hv => connect_apply_of_notMem x.1 hv, fun w hw => h2 x.2 hw⟩
  let Δ : cycles f A →+ Homology f B := (QuotientAddGroup.mk' _).comp δ
  have hker : (boundaries f A).addSubgroupOf (cycles f A) = Δ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨-, y, hy⟩
      refine ⟨(δ x).2.1, 0 - total f (A ∪ B) y, fun w hw => ?_⟩
      have h3 := hS.total_total y (mem_union_right A hw)
      rw [total_union hAB, total_congr (S := A) (fun v hv => (h1 y hv).trans (hy v hv))] at h3
      rw [total_sub, total_zero, zero_sub]
      exact (neg_eq_of_add_eq_zero_left h3).trans (connect_apply_of_mem x.1 hw).symm
    · rintro ⟨-, z, hz⟩
      have h3 : ∀ w ∈ A ∪ B, total f (A ∪ B) (x.1 - fun v => if v ∈ B then z v else 0) w = 0 := by
        have h4 (w : V) : total f A (x.1 - fun v => if v ∈ B then z v else 0) w =
            total f A x.1 w := total_congr (fun v hv => by
          rw [Pi.sub_apply, if_neg (disjoint_left.1 hAB hv), sub_zero]) w
        intro w hw
        rcases mem_union.1 hw with hw | hw
        · rw [h1 _ hw, h4, x.2.2 w hw]
        · rw [total_union hAB, h4, total_sub, total_eq_zero (S := B) (fun v hv => x.2.1 v (hB hv)),
            zero_sub, total_congr (y := z) (fun v hv => if_pos hv), hz w hw, ← sub_eq_add_neg,
            sub_eq_zero]
          exact (connect_apply_of_mem x.1 hw).symm
      obtain ⟨y, hy⟩ := h _ h3
      refine ⟨x.2.1, y, fun w hw => ?_⟩
      rw [← h1 y hw, hy w (mem_union_left B hw), Pi.sub_apply, if_neg (disjoint_left.1 hAB hw),
        sub_zero]
  have hsurj : Function.Surjective Δ := by
    intro c
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective c
    have h3 (w : V) : total f A b.1 w = 0 :=
      total_eq_zero (fun v hv => b.2.1 v (disjoint_left.1 hAB hv)) w
    obtain ⟨y, hy⟩ := h b.1 fun w hw => by
      rcases mem_union.1 hw with hw | hw
      · rw [h1 _ hw, h3]
      · rw [total_union hAB, h3, b.2.2 w hw, add_zero]
    have h4 (w : V) : total f A (fun v => if v ∈ A then y v else 0) w = total f A y w :=
      total_congr (fun v hv => if_pos hv) w
    refine ⟨⟨fun v => if v ∈ A then y v else 0, fun v hv => if_neg hv, fun w hw => ?_⟩, ?_⟩
    · rw [h4, ← h1 y hw, hy w (mem_union_left B hw), b.2.1 w (disjoint_left.1 hAB hw)]
    · refine QuotientAddGroup.eq.2 ⟨fun v hv => ?_, y, fun w hw => ?_⟩
      · show -connect f A B (fun v => if v ∈ A then y v else 0) v + b.1 v = 0
        rw [connect_apply_of_notMem _ hv, b.2.1 v hv, neg_zero, add_zero]
      · show _ = -connect f A B (fun v => if v ∈ A then y v else 0) w + b.1 w
        rw [connect_apply_of_mem _ hw, h4, ← hy w (mem_union_right A hw), total_union hAB,
          neg_add_cancel_left]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Δ hsurj)⟩

end FurtherProofs.SingularCube
