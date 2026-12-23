import Canon.Lemmas.Links2.AlmostInvariant.Examples
import Canon.Published2.AlmostInvariant.Crossing
import Canon.Published3.GroupTheory.Wall
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Crossing of almost invariant sets

Whether two nontrivial almost invariant sets cross does not depend on the subgroups over which they
are almost invariant, nor on the point at which the corners are measured. Hence crossing is a
symmetric relation.

## Main results

* `Published2.AlmostInvariant.isHFinite_inter_iff`: a corner is small for one of the two sets
  exactly if it is small for the other.
* `Published2.AlmostInvariant.crosses_iff`: crossing may be tested at any one point.
* `Published2.AlmostInvariant.Crosses.of_isNontrivial`: crossing does not depend on the subgroups.
* `Published2.AlmostInvariant.crosses_stabilizer_iff`: crossing may be tested over the stabilisers.
-/

open Set
open scoped Pointwise

namespace Published2.AlmostInvariant

open RelativeEnds

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G} {A B : Set X}

/-- If the elements that carry `x` into `A` and `y` into `B` form an `H`-finite set, where `A` is
nontrivial over `H`, then they form a `K`-finite set for every subgroup `K` over which `B` is almost
invariant. -/
theorem isHFinite_of_isNontrivial (hA : IsNontrivial H A) (hB : IsAlmostInvariant K B) {x y : X}
    (h : IsHFinite H {g : G | g • x ∈ A ∧ g • y ∈ B}) :
    IsHFinite K {g : G | g • x ∈ A ∧ g • y ∈ B} := by
  obtain ⟨F, hF, hAB⟩ := h
  obtain ⟨a, ha, haF⟩ := not_subset.1 fun e => hA.not_isHFinite x ⟨F, hF, e⟩
  refine (IsHFinite.biUnion hF fun f _ => hB.isHFinite y ((f⁻¹ * a) • y)).mono fun g hg => ?_
  obtain ⟨k, hk, f, hf, rfl⟩ := hAB hg
  refine mem_iUnion₂.2 ⟨f, hf, hg.2, fun hB' => haF ?_⟩
  have e : (k * f) • (f⁻¹ * a) • y = (k * a) • y := by
    rw [smul_smul, mul_assoc, mul_inv_cancel_left]
  have hka : (k * a) • x ∈ A := by
    rw [← hA.smul_eq k hk, mul_smul]
    exact smul_mem_smul_set ha
  obtain ⟨l, hl, f', hf', e'⟩ := hAB (show k * a ∈ _ from ⟨hka, e ▸ hB'⟩)
  exact ⟨k⁻¹ * l, mul_mem (inv_mem hk) hl, f', hf',
    (mul_assoc _ _ _).trans ((congrArg (k⁻¹ * ·) e').trans (inv_mul_cancel_left k a))⟩

/-- **A corner is small for both sets or for none.** Let `A` be nontrivial over `H` and `B` over
`K`. The elements that carry `x` into `A ∩ B` form an `H`-finite set exactly if those that carry `y`
into `A ∩ B` form a `K`-finite set. -/
theorem isHFinite_inter_iff (hA : IsNontrivial H A) (hB : IsNontrivial K B) (x y : X) :
    IsHFinite H {g : G | g • x ∈ A ∩ B} ↔ IsHFinite K {g : G | g • y ∈ A ∩ B} := by
  have key {H K : Subgroup G} {A B : Set X} (hA : IsNontrivial H A) (hB : IsNontrivial K B)
      (x y : X) (h : IsHFinite H {g : G | g • x ∈ A ∩ B}) :
      IsHFinite K {g : G | g • y ∈ A ∩ B} := by
    -- first the point is moved for `A`, then for `B`
    have h₁ : IsHFinite H {g : G | g • y ∈ A ∧ g • x ∈ B} :=
      (h.union (hA.isHFinite y x)).mono fun g hg => by
        by_cases hgx : g • x ∈ A
        exacts [.inl ⟨hgx, hg.2⟩, .inr ⟨hg.1, hgx⟩]
    exact ((isHFinite_of_isNontrivial hA hB.toIsAlmostInvariant h₁).union
      (hB.isHFinite y x)).mono fun g hg => by
        by_cases hgx : g • x ∈ B
        exacts [.inl ⟨hg.1, hgx⟩, .inr ⟨hg.2, hgx⟩]
  refine ⟨key hA hB x y, fun h => ?_⟩
  rw [inter_comm] at h ⊢
  exact key hB hA y x h

/-- **One point is enough.** Nontrivial almost invariant sets `A` over `H` and `B` over `K` cross
exactly if at some point `x`, chosen in any way, no corner is small. -/
theorem crosses_iff (hA : IsNontrivial H A) (hB : IsNontrivial K B) (x : X) :
    Crosses H K A B ↔
      ¬ IsHFinite H {g : G | g • x ∈ A ∩ B} ∧ ¬ IsHFinite H {g : G | g • x ∈ A \ B} ∧
        ¬ IsHFinite H {g : G | g • x ∈ B \ A} ∧ ¬ IsHFinite H {g : G | g • x ∈ (A ∪ B)ᶜ} := by
  refine ⟨fun h => h.2.2 x, fun h => ⟨hA, hB, fun y => ?_⟩⟩
  have key {C D : Set X} (hC : IsNontrivial H C) (hD : IsNontrivial K D)
      (h : ¬ IsHFinite H {g : G | g • x ∈ C ∩ D}) : ¬ IsHFinite H {g : G | g • y ∈ C ∩ D} := by
    rwa [isHFinite_inter_iff hC hD y y, ← isHFinite_inter_iff hC hD x y]
  simp only [sdiff_eq, compl_union, inter_comm B] at *
  exact ⟨key hA hB h.1, key hA hB.compl h.2.1, key hA.compl hB h.2.2.1,
    key hA.compl hB.compl h.2.2.2⟩

/-- **The subgroups do not matter.** If two sets are nontrivial over other subgroups as well, then
they cross over these exactly if they cross over the given ones. -/
theorem Crosses.of_isNontrivial {H' K' : Subgroup G} (h : Crosses H K A B) (hA : IsNontrivial H' A)
    (hB : IsNontrivial K' B) : Crosses H' K' A B := by
  obtain ⟨hA', -, h⟩ := h
  refine ⟨hA, hB, fun x => ?_⟩
  have key {C D : Set X} (hC : IsNontrivial H' C) (hC' : IsNontrivial H C) (hD : IsNontrivial K' D)
      (h : ¬ IsHFinite H {g : G | g • x ∈ C ∩ D}) : ¬ IsHFinite H' {g : G | g • x ∈ C ∩ D} := by
    rwa [isHFinite_inter_iff hC hD x x, ← isHFinite_inter_iff hC' hD x x]
  have hx := h x
  simp only [sdiff_eq, compl_union, inter_comm B] at *
  exact ⟨key hA hA' hB hx.1, key hA hA' hB.compl hx.2.1, key hA.compl hA'.compl hB hx.2.2.1,
    key hA.compl hA'.compl hB.compl hx.2.2.2⟩

/-- Crossing is symmetric. -/
theorem Crosses.symm (h : Crosses H K A B) : Crosses K H B A := by
  obtain ⟨hA, hB, h⟩ := h
  refine ⟨hB, hA, fun x => ?_⟩
  have e {C D : Set X} (hC : IsNontrivial H C) (hD : IsNontrivial K D) :
      IsHFinite K {g : G | g • x ∈ D ∩ C} ↔ IsHFinite H {g : G | g • x ∈ C ∩ D} := by
    rw [isHFinite_inter_iff hD hC x x, inter_comm]
  have hx := h x
  rw [e hA hB, Set.sdiff_eq, e hA.compl hB, Set.sdiff_eq, inter_comm A Bᶜ,
    e hA hB.compl, compl_union, e hA.compl hB.compl]
  rw [Set.sdiff_eq, Set.sdiff_eq, compl_union, inter_comm B Aᶜ] at hx
  exact ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩

/-- A set that crosses another also crosses its complement. -/
theorem Crosses.compl_right (h : Crosses H K A B) : Crosses H K A Bᶜ := by
  obtain ⟨hA, hB, h⟩ := h
  refine ⟨hA, hB.compl, fun x => ?_⟩
  have hx := h x
  simp only [Set.sdiff_eq, compl_union, compl_compl, inter_comm _ Aᶜ] at hx ⊢
  exact ⟨hx.2.1, hx.1, hx.2.2.2, hx.2.2.1⟩

/-- The complement of a set that crosses another crosses it too. -/
theorem Crosses.compl_left (h : Crosses H K A B) : Crosses H K Aᶜ B :=
  h.symm.compl_right.symm

/-- Translates of crossing sets cross. -/
theorem Crosses.smul (h : Crosses H K A B) (g : G) :
    Crosses (H.map (MulAut.conj g).toMonoidHom) (K.map (MulAut.conj g).toMonoidHom) (g • A)
      (g • B) := by
  obtain ⟨hA, hB, h⟩ := h
  refine ⟨hA.smul g, hB.smul g, fun x => ?_⟩
  simp only [← smul_set_inter, ← smul_set_sdiff, ← smul_set_union, ← smul_set_compl,
    setOf_smul_mem_smul, isHFinite_map_conj_iff]
  exact h x

/-- Crossing sets are half-spaces of crossing walls: none of their four corners is empty. -/
theorem Crosses.wallsCross (h : Crosses H K A B) : Published3.WallsCross A B := by
  obtain ⟨hA, -, h⟩ := h
  obtain ⟨x, -⟩ := hA.exists_not_isHFinite
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x
  have key {C : Set X} (h : ¬ IsHFinite H {g : G | g • x ∈ C}) : C.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.1 e] at h
    exact h ⟨∅, finite_empty, by simp⟩
  exact ⟨key h₁, key h₂, inter_comm B Aᶜ ▸ key h₃, compl_union A B ▸ key h₄⟩

/-- A nontrivial almost invariant set over `H` is one over its stabiliser, which contains `H` with
finite index. -/
theorem IsNontrivial.stabilizer (h : IsNontrivial H A) :
    IsNontrivial (MulAction.stabilizer G A) A := by
  have hH : H ≤ MulAction.stabilizer G A := fun k hk => h.smul_eq k hk
  obtain ⟨x, h₁, h₂⟩ := h.exists_not_isHFinite
  -- the stabiliser is `H`-finite: it moves elements that carry `x` into `A` and `y` outside `A`
  have hS : IsHFinite H (MulAction.stabilizer G A : Set G) := by
    obtain ⟨a, ha⟩ : {g : G | g • x ∈ A}.Nonempty := by
      by_contra e
      exact h₁ ⟨∅, finite_empty, by simp [not_nonempty_iff_eq_empty.1 e]⟩
    obtain ⟨b, hb⟩ : {g : G | g • x ∉ A}.Nonempty := by
      by_contra e
      exact h₂ ⟨∅, finite_empty, by simp [not_nonempty_iff_eq_empty.1 e]⟩
    obtain ⟨F, hF, hAF⟩ := h.isHFinite x ((a⁻¹ * b) • x)
    refine ⟨(· * a⁻¹) '' F, hF.image _, fun k hk => ?_⟩
    have mem (p : X) : k • p ∈ A ↔ p ∈ A := by
      conv_lhs => rw [← show k • A = A from hk, smul_mem_smul_set_iff]
    obtain ⟨l, hl, f, hf, e⟩ := hAF (show k * a ∈ _ from ⟨by rwa [mul_smul, mem], by
      rwa [smul_smul, mul_assoc, mul_inv_cancel_left, mul_smul, mem]⟩)
    exact ⟨l, hl, f * a⁻¹, ⟨f, hf, rfl⟩, (mul_assoc l f a⁻¹).symm.trans (mul_inv_eq_of_eq_mul e)⟩
  have key {S : Set G} (hS' : IsHFinite (MulAction.stabilizer G A) S) : IsHFinite H S := by
    obtain ⟨F, hF, hF'⟩ := hS
    obtain ⟨E, hE, hE'⟩ := hS'
    refine ⟨F * E, hF.mul hE, fun g hg => ?_⟩
    obtain ⟨k, hk, e, he, rfl⟩ := hE' hg
    obtain ⟨l, hl, f, hf, rfl⟩ := hF' hk
    exact ⟨l, hl, f * e, ⟨f, hf, e, he, rfl⟩, (mul_assoc l f e).symm⟩
  exact ⟨⟨fun k hk => hk, fun y z => (h.isHFinite y z).imp fun F hF =>
    ⟨hF.1, hF.2.trans (mul_subset_mul_right hH)⟩⟩, x, fun e => h₁ (key e), fun e => h₂ (key e)⟩

/-- Crossing may be tested over the stabilisers. -/
theorem crosses_stabilizer_iff (hA : IsNontrivial H A) (hB : IsNontrivial K B) :
    Crosses (MulAction.stabilizer G A) (MulAction.stabilizer G B) A B ↔ Crosses H K A B :=
  ⟨fun h => h.of_isNontrivial hA hB, fun h => h.of_isNontrivial hA.stabilizer hB.stabilizer⟩

/-- In the plane, a vertical and a horizontal half-plane cross, over the translations along their
edges. -/
theorem crosses_fst_snd (k l : ℤ) :
    Crosses (AddMonoidHom.fst ℤ ℤ).toMultiplicative.ker (AddMonoidHom.snd ℤ ℤ).toMultiplicative.ker
      {p : ℤ × ℤ | k ≤ p.1} {p : ℤ × ℤ | l ≤ p.2} := by
  refine (crosses_iff (isNontrivial_halfPlane (AddMonoidHom.fst ℤ ℤ) (p := (1, 0)) rfl k)
    (isNontrivial_halfPlane (AddMonoidHom.snd ℤ ℤ) (p := (0, 1)) rfl l) 0).2 ⟨?_, ?_, ?_, ?_⟩
  · refine not_isHFinite_ker (v := fun n => (k + n, l)) (fun m n h => by simpa using h) fun n => ?_
    simp
  · refine not_isHFinite_ker (v := fun n => (k + n, l - 1)) (fun m n h => by simpa using h)
      fun n => ?_
    simp
  · refine not_isHFinite_ker (v := fun n => (k - 1 - n, l)) (fun m n h => by simpa using h)
      fun n => ?_
    simp only [smul_zero_ofAdd, mem_sdiff, mem_ofPred, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    omega
  · refine not_isHFinite_ker (v := fun n => (k - 1 - n, l - 1)) (fun m n h => by simpa using h)
      fun n => ?_
    simp only [smul_zero_ofAdd, mem_compl_iff, mem_union, mem_ofPred, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd]
    omega

/-- Two vertical half-planes do not cross. -/
theorem not_crosses_fst_fst (H K : Subgroup (Multiplicative (ℤ × ℤ))) (k l : ℤ) :
    ¬ Crosses H K {p : ℤ × ℤ | k ≤ p.1} {p : ℤ × ℤ | l ≤ p.1} := by
  intro h
  obtain ⟨-, ⟨x, h₁, h₂⟩, ⟨y, h₃, h₄⟩, -⟩ := h.wallsCross
  simp only [mem_compl_iff, mem_ofPred] at h₁ h₂ h₃ h₄
  omega

/-- Two sets of integers between two half-lines do not cross: one of them has only finitely many
elements outside the other. -/
theorem not_crosses_of_subset (H K : Subgroup (Multiplicative ℤ)) {Y Z : Set ℤ} {a b : ℤ}
    (hY : Ici b ⊆ Y) (hY' : Y ⊆ Ici a) (hZ : Ici b ⊆ Z) (hZ' : Z ⊆ Ici a) : ¬ Crosses H K Y Z := by
  intro h
  refine ((h.of_isNontrivial (isNontrivial_of_subset hY hY') (isNontrivial_of_subset hZ hZ')).2.2
    0).2.1 (isHFinite_bot.2 (((finite_Icc a b).image Multiplicative.ofAdd).subset ?_))
  rintro g ⟨h₁, h₂⟩
  have h₃ : a ≤ g.toAdd + 0 := hY' h₁
  have h₄ : ¬ b ≤ g.toAdd + 0 := fun h => h₂ (hZ h)
  exact ⟨g.toAdd, ⟨by omega, by omega⟩, rfl⟩

end Published2.AlmostInvariant
