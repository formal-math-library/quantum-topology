/-
Reordering the factors of a tensor power which are named by a list.
-/
import Canon.Lemmas.Kuperberg.BlockSwap

/-!
# Tensor powers with named factors

The factors of the tensor power `tensorPow H L.length` are named by the entries of the list `L`.
When no name stands twice in `L`, there is one symmetry of the category from the power named by `L`
to the power named by a rearrangement of `L` which keeps the names. So a morphism can be applied to
factors which are given by their names, wherever they stand.

## Main definitions

* `FurtherProofs.KuperbergFramed.reorder H h`: the symmetry from the factors named by `L` to those
  named by `U`, for `h : L.Perm U`.
* `FurtherProofs.KuperbergFramed.onFront H φ r`: the morphism `φ` on the first factors.
* `FurtherProofs.KuperbergFramed.behind H l φ`: the morphism `φ` behind the factors `l`.

## Main results

* `FurtherProofs.KuperbergFramed.reorder_eq_of_applyWord_eq`: any word of exchanges may be used.
* `FurtherProofs.KuperbergFramed.reorder_trans`, `FurtherProofs.KuperbergFramed.reorder_block`,
  `FurtherProofs.KuperbergFramed.behind_reorder`.
-/

open CategoryTheory MonoidalCategory Kuperberg

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w} [DecidableEq X] (H : C) {L U V : List X}

/-- The symmetry which leads every factor named by an entry of `L` to the place of its name in the
rearranged list `U`. -/
def reorder (h : L.Perm U) : tensorPow H L.length ⟶ tensorPow H U.length :=
  swapWord H L.length (sortWord L U 0) ≫ eqToHom (congrArg (tensorPow H) h.length_eq)

/-- Every word of exchanges which rearranges `L` into `U` gives the symmetry. -/
theorem reorder_eq_of_applyWord_eq (h : L.Perm U) (hL : L.Nodup) {s : List ℕ}
    (hs : applyWord s L = U) (e : L.length = U.length) :
    reorder H h = swapWord H L.length s ≫ eqToHom (congrArg (tensorPow H) e) := by
  have h0 := applyWord_sortWord h []
  simp only [List.length_nil, List.nil_append] at h0
  rw [reorder, swapWord_eq_of_applyWord_eq H hL (h0.trans hs.symm)]

/-- A list which is not rearranged. -/
theorem reorder_refl (h : L.Perm L) (hL : L.Nodup) : reorder H h = 𝟙 _ := by
  rw [reorder_eq_of_applyWord_eq H h hL (s := []) rfl rfl, eqToHom_refl, Category.comp_id]
  rfl

/-- Equal lists. -/
theorem reorder_of_eq (e : L = U) (hL : L.Nodup) :
    reorder H (.of_eq e) = eqToHom (by rw [e]) := by
  subst e
  rw [reorder_refl H _ hL, eqToHom_refl]

/-- Two rearrangements one after the other. -/
@[reassoc]
theorem reorder_trans (h : L.Perm U) (h' : U.Perm V) (hL : L.Nodup) :
    reorder H h ≫ reorder H h' = reorder H (h.trans h') := by
  have h1 := applyWord_sortWord h []
  have h2 := applyWord_sortWord h' []
  simp only [List.length_nil, List.nil_append] at h1 h2
  rw [reorder_eq_of_applyWord_eq H (h.trans h') hL (s := sortWord L U 0 ++ sortWord U V 0)
    (by rw [applyWord_append, h1, h2]) (h.trans h').length_eq, swapWord_append, reorder, reorder]
  simp only [Category.assoc]
  rw [eqToHom_swapWord_assoc H h.length_eq, eqToHom_trans]

/-- A rearrangement and its inverse. -/
@[reassoc]
theorem reorder_symm (h : L.Perm U) (h' : U.Perm L) (hL : L.Nodup) :
    reorder H h ≫ reorder H h' = 𝟙 _ := by
  rw [reorder_trans H h h' hL, reorder_refl H _ hL]

section Blocks

omit [SymmetricCategory C] [DecidableEq X] in
/-- The morphism `φ` on the factors behind the factors `l`. -/
def behind (l : List X) {r r' : List X} (φ : tensorPow H r.length ⟶ tensorPow H r'.length) :
    tensorPow H (l ++ r).length ⟶ tensorPow H (l ++ r').length :=
  (tensorPowAppend H l r).inv ≫ tensorPow H l.length ◁ φ ≫ (tensorPowAppend H l r').hom

omit [SymmetricCategory C] [DecidableEq X] in
/-- The morphism `φ` on the first factors, in front of the factors `r`. -/
def onFront {x y : List X} (φ : tensorPow H x.length ⟶ tensorPow H y.length) (r : List X) :
    tensorPow H (x ++ r).length ⟶ tensorPow H (y ++ r).length :=
  (tensorPowAppend H x r).inv ≫ φ ▷ tensorPow H r.length ≫ (tensorPowAppend H y r).hom

omit [SymmetricCategory C] [DecidableEq X] in
/-- Two morphisms on the first factors one after the other. -/
@[reassoc]
theorem onFront_comp {x y z : List X} (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (ψ : tensorPow H y.length ⟶ tensorPow H z.length) (r : List X) :
    onFront H φ r ≫ onFront H ψ r = onFront H (φ ≫ ψ) r := by
  simp [onFront]

omit [SymmetricCategory C] [DecidableEq X] in
/-- The identity on the first factors. -/
theorem onFront_id (x r : List X) : onFront H (𝟙 (tensorPow H x.length)) r = 𝟙 _ := by
  simp [onFront]

omit [SymmetricCategory C] [DecidableEq X] in
/-- Two morphisms on the later factors one after the other. -/
@[reassoc]
theorem behind_comp (l : List X) {x y z : List X}
    (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (ψ : tensorPow H y.length ⟶ tensorPow H z.length) :
    behind H l φ ≫ behind H l ψ = behind H l (φ ≫ ψ) := by
  simp [behind]

omit [SymmetricCategory C] [DecidableEq X] in
/-- Morphisms on the first and on the later factors commute. -/
@[reassoc]
theorem onFront_behind {x y r s : List X} (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (ψ : tensorPow H r.length ⟶ tensorPow H s.length) :
    onFront H φ r ≫ behind H y ψ = behind H x ψ ≫ onFront H φ s := by
  simp only [onFront, behind, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc]

omit [DecidableEq X] in
/-- A morphism on a block of factors passes the symmetry which leads the block to the front. -/
@[reassoc]
theorem behind_onFront_blockHom (l : List X) {x y : List X}
    (φ : tensorPow H x.length ⟶ tensorPow H y.length) (r : List X) :
    behind H l (onFront H φ r) ≫ blockHom H l y r = blockHom H l x r ≫ onFront H φ (l ++ r) := by
  have h : ∀ {A B B' R : C} (f : B ⟶ B'), A ◁ f ▷ R ≫ (α_ A B' R).inv ≫ (β_ A B').hom ▷ R ≫
      (α_ B' A R).hom = (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom ≫ f ▷ (A ⊗ R) := by
    intro A B B' R f
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
      associator_naturality_left]
  simp only [onFront, behind, blockHom, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
  rw [← whiskerLeft_comp_assoc _ (tensorPowAppend H y r).hom, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, reassoc_of% (h (A := tensorPow H l.length) (R := tensorPow H r.length) φ),
    whisker_exchange_assoc]

/-- A rearrangement of the later factors. -/
theorem behind_reorder (l : List X) (h : L.Perm U) (hL : (l ++ L).Nodup) :
    behind H l (reorder H h) = reorder H (h.append_left l) := by
  have h0 := applyWord_sortWord h []
  simp only [List.length_nil, List.nil_append] at h0
  have key : tensorPow H l.length ◁ eqToHom (congrArg (tensorPow H) h.length_eq) ≫
      (tensorPowAppend H l U).hom = (tensorPowAppend H l L).hom ≫
        eqToHom (congrArg (tensorPow H) (h.append_left l).length_eq) := by
    rw [tensorPowAppend_hom_congr H l L l U rfl h.length_eq.symm, eqToHom_refl, id_tensorHom,
      ← whiskerLeft_comp_assoc, eqToHom_trans, eqToHom_refl, whiskerLeft_id, Category.id_comp]
  rw [reorder_eq_of_applyWord_eq H (h.append_left l) hL
    (s := (sortWord L U 0).map (· + l.length)) (by rw [applyWord_map_add, h0])
    (h.append_left l).length_eq, swapWord_map_add, behind, reorder, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [key]

/-- The symmetry which leads the second block of factors to the front. -/
theorem reorder_block (l x r : List X) (h : (l ++ (x ++ r)).Perm (x ++ (l ++ r)))
    (hL : (l ++ (x ++ r)).Nodup) : reorder H h = blockHom H l x r := by
  rw [reorder_eq_of_applyWord_eq H h hL (applyWord_blockWord l x r) h.length_eq,
    swapWord_blockWord]

omit [SymmetricCategory C] [DecidableEq X] in
/-- A morphism on factors behind the first one, in front of further factors. -/
theorem onFront_cons_whiskerLeft (a b : X) {x y : List X}
    (φ : tensorPow H x.length ⟶ tensorPow H y.length) (r : List X) :
    onFront H (x := a :: x) (y := b :: y) (H ◁ φ) r = H ◁ onFront H φ r := by
  change ((H ◁ (tensorPowAppend H x r).inv ≫ (α_ H _ _).inv) ≫ (H ◁ φ) ▷ _ ≫
    (α_ H _ _).hom ≫ H ◁ (tensorPowAppend H y r).hom) = _
  simp [onFront]

omit [DecidableEq X] in
/-- The exchange of the first two of three factors, between two splittings. -/
theorem onFront_swap_aux {T R S : C} (p : T ⊗ R ≅ S) :
    (H ◁ (H ◁ p.inv ≫ (α_ H T R).inv) ≫ (α_ H (H ⊗ T) R).inv) ≫
        ((α_ H H T).inv ≫ (β_ H H).hom ▷ T ≫ (α_ H H T).hom) ▷ R ≫
        (α_ H (H ⊗ T) R).hom ≫ H ◁ ((α_ H T R).hom ≫ H ◁ p.hom) =
      (α_ H H S).inv ≫ (β_ H H).hom ▷ S ≫ (α_ H H S).hom := by
  have e : H ◁ H ◁ p.hom ≫ H ◁ (H ◁ p.inv ≫ (α_ H T R).inv) = H ◁ (α_ H T R).inv := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]
  rw [← cancel_epi (H ◁ H ◁ p.hom), swapFirst_naturality]
  simp only [Category.assoc]
  rw [reassoc_of% e]
  monoidal

omit [DecidableEq X] in
/-- The exchange of two factors, in front of further factors. -/
theorem onFront_swap (r : List X) : ∀ (x : List X) (i : ℕ), i + 1 < x.length →
    onFront H (x := x) (y := x) (swap H x.length i) r = swap H (x ++ r).length i
  | a :: b :: x, 0, _ => onFront_swap_aux H (tensorPowAppend H x r)
  | a :: x, i + 1, h => by
    have ih := onFront_swap r x i (by simpa using h)
    change onFront H (x := a :: x) (y := a :: x) (swap H (x.length + 1) (i + 1)) r =
      swap H ((x ++ r).length + 1) (i + 1)
    rw [swap_succ, swap_succ, ← ih]
    exact onFront_cons_whiskerLeft H a a _ r

omit [DecidableEq X] in
/-- A word of exchanges within the first factors, in front of further factors. -/
theorem onFront_swapWord (r x : List X) (s : List ℕ) (hs : ∀ i ∈ s, i + 1 < x.length) :
    onFront H (x := x) (y := x) (swapWord H x.length s) r = swapWord H (x ++ r).length s := by
  induction s with
  | nil => exact onFront_id H x r
  | cons i s ih =>
    rw [swapWord_cons, swapWord_cons, ← onFront_comp H (y := x), onFront_swap H r x i
      (hs i List.mem_cons_self), ih fun j hj => hs j (List.mem_cons_of_mem i hj)]

omit [DecidableEq X] in
/-- An exchange within the first entries leaves the later entries alone. -/
theorem swapAt_append : ∀ (x r : List X) (i : ℕ), i + 1 < x.length →
    swapAt (x ++ r) i = swapAt x i ++ r ∧ (swapAt x i).length = x.length
  | a :: b :: x, r, 0, _ => ⟨rfl, rfl⟩
  | a :: x, r, i + 1, h => by
    have ih := swapAt_append x r i (by simpa using h)
    rw [List.cons_append, swapAt_cons_succ, swapAt_cons_succ, ih.1, List.length_cons, ih.2]
    exact ⟨rfl, rfl⟩

omit [DecidableEq X] in
/-- Exchanges within the first entries leave the later entries alone. -/
theorem applyWord_append_of_lt (r : List X) (s : List ℕ) :
    ∀ x : List X, (∀ i ∈ s, i + 1 < x.length) → applyWord s (x ++ r) = applyWord s x ++ r := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    intro x hs
    have h := swapAt_append x r i (hs i List.mem_cons_self)
    rw [applyWord_cons, applyWord_cons, h.1, ih _ fun j hj => by
      rw [h.2]; exact hs j (List.mem_cons_of_mem i hj)]

omit [DecidableEq X] in
/-- Every rearrangement is made by exchanges of neighbours. -/
theorem exists_applyWord_eq (h : L.Perm U) :
    ∃ s : List ℕ, (∀ i ∈ s, i + 1 < L.length) ∧ applyWord s L = U := by
  induction h with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons a L U _ ih =>
    obtain ⟨s, hs, rfl⟩ := ih
    refine ⟨s.map (· + 1), fun i hi => ?_, applyWord_map_add s [a] L⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    simpa using hs j hj
  | swap a b L => exact ⟨[0], by simp, rfl⟩
  | @trans L U V h _ ih ih' =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨s', hs', rfl⟩ := ih'
    refine ⟨s ++ s', fun i hi => ?_, applyWord_append s s' L⟩
    rcases List.mem_append.1 hi with hi | hi
    · exact hs i hi
    · exact (hs' i hi).trans_eq h.length_eq.symm

/-- A rearrangement of the first factors. -/
theorem onFront_reorder (h : L.Perm U) (r : List X) (hL : (L ++ r).Nodup) :
    onFront H (reorder H h) r = reorder H (h.append_right r) := by
  obtain ⟨s, hs, rfl⟩ := exists_applyWord_eq h
  have key : onFront H (x := L) (y := applyWord s L)
      (eqToHom (congrArg (tensorPow H) h.length_eq)) r =
      eqToHom (congrArg (tensorPow H) (h.append_right r).length_eq) := by
    rw [onFront, tensorPowAppend_hom_congr H L r (applyWord s L) r h.length_eq.symm rfl,
      eqToHom_refl, tensorHom_id, ← comp_whiskerRight_assoc, eqToHom_trans, eqToHom_refl,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [reorder_eq_of_applyWord_eq H h (List.Nodup.of_append_left hL) rfl h.length_eq,
    reorder_eq_of_applyWord_eq H (h.append_right r) hL (applyWord_append_of_lt r s L hs)
      (h.append_right r).length_eq, ← onFront_comp H (y := L), onFront_swapWord H r L s hs, key]

end Blocks

end FurtherProofs.KuperbergFramed
