import Canon.Lemmas.BarNatan.RenamingCoherence
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cobordisms between numbered circles

The collections `circles n` of numbered circles are closed under disjoint union, once the circles of
the union are numbered, those of the first part before those of the second one. This file gives the
renumberings with which the disjoint union of cobordisms between numbered circles is associative,
unital and commutative.

## Main definitions

* `Published3.Frobenius.blocks a b`: the numbers of `a` things followed by `b` things.
* `Published3.Frobenius.swapBlocks a b`: the exchange of the two blocks.
* `Published3.Frobenius.renumber e`: numbered circles with other numbers.
* `Published3.Frobenius.sideBySide S T`: the disjoint union of cobordisms between numbered circles.

## Main results

* `Published3.Frobenius.sideBySide_comp`, `Published3.Frobenius.sideBySide_assoc`,
  `Published3.Frobenius.sideBySide_comm`.
* `Published3.Frobenius.IsProduct.eq`: the coherence of the renumberings.
-/

open BarNatan

open BarNatan.Smoothing (circles)

namespace Published3.Frobenius

/-! ### Numbers -/

/-- The numbers of two blocks of `a` and of `b` things, the first block before the second. -/
def blocks (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (b + a) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm a b))

/-- The exchange of a first block of `a` and a second block of `b` things. -/
def swapBlocks (a b : ℕ) : Fin (b + a) ≃ Fin (a + b) :=
  (blocks a b).symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans (blocks b a))

/-- Two bijections, one on the first and one on the second block. -/
def besideBlocks {a b a' b' : ℕ} (e : Fin a ≃ Fin b) (f : Fin a' ≃ Fin b') :
    Fin (a' + a) ≃ Fin (b' + b) :=
  (blocks a a').symm.trans ((Equiv.sumCongr e f).trans (blocks b b'))

theorem swapBlocks_val (a b : ℕ) (i : Fin (b + a)) :
    (swapBlocks a b i : ℕ) = if (i : ℕ) < a then b + (i : ℕ) else i - a := by
  obtain ⟨x, rfl⟩ := (blocks a b).surjective i
  have h : swapBlocks a b (blocks a b x) = blocks b a x.swap :=
    congrArg (fun z => blocks b a (Sum.swap z)) ((blocks a b).symm_apply_apply x)
  rw [h]
  rcases x with x | x
  · exact (if_pos x.2).symm
  · exact ((if_neg (Nat.le_add_right a x).not_gt).trans (Nat.add_sub_cancel_left a x)).symm

theorem besideBlocks_val {a b a' b' : ℕ} (e : Fin a ≃ Fin b) (f : Fin a' ≃ Fin b')
    (i : Fin (a' + a)) : (besideBlocks e f i : ℕ) = if h : (i : ℕ) < a then (e ⟨i, h⟩ : ℕ) else
      b + (f ⟨i - a, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩ : ℕ) := by
  obtain ⟨x, rfl⟩ := (blocks a a').surjective i
  have h : besideBlocks e f (blocks a a' x) = blocks b b' (Sum.map e f x) :=
    congrArg (fun z => blocks b b' (Sum.map e f z)) ((blocks a a').symm_apply_apply x)
  rw [h]
  rcases x with x | x
  · rw [dif_pos (show (blocks a a' (Sum.inl x) : ℕ) < a from x.2)]
    rfl
  · rw [dif_neg (show ¬(blocks a a' (Sum.inr x) : ℕ) < a from (Nat.le_add_right a x).not_gt)]
    exact congrArg (fun y => b + (f y : ℕ)) (Fin.ext (Nat.add_sub_cancel_left a x).symm)

/-- Exchanging a block with two others is exchanging it with the one and then with the other. -/
theorem swapBlocks_right (a b c : ℕ) : (finCongr (Nat.add_assoc c b a).symm).trans
      ((swapBlocks a (c + b)).trans (finCongr (Nat.add_assoc a c b).symm)) =
    (besideBlocks (swapBlocks a b) (Equiv.refl (Fin c))).trans
      ((finCongr (Nat.add_assoc c a b).symm).trans
        (besideBlocks (Equiv.refl (Fin b)) (swapBlocks a c))) := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, swapBlocks_val, besideBlocks_val,
    Equiv.refl_apply]
  have h := i.2
  split_ifs <;> omega

/-- Exchanging two blocks with a third one is exchanging the second and then the first with it. -/
theorem swapBlocks_left (a b c : ℕ) : (finCongr (Nat.add_assoc c b a)).trans
      ((swapBlocks (b + a) c).trans (finCongr (Nat.add_assoc b a c))) =
    (besideBlocks (Equiv.refl (Fin a)) (swapBlocks b c)).trans
      ((finCongr (Nat.add_assoc b c a)).trans
        (besideBlocks (swapBlocks a c) (Equiv.refl (Fin b)))) := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, swapBlocks_val, besideBlocks_val,
    Equiv.refl_apply]
  have h := i.2
  split_ifs <;> omega

/-- The exchange is undone by the other exchange. -/
theorem swapBlocks_swapBlocks (a b : ℕ) :
    (swapBlocks a b).trans (swapBlocks b a) = Equiv.refl _ := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Equiv.trans_apply, swapBlocks_val, swapBlocks_val, Equiv.refl_apply]
  have h := i.2
  split_ifs <;> omega

/-! ### Renumbered circles -/

/-- Numbered circles with other numbers. -/
def renumber {a b : ℕ} (e : Fin a ≃ Fin b) : (circles a).Iso (circles b) :=
  ⟨fun i => i.elim0, e⟩

/-- The circles of two collections, those of the first one before those of the second one. -/
def numberUnion (a b : ℕ) : ((circles a).union (circles b)).Iso (circles (b + a)) :=
  ⟨fun i => i.elim0, blocks a b⟩

/-- Renamings to numbered circles that give the same numbers are equal. -/
theorem iso_circles_ext {b : ℕ} {O : Smoothing 0} {x y : O.Iso (circles b)}
    (h : ∀ i, (x.loop i : Fin b).1 = (y.loop i : Fin b).1) : x = y :=
  Smoothing.Iso.ext (Equiv.ext fun i => Fin.ext (h i))

/-- The cylinders over circles that are renumbered twice. -/
theorem ofIso_renumber_comp {a b c : ℕ} (e : Fin a ≃ Fin b) (f : Fin b ≃ Fin c) :
    (Cobordism.ofIso (renumber e)).comp (Cobordism.ofIso (renumber f)) =
      Cobordism.ofIso (renumber (e.trans f)) :=
  Cobordism.ofIso_trans _ _

/-- The cylinders over circles that keep their numbers. -/
theorem ofIso_renumber_refl (a : ℕ) :
    Cobordism.ofIso (renumber (Equiv.refl (Fin a))) = Cobordism.id (circles a) :=
  Cobordism.ofIso_refl _

/-! ### Disjoint unions -/

variable {a b a' b' a'' b'' : ℕ}

/-- The disjoint union of two cobordisms between numbered circles: the circles of the first
cobordism come before those of the second one. -/
def sideBySide (S : Cobordism (circles a) (circles b)) (T : Cobordism (circles a') (circles b')) :
    Cobordism (circles (a' + a)) (circles (b' + b)) :=
  (S.disjointUnion T).transport (numberUnion a a') (numberUnion b b')

variable (S : Cobordism (circles a) (circles b)) (T : Cobordism (circles a') (circles b'))
  (U : Cobordism (circles a'') (circles b''))

/-- Cylinders beside cylinders are cylinders. -/
theorem sideBySide_id (a b : ℕ) :
    sideBySide (Cobordism.id (circles a)) (Cobordism.id (circles b)) = Cobordism.id _ :=
  (congrArg (Cobordism.transport _ _) (Cobordism.disjointUnion_id _ _)).trans
    (Cobordism.transport_id _)

/-- Composition in a disjoint union. -/
theorem sideBySide_comp {c c' : ℕ} (S' : Cobordism (circles b) (circles c))
    (T' : Cobordism (circles b') (circles c')) :
    (sideBySide S T).comp (sideBySide S' T') = sideBySide (S.comp S') (T.comp T') := by
  unfold sideBySide
  rw [← Cobordism.transport_comp, Cobordism.disjointUnion_comp]

/-- Cylinders over renumbered circles, side by side. -/
theorem sideBySide_ofIso (e : Fin a ≃ Fin b) (f : Fin a' ≃ Fin b') :
    sideBySide (Cobordism.ofIso (renumber e)) (Cobordism.ofIso (renumber f)) =
      Cobordism.ofIso (renumber (besideBlocks e f)) := by
  rw [sideBySide, Cobordism.ofIso_disjointUnion, Cobordism.ofIso, Cobordism.transport_transport,
    Cobordism.ofIso, ← Cobordism.transport_id (numberUnion a a'), Cobordism.transport_transport]
  refine congrArg (fun y => Cobordism.transport _ y _) (Smoothing.Iso.ext (Equiv.ext fun i => ?_))
  exact congrArg (fun z => blocks b b' (Sum.map e f z)) ((blocks a a').symm_apply_apply i).symm

/-- The numbers of three parts do not depend on the way in which the parts are grouped. -/
theorem unionAssoc_trans (a b c : ℕ) :
    (Smoothing.unionAssoc (circles a) (circles b) (circles c)).trans
      ((Smoothing.Iso.union (.refl _) (numberUnion b c)).trans (numberUnion a (c + b))) =
    (((numberUnion a b).union (.refl _)).trans (numberUnion (b + a) c)).trans
      (renumber (finCongr (Nat.add_assoc c b a).symm)) := by
  refine iso_circles_ext fun i => ?_
  rcases i with (i | i) | i
  · rfl
  · rfl
  · exact (Nat.add_assoc _ _ _).symm.trans (congrArg (· + _) (Nat.add_comm _ _))

/-- The disjoint union is associative. -/
theorem sideBySide_assoc : sideBySide S (sideBySide T U) =
    (sideBySide (sideBySide S T) U).transport
      (renumber (finCongr (Nat.add_assoc a'' a' a).symm))
      (renumber (finCongr (Nat.add_assoc b'' b' b).symm)) := by
  have hl : sideBySide (sideBySide S T) U = ((S.disjointUnion T).disjointUnion U).transport
      (((numberUnion a a').union (.refl _)).trans (numberUnion (a' + a) a''))
      (((numberUnion b b').union (.refl _)).trans (numberUnion (b' + b) b'')) := by
    rw [← Cobordism.transport_transport, Cobordism.transport_disjointUnion,
      Cobordism.transport_refl]
    rfl
  have hr : sideBySide S (sideBySide T U) = (S.disjointUnion (T.disjointUnion U)).transport
      ((Smoothing.Iso.union (.refl _) (numberUnion a' a'')).trans (numberUnion a (a'' + a')))
      ((Smoothing.Iso.union (.refl _) (numberUnion b' b'')).trans (numberUnion b (b'' + b'))) := by
    rw [← Cobordism.transport_transport, Cobordism.transport_disjointUnion,
      Cobordism.transport_refl]
    rfl
  rw [hl, hr, ← Cobordism.transport_unionAssoc, Cobordism.transport_transport,
    Cobordism.transport_transport]
  exact congrArg₂ (fun x y => Cobordism.transport x y _) (unionAssoc_trans _ _ _)
    (unionAssoc_trans _ _ _)

/-- The empty cobordism in front of a cobordism changes nothing. -/
theorem id_sideBySide : S = (sideBySide (Cobordism.id (circles 0)) S).transport
    (renumber (Equiv.refl _)) (renumber (Equiv.refl _)) := by
  rw [sideBySide, Cobordism.transport_transport]
  refine (Cobordism.transport_emptyUnion S).symm.trans
    (congrArg₂ (fun x y => Cobordism.transport x y _) ?_ ?_)
  all_goals
    refine iso_circles_ext fun i => ?_
    rcases i with i | i
    · exact Fin.elim0 i
    · exact (Nat.zero_add _).symm

/-- The empty cobordism behind a cobordism changes nothing. -/
theorem sideBySide_id_zero : S = (sideBySide S (Cobordism.id (circles 0))).transport
    (renumber (finCongr (Nat.zero_add a))) (renumber (finCongr (Nat.zero_add b))) := by
  rw [sideBySide, Cobordism.transport_transport]
  refine (Cobordism.transport_unionEmpty S).symm.trans
    (congrArg₂ (fun x y => Cobordism.transport x y _) ?_ ?_)
  all_goals
    refine iso_circles_ext fun i => ?_
    rcases i with i | i
    · rfl
    · exact Fin.elim0 i

/-- The renaming that exchanges the parts of a disjoint union. -/
def unionComm (A B : Smoothing 0) : (A.union B).Iso (B.union A) :=
  ⟨fun i => i.elim0, Equiv.sumComm _ _⟩

/-- The disjoint union is commutative up to renaming. -/
theorem transport_unionComm {A A' B B' : Smoothing 0} (S : Cobordism A A') (T : Cobordism B B') :
    (S.disjointUnion T).transport (unionComm A B) (unionComm A' B') = T.disjointUnion S := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) (add_comm _ _)
  · rcases x with i | (l | l) | (l | l) <;> rcases y with j | (m | m) | (m | m) <;>
      first
      | exact i.elim0
      | exact j.elim0
      | exact Iff.rfl
  · rcases x with i | (l | l) | (l | l)
    · exact i.elim0
    all_goals rfl

/-- The disjoint union is commutative. -/
theorem sideBySide_comm : sideBySide T S = (sideBySide S T).transport
    (renumber (swapBlocks a a')) (renumber (swapBlocks b b')) := by
  unfold sideBySide
  rw [← transport_unionComm, Cobordism.transport_transport, Cobordism.transport_transport]
  refine congrArg₂ (fun x y => Cobordism.transport x y _) ?_ ?_
  all_goals exact Smoothing.Iso.ext (Equiv.ext fun i => (congrArg (fun z => blocks _ _ (Sum.swap z))
    ((blocks _ _).symm_apply_apply i)).symm)

/-! ### The twist -/

/-- The cylinders over circles that are exchanged with two other collections. -/
theorem ofIso_swapBlocks_right (a b c : ℕ) :
    (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc c b a).symm))).comp
      ((Cobordism.ofIso (renumber (swapBlocks a (c + b)))).comp
        (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc a c b).symm)))) =
    (sideBySide (Cobordism.ofIso (renumber (swapBlocks a b))) (Cobordism.id (circles c))).comp
      ((Cobordism.ofIso (renumber (finCongr (Nat.add_assoc c a b).symm))).comp
        (sideBySide (Cobordism.id (circles b)) (Cobordism.ofIso (renumber (swapBlocks a c))))) := by
  rw [← ofIso_renumber_refl, ← ofIso_renumber_refl, sideBySide_ofIso, sideBySide_ofIso]
  simp only [ofIso_renumber_comp]
  rw [swapBlocks_right]

/-- The cylinders over two collections of circles that are exchanged with a third one. -/
theorem ofIso_swapBlocks_left (a b c : ℕ) :
    (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc c b a)))).comp
      ((Cobordism.ofIso (renumber (swapBlocks (b + a) c))).comp
        (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc b a c))))) =
    (sideBySide (Cobordism.id (circles a)) (Cobordism.ofIso (renumber (swapBlocks b c)))).comp
      ((Cobordism.ofIso (renumber (finCongr (Nat.add_assoc b c a)))).comp
        (sideBySide (Cobordism.ofIso (renumber (swapBlocks a c))) (Cobordism.id (circles b)))) := by
  rw [← ofIso_renumber_refl, ← ofIso_renumber_refl, sideBySide_ofIso, sideBySide_ofIso]
  simp only [ofIso_renumber_comp]
  rw [swapBlocks_left]

/-- The twist is undone by the other twist. -/
theorem ofIso_swapBlocks_comp (a b : ℕ) :
    (Cobordism.ofIso (renumber (swapBlocks a b))).comp
      (Cobordism.ofIso (renumber (swapBlocks b a))) = Cobordism.id _ := by
  rw [ofIso_renumber_comp, swapBlocks_swapBlocks, ofIso_renumber_refl]

/-! ### Cylinders over circles that keep their numbers -/

/-- The cobordism consists of cylinders, and every circle keeps its number. -/
def IsProduct (S : Cobordism (circles a) (circles b)) : Prop :=
  ∃ h : a = b, S = Cobordism.ofIso (renumber (finCongr h))

/-- The cylinders over numbered circles. -/
theorem isProduct_id (a : ℕ) : IsProduct (Cobordism.id (circles a)) :=
  ⟨rfl, (ofIso_renumber_refl a).symm⟩

variable {S T U}

/-- Only one cobordism keeps the numbers. -/
theorem IsProduct.eq {S' : Cobordism (circles a) (circles b)} (h : IsProduct S)
    (h' : IsProduct S') : S = S' :=
  h.choose_spec.trans h'.choose_spec.symm

/-- A composite of cobordisms that keep the numbers keeps them. -/
theorem IsProduct.comp {c : ℕ} {S' : Cobordism (circles b) (circles c)} (h : IsProduct S)
    (h' : IsProduct S') : IsProduct (S.comp S') := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, ofIso_renumber_comp _ _⟩

/-- A disjoint union of cobordisms that keep the numbers keeps them. -/
theorem IsProduct.sideBySide (h : IsProduct S) (h' : IsProduct T) :
    IsProduct (sideBySide S T) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, (congrArg₂ Published3.Frobenius.sideBySide (ofIso_renumber_refl a)
    (ofIso_renumber_refl a')).trans ((sideBySide_id a a').trans (ofIso_renumber_refl _).symm)⟩

end Published3.Frobenius
