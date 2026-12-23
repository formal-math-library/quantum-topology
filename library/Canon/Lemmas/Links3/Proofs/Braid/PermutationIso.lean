/-
The positive braid from a list to a rearrangement of it and the isomorphism of a permutation.
-/
import Canon.Lemmas.Links3.Braid.EvaluateBraid
import Canon.Other.Proofs.Lemmas.Category.Braided.PermutationBraid
import Canon.Published3.Braid.PermutationIso

/-!
# Positive braids of rearranged lists

In a braided monoidal category the proofs use the positive braid `Canon.positiveBraid f h` between
the products of the objects `f a` along a list of labels without repetition and along a
rearrangement of this list.  The official isomorphism `Published3.PermutationIso.permIso π X`
belongs to a permutation `π` of the places.

## Main results

In the namespace `Published3.Links.PermutationIso`:

* `permIso_eq_positiveBraid`: for labels `l 0, …, l (n - 1)` without repetition the isomorphism of
  `π` is the positive braid from this list to the list in the order that `π` gives it.
* `exists_eq_ofFn`: every rearrangement of a list without repetition arises in this way.
* `permNatIso_eq_positiveBraidNatIso`: the same for the isomorphisms of functors of the objects.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon Garside.Perm Published3.PermutationIso

namespace Published3.Links.PermutationIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- The product of the objects of a list of labels, in both versions. -/
theorem tensorList_eq (f : α → C) : ∀ L : List α,
    tensorList f L = Anyon.chargeTensor (L.map f)
  | [] => rfl
  | a :: L => congrArg (f a ⊗ ·) (tensorList_eq f L)

/-- The product of the objects of a sequence of labels, in both versions. -/
theorem tensorList_ofFn (f : α → C) {n : ℕ} (l : Fin n → α) :
    tensorList f (List.ofFn l) = Anyon.chargeObj (f ∘ l) :=
  (tensorList_eq f _).trans (congrArg _ List.map_ofFn)

/-- Exchanging two neighbours only rearranges a list. -/
theorem perm_swapAt : ∀ (i : ℕ) (L : List α), L.Perm (Anyon.swapAt i L)
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | 0, a :: b :: L => .swap b a L
  | i + 1, a :: L => (perm_swapAt i L).cons a
  | _ + 1, [] => .refl _

/-- The exchange at the front after an equality of the other factors. -/
theorem braidingFront_eqToHom [BraidedCategory C] (a b : C) {T T' : C} (h : T = T') :
    (braidingFront a b T).hom =
      eqToHom (congrArg (fun S => a ⊗ b ⊗ S) h) ≫ (braidingFront a b T').hom ≫
        eqToHom (congrArg (fun S => b ⊗ a ⊗ S) h.symm) := by
  subst h
  simp

/-- The positive braid of an exchange of two neighbours is the exchange of the two factors. -/
theorem positiveBraid_swapAt [BraidedCategory C] (f : α → C) : ∀ (i : ℕ) (L : List α), L.Nodup →
    (positiveBraid f (perm_swapAt i L)).hom =
      eqToHom (tensorList_eq f L) ≫ (Anyon.crossAt i (L.map f)).hom ≫
        eqToHom ((congrArg Anyon.chargeTensor (EvaluateBraid.map_swapAt f i L).symm).trans
          (tensorList_eq f _).symm)
  | 0, [], h =>
    (congrArg Iso.hom (positiveBraid_refl h (.refl _))).trans
      (EvaluateBraid.id_eqToHom (tensorList_eq f []))
  | 0, [a], h =>
    (congrArg Iso.hom (positiveBraid_refl h (.refl _))).trans
      (EvaluateBraid.id_eqToHom (tensorList_eq f [a]))
  | 0, a :: b :: L, h =>
    (positiveBraid_swap_front a b L h (.swap b a L)).trans
      (braidingFront_eqToHom (f a) (f b) (tensorList_eq f L))
  | i + 1, a :: L, h => by
    refine (positiveBraid_cons a h (perm_swapAt i L)).trans ?_
    rw [positiveBraid_swapAt f i L (List.nodup_cons.1 h).2]
    simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
    rfl
  | _ + 1, [], h =>
    (congrArg Iso.hom (positiveBraid_refl h (.refl _))).trans
      (EvaluateBraid.id_eqToHom (tensorList_eq f []))

/-- The sequence after the exchange of two neighbours. -/
theorem swapAt_ofFn : ∀ {m : ℕ} (i : Fin m) (l : Fin (m + 1) → α),
    Anyon.swapAt i.val (List.ofFn l) = List.ofFn (l ∘ (adjSwap i).symm)
  | m + 1, i, l => by
    have hs : ∀ k, (adjSwap i).symm k = adjSwap i k := fun k =>
      congrArg (fun π : Equiv.Perm (Fin (m + 2)) => π k) (adjSwap_inv i)
    induction i using Fin.cases with
    | zero =>
      have h : ∀ k : Fin m, adjSwap (0 : Fin (m + 1)) k.succ.succ = k.succ.succ := fun k =>
        adjSwap_apply_of_ne (by simp) (by simp)
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [Function.comp_apply, hs, h]
      rfl
    | succ i =>
      have h : ∀ k : Fin (m + 1), adjSwap i.succ k.succ = (adjSwap i k).succ := fun k =>
        Fin.ext (by simp only [adjSwap_val, Fin.val_succ]; split_ifs <;> omega)
      have h0 : adjSwap i.succ 0 = 0 := adjSwap_apply_of_ne (by simp) (by simp)
      rw [List.ofFn_succ (f := l), List.ofFn_succ (f := l ∘ _)]
      simp only [Function.comp_apply, hs, h, h0]
      exact congrArg (l 0 :: ·) (swapAt_ofFn i fun k => l k.succ)

/-- Two labels of a sequence without repetition come in this order when their places do. -/
theorem pair_sublist_ofFn {n : ℕ} {l : Fin n → α} (hl : Function.Injective l) {i j : Fin n} :
    [l i, l j].Sublist (List.ofFn l) ↔ i < j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i', j', h', hi, hj⟩ := List.pairwise_iff_forall_sublist.1
      (List.pairwise_ofFn (R := fun a b => ∃ i j, i < j ∧ l i = a ∧ l j = b).2
        fun i j h => ⟨i, j, h, rfl, rfl⟩) h
    rwa [← hl hi, ← hl hj]
  · exact List.pairwise_ofFn.1 (List.pairwise_iff_forall_sublist.2 fun h => h) h

/-- Permuting the places only rearranges a sequence. -/
theorem perm_ofFn {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → α) :
    (List.ofFn l).Perm (List.ofFn (l ∘ π.symm)) :=
  (Equiv.Perm.ofFn_comp_perm π.symm l).symm

variable [BraidedCategory C] (f : α → C)

/-- The isomorphism of a product is composed of those of the factors when the numbers of inversions
add. -/
theorem permIso_mul {m : ℕ} {π ρ : Equiv.Perm (Fin (m + 1))} (X : Fin (m + 1) → C)
    (h : invCount (π * ρ) = invCount π + invCount ρ) :
    (permIso (π * ρ) X).hom = (permIso ρ X).hom ≫ (permIso π (X ∘ ρ.symm)).hom :=
  (Anyon.braidMor_congr (permBraid_mul (Braid.braidRel_σ m) h) _ _ (comp_toPerm (π * ρ) X)).trans
    (Anyon.braidMor_mul _ _ _ _ _ (comp_toPerm ρ X) (comp_toPerm π (X ∘ ρ.symm)) _)

/-- The positive braid to an equal list. -/
theorem positiveBraid_eqToHom {L M M' : List α} (h : L.Perm M) (e : M = M') :
    (positiveBraid f (e ▸ h : L.Perm M')).hom =
      (positiveBraid f h).hom ≫ eqToHom (congrArg (tensorList f) e) := by
  subst e
  simp

/-- The isomorphism of the exchange of two neighbours is the positive braid of this exchange. -/
theorem permIso_adjSwap {m : ℕ} (i : Fin m) {l : Fin (m + 1) → α} (hl : Function.Injective l) :
    (permIso (adjSwap i) (f ∘ l)).hom = eqToHom (tensorList_ofFn f l).symm ≫
      (positiveBraid f (perm_ofFn (adjSwap i) l)).hom ≫ eqToHom (tensorList_ofFn f _) := by
  have h1 := positiveBraid_eqToHom f (perm_swapAt i.val (List.ofFn l)) (swapAt_ofFn i l)
  have h2 := Anyon.eqToHom_crossAt i.val (List.map_ofFn (f := l) (g := f))
  obtain ⟨e, he⟩ := Anyon.braidMor_σ (N := m + 1) i (f ∘ l) ((f ∘ l) ∘ (adjSwap i).symm)
    (permBraid_adjSwap (Braid.braidRel_σ m) i ▸ comp_toPerm (adjSwap i) (f ∘ l))
  refine ((Anyon.braidMor_congr (permBraid_adjSwap (Braid.braidRel_σ m) i) _ _
    (comp_toPerm (adjSwap i) (f ∘ l))).trans he).trans ?_
  rw [h1, positiveBraid_swapAt f _ _ (List.nodup_ofFn.2 hl), ← cancel_epi
    (eqToHom (congrArg Anyon.chargeTensor (List.map_ofFn (f := l) (g := f)))), ← reassoc_of% h2]
  simp

/-- A pair that the permutation of a reduced word reverses stays reversed after a further letter. -/
theorem sublist_of_isReduced {m : ℕ} {l : Fin (m + 1) → α} (hl : Function.Injective l) {i : Fin m}
    {w : List (Fin m)} (hw : IsReduced (i :: w)) {a b : α} (hab : [a, b].Sublist (List.ofFn l))
    (hba : [b, a].Sublist (List.ofFn (l ∘ (wordPerm w).symm))) :
    [b, a].Sublist (List.ofFn ((l ∘ (wordPerm w).symm) ∘ (adjSwap i).symm)) := by
  have hk : Function.Injective (l ∘ (wordPerm w).symm) := hl.comp (wordPerm w).symm.injective
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 (hba.subset (by simp : b ∈ [b, a]))
  obtain ⟨q, rfl⟩ := List.mem_ofFn.1 (hba.subset (by simp : a ∈ [_, a]))
  have hqp := (pair_sublist_ofFn hl).1 hab
  have hpq := (pair_sublist_ofFn hk).1 hba
  have hs : ∀ k, (l ∘ (wordPerm w).symm) k =
      ((l ∘ (wordPerm w).symm) ∘ (adjSwap i).symm) (adjSwap i k) := fun k => by simp
  rw [hs p, hs q, pair_sublist_ofFn (hk.comp (adjSwap i).symm.injective)]
  refine adjSwap_lt_adjSwap hpq fun h => ?_
  have hd := hw.descent_of_cons
  rw [wordPerm_cons, mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    adjSwap_succ, adjSwap_castSucc, ← h.1, ← h.2] at hd
  exact lt_asymm hqp hd

/-- The isomorphism of a reduced word is the positive braid of its permutation. -/
theorem permIso_wordPerm {m : ℕ} {l : Fin (m + 1) → α} (hl : Function.Injective l) :
    ∀ w : List (Fin m), IsReduced w →
      (permIso (wordPerm w) (f ∘ l)).hom = eqToHom (tensorList_ofFn f l).symm ≫
        (positiveBraid f (perm_ofFn (wordPerm w) l)).hom ≫ eqToHom (tensorList_ofFn f _)
  | [], _ => by
    have h : (permIso (1 : Equiv.Perm (Fin (m + 1))) (f ∘ l)).hom = 𝟙 _ :=
      (Anyon.braidMor_congr (permBraid_one (Braid.braidRel_σ m)) _ _
        (comp_toPerm 1 (f ∘ l))).trans (Anyon.braidMor_one (f ∘ l) _)
    exact h.trans ((EvaluateBraid.id_eqToHom (tensorList_ofFn f l).symm).trans
      (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
        (congrArg Iso.hom (positiveBraid_refl (List.nodup_ofFn.2 hl) (.refl _))).symm))
  | i :: w, hw => by
    have h := permIso_mul (f ∘ l) (π := adjSwap i) (ρ := wordPerm w) (by
      rw [← wordPerm_cons, hw, hw.of_cons, invCount_adjSwap, List.length_cons, Nat.add_comm])
    have ht := congrArg Iso.hom (positiveBraid_trans (f := f) (List.nodup_ofFn.2 hl)
      (perm_ofFn (wordPerm w) l) (perm_ofFn (adjSwap i) (l ∘ (wordPerm w).symm))
      fun a b => sublist_of_isReduced hl hw)
    refine h.trans ?_
    rw [permIso_wordPerm hl w hw.of_cons]
    refine (congrArg (_ ≫ ·) (permIso_adjSwap f i
      (hl.comp (wordPerm w).symm.injective))).trans ?_
    refine Eq.trans ?_ (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) ht)
    have key : ∀ {X Y Z X' Y' Z' : C} (p : X ⟶ Y) (q : Y ⟶ Z) (a : X' = X) (b : Y = Y')
        (c : Z = Z'), (eqToHom a ≫ p ≫ eqToHom b) ≫ eqToHom b.symm ≫ q ≫ eqToHom c =
          eqToHom a ≫ (p ≫ q) ≫ eqToHom c := by
      intro X Y Z X' Y' Z' p q a b c
      simp
    exact key _ _ _ _ _

/-- **Positive braids.**  For labels `l 0, …, l (n - 1)` without repetition the isomorphism of a
permutation `π` of the places is the positive braid from the list of the labels to the list in the
order that `π` gives them. -/
theorem permIso_eq_positiveBraid {n : ℕ} (π : Equiv.Perm (Fin n)) {l : Fin n → α}
    (hl : Function.Injective l) (h : (List.ofFn l).Perm (List.ofFn (l ∘ π.symm))) :
    (permIso π (f ∘ l)).hom = eqToHom (tensorList_ofFn f l).symm ≫ (positiveBraid f h).hom ≫
      eqToHom (tensorList_ofFn f (l ∘ π.symm)) := by
  cases n with
  | zero =>
    obtain rfl : π = 1 := Subsingleton.elim _ _
    exact (Anyon.braidMor_one (f ∘ l) fun _ => rfl).trans
      ((EvaluateBraid.id_eqToHom (tensorList_ofFn f l).symm).trans
        (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
          (congrArg Iso.hom (positiveBraid_refl (List.nodup_ofFn.2 hl) (.refl _))).symm))
  | succ m =>
    obtain ⟨w, rfl, hw⟩ := exists_isReduced π
    exact permIso_wordPerm f hl w hw

/-- Every rearrangement of a list without repetition is given by a permutation of the places. -/
theorem exists_eq_ofFn {L M : List α} (hL : L.Nodup) (h : L.Perm M) :
    ∃ (n : ℕ) (l : Fin n → α) (π : Equiv.Perm (Fin n)), Function.Injective l ∧
      L = List.ofFn l ∧ M = List.ofFn (l ∘ π.symm) := by
  have hM := List.nodup_iff_injective_get.1 (h.nodup_iff.1 hL)
  choose g hg using fun i : Fin L.length =>
    List.mem_iff_get.1 (h.mem_iff.2 (List.get_mem M (i.cast h.length_eq)))
  have hi : Function.Injective g := fun i j hij =>
    Fin.cast_injective _ (hM ((hg i).symm.trans ((congrArg L.get hij).trans (hg j))))
  refine ⟨L.length, L.get, (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hi)).symm,
    List.nodup_iff_injective_get.1 hL, (List.ofFn_get L).symm, ?_⟩
  refine List.ext_get (by rw [List.length_ofFn, h.length_eq]) fun i h1 h2 => ?_
  rw [List.get_ofFn]
  exact (hg ⟨i, h.length_eq.trans_gt h1⟩).symm

omit [BraidedCategory C] in
/-- The functor of the product along a list of labels, in both versions. -/
theorem tensorListFunctor_eq : ∀ L : List α,
    tensorListFunctor C L = Anyon.chargeTensor (L.map fun a => Pi.eval (fun _ => C) a)
  | [] => rfl
  | a :: L => congrArg (Pi.eval (fun _ => C) a ⊗ ·) (tensorListFunctor_eq L)

omit [BraidedCategory C] in
/-- The functor of the product along a sequence of labels, in both versions. -/
theorem tensorListFunctor_ofFn {n : ℕ} (l : Fin n → α) :
    tensorListFunctor C (List.ofFn l) = tensorFunctor C l :=
  (tensorListFunctor_eq _).trans (congrArg _ List.map_ofFn)

/-- **Positive braids as isomorphisms of functors.**  For labels `l 0, …, l (n - 1)` without
repetition the natural isomorphism of a permutation `π` of the places is that of the positive
braid. -/
theorem permNatIso_eq_positiveBraidNatIso {n : ℕ} (π : Equiv.Perm (Fin n)) {l : Fin n → α}
    (hl : Function.Injective l) (h : (List.ofFn l).Perm (List.ofFn (l ∘ π.symm))) :
    (permNatIso C π l).hom = eqToHom (tensorListFunctor_ofFn l).symm ≫
      (positiveBraidNatIso C h).hom ≫ eqToHom (tensorListFunctor_ofFn (l ∘ π.symm)) := by
  ext1
  funext X
  have e : ∀ {m : ℕ} (k : Fin m → α), (tensorFunctor C k).obj X = Anyon.chargeObj (X ∘ k) :=
    fun k => EvaluateBraid.chargeObj_obj X _
  have hX : (permNatIso C π l).hom.app X =
      eqToHom (e l) ≫ (permIso π (X ∘ l)).hom ≫ eqToHom (e (l ∘ π.symm)).symm :=
    EvaluateBraid.braidMor_app X _ _ _ (comp_toPerm π _)
  rw [hX, permIso_eq_positiveBraid X π hl h, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app,
    eqToHom_app]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

end Published3.Links.PermutationIso
