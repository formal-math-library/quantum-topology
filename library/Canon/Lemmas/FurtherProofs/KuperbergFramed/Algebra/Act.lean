/-
Morphisms applied to named factors of a tensor power.
-/
import Canon.Lemmas.Kuperberg.CircleOrder
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Reorder

/-!
# Morphisms applied to named factors

The factors of a tensor power are named by the entries of a list without repetitions. A morphism
`φ` from a tensor power named by `x` to one named by `y` can be applied to the factors named by `x`
of a larger tensor power, wherever they stand; the other factors keep their names.

## Main definitions

* `FurtherProofs.KuperbergFramed.act H φ h h'`: the morphism `φ` applied to the factors `x`.

## Main results

* `FurtherProofs.KuperbergFramed.onFront_act`, `FurtherProofs.KuperbergFramed.behind_act`: a
  morphism applied to factors of one of two blocks.
* `FurtherProofs.KuperbergFramed.tensorMap_reorder`: the endomorphisms of the factors are carried
  along by a rearrangement.
-/

open CategoryTheory MonoidalCategory Kuperberg

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w} [DecidableEq X] (H : C) {L L' M x y r r' : List X}

/-- The morphism `φ` applied to the factors named by `x`, which become factors named by `y`; the
other factors are named by `r`. -/
def act (φ : tensorPow H x.length ⟶ tensorPow H y.length) (h : L.Perm (x ++ r))
    (h' : (y ++ r).Perm L') : tensorPow H L.length ⟶ tensorPow H L'.length :=
  reorder H h ≫ onFront H φ r ≫ reorder H h'

/-- A rearrangement before a morphism on named factors. -/
@[reassoc]
theorem reorder_act (g : M.Perm L) (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (h : L.Perm (x ++ r)) (h' : (y ++ r).Perm L') (hM : M.Nodup) :
    reorder H g ≫ act H φ h h' = act H φ (g.trans h) h' := by
  rw [act, act, reorder_trans_assoc H g h hM]

/-- A rearrangement after a morphism on named factors. -/
@[reassoc]
theorem act_reorder (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (h : L.Perm (x ++ r)) (h' : (y ++ r).Perm L') (g : L'.Perm M) (hM : M.Nodup) :
    act H φ h h' ≫ reorder H g = act H φ h (h'.trans g) := by
  rw [act, act, Category.assoc, Category.assoc,
    reorder_trans H h' g ((h'.trans g).nodup_iff.2 hM)]

/-- The other factors may be listed in another order. -/
theorem act_congr (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (h : L.Perm (x ++ r)) (h' : (y ++ r).Perm L') (k : L.Perm (x ++ r')) (k' : (y ++ r').Perm L')
    (hL : L.Nodup) (hL' : L'.Nodup) : act H φ h h' = act H φ k k' := by
  have hr : r.Perm r' := (List.perm_append_left_iff x).1 (h.symm.trans k)
  rw [act, act, ← reorder_trans H h (hr.append_left x) hL,
    ← behind_reorder H x hr (h.nodup_iff.1 hL), Category.assoc, ← onFront_behind_assoc,
    behind_reorder H y hr (h'.nodup_iff.2 hL'),
    reorder_trans H (hr.append_left y) k' (h'.nodup_iff.2 hL')]

section Joining

omit [SymmetricCategory C] in
/-- A factor in front of two ways of joining three objects. -/
theorem tensorPowAppend_assoc_aux {T R S U V W W' : C} (p : T ⊗ R ⟶ U) (q : U ⊗ S ⟶ V)
    (j : R ⊗ S ⟶ W) (k : T ⊗ W ⟶ W') (e : W' ⟶ V)
    (h : p ▷ S ≫ q = (α_ T R S).hom ≫ T ◁ j ≫ k ≫ e) :
    ((α_ H T R).hom ≫ H ◁ p) ▷ S ≫ (α_ H U S).hom ≫ H ◁ q =
      (α_ (H ⊗ T) R S).hom ≫ (H ⊗ T) ◁ j ≫ ((α_ H T W).hom ≫ H ◁ k) ≫ H ◁ e := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, h]
  simp only [whiskerLeft_comp]
  monoidal

omit [SymmetricCategory C] [DecidableEq X] in
/-- Joining three tensor powers in the two possible ways. -/
theorem tensorPowAppend_assoc (x r s : List X) :
    (tensorPowAppend H x r).hom ▷ tensorPow H s.length ≫ (tensorPowAppend H (x ++ r) s).hom =
      (α_ _ _ _).hom ≫ tensorPow H x.length ◁ (tensorPowAppend H r s).hom ≫
        (tensorPowAppend H x (r ++ s)).hom ≫
        eqToHom (congrArg (fun l : List X => tensorPow H l.length)
          (List.append_assoc x r s).symm) := by
  induction x with
  | nil =>
    change (λ_ _).hom ▷ _ ≫ (tensorPowAppend H r s).hom =
      (α_ _ _ _).hom ≫ 𝟙_ C ◁ _ ≫ (λ_ _).hom ≫ eqToHom _
    rw [eqToHom_refl, Category.comp_id, leftUnitor_naturality]
    monoidal
  | cons a x ih =>
    have h := tensorPowAppend_assoc_aux H _ _ _ _ _ ih
    rw [whiskerLeft_eqToHom] at h
    exact h

omit [SymmetricCategory C] [DecidableEq X] in
/-- A morphism on the first of three blocks of factors. -/
theorem onFront_onFront (φ : tensorPow H x.length ⟶ tensorPow H y.length) (r s : List X) :
    onFront H (onFront H φ r) s =
      eqToHom (congrArg (fun l : List X => tensorPow H l.length) (List.append_assoc x r s)) ≫
        onFront H φ (r ++ s) ≫
        eqToHom (congrArg (fun l : List X => tensorPow H l.length)
          (List.append_assoc y r s).symm) := by
  have hx := tensorPowAppend_assoc H x r s
  have hy := tensorPowAppend_assoc H y r s
  rw [← cancel_epi ((tensorPowAppend H x r).hom ▷ tensorPow H s.length ≫
    (tensorPowAppend H (x ++ r) s).hom)]
  simp only [onFront, comp_whiskerRight, Category.assoc]
  rw [hy, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, reassoc_of% hx, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, associator_naturality_left_assoc, whisker_exchange_assoc]

/-- A morphism on named factors of the first of two blocks. -/
theorem onFront_act (φ : tensorPow H x.length ⟶ tensorPow H y.length) (h : L.Perm (x ++ r))
    (h' : (y ++ r).Perm L') (s : List X) (k : (L ++ s).Perm (x ++ (r ++ s)))
    (k' : (y ++ (r ++ s)).Perm (L' ++ s)) (hL : (L ++ s).Nodup) (hL' : (L' ++ s).Nodup) :
    onFront H (act H φ h h') s = act H φ k k' := by
  have hx : ((x ++ r) ++ s).Nodup := (h.append_right s).nodup_iff.1 hL
  have hy : ((y ++ r) ++ s).Nodup := (h'.append_right s).nodup_iff.2 hL'
  rw [act, ← onFront_comp, ← onFront_comp, onFront_reorder H h s hL, onFront_reorder H h' s hy,
    onFront_onFront, ← reorder_of_eq H (List.append_assoc x r s) hx,
    ← reorder_of_eq H (List.append_assoc y r s).symm (List.append_assoc y r s ▸ hy)]
  simp only [Category.assoc]
  rw [reorder_trans_assoc H _ _ hL, reorder_trans H _ _ (List.append_assoc y r s ▸ hy), act]

/-- A morphism on named factors of the second of two blocks. -/
theorem behind_act (φ : tensorPow H x.length ⟶ tensorPow H y.length) (h : L.Perm (x ++ r))
    (h' : (y ++ r).Perm L') (l : List X) (k : (l ++ L).Perm (x ++ (l ++ r)))
    (k' : (y ++ (l ++ r)).Perm (l ++ L')) (hL : (l ++ L).Nodup) (hL' : (l ++ L').Nodup) :
    behind H l (act H φ h h') = act H φ k k' := by
  have hx : (l ++ (x ++ r)).Nodup := (h.append_left l).nodup_iff.1 hL
  have hy : (l ++ (y ++ r)).Nodup := (h'.append_left l).nodup_iff.2 hL'
  have e : behind H l (onFront H φ r) = act H φ ((h.symm.append_left l).trans k)
      (k'.trans (h'.symm.append_left l)) := by
    rw [act, reorder_block H l x r _ hx, ← behind_onFront_blockHom_assoc,
      ← reorder_block H l y r ((h'.append_left l).trans k'.symm) hy, reorder_symm H _ _ hy,
      Category.comp_id]
  rw [act, ← behind_comp, ← behind_comp, behind_reorder H l h hL, behind_reorder H l h' hy, e,
    act_reorder H _ _ _ _ hL', reorder_act H _ _ _ _ hL]

end Joining

section Endomorphisms

variable (f : X → (H ⟶ H))

omit [SymmetricCategory C] [DecidableEq X] in
/-- The endomorphisms of the factors of two blocks. -/
theorem tensorMap_append (x r : List X) :
    tensorMap H f (x ++ r) = onFront H (tensorMap H f x) r ≫ behind H x (tensorMap H f r) := by
  have h : (tensorPowAppend H x r).hom ≫ tensorMap H f (x ++ r) =
      (tensorMap H f x ⊗ₘ tensorMap H f r) ≫ (tensorPowAppend H x r).hom := by
    induction x with
    | nil =>
      change (λ_ _).hom ≫ tensorMap H f r = (𝟙 (𝟙_ C) ⊗ₘ tensorMap H f r) ≫ (λ_ _).hom
      rw [id_tensorHom, leftUnitor_naturality]
    | cons a x ih =>
      change ((α_ _ _ _).hom ≫ H ◁ (tensorPowAppend H x r).hom) ≫
        (f a ⊗ₘ tensorMap H f (x ++ r)) = ((f a ⊗ₘ tensorMap H f x) ⊗ₘ tensorMap H f r) ≫
        (α_ _ _ _).hom ≫ H ◁ (tensorPowAppend H x r).hom
      rw [associator_naturality_assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ih]
  rw [← cancel_epi (tensorPowAppend H x r).hom, h, onFront, behind, tensorHom_def]
  simp

omit [SymmetricCategory C] [DecidableEq X] in
/-- A morphism behind one factor. -/
theorem behind_singleton (a : X) (φ : tensorPow H x.length ⟶ tensorPow H y.length) :
    behind H [a] φ = H ◁ φ := by
  change ((H ◁ (λ_ (tensorPow H x.length)).inv ≫ (α_ H (𝟙_ C) _).inv) ≫ (H ⊗ 𝟙_ C) ◁ φ ≫
    (α_ H (𝟙_ C) _).hom ≫ H ◁ (λ_ (tensorPow H y.length)).hom) = _
  simp

/-- The endomorphisms of the factors are carried along by a rearrangement. -/
@[reassoc]
theorem tensorMap_reorder (h : L.Perm M) (hL : L.Nodup) :
    tensorMap H f L ≫ reorder H h = reorder H h ≫ tensorMap H f M := by
  induction h with
  | nil => rw [reorder_refl H _ List.nodup_nil, Category.comp_id, Category.id_comp]
  | @cons a L M h ih =>
    have e : reorder H (h.cons a) = H ◁ reorder H h := by
      rw [← behind_singleton H a, behind_reorder H [a] h hL]
    change (f a ⊗ₘ tensorMap H f L) ≫ _ = _ ≫ (f a ⊗ₘ tensorMap H f M)
    rw [e, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, ih (List.nodup_cons.1 hL).2]
  | swap a b L =>
    have e : reorder H (List.Perm.swap a b L) = swap H (L.length + 2) 0 := by
      refine (reorder_eq_of_applyWord_eq H (.swap a b L) hL (s := [0]) rfl rfl).trans ?_
      change (swap H (L.length + 2) 0 ≫ 𝟙 _) ≫ 𝟙 _ = _
      rw [Category.comp_id, Category.comp_id]
    rw [e]
    refine (tensorHom_braiding_aux (f b) (f a) (tensorMap H f L)).trans ?_
    change _ = ((α_ H H _).inv ≫ (β_ H H).hom ▷ _ ≫ (α_ H H _).hom) ≫
      (f a ⊗ₘ (f b ⊗ₘ tensorMap H f L))
    rw [Category.assoc, Category.assoc]
  | @trans L M N h h' ih ih' =>
    rw [← reorder_trans H h h' hL, reassoc_of% (ih hL), ih' (h.nodup_iff.1 hL), Category.assoc]

end Endomorphisms

end FurtherProofs.KuperbergFramed
