/-
Constructions of cyclic multimodules.
-/
import Canon.DefectTQFT.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.TensorModule
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Constructions of cyclic multimodules

The twist of the object intertwines every action with the turned one.  So a list of algebras
without a rotation that leaves it as it is needs no choice of an equivariance.

* `FurtherTheory.RTDefect.comp_twist`: the twist and the turned action.
* `FurtherTheory.RTDefect.CyclicMultimodule.ofActions`: the multimodule of commuting actions.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

/-- The values of a rotation of a list. -/
theorem val_finRotate_pow {n : ℕ} (p : ℕ) (i : Fin n) :
    ((finRotate n ^ p) i : ℕ) = (i + p) % n := by
  induction p with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ p ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, Nat.add_assoc]

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k}

/-- The twist of the object intertwines an action with the turned one. -/
theorem comp_twist {A M : B.Obj} (a : A ⊗ M ⟶ M) :
    a ≫ B.twist.hom.app M = A ◁ B.twist.hom.app M ≫ turnedAction B a := by
  have h : a ≫ B.twist.hom.app M = B.twist.hom.app (A ⊗ M) ≫ a := B.twist.hom.naturality a
  rw [h, B.isRibbon.1, turnedAction, MonoidalCategory.tensorHom_def']
  dsimp only [Functor.id_obj]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc]

/-- Turned actions of intertwined actions are intertwined. -/
theorem turnedAction_comp {A M N : B.Obj} (a : A ⊗ M ⟶ M) (b : A ⊗ N ⟶ N) (f : M ⟶ N)
    (h : a ≫ f = A ◁ f ≫ b) : turnedAction B a ≫ f = A ◁ f ≫ turnedAction B b := by
  simp only [turnedAction, Category.assoc, h]
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, ← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc]

/-- A turned action is the action conjugated by the twist of the object. -/
theorem turnedAction_eq_conj {A M : B.Obj} (a : A ⊗ M ⟶ M) :
    turnedAction B a = A ◁ B.twist.inv.app M ≫ a ≫ B.twist.hom.app M := by
  rw [comp_twist, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- The turned action of an algebra is an action of this algebra. -/
theorem IsAction.turned {A : Mon B.Obj} {M : B.Obj} {a : A.X ⊗ M ⟶ M} (h : IsAction A a) :
    IsAction A (turnedAction B a) := by
  rw [turnedAction_eq_conj]
  refine ⟨?_, ?_⟩
  · dsimp only [Functor.id_obj]
    rw [← whisker_exchange_assoc, reassoc_of% h.1]
    simp
  · dsimp only [Functor.id_obj]
    rw [← whisker_exchange_assoc, reassoc_of% h.2, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.id_obj, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp]
    monoidal

namespace CyclicMultimodule

variable {L : Type t} {alg : L → Mon B.Obj} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- Only the trivial rotation and the full turn leave the list as it is. -/
def IsAsymmetric (list : Fin n → L × ℤˣ) : Prop :=
  ∀ p, 0 < p → p < n → ∃ i, list ((finRotate n ^ p) i) ≠ list i

theorem smul_congr {M : B.Obj} (act : ∀ i {a}, list i = a → ModObj (signedAlgebra B alg a).X M)
    {i j : Fin n} (hij : i = j) {a : L × ℤˣ} (hi : list i = a) (hj : list j = a) :
    (act i hi).smul = (act j hj).smul := by
  subst hij
  rfl

/-- The cyclic multimodule of commuting actions of an asymmetric list: its equivariance is the
twist. -/
def ofActions (hn : n ≠ 0) (hl : IsAsymmetric list) (M : B.Obj)
    (act : ∀ i {a}, list i = a → ModObj (signedAlgebra B alg a).X M)
    (comm : ∀ i j, i < j → BraidCommute (act i rfl).smul (act j rfl).smul) :
    CyclicMultimodule B alg list where
  obj := M
  act := act
  act_comm := comm
  rotation p _ _ := if p = 0 then Iso.refl M else B.twist.app M
  rotation_zero _ _ := if_pos rfl
  rotation_add p q _ _ hpq h h' _ := by
    have key : ∀ p, p ≤ n → (∀ i, list ((finRotate n ^ p) i) = list i) → p = 0 ∨ p = n :=
      fun p hp h => by
        by_contra hc
        rw [not_or] at hc
        obtain ⟨i, hi⟩ := hl p (Nat.pos_of_ne_zero hc.1) (lt_of_le_of_ne hp hc.2)
        exact hi (h i)
    rcases key p (by omega) h with rfl | rfl
    · simp
    · obtain rfl : q = 0 := by omega
      simp [hn]
  rotation_full _ _ := if_neg hn
  rotation_act p hp h i := by
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · rw [if_pos rfl, Nat.add_zero, Nat.div_eq_of_lt i.isLt]
      exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ (act i rfl).smul) (MonoidalCategory.whiskerLeft_id _ _).symm))
    · obtain rfl : p = n := by
        by_contra hc
        obtain ⟨i, hi⟩ := hl p h0 (lt_of_le_of_ne hp hc)
        exact hi (h i)
      have hd : ((i : ℕ) + p) / p = 1 := by
        rw [Nat.add_div_right _ h0, Nat.div_eq_of_lt i.isLt]
      have hi : (finRotate p ^ p) i = i := Fin.ext (by
        rw [val_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      rw [if_neg hn, hd, smul_congr act hi (h i) rfl]
      exact comp_twist _

/-- An object of trivial twist as a cyclic multimodule over an empty list of algebras. -/
def ofEmpty (list : Fin 0 → L × ℤˣ) (M : B.Obj) (h : B.twist.hom.app M = 𝟙 M) :
    CyclicMultimodule B alg list where
  obj := M
  act i := i.elim0
  act_comm i := i.elim0
  rotation _ _ _ := Iso.refl M
  rotation_zero _ _ := rfl
  rotation_add _ _ _ _ _ _ _ _ := (Iso.refl_trans _).symm
  rotation_full _ _ := Iso.ext h.symm
  rotation_act _ _ _ i := i.elim0

/-- A zero object as a cyclic multimodule over any list of algebras. -/
def ofIsZero {M : B.Obj} (h : Limits.IsZero M) : CyclicMultimodule B alg list where
  obj := M
  act _ _ _ :=
    { smul := h.from_ _
      one_smul := h.eq_of_tgt _ _
      mul_smul := h.eq_of_tgt _ _ }
  act_comm _ _ _ := h.eq_of_tgt _ _
  rotation _ _ _ := Iso.refl M
  rotation_zero _ _ := rfl
  rotation_add _ _ _ _ _ _ _ _ := (Iso.refl_trans _).symm
  rotation_full _ _ := Iso.ext (h.eq_of_tgt _ _)
  rotation_act _ _ _ _ := h.eq_of_tgt _ _

/-- Cyclic multimodules with the same object, actions and equivariance are equal. -/
theorem ext' {M N : CyclicMultimodule B alg list} (ho : M.obj = N.obj) (ha : HEq M.act N.act)
    (hr : HEq M.rotation N.rotation) : M = N := by
  cases M
  cases N
  cases ho
  cases ha
  cases hr
  rfl

/-- Over an asymmetric list the actions determine the multimodule. -/
theorem eq_ofActions (hn : n ≠ 0) (hl : IsAsymmetric list) (M : CyclicMultimodule B alg list) :
    M = ofActions hn hl M.obj M.act M.act_comm := by
  refine ext' rfl HEq.rfl (heq_of_eq (funext fun p => funext fun hp => funext fun h => ?_))
  change M.rotation p hp h = if p = 0 then Iso.refl M.obj else B.twist.app M.obj
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · rw [if_pos rfl, M.rotation_zero]
  · obtain rfl : p = n := by
      by_contra hc
      obtain ⟨i, hi⟩ := hl p h0 (lt_of_le_of_ne hp hc)
      exact hi (h i)
    rw [if_neg hn, M.rotation_full]

/-- Over an asymmetric list, multimodules with the same object and actions are equal. -/
theorem eq_of_smul (hn : n ≠ 0) (hl : IsAsymmetric list) {M N : CyclicMultimodule B alg list}
    (ho : M.obj = N.obj) (ha : ∀ i, HEq (M.act i rfl).smul (N.act i rfl).smul) : M = N := by
  rw [eq_ofActions hn hl M, eq_ofActions hn hl N]
  obtain ⟨M, a, c, r, r0, ra, rf, rc⟩ := M
  obtain ⟨N, a', c', r', r0', ra', rf', rc'⟩ := N
  change M = N at ho
  subst ho
  have : @a = @a' := funext fun i => funext fun b => funext fun hb => by
    subst hb
    exact ModObj.ext _ _ (eq_of_heq (ha i))
  subst this
  rfl

/-- The actions of a cyclic multimodule are actions of the signed algebras. -/
theorem isAction (M : CyclicMultimodule B alg list) (i : Fin n) :
    IsAction (signedAlgebra B alg (list i)) (M.act i rfl).smul :=
  ⟨(M.act i rfl).one_smul, (M.act i rfl).mul_smul⟩

/-- The module over the tensor product of the signed algebras. -/
def toMod (M : CyclicMultimodule B alg list) :
    CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X :=
  letI : ModObj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X M.obj :=
    { smul := jointAction (fun i => signedAlgebra B alg (list i)) fun i => (M.act i rfl).smul
      one_smul := (isAction_jointAction _ M.isAction M.act_comm).1
      mul_smul := (isAction_jointAction _ M.isAction M.act_comm).2 }
  ⟨M.obj⟩

/-- Over an asymmetric list cyclic multimodules are the modules over the tensor product. -/
theorem bijective_toMod (hn : n ≠ 0) (hl : IsAsymmetric list) :
    Function.Bijective (toMod : CyclicMultimodule B alg list → _) := by
  refine ⟨fun M N h => ?_, fun N => ?_⟩
  · obtain ⟨ho, hm⟩ := CategoryTheory.Mod.mk.inj h
    refine eq_of_smul hn hl ho fun i => ?_
    rw [← factorHom_jointAction _ M.isAction M.act_comm i,
      ← factorHom_jointAction _ N.isAction N.act_comm i]
    obtain ⟨M, a, c, r, r0, ra, rf, rc⟩ := M
    obtain ⟨N, a', c', r', r0', ra', rf', rc'⟩ := N
    change M = N at ho
    subst ho
    exact heq_of_eq (congrArg ((factorHom _ i).hom ▷ M ≫ ·)
      (congrArg (fun m => m.smul) (eq_of_heq hm)))
  · have h : IsAction _ N.mod.smul := ⟨N.mod.one_smul, N.mod.mul_smul⟩
    let act : ∀ i {a}, list i = a → ModObj (signedAlgebra B alg a).X N.X := fun i a hi =>
      { smul := (hi ▸ factorHom (fun i => signedAlgebra B alg (list i)) i :
          signedAlgebra B alg a ⟶ _).hom ▷ N.X ≫ N.mod.smul
        one_smul := (h.restrict _).1
        mul_smul := (h.restrict _).2 }
    refine ⟨ofActions hn hl N.X act (h.comm_factorHom _), ?_⟩
    refine congrArg (@CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ N.X) (ModObj.ext _ _ ?_)
    exact (h.eq_jointAction _).symm

/-- Iterated turns of intertwined actions are intertwined. -/
theorem iterate_turnedAction_comp {A M N : B.Obj} (a : A ⊗ M ⟶ M) (b : A ⊗ N ⟶ N) (f : M ⟶ N)
    (h : a ≫ f = A ◁ f ≫ b) (m : ℕ) :
    (turnedAction B)^[m] a ≫ f = A ◁ f ≫ (turnedAction B)^[m] b := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact turnedAction_comp _ _ f ih

section Repeated

variable (a : L × ℤˣ) {M : B.Obj} (act : Fin n → ModObj (signedAlgebra B alg a).X M) (r : M ≅ M)

/-- The iterates of an automorphism. -/
def isoPow : ℕ → (M ≅ M)
  | 0 => Iso.refl M
  | p + 1 => isoPow p ≪≫ r

theorem isoPow_add (p q : ℕ) : isoPow r (p + q) = isoPow r p ≪≫ isoPow r q := by
  induction q with
  | zero => exact (Iso.trans_refl _).symm
  | succ q ih => rw [← Nat.add_assoc, isoPow, ih, isoPow, Iso.trans_assoc]

theorem isoPow_act (hr : ∀ i, (act i).smul ≫ r.hom =
      _ ◁ r.hom ≫ (turnedAction B)^[(i + 1) / n] (act (finRotate n i)).smul) (p : ℕ) (i : Fin n) :
    (act i).smul ≫ (isoPow r p).hom =
      _ ◁ (isoPow r p).hom ≫ (turnedAction B)^[(i + p) / n] (act ((finRotate n ^ p) i)).smul := by
  induction p with
  | zero =>
    rw [Nat.add_zero, Nat.div_eq_of_lt i.isLt]
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (act i).smul) (MonoidalCategory.whiskerLeft_id _ _).symm))
  | succ p ih =>
    have h := iterate_turnedAction_comp _ _ r.hom (hr ((finRotate n ^ p) i)) ((i + p) / n)
    have hd : (i + p) / n + (((finRotate n ^ p) i : ℕ) + 1) / n = (i + (p + 1)) / n := by
      rw [val_finRotate_pow, ← Nat.add_assoc]
      conv_rhs => rw [← Nat.div_add_mod ((i : ℕ) + p) n, Nat.add_assoc,
        Nat.mul_add_div i.pos]
    rw [isoPow, Iso.trans_hom, reassoc_of% ih, h, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← Function.iterate_add_apply, hd, pow_succ', Equiv.Perm.mul_apply]

/-- The cyclic multimodule of commuting actions of copies of one algebra and an automorphism that
carries each to the next. -/
def ofRepeated (comm : ∀ i j, i < j → BraidCommute (act i).smul (act j).smul)
    (hr : ∀ i, (act i).smul ≫ r.hom =
      _ ◁ r.hom ≫ (turnedAction B)^[(i + 1) / n] (act (finRotate n i)).smul)
    (hθ : isoPow r n = B.twist.app M) :
    CyclicMultimodule B alg fun _ : Fin n => a where
  obj := M
  act i _ hb := hb ▸ act i
  act_comm := comm
  rotation p _ _ := isoPow r p
  rotation_zero _ _ := rfl
  rotation_add p q _ _ _ _ _ _ := isoPow_add r p q
  rotation_full _ _ := hθ
  rotation_act p _ _ i := isoPow_act a act r hr p i

end Repeated

/-- An algebra as a cyclic multimodule over itself. -/
def regular (a : L) : CyclicMultimodule B alg ![(a, 1)] :=
  ofActions one_ne_zero (fun _ h0 h1 => absurd h0 (by omega)) (alg a).X
    (fun i _ h => h ▸ match i with
      | 0 => ModObj.regular (alg a).X)
    fun i j hij => absurd hij (by omega)

section Bimodule

variable (a d : L)

theorem isAsymmetric_pair : IsAsymmetric ![(a, 1), (d, -1)] := fun p h0 h2 => ⟨0, fun h => by
  obtain rfl : p = 1 := by omega
  exact absurd (congrArg Prod.snd h) (show (-1 : ℤˣ) ≠ 1 by decide)⟩

variable {a d}

/-- The action of the second algebra, which is the opposite of `alg d`. -/
def secondAction (M : CyclicMultimodule B alg ![(a, 1), (d, -1)]) :
    (alg d).X ⊗ M.obj ⟶ M.obj :=
  (M.act 1 rfl).smul

theorem braiding_secondAction (M : CyclicMultimodule B alg ![(a, 1), (d, -1)]) :
    (β_ _ _).hom ≫ (β_ (alg d).X M.obj).inv ≫ secondAction M = secondAction M :=
  Iso.hom_inv_id_assoc _ _

theorem isRightAction_secondAction (M : CyclicMultimodule B alg ![(a, 1), (d, -1)]) :
    IsRightAction (alg d) ((β_ (alg d).X M.obj).inv ≫ secondAction M) := by
  rw [← isAction_braidedOpposite_iff]
  exact (congrArg (IsAction (Mon.braidedOpposite (alg d))) (braiding_secondAction M)).mpr
    (M.isAction 1)

/-- The bimodule of a cyclic multimodule over `A` and the opposite of `D`. -/
def toBimod (M : CyclicMultimodule B alg ![(a, 1), (d, -1)]) : Bimod (alg a) (alg d) where
  X := M.obj
  actLeft := (M.act 0 rfl).smul
  one_actLeft := (M.isAction 0).1
  left_assoc := (M.isAction 0).2
  actRight := (β_ _ _).inv ≫ secondAction M
  actRight_one := (isRightAction_secondAction M).1
  right_assoc := (isRightAction_secondAction M).2
  middle_assoc := (braidCommute_iff _ _).1
    ((congrArg (BraidCommute (M.act 0 rfl).smul) (braiding_secondAction M)).mpr
      (M.act_comm 0 1 (by decide)))

/-- Bimodules with the same object and the same actions are equal. -/
theorem bimod_ext {A D : Mon B.Obj} {X Y : Bimod A D} (h : X.X = Y.X)
    (hl : HEq X.actLeft Y.actLeft) (hr : HEq X.actRight Y.actRight) : X = Y := by
  cases X
  cases Y
  cases h
  cases hl
  cases hr
  rfl

/-- The two actions of a bimodule. -/
@[instance_reducible]
def bimodAct (X : Bimod (alg a) (alg d)) :
    ∀ i : Fin 2, ModObj (signedAlgebra B alg (![(a, 1), (d, -1)] i)).X X.X
  | 0 => { smul := X.actLeft, one_smul := X.one_actLeft, mul_smul := X.left_assoc }
  | 1 =>
    have h := (isAction_braidedOpposite_iff (alg d) X.actRight).2 ⟨X.actRight_one, X.right_assoc⟩
    { smul := (β_ (alg d).X X.X).hom ≫ X.actRight, one_smul := h.1, mul_smul := h.2 }

/-- Cyclic multimodules over `A` and the opposite of `D` are `A`-`D`-bimodules. -/
theorem bijective_toBimod :
    Function.Bijective (toBimod : CyclicMultimodule B alg ![(a, 1), (d, -1)] → _) := by
  refine ⟨fun M N h => ?_, fun X => ?_⟩
  · obtain ⟨ho, hl, hr⟩ := Bimod.mk.inj h
    refine eq_of_smul two_ne_zero (isAsymmetric_pair a d) ho fun i => ?_
    obtain ⟨M, m, c, r, r0, ra, rf, rc⟩ := M
    obtain ⟨N, m', c', r', r0', ra', rf', rc'⟩ := N
    change M = N at ho
    subst ho
    match i with
    | 0 => exact hl
    | 1 => exact heq_of_eq ((cancel_epi (β_ (alg d).X M).inv).1 (eq_of_heq hr))
  · refine ⟨ofActions two_ne_zero (isAsymmetric_pair a d) X.X (fun i _ hb => hb ▸ bimodAct X i)
      fun i j hij => ?_, ?_⟩
    · match i, j, hij with
      | 0, 1, _ => exact (braidCommute_iff _ _).2 X.middle_assoc
      | 0, 0, h => exact absurd h (lt_irrefl _)
      | 1, 0, h => exact absurd h (by decide)
      | 1, 1, h => exact absurd h (lt_irrefl _)
    · exact bimod_ext rfl HEq.rfl (heq_of_eq (Iso.inv_hom_id_assoc (β_ (alg d).X X.X) X.actRight))

end Bimodule

section Square

open MonObj DefectTQFT.RTDefect

variable (Y : B.Obj)

/-- The exchange of two copies, the one that comes to the front turned once. -/
def exchange : Y ⊗ Y ≅ Y ⊗ Y :=
  β_ Y Y ≪≫ whiskerRightIso (B.twist.app Y) Y

/-- Done twice, the exchange is one turn of both. -/
theorem exchange_trans_exchange : exchange Y ≪≫ exchange Y = B.twist.app (Y ⊗ Y) := by
  refine Iso.ext ?_
  change ((β_ Y Y).hom ≫ B.twist.hom.app Y ▷ Y) ≫ (β_ Y Y).hom ≫ B.twist.hom.app Y ▷ Y =
    B.twist.hom.app (Y ⊗ Y)
  rw [B.isRibbon.1, MonoidalCategory.tensorHom_def', Category.assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left_assoc]

variable [MonObj Y]

/-- The exchange carries the action of the first copy to that of the second. -/
theorem regularFst_exchange :
    regularFst Y Y ≫ (exchange Y).hom = Y ◁ (exchange Y).hom ≫ regularSnd Y Y := by
  change regularFst Y Y ≫ (β_ Y Y).hom ≫ B.twist.hom.app Y ▷ Y =
    Y ◁ ((β_ Y Y).hom ≫ B.twist.hom.app Y ▷ Y) ≫ regularSnd Y Y
  simp only [regularFst, regularSnd, Category.assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    BraidedCategory.braiding_tensor_left_hom]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  monoidal

/-- It carries the action of the second copy to the turned one of the first. -/
theorem regularSnd_exchange : regularSnd Y Y ≫ (exchange Y).hom =
    Y ◁ (exchange Y).hom ≫ turnedAction B (regularFst Y Y) := by
  have h := congrArg Iso.hom (exchange_trans_exchange Y)
  rw [Iso.trans_hom] at h
  rw [← cancel_epi (Y ◁ (exchange Y).hom), ← reassoc_of% (regularFst_exchange Y), h,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  exact comp_twist _

end Square

/-- The two actions of an algebra on its square. -/
@[instance_reducible]
def squareAct (a : L) : ∀ _ : Fin 2, ModObj (signedAlgebra B alg (a, 1)).X ((alg a).X ⊗ (alg a).X)
  | 0 => { smul := DefectTQFT.RTDefect.regularFst (alg a).X (alg a).X
           one_smul := DefectTQFT.RTDefect.regularFst_one _ _
           mul_smul := DefectTQFT.RTDefect.regularFst_mul _ _ }
  | 1 => { smul := DefectTQFT.RTDefect.regularSnd (alg a).X (alg a).X
           one_smul := DefectTQFT.RTDefect.regularSnd_one _ _
           mul_smul := DefectTQFT.RTDefect.regularSnd_mul _ _ }

/-- The square of an algebra as a cyclic multimodule over two copies of it. -/
def square (a : L) : CyclicMultimodule B alg fun _ : Fin 2 => (a, 1) :=
  ofRepeated (a, 1) (squareAct a) (exchange (alg a).X)
    (fun i j hij => match i, j, hij with
      | 0, 1, _ => DefectTQFT.RTDefect.regular_comm _ _
      | 0, 0, h => absurd h (lt_irrefl _)
      | 1, 0, h => absurd h (by decide)
      | 1, 1, h => absurd h (lt_irrefl _))
    (fun i => match i with
      | 0 => regularFst_exchange _
      | 1 => regularSnd_exchange _)
    ((congrArg (· ≪≫ exchange _) (Iso.refl_trans _)).trans (exchange_trans_exchange _))

/-- The first power of the equivariance of a repeated algebra gives all the others. -/
theorem rotation_pow {a : L × ℤˣ} (M : CyclicMultimodule B alg fun _ : Fin n => a) (hn : 0 < n)
    (p : ℕ) (hp : p ≤ n) : M.rotation p hp (fun _ => rfl) =
      isoPow (M.rotation 1 hn fun _ => rfl) p := by
  induction p with
  | zero => exact M.rotation_zero hp _
  | succ p ih =>
    rw [isoPow, ← ih (Nat.le_of_succ_le hp)]
    exact M.rotation_add p 1 _ _ hp _ _ _

section Unit

variable (B)

/-- The unit algebra, as the only member of a family. -/
abbrev unitAlgebra (_ : Unit) : Mon B.Obj :=
  𝟙_ (Mon B.Obj)

variable {B}

/-- The unit algebra acts by the unit constraint alone. -/
theorem smul_unit {X : B.Obj} (m : ModObj (signedAlgebra B (unitAlgebra B) ((), 1)).X X) :
    m.smul = (λ_ X).hom := by
  have h := m.one_smul
  change 𝟙 (𝟙_ B.Obj) ▷ X ≫ m.smul = (λ_ X).hom at h
  rw [id_whiskerRight] at h
  exact (Category.id_comp _).symm.trans h

theorem turnedAction_unit (X : B.Obj) : turnedAction B (λ_ X).hom = (λ_ X).hom := by
  rw [turnedAction_eq_conj]
  simp

/-- An object with an `n`-th root of its twist, as a cyclic multimodule over copies of the unit
algebra. -/
def ofRoot {X : B.Obj} (r : X ≅ X) (h : isoPow r n = B.twist.app X) :
    CyclicMultimodule B (unitAlgebra B) fun _ : Fin n => ((), 1) :=
  ofRepeated ((), 1) (fun _ => inferInstanceAs (ModObj (𝟙_ B.Obj) X)) r
    (fun i j _ => by
      change 𝟙_ B.Obj ◁ (λ_ X).hom ≫ (λ_ X).hom = (α_ _ _ X).inv ≫
        (β_ (𝟙_ B.Obj) (𝟙_ B.Obj)).hom ▷ X ≫ (α_ _ _ X).hom ≫ 𝟙_ B.Obj ◁ (λ_ X).hom ≫ (λ_ X).hom
      rw [braiding_tensorUnit_left]
      monoidal)
    (fun i => by
      have ht : ∀ m : ℕ, (turnedAction B)^[m] (λ_ X).hom = (λ_ X).hom := fun m =>
        Function.iterate_fixed (turnedAction_unit X) m
      change (λ_ X).hom ≫ r.hom = 𝟙_ B.Obj ◁ r.hom ≫ (turnedAction B)^[_] (λ_ X).hom
      rw [ht]
      exact (leftUnitor_naturality r.hom).symm) h

end Unit

section Shift

/-- If two actions commute up to the braiding, so does the second with the first turned. -/
theorem braidCommute_turned {X Y M : B.Obj} {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M}
    (h : BraidCommute a b) : BraidCommute b (turnedAction B a) := by
  rw [BraidCommute] at h ⊢
  simp only [turnedAction]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  monoidal

variable (M : CyclicMultimodule B alg list)

/-- The actions numbered from the second place, the first one turned and standing last. -/
@[instance_reducible]
def shiftAct (i : Fin n) {a : L × ℤˣ} (h : list (finRotate n i) = a) :
    ModObj (signedAlgebra B alg a).X M.obj :=
  have ha : IsAction (signedAlgebra B alg a)
      ((turnedAction B)^[(i + 1) / n] (M.act (finRotate n i) h).smul) := by
    generalize ((i : ℕ) + 1) / n = m
    induction m with
    | zero => exact ⟨(M.act (finRotate n i) h).one_smul, (M.act (finRotate n i) h).mul_smul⟩
    | succ m ih => exact (Function.iterate_succ_apply' _ _ _) ▸ ih.turned
  { smul := (turnedAction B)^[(i + 1) / n] (M.act (finRotate n i) h).smul
    one_smul := ha.1
    mul_smul := ha.2 }

theorem shiftAct_smul {i j : Fin n} (hij : finRotate n i = j) {a : L × ℤˣ}
    (h : list (finRotate n i) = a) (h' : list j = a) :
    (M.shiftAct i h).smul = (turnedAction B)^[(i + 1) / n] (M.act j h').smul := by
  subst hij
  rfl

/-- Turns on the two sides of a division with remainder. -/
theorem add_div_eq (i p q : ℕ) (h : 0 < n) :
    (i + p) / n + ((i + p) % n + q) / n = (i + p + q) / n := by
  conv_rhs => rw [← Nat.div_add_mod (i + p) n, Nat.add_assoc, Nat.mul_add_div h]

/-- A cyclic multimodule numbered from the second algebra of its list. -/
def shift : CyclicMultimodule B alg fun i => list (finRotate n i) where
  obj := M.obj
  act := M.shiftAct
  act_comm i j hij := by
    have hi : (i + 1 : ℕ) < n := by omega
    have hi' : finRotate n i = ⟨i + 1, hi⟩ := Fin.ext
      ((val_finRotate_pow 1 i).trans (Nat.mod_eq_of_lt hi))
    change BraidCommute (M.shiftAct i rfl).smul (M.shiftAct j rfl).smul
    rw [M.shiftAct_smul rfl rfl rfl, Nat.div_eq_of_lt hi, M.shiftAct_smul rfl rfl rfl]
    rcases Nat.lt_or_ge (j + 1) n with hj | hj
    · have hj' : finRotate n j = ⟨j + 1, hj⟩ := Fin.ext
        ((val_finRotate_pow 1 j).trans (Nat.mod_eq_of_lt hj))
      rw [Nat.div_eq_of_lt hj]
      exact M.act_comm _ _ (by rw [hi', hj']; exact Nat.succ_lt_succ hij)
    · have hj0 : (j + 1 : ℕ) = n := by omega
      have hj' : ((finRotate n j : Fin n) : ℕ) = 0 := (val_finRotate_pow 1 j).trans (by
        rw [hj0, Nat.mod_self])
      rw [hj0, Nat.div_self i.pos]
      exact braidCommute_turned (M.act_comm _ _ (by
        rw [Fin.lt_def, hj', hi']
        exact Nat.succ_pos _))
  rotation p hp h := M.rotation p hp fun i => by
    obtain ⟨i, rfl⟩ := (finRotate n).surjective i
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    exact h i
  rotation_zero _ _ := M.rotation_zero _ _
  rotation_add p q _ _ _ _ _ _ := M.rotation_add _ _ _ _ _ _ _ _
  rotation_full _ _ := M.rotation_full _ _
  rotation_act p hp h i := by
    have h' : ∀ i, list ((finRotate n ^ p) i) = list i := fun i => by
      obtain ⟨i, rfl⟩ := (finRotate n).surjective i
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
      exact h i
    have hr : finRotate n ((finRotate n ^ p) i) = (finRotate n ^ p) (finRotate n i) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
    rw [M.shiftAct_smul rfl rfl rfl, M.shiftAct_smul hr (h i) (h' (finRotate n i)),
      ← Function.iterate_add_apply, val_finRotate_pow, add_div_eq _ _ _ i.pos]
    refine (iterate_turnedAction_comp _ _ _ (M.rotation_act p hp h' (finRotate n i)) _).trans ?_
    rw [← Function.iterate_add_apply, show ((finRotate n i : Fin n) : ℕ) = (i + 1) % n from
      val_finRotate_pow 1 i, add_div_eq _ _ _ i.pos, Nat.add_right_comm]

end Shift

end CyclicMultimodule

end FurtherTheory.RTDefect
