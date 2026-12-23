/-
Cyclic multimodules over lists that some rotations leave as they are.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule

/-!
# Cyclic multimodules and the period of their list

The rotations that leave a list as it is are the multiples of one of them, its period.  So a cyclic
multimodule is a module over the tensor product of the signed algebras with one automorphism.

## Main results

* `FurtherTheory.RTDefect.CyclicMultimodule.bijective_toMod_turn`
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect.CyclicMultimodule

variable {L : Type t} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- The least positive number of places by which a list can be rotated without a change. -/
def period (list : Fin n → L × ℤˣ) : ℕ :=
  Function.minimalPeriod (fun (l : Fin n → L × ℤˣ) i => l (finRotate n i)) list

/-- The rotations that leave the list as it is are the multiples of its period. -/
theorem period_dvd_iff {p : ℕ} : period list ∣ p ↔ ∀ i, list ((finRotate n ^ p) i) = list i := by
  rw [period, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
    Function.IsFixedPt, funext_iff]
  have h (l : Fin n → L × ℤˣ) i :
      (fun (l : Fin n → L × ℤˣ) i => l (finRotate n i))^[p] l i = l ((finRotate n ^ p) i) := by
    induction p generalizing l with
    | zero => rfl
    | succ p ih => rw [Function.iterate_succ_apply, ih, pow_succ', Equiv.Perm.mul_apply]
  simp only [h]

theorem period_dvd : period list ∣ n :=
  period_dvd_iff.2 fun i => congrArg list (Fin.ext
    ((val_finRotate_pow n i).trans (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])))

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {alg : L → Mon B.Obj}

/-- The equivariance for the rotation by the period of the list. -/
def turn (hn : n ≠ 0) (M : CyclicMultimodule B alg list) : M.obj ≅ M.obj :=
  M.rotation (period list) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) period_dvd)
    (period_dvd_iff.1 dvd_rfl)

theorem rotation_eq (hn : n ≠ 0) (M : CyclicMultimodule B alg list) (p : ℕ) (hp : p ≤ n)
    (h : ∀ i, list ((finRotate n ^ p) i) = list i) :
    M.rotation p hp h = isoPow (M.turn hn) (p / period list) := by
  have h0 : 0 < period list := Nat.pos_of_dvd_of_pos period_dvd (Nat.pos_of_ne_zero hn)
  obtain ⟨q, rfl⟩ := period_dvd_iff.2 h
  rw [Nat.mul_div_cancel_left _ h0]
  induction q with
  | zero => exact M.rotation_zero _ _
  | succ q ih =>
    have hq : period list * q ≤ n := (Nat.mul_le_mul_left _ q.le_succ).trans hp
    rw [isoPow, ← ih hq (period_dvd_iff.1 ⟨q, rfl⟩)]
    exact M.rotation_add _ _ _ _ hp _ _ h

/-- The action of the algebra in one place on a module over the tensor product. -/
@[instance_reducible]
def placeAct (N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X)
    (i : Fin n) {a : L × ℤˣ} (h : list i = a) : ModObj (signedAlgebra B alg a).X N.X :=
  have hN : IsAction _ N.mod.smul := ⟨N.mod.one_smul, N.mod.mul_smul⟩
  { smul := (h ▸ factorHom (fun i => signedAlgebra B alg (list i)) i :
      signedAlgebra B alg a ⟶ _).hom ▷ N.X ≫ N.mod.smul
    one_smul := (hN.restrict _).1
    mul_smul := (hN.restrict _).2 }

/-- An automorphism of a module over the tensor product that carries the action of each place to
that of the place one period further on, and whose turns around the whole list are the twist. -/
def IsTurn (N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X)
    (r : N.X ≅ N.X) : Prop :=
  isoPow r (n / period list) = B.twist.app N.X ∧
    ∀ i, (placeAct N i rfl).smul ≫ r.hom =
      _ ◁ r.hom ≫ (turnedAction B)^[(i + period list) / n]
        (placeAct N ((finRotate n ^ period list) i) (period_dvd_iff.1 dvd_rfl i)).smul

theorem placeAct_toMod (M : CyclicMultimodule B alg list) (i : Fin n) {a : L × ℤˣ}
    (h : list i = a) : placeAct M.toMod i h = M.act i h := by
  subst h
  exact ModObj.ext _ _ (factorHom_jointAction _ M.isAction M.act_comm i)

theorem isTurn_turn (hn : n ≠ 0) (M : CyclicMultimodule B alg list) :
    IsTurn M.toMod (M.turn hn) := by
  refine ⟨(M.rotation_eq hn n le_rfl (period_dvd_iff.1 period_dvd)).symm.trans
    (M.rotation_full _ _), fun i => ?_⟩
  rw [placeAct_toMod, placeAct_toMod]
  exact M.rotation_act _ _ _ i

/-- The iterates of the automorphism carry the actions by multiples of the period. -/
theorem IsTurn.isoPow_act
    {N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X}
    {r : N.X ≅ N.X} (hr : IsTurn N r) (q : ℕ) {i j : Fin n}
    (hij : (finRotate n ^ (period list * q)) i = j) (h : list j = list i) :
    (placeAct N i rfl).smul ≫ (isoPow r q).hom =
      _ ◁ (isoPow r q).hom ≫ (turnedAction B)^[(i + period list * q) / n]
        (placeAct N j h).smul := by
  have key {i j : Fin n} (hij : (finRotate n ^ period list) i = j) {a : L × ℤˣ} (hi : list i = a)
      (hj : list j = a) : (placeAct N i hi).smul ≫ r.hom =
        _ ◁ r.hom ≫ (turnedAction B)^[(i + period list) / n] (placeAct N j hj).smul := by
    subst hi hij
    exact hr.2 i
  induction q generalizing j with
  | zero =>
    obtain rfl : i = j := hij
    rw [Nat.mul_zero, Nat.add_zero, Nat.div_eq_of_lt i.isLt]
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (placeAct N i rfl).smul) (MonoidalCategory.whiskerLeft_id _ _).symm))
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_add, Equiv.Perm.mul_apply] at hij
    have hq : list ((finRotate n ^ (period list * q)) i) = list i := period_dvd_iff.1 ⟨q, rfl⟩ i
    rw [isoPow, Iso.trans_hom, reassoc_of% ih rfl hq, iterate_turnedAction_comp _ _ r.hom
      (key hij hq h), MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Function.iterate_add_apply, val_finRotate_pow, add_div_eq _ _ _ i.pos, Nat.mul_succ,
      Nat.add_assoc]

variable (alg list) in
/-- The modules over the tensor product with an automorphism as in `IsTurn`. -/
abbrev TurnedMod :=
  {x : Σ N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X,
    N.X ≅ N.X // IsTurn x.1 x.2}

/-- The cyclic multimodule of a module over the tensor product with an automorphism. -/
def ofTurn (hn : n ≠ 0) (x : TurnedMod list alg) : CyclicMultimodule B alg list where
  obj := x.1.1.X
  act i _ h := placeAct x.1.1 i h
  act_comm := IsAction.comm_factorHom _ ⟨x.1.1.mod.one_smul, x.1.1.mod.mul_smul⟩
  rotation p _ _ := isoPow x.1.2 (p / period list)
  rotation_zero _ _ := by rw [Nat.zero_div]; rfl
  rotation_add p q _ _ _ h _ _ := by
    rw [Nat.add_div_of_dvd_right (period_dvd_iff.2 h), isoPow_add]
  rotation_full _ _ := x.2.1
  rotation_act p _ h i := by
    have h0 : 0 < period list := Nat.pos_of_dvd_of_pos period_dvd (Nat.pos_of_ne_zero hn)
    obtain ⟨q, rfl⟩ := period_dvd_iff.2 h
    rw [Nat.mul_div_cancel_left _ h0]
    exact x.2.isoPow_act q rfl (h i)

/-- **Cyclic multimodules are modules over the tensor product with one automorphism**: it carries
the action of each place to that of the place one period further on, and its turns around the whole
list are the twist. -/
theorem bijective_toMod_turn (hn : n ≠ 0) :
    Function.Bijective (fun M => ⟨⟨M.toMod, M.turn hn⟩, M.isTurn_turn hn⟩ :
      CyclicMultimodule B alg list → TurnedMod list alg) := by
  have h0 : 0 < period list := Nat.pos_of_dvd_of_pos period_dvd (Nat.pos_of_ne_zero hn)
  refine Function.bijective_iff_has_inverse.2 ⟨ofTurn hn, fun M => ?_, fun ⟨⟨N, r⟩, hr⟩ => ?_⟩
  · exact ext' rfl (heq_of_eq (funext fun i => funext fun _ => funext fun h =>
      M.placeAct_toMod i h)) (heq_of_eq (funext fun p => funext fun hp => funext fun h =>
        (M.rotation_eq hn p hp h).symm))
  · refine Subtype.ext (Sigma.ext ?_ (heq_of_eq ?_))
    · refine congrArg (@CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ N.X) (ModObj.ext _ _ ?_)
      exact (IsAction.eq_jointAction _ ⟨N.mod.one_smul, N.mod.mul_smul⟩).symm
    · change isoPow r (period list / period list) = r
      rw [Nat.div_self h0]
      exact Iso.refl_trans _

end FurtherTheory.RTDefect.CyclicMultimodule
