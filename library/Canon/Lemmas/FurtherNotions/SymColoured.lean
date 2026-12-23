/-
Coloured Khovanov homology at symmetric powers as the invariants of a symmetric group.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Systems
import Mathlib.RepresentationTheory.Invariants

/-!
# Links coloured by symmetric powers

On the `m`-fold cable of a component a neighbouring transposition acts by the identity minus a cap
followed by a cup.  These maps make the homology of the cables of a framed link a representation of
a product of symmetric groups, and the homology of the link coloured by the symmetric powers
`Symᵐ`, the images of the Jones–Wenzl projectors, is the space of invariants
(Hogancamp–Rose–Wedrich, Proposition sym-colored).

## Main definitions

* `FurtherNotions.KirbyColour.dottedPerm`: the symmetric group on a tensor power of the essential
  circle.
* `FurtherNotions.KirbyColour.cableAction`: the symmetric groups on the values at tensor powers.

## Main results

* `FurtherNotions.KirbyColour.cableAction_swap`: the action of a neighbouring transposition.
* `FurtherNotions.KirbyColour.invariants_cableAction`: the invariants are the image of the symmetrisers.
* `FurtherNotions.KirbyColour.nonempty_symColoured_equiv`: the value at symmetric powers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

open FoamCat FoamCat.KirbyColour

namespace FurtherNotions.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- The action of the symmetric group on `q^t cᵐ`: a neighbouring transposition is the identity
minus the turnback. -/
def dottedPerm (k : Type) [Field k] (t : ℤ) :
    ∀ m, Equiv.Perm (Fin m) →* End (ShiftedDottedTL.obj k t m)
  | 0 => 1
  | _ + 1 => (ShiftedDottedTL.tlTwo_turnback t).permHom

/-- A neighbouring transposition is the identity minus the turnback. -/
theorem dottedPerm_swap (t : ℤ) {m : ℕ} (i : Fin m) :
    dottedPerm k t (m + 1) (Equiv.swap i.castSucc i.succ) = 1 - ShiftedDottedTL.turnback t i :=
  (ShiftedDottedTL.tlTwo_turnback t).permHom_swap i

/-- A neighbouring transposition is the identity minus a cap followed by a cup. -/
theorem dottedPerm_swap_eq_sub (t : ℤ) {m r a b : ℕ} (hm : a + 2 + b = m) (hr : a + b = r) :
    dottedPerm k t m (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩) =
      𝟙 _ - ShiftedDottedTL.gen (m := r) .cap a b (by simpa [DottedTLGen.dom])
          (by simpa [DottedTLGen.cod]) (sub_self t).symm ≫
        ShiftedDottedTL.gen .cup a b (by simpa [DottedTLGen.dom]) (by simpa [DottedTLGen.cod])
          (sub_self t).symm := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain rfl : b = m - 1 - a := by omega
  obtain rfl : r = m - 1 := by omega
  exact dottedPerm_swap t ⟨a, by omega⟩

/-- A tuple of permutations on a tuple of tensor powers. -/
def powersPerm (k : Type) [Field k] (t : Fin n → ℤ) (m : Fin n → ℕ) :
    (∀ l, Equiv.Perm (Fin (m l))) →* End (powers k t m) where
  toFun w l := dottedPerm k (t l) (m l) (w l)
  map_one' := funext fun l => (dottedPerm k (t l) (m l)).map_one
  map_mul' v w := funext fun l => (dottedPerm k (t l) (m l)).map_mul (v l) (w l)

/-- **The symmetric groups on the homology of cables**: the permutations of the parallels of each
component act on the value at the tuple `q^(t l) c^(m l)`, a neighbouring transposition by the
identity minus a cap followed by a cup. -/
def cableAction (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (t : Fin n → ℤ) (m : Fin n → ℕ) :
    Representation k (∀ l, Equiv.Perm (Fin (m l))) (Φ.toFunctor.obj (powers k t m) p) where
  toFun w := (Φ.toFunctor.map (powersPerm k t m w) p).hom
  map_one' := by
    rw [map_one, End.one_def, CategoryTheory.Functor.map_id]
    rfl
  map_mul' v w := by
    rw [map_mul, End.mul_def, Functor.map_comp]
    rfl

/-- On a cable a neighbouring transposition of parallels acts by the identity minus the map of an
annulus dying between them followed by that of an annulus born there. -/
theorem cableAction_swap (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (t : Fin n → ℤ) (m : Fin n → ℕ)
    (i : Fin n) (j : ℕ) (hj : j ≤ m i) (x : Φ.toFunctor.obj (powers k t (addPair m i)) p) :
    cableAction Φ p t (addPair m i) (Pi.mulSingle i
        (Equiv.swap ⟨j, by simp [addPair]; omega⟩ ⟨j + 1, by simp [addPair]; omega⟩)) x =
      x - (Φ.toFunctor.map (cupAt t m i j hj) p).hom
        ((Φ.toFunctor.map (capAt t m i j hj) p).hom x) := by
  have hadd : AdditiveInEach (Φ.toFunctor ⋙ GradedObject.eval p) := fun _ _ f i u v =>
    congrArg (fun x => x p) (additiveInEach_of_lines Φ.additive_line f i u v)
  let P := powers k t (addPair m i)
  let w : Equiv.Perm (Fin (addPair m i i)) :=
    Equiv.swap ⟨j, by simp [addPair]; omega⟩ ⟨j + 1, by simp [addPair]; omega⟩
  have hw : (powersPerm k t (addPair m i) (Pi.mulSingle i w) : P ⟶ P) =
      Function.update (𝟙 P : ∀ l, P l ⟶ P l) i (dottedPerm k (t i) (addPair m i i) w) := by
    funext l
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.update_self]
      exact congrArg _ (Pi.mulSingle_eq_same _ _)
    · rw [Function.update_of_ne hl]
      exact (congrArg _ (Pi.mulSingle_eq_of_ne hl _)).trans
        (dottedPerm k (t l) (addPair m i l)).map_one
  have hc : (capAt t m i j hj ≫ cupAt t m i j hj : P ⟶ P) =
      Function.update (𝟙 P : ∀ l, P l ⟶ P l) i (𝟙 _ - dottedPerm k (t i) (addPair m i i) w) := by
    funext l
    change capAt t m i j hj l ≫ cupAt t m i j hj l = _
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.update_self, dottedPerm_swap_eq_sub (t l) (r := m l) (b := m l - j)
        (by simp [addPair]; omega) (by omega), sub_sub_cancel]
      simp only [capAt, cupAt, dif_pos]
    · rw [Function.update_of_ne hl]
      simp only [capAt, cupAt, dif_neg hl, eqToHom_trans, eqToHom_refl]
      rfl
  have h := hadd (𝟙 P) i (dottedPerm k (t i) (addPair m i i) w)
    (𝟙 _ - dottedPerm k (t i) (addPair m i i) w)
  have hid : (Function.update (𝟙 P : ∀ l, P l ⟶ P l) i (𝟙 (P i)) : P ⟶ P) = 𝟙 P :=
    Function.update_eq_self _ _
  rw [add_sub_cancel, hid, ← hw, ← hc, CategoryTheory.Functor.map_id, Functor.map_comp] at h
  exact eq_sub_of_add_eq (congrArg (fun f => f.hom x) h).symm

/-- The symmetriser absorbs permutations. -/
theorem dottedPerm_mul_dottedSymmetrizer [CharZero k] (t : ℤ) (m : ℕ) (w : Equiv.Perm (Fin m)) :
    dottedPerm k t m w * dottedSymmetrizer k t m = dottedSymmetrizer k t m := by
  cases m with
  | zero => exact one_mul _
  | succ m => exact (ShiftedDottedTL.tlTwo_turnback t).permHom_mul_symmetrizer k w

variable [CharZero k]

/-- The symmetriser is the average of the symmetric group. -/
theorem factorial_nsmul_dottedSymmetrizer (t : ℤ) (m : ℕ) :
    m.factorial • dottedSymmetrizer k t m = ∑ w, dottedPerm k t m w := by
  cases m with
  | zero => simp [dottedSymmetrizer]
  | succ m =>
    have hne : ((m + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    change _ • ((_ : k)⁻¹ • ∑ w, _) = _
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rfl

/-- **The invariants of the symmetric groups are the image of the symmetrisers.** -/
theorem invariants_cableAction (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (t : Fin n → ℤ)
    (m : Fin n → ℕ) : (cableAction Φ p t m).invariants = symmetrizedPart Φ p t m := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have hadd : AdditiveInEach (Φ.toFunctor ⋙ GradedObject.eval p) := fun _ _ f i u v =>
      congrArg (fun x => x p) (additiveInEach_of_lines Φ.additive_line f i u v)
    have hsmul := (hadd.mapMultilinear (powers k t m) (powers k t m)).map_smul_univ
      (fun l => (m l).factorial) (symmetrizers t m)
    have hsum := hadd.map_sum (A := powers k t m) (B := powers k t m)
      fun l w => dottedPerm k (t l) (m l) w
    have h : (fun l => (m l).factorial • symmetrizers t m l : powers k t m ⟶ powers k t m) =
        fun l => ∑ w, dottedPerm k (t l) (m l) w :=
      funext fun l => factorial_nsmul_dottedSymmetrizer (t l) (m l)
    have key := hsmul.symm.trans ((congrArg _ h).trans hsum)
    have hact : (∑ w, cableAction Φ p t m w) x = (∏ l, (m l).factorial) • x := by
      rw [LinearMap.sum_apply, Finset.sum_congr rfl fun w _ => hx w, Finset.sum_const]
      simp [Fintype.card_perm]
    have hne : ((∏ l, (m l).factorial : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => Nat.factorial_ne_zero (m l))
    refine ⟨x, smul_right_injective _ hne ?_⟩
    simp only [Nat.cast_smul_eq_nsmul]
    have hmap := congrArg (fun f => f.hom x) key
    rw [ModuleCat.hom_nsmul, ModuleCat.hom_sum] at hmap
    exact hmap.trans hact
  · rintro _ ⟨x, rfl⟩ w
    have h : symmetrizers t m ≫ powersPerm k t m w = symmetrizers t m :=
      funext fun l => dottedPerm_mul_dottedSymmetrizer (t l) (m l) (w l)
    have key := congrArg (fun f => (Φ.toFunctor.map f p).hom x) h
    rwa [Functor.map_comp] at key

variable {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **Coloured homology at symmetric powers is the space of invariants**: the extension to colours
of a cabling functor takes the tuple of the colours `q^(t l) Sym^(m l)` to the vectors of the value
at `q^(t l) c^(m l)` that the permutations of the parallels of each component fix. -/
theorem nonempty_symColoured_equiv (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ)
    (t : Fin n → ℤ) (m : Fin n → ℕ) :
    Nonempty (Ψ.obj (fun l => Ind.yoneda.obj (symPower k (t l) (m l))) p ≃ₗ[k]
      (cableAction Φ p t m).invariants) := by
  rw [invariants_cableAction]
  let P := Functor.pi fun _ : Fin n => colourEmbedding k
  let a : (fun l => Ind.yoneda.obj (symPower k (t l) (m l))) ⟶ P.obj (powers k t m) :=
    fun l => Ind.yoneda.map (symPower k (t l) (m l)).decompId_i
  let b : P.obj (powers k t m) ⟶ fun l => Ind.yoneda.obj (symPower k (t l) (m l)) :=
    fun l => Ind.yoneda.map (symPower k (t l) (m l)).decompId_p
  have hab : a ≫ b = 𝟙 _ := funext fun l => (Ind.yoneda.map_comp _ _).symm.trans
    ((congrArg Ind.yoneda.map (Karoubi.decompId (symPower k (t l) (m l))).symm).trans
      (Ind.yoneda.map_id _))
  have hba : b ≫ a = P.map (symmetrizers t m) := funext fun l =>
    (Ind.yoneda.map_comp _ _).symm.trans (congrArg Ind.yoneda.map
      (Karoubi.hom_ext _ _ (symPower k (t l) (m l)).idem))
  let i := ((Ψ ⋙ GradedObject.eval p).map a ≫ (powersValueIso hΨ p).hom.app (powers k t m)).hom
  let r := ((powersValueIso hΨ p).inv.app (powers k t m) ≫ (Ψ ⋙ GradedObject.eval p).map b).hom
  have hri : r ∘ₗ i = LinearMap.id :=
    congrArg ModuleCat.Hom.hom (retract_value (powersValueIso hΨ p) a b hab)
  have hir : i ∘ₗ r = (Φ.toFunctor.map (symmetrizers t m) p).hom :=
    congrArg ModuleCat.Hom.hom (retract_idem (powersValueIso hΨ p) a b hba)
  exact ⟨(LinearEquiv.ofInjective i (LinearMap.injective_of_comp_eq_id _ _ hri)).trans
    (LinearEquiv.ofEq _ _ ((LinearMap.range_comp_of_range_eq_top i (LinearMap.range_eq_top.2
      (LinearMap.surjective_of_comp_eq_id _ _ hri))).symm.trans (congrArg LinearMap.range hir)))⟩

end FurtherNotions.KirbyColour

end
