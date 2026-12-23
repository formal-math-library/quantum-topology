/-
The dimensions of spaces of invariants, summed over the colourings of a ring.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.RingPairing
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.TensorCat.SemisimpleSpherical

/-!
# The colourings of a ring

In a braided category the number of invariants of a list of objects, the dimension of the space of
morphisms from the unit to their product, does not depend on their order.  In a braided fusion
category whose simple objects have scalar endomorphisms, a simple object in one list and its dual
in another can be summed away.  Hence so can the simple colours of the faces in a ring of lists
each of which shares a face with the next, except for one.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.finrank_tensorList_perm`
* `FurtherTheorems.GeneralisedOrbifolds.finrank_hom_tensor`
* `FurtherTheorems.GeneralisedOrbifolds.sum_finrank_signedObj_mul`
* `FurtherTheorems.GeneralisedOrbifolds.sum_prod_finrank_ring`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module
open RibbonDiagramB (signedObj)
open SkeinStructure.GraphBasis (lowerLoops nonempty_tensorList_append_iso
  nonempty_tensorList_iso_of_perm)
open TensorCat (SimpleClass IsFusion)

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The number of invariants does not depend on the order of the objects. -/
theorem finrank_tensorList_perm {l l' : List C} (h : l.Perm l') :
    finrank k (𝟙_ C ⟶ tensorList l) = finrank k (𝟙_ C ⟶ tensorList l') :=
  (Linear.homCongr k (Iso.refl _) (nonempty_tensorList_iso_of_perm h).some).finrank_eq

variable [RightRigidCategory C]

/-- Morphisms between products of two objects are invariants of four. -/
theorem finrank_hom_tensor [MonoidalPreadditive C] [MonoidalLinear k C] (A B X Y : C) :
    finrank k (A ⊗ B ⟶ X ⊗ Y) = finrank k (𝟙_ C ⟶ tensorList [X, Y, Aᘁ, Bᘁ]) := by
  rw [finrank_tensorList_perm (((List.Perm.swap Bᘁ Aᘁ []).cons Y).cons X),
    (Semisimple.tensorRightHomLinearEquiv (k := k) A B Bᘁ (X ⊗ Y)).finrank_eq,
    (Linear.homCongr k (λ_ A).symm (Iso.refl ((X ⊗ Y) ⊗ Bᘁ))).finrank_eq,
    (Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ C) A Aᘁ ((X ⊗ Y) ⊗ Bᘁ)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl _) (α_ _ _ _ ≪≫ α_ _ _ _)).finrank_eq

variable [IsFusion k C] [Fintype (SimpleClass C)]

/-- **A simple object in one list and its dual in another** are summed away. -/
theorem sum_finrank_signedObj_mul (hS : ∀ X : C, Simple X → IsSimpleObject k X) (b : Bool)
    (l l' : List C) :
    ∑ a : SimpleClass C, finrank k (𝟙_ C ⟶ tensorList (signedObj (a.out, b) :: l)) *
        finrank k (𝟙_ C ⟶ tensorList (signedObj (a.out, !b) :: l')) =
      finrank k (𝟙_ C ⟶ tensorList (l ++ l')) := by
  wlog hb : b generalizing b l l'
  · rw [finrank_tensorList_perm List.perm_append_comm, ← this (!b) l' l (by simpa using hb)]
    exact Finset.sum_congr rfl fun a _ => by rw [Bool.not_not, mul_comm]
  subst hb
  have := TensorCat.IsMultitensor.monoidalPreadditiveB k (C := C)
  have : MonoidalLinear k C := TensorCat.IsMultitensor.monoidalLinear
  have hsplit (X : C) (h : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
    ((hS X h).2 f).imp fun c hc => hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
  have h1 (Z : C) : finrank k ((tensorList l)ᘁ ⟶ Z) = finrank k (𝟙_ C ⟶ tensorList l ⊗ Z) :=
    (Linear.homCongr k (ρ_ _).symm (Iso.refl Z) ≪≫ₗ
      Semisimple.tensorLeftHomLinearEquiv (𝟙_ C) (tensorList l) (tensorList l)ᘁ Z).finrank_eq
  have h2 (X : C) : finrank k (X ⟶ tensorList l') = finrank k (𝟙_ C ⟶ tensorList (Xᘁ :: l')) := by
    let _ := BraidedCategory.exactPairing_swap X Xᘁ
    exact (Linear.homCongr k (ρ_ X).symm (Iso.refl _) ≪≫ₗ
      Semisimple.tensorLeftHomLinearEquiv (𝟙_ C) Xᘁ X (tensorList l') ≪≫ₗ
      Linear.homCongr k (Iso.refl _) (tensorListCons Xᘁ l').symm).finrank_eq
  rw [(Linear.homCongr k (Iso.refl _) (nonempty_tensorList_append_iso l l').some).finrank_eq, ← h1,
    TensorCat.finrank_hom_eq_sum_simpleClass k hsplit]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, h2, (Linear.homCongr k (Iso.refl _) (β_ (tensorList l) a.out ≪≫
    (tensorListCons a.out l).symm)).finrank_eq]
  rfl

/-- The colours of the faces in a chain of lists are summed away. -/
theorem sum_prod_finrank_chain (hS : ∀ X : C, Simple X → IsSimpleObject k X) (y : SimpleClass C) :
    ∀ {n : ℕ} (up : Fin (n + 2) → Bool) (l : Fin (n + 1) → List C) (x : SimpleClass C),
      ∑ s : Fin n → SimpleClass C, ∏ i, finrank k (𝟙_ C ⟶ tensorList
        (signedObj (((Fin.cons x s : Fin (n + 1) → SimpleClass C) i).out, !up i.castSucc) ::
          signedObj (((Fin.snoc s y : Fin (n + 1) → SimpleClass C) i).out, up i.succ) :: l i)) =
      finrank k (𝟙_ C ⟶ tensorList (signedObj (x.out, !up 0) ::
        signedObj (y.out, up (Fin.last _)) :: (List.ofFn l).flatten))
  | 0, up, l, x => by
    rw [Fintype.sum_unique, Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rfl
  | n + 1, up, l, x => by
    rw [List.ofFn_succ, List.flatten_cons,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => SimpleClass C).sum_comp, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) ((sum_finrank_signedObj_mul hS (up 1)
      (signedObj (x.out, !up 0) :: l 0) (signedObj (y.out, up (Fin.last _)) ::
        (List.ofFn fun i => l i.succ).flatten)).trans
          (finrank_tensorList_perm (List.perm_middle.cons _)))
    refine Eq.trans ?_ (congrArg _ (sum_prod_finrank_chain hS y (fun i => up i.succ)
      (fun i => l i.succ) c))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => (Fin.prod_univ_succ _).trans (congrArg₂ (· * ·)
      (finrank_tensorList_perm (List.Perm.swap _ _ _)) (Finset.prod_congr rfl fun i _ => ?_))
    exact congrArg (fun z : SimpleClass C => finrank k (𝟙_ C ⟶ tensorList
      (signedObj (((Fin.cons c s : Fin (n + 1) → SimpleClass C) i).out, !up i.succ.castSucc) ::
        signedObj (z.out, up i.succ.succ) :: l i.succ)))
      (congrFun (Fin.cons_snoc_eq_snoc_cons c s y).symm i.succ)

/-- **The colourings of a ring**: the simple colours `s i` of the faces between neighbours, each
outgoing on one side and incoming on the other, are summed away but for one. -/
theorem sum_prod_finrank_ring (hS : ∀ X : C, Simple X → IsSimpleObject k X) {n : ℕ}
    (up : Fin (n + 1) → Bool) (l : Fin (n + 1) → List C) :
    ∑ s : Fin (n + 1) → SimpleClass C, ∏ i, finrank k (𝟙_ C ⟶ tensorList
        (signedObj ((s i).out, !up i) :: signedObj ((s (i + 1)).out, up (i + 1)) :: l i)) =
      ∑ a : Fin 1 → SimpleClass C, finrank k
        (𝟙_ C ⟶ tensorList (List.ofFn l).flatten ⊗ lowerLoops 1 fun i => (a i).out) := by
  have hsucc (x : SimpleClass C) (s : Fin n → SimpleClass C) (i : Fin (n + 1)) :
      (Fin.snoc s x : Fin (n + 1) → SimpleClass C) i = (Fin.cons x s : Fin (n + 1) → _) (i + 1) :=
    (congrFun (Fin.snoc_eq_cons_rotate s x) i).trans (congrArg _ (finRotate_apply i))
  let up' : Fin (n + 2) → Bool := Fin.cons (up 0) fun i => up (i + 1)
  have hup (i : Fin (n + 1)) : up' i.castSucc = up i := by
    cases n with
    | zero => rw [Fin.fin_one_eq_zero i]; rfl
    | succ n => exact Fin.cases rfl (fun j => congrArg up Fin.coeSucc_eq_succ) i
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => SimpleClass C).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique (Fin 1) (SimpleClass C)).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (Eq.trans (Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun i _ => ?_)
    (sum_prod_finrank_chain hS x up' l x)).trans ?_
  · rw [hup, hsucc]
    rfl
  have hL (b : Bool) : (signedObj (x.out, !b) :: signedObj (x.out, b) :: (List.ofFn l).flatten).Perm
      ((List.ofFn l).flatten ++ [(x.out)ᘁ, x.out]) := by
    cases b
    · exact (List.Perm.swap _ _ _).trans (List.perm_append_comm (l₁ := [_, _]))
    · exact List.perm_append_comm (l₁ := [_, _])
  rw [show up' (Fin.last _) = up' 0 from congrArg up (Fin.last_add_one n),
    finrank_tensorList_perm (hL (up' 0))]
  exact (Linear.homCongr k (Iso.refl _) ((nonempty_tensorList_append_iso _ _).some ≪≫
    whiskerLeftIso _ (ρ_ _).symm)).finrank_eq

end FurtherTheorems.GeneralisedOrbifolds
