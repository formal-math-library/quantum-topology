import Canon.Bridge.Proofs.HigherBord.FieldTheory.Setup
import Canon.Lemmas.FurtherTheorems.MonoidalTower.Deloopings
import Canon.Lemmas.FurtherTheorems.MonoidalTower.Proofs.HybridCompletions

/-!
# The layers of the tower of bordism categories

The layers of the tower of bordism categories exist, and each is a delooping of every completion of
the `Γ`-object of disjoint bordisms. So they are monoidal, and each is the looping of the next.

## Main results

* `FurtherTheorems.MonoidalTower.nonempty_bordLayer`: the layers exist.
* `FurtherTheorems.MonoidalTower.areWeaklyEquivalent_bordLayer`: they are deloopings.
* `FurtherTheorems.MonoidalTower.areWeaklyEquivalent_looping_bordLayer`: each is the looping of the
  next.
-/

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram

universe u v w

namespace FurtherTheorems.MonoidalTower

variable {n d k : ℕ}

/-- The deloopings of a completion are completions at all values of the new indices. -/
theorem isCompletion_iteratedDeloopingMap {F G : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    {α : F ⟶ G} (hα : ∀ m, IsCompletion (α.app m)) (k : ℕ) (m : SegalGamma)
    (l : Fin k → SimplexCategory) :
    IsCompletion (Functor.whiskerLeft (prependFunctor l).op ((iteratedDeloopingMap α k).app m)) :=
  isCompletion_whiskerLeft_iteratedDeloopingMap hα k _
    (fun i hi => ⟨l ⟨i, hi⟩, ⟨eqToIso (prependFunctor_comp_eval l hi)⟩⟩)
    (fun j => ⟨eqToIso (prependFunctor_comp_eval_addNat l j)⟩) m

/-- Every layer of the tower of bordism categories is a delooping of every completion of the
`Γ`-object of bordisms. -/
theorem areWeaklyEquivalent_bordLayer (A : BordGamma n d) (X : BordLayer n d k) :
    AreWeaklyEquivalent ((iteratedDelooping k A.obj).obj (1 : ℕ)) X.obj := by
  obtain ⟨P, j, c, -, hj, hc⟩ := A.isCompletion
  obtain ⟨P', j', c', -, hj', hc'⟩ := X.isCompletion
  obtain ⟨i, hi⟩ := exists_isWeakEquivalence_emptyPBord j hj k
  exact areWeaklyEquivalent_of_isCompletion hi (isCompletion_iteratedDeloopingMap hc k _) hj'
    hc'.2.2

/-- The layers exist. -/
theorem nonempty_bordLayer (hd : d ≤ n) (k : ℕ) : Nonempty (BordLayer n d k) := by
  obtain ⟨A⟩ := nonempty_bordGamma hd
  obtain ⟨P, j, c, -, hj, hc⟩ := A.isCompletion
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{0} d
  let j' : PBordGamma n d ⟶ PBordGamma n d ⋙ W := Functor.whiskerLeft (PBordGamma n d) N
  let c' : PBordGamma n d ⋙ W ⟶ A.obj ⋙ W := Functor.whiskerRight (j ≫ c) W
  have hj' : ∀ m K, IsWeakEquivalence ((j'.app m).app K) := fun _ => hN _
  have hc' : ∀ m, IsCompletion (c'.app m) := fun m => (hc m).map_kanReplacement (hj m) hW hN
  have h := ((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).1 d hd).2.2
  have hP := h.1 _ j' hj' fun _ => hW _
  have hB : IsSymmetricMonoidalComplete (A.obj ⋙ W) := h.2.2 _ _ ⟨_, j', c', rfl, hj', hc'⟩
  obtain ⟨i, hi⟩ := exists_isWeakEquivalence_emptyPBord j' hj' k
  exact ⟨⟨_, _, _, i, (iteratedDeloopingMap c' k).app _, rfl, hi,
    ⟨(hP.iteratedDelooping k fun _ => hW _).1 _, fun j hj =>
      satisfiesSC_of_isWeakEquivalence_toUnit fun L =>
        isWeakEquivalence_toUnit_iteratedDelooping hP (fun _ => hW _) k _ L j hj⟩,
    isHybrid_iteratedDelooping hB k _, isCompletion_iteratedDeloopingMap hc' k _⟩⟩

/-- Weakly equivalent diagrams are contractible at the same places. -/
theorem isWeakEquivalence_toUnit_congr {D : Type w} [Category.{v} D] {F G : D ⥤ SSet.{u}}
    (h : AreWeaklyEquivalent F G) (K : D) :
    IsWeakEquivalence (toUnit (F.obj K)) ↔ IsWeakEquivalence (toUnit (G.obj K)) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    rw [← toUnit_unique (τ.app K ≫ toUnit _) (toUnit _)]
    exact ⟨fun h => .of_comp_left (hτ K) h, fun h => (hτ K).comp h⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Weakly equivalent diagrams restrict to weakly equivalent ones. -/
theorem areWeaklyEquivalent_comp {C : Type*} [Category* C] {D : Type w} [Category.{v} D] (R : C ⥤ D)
    {F G : D ⥤ SSet.{u}} (h : AreWeaklyEquivalent F G) : AreWeaklyEquivalent (R ⋙ F) (R ⋙ G) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.whiskerLeft R τ, fun x => hτ _⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The bordism categories are symmetric monoidal complete fold Segal spaces. -/
theorem isSymmetricMonoidalComplete_bordGamma (hd : d ≤ n) (A : BordGamma n d) :
    IsSymmetricMonoidalComplete A.obj :=
  ⟨A.isSymmetricMonoidal_obj hd, fun m =>
    let ⟨_, _, _, _, _, hc⟩ := A.isCompletion
    (hc m).2.1⟩

/-- The layers are contractible where one of the new indices is `0`. -/
theorem isWeakEquivalence_toUnit_bordLayer (hd : d ≤ n) (X : BordLayer n d k)
    (L : Fin (d + k) → SimplexCategory) (i : Fin (d + k)) (hi : (i : ℕ) < k) (hL : L i = ⦋0⦌) :
    IsWeakEquivalence (toUnit (X.obj.obj (op L))) := by
  obtain ⟨A⟩ := nonempty_bordGamma hd
  have hA := isSymmetricMonoidalComplete_bordGamma hd A
  exact (isWeakEquivalence_toUnit_congr (areWeaklyEquivalent_bordLayer A X) (op L)).1
    (isWeakEquivalence_toUnit_iteratedDelooping hA.1 (fun m K => (hA.2 m).2.1 K.unop) k _ L i hi hL)

/-- The layers are connected in the new directions. -/
theorem isJConnected_bordLayer (hd : d ≤ n) (X : BordLayer n d k) {j : ℕ} (hj : j < k) :
    IsJConnected j X.obj := fun i hi _ =>
  isWeakEquivalence_toUnit_bordLayer hd X _ i (hi.trans_lt hj)
    (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])

/-- A layer is the looping of the next. -/
theorem areWeaklyEquivalent_looping_bordLayer (hd : d ≤ n) (X : BordLayer n d k)
    (Y : BordLayer n d (k + 1)) (x : Y.obj.Obj) : AreWeaklyEquivalent X.obj (Y.obj.looping x) := by
  obtain ⟨A⟩ := nonempty_bordGamma hd
  obtain ⟨_, _, _, _, _, hY⟩ := Y.isCompletion
  let D := iteratedDelooping k A.obj
  let e : ((delooping D).obj (1 : ℕ)).curry.obj (op ⦋1⦌) ≅ D.obj (1 : ℕ) :=
    (deloopingArrowsIso D ≪≫ Functor.isoWhiskerRight SegalGamma.oneSmashRightIso D ≪≫
      D.leftUnitor).app (1 : ℕ)
  have h1 : AreWeaklyEquivalent (((delooping D).obj (1 : ℕ)).curry.obj (op ⦋1⦌))
      (Y.obj.curry.obj (op ⦋1⦌)) :=
    areWeaklyEquivalent_comp (CategoryTheory.Prod.sectR ⦋1⦌ _ ⋙ consFunctor (d + k)).op
      (areWeaklyEquivalent_bordLayer A Y)
  have h2 : AreWeaklyEquivalent (Y.obj.looping x) (Y.obj.curry.obj (op ⦋1⦌)) :=
    .rel _ _ ⟨(hoPullbackFunctor.fst _ _ : Y.obj.homSpace x x ⟶ _), fun K =>
      isWeakEquivalence_homSpace_fst (fun M => hY.2.1.2.1 M.unop) x x K.unop
        (isWeakEquivalence_toUnit_bordLayer hd Y _ 0 (Nat.succ_pos k) rfl)⟩
  exact ((areWeaklyEquivalent_bordLayer A X).symm _ _).trans _ _ _
    ((Relation.EqvGen.rel _ _ ⟨e.inv, fun K => isWeakEquivalence_of_isIso _⟩).trans _ _ _
      (h1.trans _ _ _ (h2.symm _ _)))

end FurtherTheorems.MonoidalTower
