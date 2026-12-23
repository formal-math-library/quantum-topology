import Canon.Lemmas.FurtherNotions.AssociatedMap.ModuleAction
import Canon.Lemmas.FurtherNotions.BimoduleTuples.EntryPartition
import Canon.Lemmas.FurtherNotions.BimoduleTuples.Tuples

/-!
# The constant tuples under the tuples of a bimodule

The tuples `(P, …, P, X)` map to the constant tuples of `X` by a map `δ` from `X` to `P` at the
entries that are not marked.  Their entries are those that are left out with the marked one and the
marked one.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.everywhereHom g`: the map of constant tuples of a map of entries.
* `FurtherNotions.BimoduleTuples.filling δ`: the map from the tuples `(P, …, P, X)` to those of `X`.
* `FurtherNotions.BimoduleTuples.skipping_everywhereHom`: leaving out the marked entry before or after.
-/

universe v w u

open CategoryTheory InfinityCat InfinityCat.PointedTuple Opposite Simplicial
open MonoidalCategory CartesianMonoidalCategory
open FurtherNotions.AssociatedMap

noncomputable section

namespace FurtherNotions.BimoduleTuples

variable {C : Type w} [Category.{v} C] {X P : C}

/-- The map of constant tuples of a map of their entries. -/
def everywhereHom {Y Y' : C} (g : Y' ⟶ Y) : everywhere Y ⟶ everywhere Y' where
  app d := ⟨𝟙 d, fun _ _ _ => g⟩
  naturality d d' f := Hom.ext' ((Category.comp_id f).trans (Category.id_comp f).symm)
    fun i k h h' => by
      have hf : f i = some k := (congrFun (Category.comp_id f) i).symm.trans h
      refine (Hom.comp_map ((everywhere Y).map f)
        (⟨𝟙 d', fun _ _ _ => g⟩ : (everywhere Y).obj d' ⟶ (everywhere Y').obj d') hf rfl h).trans
        (Eq.trans ?_ (Hom.comp_map
          (⟨𝟙 d, fun _ _ _ => g⟩ : (everywhere Y).obj d ⟶ (everywhere Y').obj d)
          ((everywhere Y').map f) rfl hf h').symm)
      exact (Category.comp_id g).trans (Category.id_comp g).symm

variable (δ : X ⟶ P)

/-- The maps from the tuples `(P, …, P, X)` to the constant tuples of `X`. -/
def filling : pairTuples δ ⟶ DeltaN.addMarked.op ⋙ algebraTuples X where
  app a := ⟨some, fun i _ _ => back δ (marked a.unop i) true (Bool.le_true _)⟩
  naturality a b f := Hom.ext' ((Category.comp_id
      ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f)).trans (Category.id_comp _).symm)
    fun i k hf hg => by
      have hk : (DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f i = some k :=
        (congrFun (Category.comp_id ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f)) i).symm.trans hf
      refine (Hom.comp_map _ _ hk rfl hf).trans (Eq.trans ?_ (Hom.comp_map _ _ rfl hk hg).symm)
      exact (back_comp δ _ _ _ (marked_le f hk) _ _).trans (Category.id_comp _).symm

/-- **Leaving out the marked entry** before or after filling the other entries in. -/
theorem skipping_everywhereHom :
    skipping δ ≫ Functor.whiskerLeft (DeltaN.cut 1) (everywhereHom δ) =
      filling δ ≫ Functor.whiskerRight leaveMarked (algebraTuples X) := by
  refine NatTrans.ext (funext fun a => Hom.ext' ?_ fun i j hf hg => ?_)
  · exact (Category.comp_id ((DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op)).trans
      (Category.id_comp _).symm
  · have hj : (DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op i = some j :=
      (congrFun (Category.comp_id ((DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op))
        i).symm.trans hf
    refine (Hom.comp_map _ _ hj rfl hf).trans (Eq.trans ?_ (Hom.comp_map _ _ rfl hj hg).symm)
    exact (back_comp δ _ false true (marked_le_false hj) (Bool.le_true _) _).trans
      (Category.id_comp _).symm

/-- Cells with one number are one cell. -/
theorem cellNumber_injective (a : DeltaN.{w} 1) : Function.Injective (cellNumber a) :=
  fun _ _ h => (DeltaN.cellEquiv a.shape).symm.injective (funext fun k => by
    obtain rfl := Subsingleton.elim 0 k
    exact Fin.ext h)

/-- Every number below `n` is that of a cell of `[n]`. -/
theorem exists_cellNumber_eq (a : DeltaN.{w} 1) {m : ℕ} (hm : m < (a.shape 0).len) :
    ∃ i, cellNumber a i = m := by
  refine ⟨DeltaN.cellEquiv a.shape fun k => ⟨m, by rwa [← Subsingleton.elim 0 k]⟩, ?_⟩
  rw [cellNumber, Equiv.symm_apply_apply]

/-- The image of a cell under the cut functor is the cell that covers it. -/
theorem cut_map_eq_some_iff_cellNumber {a b : (DeltaN.{w} 1)ᵒᵖ} (f : a ⟶ b)
    {i : Fin (DeltaN.numCells a.unop.shape)} {j : Fin (DeltaN.numCells b.unop.shape)} :
    (DeltaN.cut 1).map f i = some j ↔
      DeltaN.valFn (f.unop 0) (cellNumber b.unop j) ≤ cellNumber a.unop i ∧
        cellNumber a.unop i + 1 ≤ DeltaN.valFn (f.unop 0) (cellNumber b.unop j + 1) := by
  refine ⟨covers_of_cut_map f, fun h => ?_⟩
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv a.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv b.unop.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f.unop c d).2 fun k => ?_
  obtain rfl := Subsingleton.elim 0 k
  rw [cellNumber, cellNumber, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact ⟨Fin.le_def.2 ((DeltaN.valFn_eq (f.unop 0) (d 0).castSucc).symm.trans_le h.1),
    Fin.le_def.2 (h.2.trans_eq (DeltaN.valFn_eq (f.unop 0) (d 0).succ))⟩

/-- The cells that are not left out keep their number. -/
theorem skipping_index_iff {a : (DeltaN.{w} 1)ᵒᵖ}
    {i : Fin (DeltaN.numCells (DeltaN.addMarked.obj a.unop).shape)}
    {j : Fin (DeltaN.numCells a.unop.shape)} :
    (DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op i = some j ↔
      cellNumber (DeltaN.addMarked.obj a.unop) i = cellNumber a.unop j := by
  have hv : ∀ m, DeltaN.valFn (DeltaN.skipMarked.app a.unop 0) m = min m (a.unop.shape 0).len :=
    fun m => by
      change (((Fin.last ((a.unop.shape 0).len + 1)).succAbove
        ⟨min m (a.unop.shape 0).len, _⟩ : Fin ((a.unop.shape 0).len + 1 + 1)) : ℕ) = _
      rw [Fin.succAbove_last]
      rfl
  have key : ∀ {c d n : ℕ}, c < n → (min c n ≤ d ∧ d + 1 ≤ min (c + 1) n ↔ d = c) := by omega
  refine (cut_map_eq_some_iff_cellNumber (a := op (DeltaN.addMarked.obj a.unop)) (b := a)
    (DeltaN.skipMarked.app a.unop).op).trans (Iff.trans ?_ (key (cellNumber_lt a.unop j)))
  exact and_congr (iff_of_eq (congrArg (· ≤ _) (hv _))) (iff_of_eq (congrArg (_ ≤ ·) (hv _)))

/-- The restriction of a marked interval to its marked cell. -/
abbrev keepMarked (n : ℕ) : DeltaN.addMarked.op.obj (op (DeltaN.of.{w} fun _ => ⦋n⦌)) ⟶
    DeltaN.addMarked.op.obj (op (DeltaN.of fun _ => ⦋0⦌)) :=
  DeltaN.addMarked.op.map (AssociatedMap.lastVertex.{w} n)

/-- The restriction to the marked cell keeps the marked cell. -/
theorem keepMarked_index_iff {n : ℕ}
    {i : Fin (DeltaN.numCells (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋n⦌)).shape)}
    {j : Fin (DeltaN.numCells (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋0⦌)).shape)} :
    (DeltaN.cut 1).map (keepMarked.{w} n) i = some j ↔
      cellNumber (DeltaN.addMarked.obj (DeltaN.of fun _ => ⦋n⦌)) i = n := by
  have hv : ∀ m, DeltaN.valFn ((DeltaN.addMarked.map (AssociatedMap.lastVertex.{w} n).unop) 0) m =
      if m ≤ 0 then n else n + 1 := fun m =>
    valFn_addTop (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) m
  have hj : cellNumber (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋0⦌)) j = 0 :=
    Nat.lt_one_iff.1 (cellNumber_lt (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋0⦌)) j)
  have key : ∀ {c d : ℕ}, c = 0 → d < n + 1 → ((if c ≤ 0 then n else n + 1) ≤ d ∧
      d + 1 ≤ (if c + 1 ≤ 0 then n else n + 1) ↔ d = n) := fun hc hd => by
    rw [if_pos hc.le, if_neg (by omega)]
    omega
  refine (cut_map_eq_some_iff_cellNumber (keepMarked.{w} n)).trans
    (Iff.trans ?_ (key hj
      (cellNumber_lt (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋n⦌)) i)))
  exact and_congr (iff_of_eq (congrArg (· ≤ _) (hv _))) (iff_of_eq (congrArg (_ ≤ ·) (hv _)))

/-- The marked entry of the tuples `(P, …, P, X)`. -/
abbrev markedEntry (n : ℕ) : (pairTuples δ).obj (op (DeltaN.of fun _ => ⦋n⦌)) ⟶
    (algebraTuples X).obj (DeltaN.addMarked.op.obj (op (DeltaN.of fun _ => ⦋0⦌))) :=
  (filling δ).app _ ≫ (algebraTuples X).map (keepMarked.{w} n)

/-- The marked entry is kept at the marked cell. -/
theorem markedEntry_index (n : ℕ) : (markedEntry δ n).index =
    (DeltaN.cut 1).map (keepMarked.{w} n) :=
  Category.id_comp ((DeltaN.cut 1).map (keepMarked.{w} n))

/-- The map back between equal entries is an isomorphism. -/
theorem isIso_back {b b' : Bool} (h : b ≤ b') (e : b = b') : IsIso (back δ b b' h) := by
  subst e
  rw [back_self]
  infer_instance

/-- **The tuples `(P, …, P, X)` are their marked entry and the other ones.** -/
theorem isEquivalence_lift_markedEntry {F : PointedTuple C ⥤ SSet.{u}} (hF : IsEntrywise F)
    (n : ℕ) : IsEquivalence (lift (F.map ((skipping δ).app (op (DeltaN.of fun _ => ⦋n⦌))))
      (F.map (markedEntry δ n))) := by
  let a : DeltaN.{w} 1 := DeltaN.of fun _ => ⦋n⦌
  have hs : ∀ i j, ((skipping δ).app (op a)).index i = some j ↔
      cellNumber (DeltaN.addMarked.obj a) i = cellNumber a j := fun i j =>
    skipping_index_iff (a := op a)
  have ht : ∀ i j, (markedEntry δ n).index i = some j ↔
      cellNumber (DeltaN.addMarked.obj a) i = n := fun i j =>
    (iff_of_eq (congrArg (fun f => f i = some j) (markedEntry_index δ n))).trans
      keepMarked_index_iff
  refine isEquivalence_lift_of_entries hF _ _ (fun i j h => ?_) (fun i j h => ?_) (fun j => ?_)
    (fun j => ?_) fun i => ?_
  · exact isIso_back δ _ (Bool.eq_false_of_le_false (marked_le_false h))
  · have hi : marked a i = true := decide_eq_true ((ht i j).1 h)
    have hj : (DeltaN.cut 1).map (keepMarked.{w} n) i =
        some j := (congrFun (markedEntry_index δ n) i).symm.trans h
    exact (congrArg (fun m : X ⟶ entry X P (marked a i) => IsIso m)
      (Hom.comp_map _ _ rfl hj h)).mpr (IsIso.comp_isIso' (inferInstance : IsIso (𝟙 X))
        (isIso_back δ (Bool.le_true (marked a i)) hi))
  · obtain ⟨i, hi⟩ := exists_cellNumber_eq (DeltaN.addMarked.obj a)
      ((cellNumber_lt a j).trans (Nat.lt_succ_self _))
    exact ⟨i, (hs i j).2 hi, fun i' hi' =>
      cellNumber_injective _ (((hs i' j).1 hi').trans hi.symm)⟩
  · obtain ⟨i, hi⟩ := exists_cellNumber_eq (DeltaN.addMarked.obj a) (Nat.lt_succ_self n)
    exact ⟨i, (ht i j).2 hi, fun i' hi' =>
      cellNumber_injective _ (((ht i' j).1 hi').trans hi.symm)⟩
  · have hi : cellNumber (DeltaN.addMarked.obj a) i < n + 1 :=
      cellNumber_lt (DeltaN.addMarked.obj a) i
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ Option.ne_none_iff_exists'.symm
    · obtain ⟨j, -⟩ := exists_cellNumber_eq (DeltaN.addMarked.{w}.obj (DeltaN.of fun _ => ⦋0⦌))
        Nat.zero_lt_one
      refine ⟨j, (ht i j).2 (le_antisymm (Nat.le_of_lt_succ hi) (not_lt.1 fun hn => ?_))⟩
      obtain ⟨j', hj'⟩ := exists_cellNumber_eq a hn
      exact Option.some_ne_none _ (((hs i j').2 hj'.symm).symm.trans h)
    · obtain ⟨j, hj⟩ := h
      refine Option.eq_none_iff_forall_ne_some.2 fun j' hj' => ?_
      exact (cellNumber_lt a j').ne (((hs i j').1 hj').symm.trans ((ht i j).1 hj))

end FurtherNotions.BimoduleTuples

end
