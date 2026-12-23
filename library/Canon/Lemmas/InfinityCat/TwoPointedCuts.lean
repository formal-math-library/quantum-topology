import Canon.InfinityCat.ModulePair
import Canon.Lemmas.InfinityCat.BimodulePair

/-!
# Cuts of simplicial indices and the bar construction

A monotone map `[a + 2] ⟶ [2]` of the bar construction has as its semi-inert map the injective
map `⟨2⟩ ⟶ ⟨a + 2⟩` that takes the two points to the empty and the full downward-closed subset of
`[a]`.  So the diagram of an object of `Mod_A(C)^⊗` over `⟨2⟩` on injective maps, restricted to the
downward-closed subsets, is the bar construction of its pair of bimodules.

## Main results

* `InfinityCat.TwoPointed.cuts_comp_toSemiInert`
* `InfinityCat.nerveMap_cuts_comp_modulePair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Maps of pointed finite sets with the same numbers as values are equal. -/
theorem FinPtd.heq_of_map_val {a b a' b' : FinPtd.{u}} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a.card = a'.card) (hb : b.card = b'.card)
    (h : ∀ (i : Fin a.card) (i' : Fin a'.card), (i : ℕ) = i' →
      (f i).map Fin.val = (g i').map Fin.val) : HEq f g := by
  obtain rfl : a = a' := ULift.ext _ _ ha
  obtain rfl : b = b' := ULift.ext _ _ hb
  exact heq_of_eq (funext fun i => Option.map_injective Fin.val_injective (h i i rfl))

/-- Arrows are equal if their ends and their maps are. -/
theorem FinPtd.arrow_ext {P Q : Arrow FinPtd.{u}} (hl : P.left = Q.left) (hr : P.right = Q.right)
    (h : HEq P.hom Q.hom) : P = Q := by
  obtain ⟨a, b, f⟩ := P
  obtain ⟨a', b', g⟩ := Q
  obtain rfl : a = a' := hl
  obtain rfl : b = b' := hr
  exact congrArg Arrow.mk (eq_of_heq h)

/-- Squares of semi-inert maps are equal if their sides are. -/
theorem FinPtd.SemiInertArrow.heq {P Q P' Q' : SemiInertArrow.{u}} {s : P ⟶ Q} {t : P' ⟶ Q'}
    (hP : P = P') (hQ : Q = Q') (hl : HEq s.hom.left t.hom.left)
    (hr : HEq s.hom.right t.hom.right) : HEq s t := by
  subst hP hQ
  exact heq_of_eq (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (eq_of_heq hl) (eq_of_heq hr)))

namespace TwoPointed

open DeltaN

/-- A bar object has two steps more. -/
theorem numCells_bar (X : DeltaN.{u} 1) :
    numCells (bar.obj X).obj.left.shape = (X.shape 0).len + 2 :=
  Fin.prod_univ_one _

/-- The semi-inert map of a bar object takes the two points to the first and the last step. -/
theorem cutArrow_bar_val (X : DeltaN.{u} 1) (i : Fin 2) :
    ((cutArrow.obj (op (bar.obj X))).obj.hom i).map Fin.val =
      some (if i = 0 then 0 else (X.shape 0).len + 1) := by
  let e : Fin ((X.shape 0).len + 2) := if i = 0 then 0 else Fin.last _
  have key := (cut_map_eq_some_iff (Y := of.{u} two) (bar.obj X).obj.hom (fun _ => i)
    (fun _ => e)).2 fun k => by
      change barCellFun _ (Fin.castSucc (if i = 0 then 0 else Fin.last _)) ≤ i.castSucc ∧
        i.succ ≤ barCellFun _ (Fin.succ (if i = 0 then 0 else Fin.last _))
      match i with
      | 0 =>
        rw [if_pos rfl, show Fin.succ (0 : Fin ((X.shape 0).len + 2)) =
          (0 : Fin ((X.shape 0).len + 1)).castSucc.succ from rfl, barCellFun_mid]
        exact ⟨le_rfl, le_rfl⟩
      | 1 =>
        rw [if_neg (by decide), barCellFun_last, ← Fin.succ_last, ← Fin.succ_castSucc,
          barCellFun_mid]
        exact ⟨le_rfl, le_rfl⟩
  rw [show cellEquiv two (fun _ => i) = i from Fin.ext (cellEquiv_one two _)] at key
  refine (congrArg (Option.map Fin.val) key).trans (congrArg some ((cellEquiv_one _ _).trans ?_))
  change ((if i = 0 then 0 else Fin.last _ : Fin ((X.shape 0).len + 2)) : ℕ) = _
  split_ifs <;> rfl

/-- A morphism of bar objects takes the steps to the inverse images of the cuts. -/
theorem cut_bar_map_val {X Y : DeltaN.{u} 1} (f : X ⟶ Y)
    (x : Fin (numCells (bar.obj Y).obj.left.shape)) (y : Fin ((Y.shape 0).len + 2))
    (h : (x : ℕ) = y) :
    ((cut.{u} 1).map (bar.map f).hom.left.op x).map Fin.val =
      some (preimageCard (f 0).toOrderHom y : ℕ) := by
  obtain rfl : x = cellEquiv (bar.obj Y).obj.left.shape (fun _ => y) :=
    Fin.ext (h.trans (cellEquiv_one (bar.obj Y).obj.left.shape fun _ => y).symm)
  refine (congrArg (Option.map Fin.val) ((cut_map_eq_some_iff (bar.map f).hom.left (fun _ => y)
    (fun _ => preimageCard (f 0).toOrderHom y)).2 fun k => ?_)).trans
      (congrArg some (cellEquiv_one _ _))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  change barFun (f 0).toOrderHom (Fin.castSucc (preimageCard (f 0).toOrderHom y)) ≤ y.castSucc ∧
    y.succ ≤ barFun (f 0).toOrderHom (Fin.succ (preimageCard (f 0).toOrderHom y))
  have hlt := lt_preimageCard_iff (f 0).toOrderHom y
  generalize preimageCard (f 0).toOrderHom y = d at hlt
  constructor
  · induction d using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ j =>
      rw [← Fin.succ_castSucc, barFun_mid, Fin.le_def]
      have := (hlt j).1 (by simp)
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  · induction d using Fin.lastCases with
    | last => rw [barFun_last, ← Fin.succ_last]; exact Fin.succ_le_succ_iff.2 (Fin.le_last _)
    | cast j =>
      rw [barFun_mid, Fin.succ_le_succ_iff, Fin.le_def]
      have := (not_congr (hlt j)).1 (by simp)
      simpa using this

/-- The two-pointed sets of downward-closed subsets, as semi-inert maps, are those of the bar
construction. -/
theorem cuts_comp_toSemiInert : cuts.{u} ⋙ toSemiInert = bar.op ⋙ cutArrow := by
  have hobj : ∀ X, (cuts.{u} ⋙ toSemiInert).obj X = (bar.op ⋙ cutArrow).obj X := fun X => by
    refine ObjectProperty.FullSubcategory.ext (FinPtd.arrow_ext rfl
      (ULift.ext _ _ (numCells_bar X.unop).symm)
      (FinPtd.heq_of_map_val rfl (numCells_bar X.unop).symm fun (i i' : Fin 2) hi => ?_))
    obtain rfl : i = i' := Fin.ext hi
    refine Eq.trans ?_ (cutArrow_bar_val X.unop i).symm
    change some ((if i = 0 then 0 else Fin.last _ : Fin ((X.unop.shape 0).len + 2)) : ℕ) = _
    split_ifs <;> rfl
  refine CategoryTheory.Functor.hext hobj fun X Y f => FinPtd.SemiInertArrow.heq (hobj X) (hobj Y)
    HEq.rfl ?_
  refine FinPtd.heq_of_map_val (numCells_bar X.unop).symm (numCells_bar Y.unop).symm
    fun (i : Fin ((X.unop.shape 0).len + 2)) i' hi => ?_
  exact (cut_bar_map_val f.unop i' i hi.symm).symm

end TwoPointed

/-- On the downward-closed subsets the values of an object of `Mod_A(C)^⊗` over `⟨2⟩` are the bar
construction of its pair of bimodules. -/
theorem nerveMap_cuts_comp_modulePair {C : SSet.{u}} (q : C ⟶ NFin.{u})
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    nerveMap TwoPointed.cuts ≫ modulePair q A X =
      NDelta.bar ≫ bimodulePair q A X ≫ pullback.snd (NDelta.cut.{u} 1) q := by
  refine Eq.trans ?_ (congrArg (NDelta.bar ≫ ·) (pullback.lift_snd _ _ _)).symm
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg (X.1.1.map.app d) (Subtype.ext (Prod.ext rfl
    (congrArg (fun Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.SemiInertArrow.{u} => (nerveMap Φ).app d z)
      TwoPointed.cuts_comp_toSemiInert)))

end InfinityCat
