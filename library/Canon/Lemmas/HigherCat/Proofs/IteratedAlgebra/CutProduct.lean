import Canon.ChainFactorization.ModuleEnvelope
import Canon.InfinityCat.DeltaCut

/-!
# The cut functor as an iterated smash product

The category `Δⁿ⁺¹` is the product of `Δ` and `Δⁿ`, and the pointed set of the cells of an object of
`Δⁿ⁺¹` is the smash product of those of its first coordinate and of the remaining ones.

## Main definitions and results

* `HigherCat.NDelta.split`: the map `N(Δⁿ⁺¹)ᵒᵖ ⟶ N(Δ)ᵒᵖ × N(Δⁿ)ᵒᵖ`, an isomorphism
* `HigherCat.NDelta.cut_succ`: the cut functor is the smash product of those of the two factors
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.DeltaN

namespace HigherCat

/-- Pointed maps with the same values are equal. -/
theorem FinPtd.heq_of_forall {a b a' b' : FinPtd.{u}} (ha : a = a') (hb : b = b') {f : a ⟶ b}
    {g : a' ⟶ b'} (h : ∀ (i : Fin a.card) (j : Fin a'.card), (i : ℕ) = j →
      (f i).map Fin.val = (g j).map Fin.val) : HEq f g := by
  subst ha hb
  exact heq_of_eq (funext fun i => Option.map_injective Fin.val_injective (h i i rfl))

namespace DeltaN

variable {n : ℕ}

/-- The first coordinate. -/
def head (n : ℕ) : DeltaN.{u} (n + 1) ⥤ DeltaN.{u} 1 where
  obj X := DeltaN.of fun _ => X.shape 0
  map f := fun _ => f 0

/-- The coordinates after the first one. -/
def tail (n : ℕ) : DeltaN.{u} (n + 1) ⥤ DeltaN.{u} n where
  obj X := DeltaN.of fun k => X.shape k.succ
  map f := fun k => f k.succ

/-- The cells of an object are the pairs of a cell of the first coordinate and one of the others. -/
theorem numCells_succ (X : DeltaN.{u} (n + 1)) :
    numCells X.shape = numCells ((head n).obj X).shape * numCells ((tail n).obj X).shape := by
  rw [numCells, Fin.prod_univ_succ, numCells, Fin.prod_univ_one]
  rfl

/-- The first coordinate of a cell. -/
def headCell {X : DeltaN.{u} (n + 1)} (c : Cell X.shape) : Cell ((head n).obj X).shape :=
  fun _ => c 0

/-- The other coordinates of a cell. -/
def tailCell {X : DeltaN.{u} (n + 1)} (c : Cell X.shape) : Cell ((tail n).obj X).shape :=
  fun k => c k.succ

/-- The coordinates of a cell are the digits of its number, the last one being the least
significant. -/
theorem cellEquiv_eq_sum (I : Fin n → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = ∑ i : Fin n, (c (Fin.rev i) : ℕ) *
      ∏ j : Fin (i : ℕ), (I (Fin.rev (Fin.castLE i.is_lt.le j))).len :=
  finPiFinEquiv_apply (n := fun b : Fin n => (I (Fin.rev b)).len) fun b => c (Fin.rev b)

/-- The number of a cell as a point of the smash product. -/
theorem cellEquiv_pair (X : DeltaN.{u} (n + 1)) (c : Cell X.shape) :
    (cellEquiv X.shape c : ℕ) = finProdFinEquiv
      (cellEquiv ((head n).obj X).shape (headCell c),
        cellEquiv ((tail n).obj X).shape (tailCell c)) := by
  refine Eq.trans ?_ (finProdFinEquiv_apply_val _).symm
  refine (cellEquiv_eq_sum _ c).trans ((Fin.sum_univ_castSucc _).trans
    (congrArg₂ (· + ·) ?_ ((mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_))))
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (cellEquiv_eq_sum _ (tailCell c)).symm
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
    · rw [Fin.rev_castSucc]
      rfl
    · refine congrArg (fun k => (X.shape k).len) (Fin.ext ?_)
      have hj : (j : ℕ) < i := j.isLt
      simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]
      omega
  · refine (Finset.prod_congr rfl fun j _ => ?_).trans (Equiv.prod_comp Fin.revPerm fun k =>
      (((tail n).obj X).shape k).len)
    refine congrArg (fun k => (X.shape k).len) (Fin.ext ?_)
    have hj : (j : ℕ) < n := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, Fin.val_succ]
    omega
  · rw [Fin.rev_last, cellEquiv_eq_sum]
    simp [headCell]

/-- A cell covers another if each of its coordinates does. -/
theorem cutCell_eq_some_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    cutCell f c = some d ↔ ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ := by
  rw [cutCell]
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · split_ifs at h with h'
    rw [← congrFun (Option.some.inj h) k, Fin.succ_pred]
  · rw [dif_pos fun k => by rw [h k]; exact Fin.succ_ne_zero _]
    refine congrArg some (funext fun k => ?_)
    simp only [h k, Fin.pred_succ]

/-- A cell covers another if its first coordinate and its other coordinates do. -/
theorem cutCell_eq_some_iff_succ {X Y : DeltaN.{u} (n + 1)} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    cutCell f c = some d ↔ cutCell ((head n).map f) (headCell c) = some (headCell d) ∧
      cutCell ((tail n).map f) (tailCell c) = some (tailCell d) := by
  rw [cutCell_eq_some_iff, cutCell_eq_some_iff, cutCell_eq_some_iff, Fin.forall_fin_succ]
  exact and_congr ⟨fun h _ => h, fun h => h 0⟩ Iff.rfl

/-- The cut functor is the smash product of those of the first coordinate and of the others. -/
theorem cut_succ (n : ℕ) : cut.{u} (n + 1) =
    Functor.prod' ((head n).op ⋙ cut 1) ((tail n).op ⋙ cut n) ⋙ FinPtd.smash.{u} := by
  refine CategoryTheory.Functor.hext (fun X => congrArg FinPtd.of (numCells_succ X.unop))
    fun X Y f => FinPtd.heq_of_forall.{u} (congrArg FinPtd.of (numCells_succ X.unop))
      (congrArg FinPtd.of (numCells_succ Y.unop)) fun (i : Fin (numCells X.unop.shape))
        (j : Fin (numCells ((head n).obj X.unop).shape * numCells ((tail n).obj X.unop).shape))
        hij => ?_
  obtain ⟨c, rfl⟩ := (cellEquiv X.unop.shape).surjective i
  obtain rfl : finProdFinEquiv (cellEquiv ((head n).obj X.unop).shape (headCell c),
      cellEquiv ((tail n).obj X.unop).shape (tailCell c)) = j :=
    Fin.ext ((cellEquiv_pair X.unop c).symm.trans hij)
  change (((cutCell f.unop ((cellEquiv X.unop.shape).symm (cellEquiv X.unop.shape c))).map
      (cellEquiv Y.unop.shape)).map Fin.val) =
    (((cutCell ((head n).map f.unop) ((cellEquiv ((head n).obj X.unop).shape).symm
        (finProdFinEquiv.symm (finProdFinEquiv (cellEquiv ((head n).obj X.unop).shape (headCell c),
          cellEquiv ((tail n).obj X.unop).shape (tailCell c)))).1)).map
        (cellEquiv ((head n).obj Y.unop).shape)).bind fun x =>
      ((cutCell ((tail n).map f.unop) ((cellEquiv ((tail n).obj X.unop).shape).symm
        (finProdFinEquiv.symm (finProdFinEquiv (cellEquiv ((head n).obj X.unop).shape (headCell c),
          cellEquiv ((tail n).obj X.unop).shape (tailCell c)))).2)).map
        (cellEquiv ((tail n).obj Y.unop).shape)).map fun y => finProdFinEquiv (x, y)).map Fin.val
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases h : cutCell f.unop c with _ | d
  · rcases h₀ : cutCell ((head n).map f.unop) (headCell c) with _ | x
    · rfl
    · rcases h₁ : cutCell ((tail n).map f.unop) (tailCell c) with _ | y
      · rfl
      · refine absurd ((cutCell_eq_some_iff_succ f.unop c (Fin.cons (x 0) y)).2
          ⟨h₀.trans (congrArg some ?_), h₁⟩) (by rw [h]; exact nofun)
        exact funext fun k => by rw [Subsingleton.elim k 0]; rfl
  · obtain ⟨h₀, h₁⟩ := (cutCell_eq_some_iff_succ f.unop c d).1 h
    rw [h₀, h₁]
    exact congrArg some (cellEquiv_pair Y.unop d)

/-- Morphisms with the same coordinates are equal. -/
theorem heq_of_forall {X Y X' Y' : (DeltaN.{u} n)ᵒᵖ} (hX : X.unop = X'.unop)
    (hY : Y.unop = Y'.unop) {f : X ⟶ Y} {g : X' ⟶ Y'} (h : ∀ k, HEq (f.unop k) (g.unop k)) :
    HEq f g := by
  obtain rfl : X = X' := unop_injective hX
  obtain rfl : Y = Y' := unop_injective hY
  exact heq_of_eq (Quiver.Hom.unop_inj (funext fun k => eq_of_heq (h k)))

/-- A chain of objects with given first coordinate and given other coordinates. -/
def cons {J : Type*} [Category J] (y : J ⥤ (DeltaN.{u} 1)ᵒᵖ) (z : J ⥤ (DeltaN.{u} n)ᵒᵖ) :
    J ⥤ (DeltaN.{u} (n + 1))ᵒᵖ where
  obj i := op (DeltaN.of (Fin.cons ((y.obj i).unop.shape 0) (z.obj i).unop.shape))
  map f := Quiver.Hom.op fun k => Fin.cases ((y.map f).unop 0) (fun k => (z.map f).unop k) k
  map_id i := by
    refine Quiver.Hom.unop_inj (funext fun k => ?_)
    refine Fin.cases ?_ (fun k => ?_) k
    · exact congrFun (congrArg Quiver.Hom.unop (y.map_id i)) 0
    · exact congrFun (congrArg Quiver.Hom.unop (z.map_id i)) k
  map_comp f g := by
    refine Quiver.Hom.unop_inj (funext fun k => ?_)
    refine Fin.cases ?_ (fun k => ?_) k
    · exact congrFun (congrArg Quiver.Hom.unop (y.map_comp f g)) 0
    · exact congrFun (congrArg Quiver.Hom.unop (z.map_comp f g)) k

end DeltaN

namespace NDelta

variable (n : ℕ)

/-- The first coordinate and the others. -/
def split : NDelta.{u} (n + 1) ⟶ NDelta.{u} 1 ⊗ NDelta.{u} n :=
  lift (nerveMap (DeltaN.head n).op) (nerveMap (DeltaN.tail n).op)

/-- A simplex is given by its first coordinate and the others. -/
instance isIso_split : IsIso (split.{u} n) := by
  have : ∀ d, IsIso ((split.{u} n).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun (x : ComposableArrows (DeltaN.{u} (n + 1))ᵒᵖ _)
      (x' : ComposableArrows (DeltaN.{u} (n + 1))ᵒᵖ _) h => ?_,
      fun ⟨(y : ComposableArrows (DeltaN.{u} 1)ᵒᵖ _), (z : ComposableArrows (DeltaN.{u} n)ᵒᵖ _)⟩ =>
        ⟨DeltaN.cons y z, Prod.ext ?_ ?_⟩⟩
    · have h₁ : x ⋙ (DeltaN.head n).op = x' ⋙ (DeltaN.head n).op := congrArg Prod.fst h
      have h₂ : x ⋙ (DeltaN.tail n).op = x' ⋙ (DeltaN.tail n).op := congrArg Prod.snd h
      have hobj : ∀ i, (x.obj i).unop = (x'.obj i).unop := fun i => ULift.ext _ _ (funext
        (Fin.cases (congrFun (congrArg (fun F => (F.obj i).unop.shape) h₁) 0)
          (congrFun (congrArg (fun F => (F.obj i).unop.shape) h₂))))
      refine CategoryTheory.Functor.hext (fun i => congrArg op (hobj i)) fun i j f =>
        DeltaN.heq_of_forall (hobj i) (hobj j) (Fin.cases ?_ fun k => ?_)
      · exact congr_arg_heq (fun F : ComposableArrows (DeltaN.{u} 1)ᵒᵖ _ => (F.map f).unop 0) h₁
      · exact congr_arg_heq (fun F : ComposableArrows (DeltaN.{u} n)ᵒᵖ _ => (F.map f).unop k) h₂
    · have hobj : ∀ i, (DeltaN.of.{u} fun _ => (y.obj i).unop.shape 0) = (y.obj i).unop := fun i =>
        ULift.ext _ _ (funext fun k => by rw [Subsingleton.elim k 0])
      refine CategoryTheory.Functor.hext (fun i => congrArg op (hobj i)) fun i j f =>
        DeltaN.heq_of_forall (hobj i) (hobj j) fun k => ?_
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact HEq.rfl
    · exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl
  exact NatIso.isIso_of_isIso_app _

/-- The cut functor is the smash product of those of the two factors. -/
theorem cut_succ : NDelta.cut.{u} (n + 1) =
    split n ≫ ChainFactorization.smashProj (NDelta.cut 1) (NDelta.cut n) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun G => (x : ComposableArrows _ _) ⋙ G) (DeltaN.cut_succ.{u} n)

end NDelta

end HigherCat
