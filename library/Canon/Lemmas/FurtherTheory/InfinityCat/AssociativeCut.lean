import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The cut functor through the associative operad

For one factor the cut functor from the opposite of `Δ¹` to pointed finite sets is the composite
of the identification of `Δ¹` with the simplex category, the functor to the category of
operators of the associative operad, and the functor that forgets the orders of the fibres.

## Main results

* `FurtherTheory.AssociativeCut.cut_eq`: the factorisation of functors.
* `FurtherTheory.AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap`: that of their nerves.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.AssociativeCut

/-- `Δ¹` as the simplex category, on opposite categories. -/
def toSimplexOp : (DeltaN.{u} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj X := op (X.unop.shape 0)
  map f := (f.unop 0).op

/-- The inverse of `toSimplexOp`. -/
def ofSimplexOp : SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj a := op (DeltaN.of fun _ => a.unop)
  map f := Quiver.Hom.op fun _ => f.unop

/-- Forgetting the orders of the fibres, into the skeletal pointed finite sets. -/
def forgetOrders : Assoc ⥤ FinPtd.{u} where
  obj n := FinPtd.of n
  map f := fun i => (Ass.Hom.toFinPointed f).hom.toFun (some i)
  map_id n := rfl
  map_comp f g := funext fun i => by
    change (Ass.Hom.toFinPointed g).hom.toFun ((Ass.Hom.toFinPointed f).hom.toFun (some i)) =
      ((Ass.Hom.toFinPointed f).hom.toFun (some i)).bind _
    cases (Ass.Hom.toFinPointed f).hom.toFun (some i) with
    | none => exact (Ass.Hom.toFinPointed g).hom.map_point
    | some j => rfl

theorem eqToHom_apply {m n : ℕ} (h : FinPtd.of.{u} m = FinPtd.of n) (h' : m = n) (i : Fin m) :
    (eqToHom h : FinPtd.of m ⟶ FinPtd.of n) i = some (Fin.cast h' i) := by
  subst h'
  rfl

/-- The cut threshold of a monotone map at `c + 1` is `d + 1` exactly when `d` covers `c`. -/
theorem cutMap_eq_some_iff {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (c : Fin k) (d : Fin m) :
    SimplexCategory.cutMap α c = some d ↔
      α d.castSucc ≤ c.castSucc ∧ c.succ ≤ α d.succ := by
  have key : ∀ x : Fin (m + 1), (α x).val < c.val + 1 ↔
      x.val < SimplexCategory.cutThreshold α (c.val + 1) := fun x => by
    have h := HigherCat.lt_iff_val_lt_card α c.succ x
    simpa [SimplexCategory.cutThreshold, Fin.lt_def] using h
  have hle : SimplexCategory.cutThreshold α (c.val + 1) ≤ m + 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h₁ := key d.castSucc
  have h₂ := key d.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  simp only [SimplexCategory.cutMap, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
  have := d.isLt
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    omega

/-- The values of the cut functor for one factor. -/
theorem cut_map_eq_some_iff_cutMap {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)
    (hX : DeltaN.numCells X.unop.shape = (X.unop.shape 0).len)
    (hY : DeltaN.numCells Y.unop.shape = (Y.unop.shape 0).len)
    (i : Fin (DeltaN.numCells X.unop.shape)) (j : Fin (DeltaN.numCells Y.unop.shape)) :
    (DeltaN.cut.{u} 1).map f i = some j ↔
      SimplexCategory.cutMap (f.unop 0).toOrderHom (Fin.cast hX i) = some (Fin.cast hY j) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Y.unop.shape).surjective j
  have hc : Fin.cast hX (DeltaN.cellEquiv X.unop.shape c) = c 0 :=
    Fin.ext (DeltaN.cellEquiv_one _ c)
  have hd : Fin.cast hY (DeltaN.cellEquiv Y.unop.shape d) = d 0 :=
    Fin.ext (DeltaN.cellEquiv_one _ d)
  rw [hc, hd, cutMap_eq_some_iff]
  refine (DeltaN.cut_map_eq_some_iff f.unop c d).trans ⟨fun h => h 0, fun h k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact h

/-- The cut functor is the composite through the associative operad. -/
theorem cut_eq :
    DeltaN.cut.{u} 1 = toSimplexOp ⋙ SimplexCategory.cutFunctor ⋙ forgetOrders := by
  have hN : ∀ X : (DeltaN.{u} 1)ᵒᵖ, DeltaN.numCells X.unop.shape = (X.unop.shape 0).len :=
    fun X => Fin.prod_univ_one _
  have key : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (g : Fin a → Option (Fin b))
      (g' : Fin a' → Option (Fin b')),
      (∀ i j, g i = some j ↔ g' (Fin.cast ha i) = some (Fin.cast hb j)) →
      (g : FinPtd.of.{u} a ⟶ FinPtd.of b) =
        eqToHom (congrArg FinPtd.of.{u} ha) ≫ (g' : FinPtd.of.{u} a' ⟶ FinPtd.of b') ≫
          eqToHom (congrArg FinPtd.of.{u} hb).symm := by
    intro a b a' b' ha hb g g' h
    subst ha hb
    exact (funext fun i => Option.ext fun j => h i j : g = g').trans
      ((Category.id_comp (X := FinPtd.of.{u} a) (g' ≫ 𝟙 (FinPtd.of.{u} b))).trans
        (Category.comp_id (X := FinPtd.of.{u} a) (Y := FinPtd.of.{u} b) g')).symm
  exact CategoryTheory.Functor.ext (fun X => congrArg FinPtd.of.{u} (hN X)) fun X Y f =>
    key (hN X) (hN Y) _ _ (cut_map_eq_some_iff_cutMap f (hN X) (hN Y))

/-- An object of `Δ¹` is given by its one component. -/
theorem exists_eq_op_of (X : (DeltaN.{u} 1)ᵒᵖ) :
    ∃ a : SimplexCategory, X = op (DeltaN.of fun _ => a) :=
  ⟨X.unop.shape 0, congrArg op (ULift.ext _ _ (funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl))⟩

/-- The two identifications of `Δ¹` with the simplex category compose to the identity. -/
theorem toSimplexOp_comp_ofSimplexOp : toSimplexOp.{u} ⋙ ofSimplexOp = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => ?_) fun X Y f => ?_
  · obtain ⟨a, rfl⟩ := exists_eq_op_of X
    rfl
  · obtain ⟨a, rfl⟩ := exists_eq_op_of X
    obtain ⟨b, rfl⟩ := exists_eq_op_of Y
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Quiver.Hom.unop_inj (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

/-- The nerve of `toSimplexOp`. -/
def simplexMap : NDelta.{u} 1 ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ toSimplexOp)

/-- The nerve of `ofSimplexOp`. -/
def ofSimplexMap : deltaOpNerve.{u} ⟶ NDelta.{u} 1 where
  app _ := ↾fun x => x.down ⋙ ofSimplexOp

/-- The nerve of the opposite of `Δ¹` is that of the opposite of the simplex category. -/
def simplexIso : NDelta.{u} 1 ≅ deltaOpNerve.{u} where
  hom := simplexMap
  inv := ofSimplexMap
  hom_inv_id := by
    ext Δ x
    exact congrArg (fun F => x ⋙ F) toSimplexOp_comp_ofSimplexOp
  inv_hom_id := rfl

/-- The nerve of `forgetOrders`. -/
def forgetMap : assNerve.{u} ⟶ NFin.{u} where
  app _ := ↾fun x => x.down ⋙ forgetOrders

/-- The nerve of the cut functor is the composite through the associative ∞-operad. -/
theorem simplexMap_comp_cutNerve_comp_forgetMap :
    simplexIso.{u}.hom ≫ cutNerve.{u} ≫ forgetMap.{u} = NDelta.cut.{u} 1 := by
  ext Δ x
  change (x ⋙ toSimplexOp) ⋙ SimplexCategory.cutFunctor ⋙ forgetOrders = x ⋙ DeltaN.cut.{u} 1
  rw [cut_eq]
  rfl

end FurtherTheory.AssociativeCut
