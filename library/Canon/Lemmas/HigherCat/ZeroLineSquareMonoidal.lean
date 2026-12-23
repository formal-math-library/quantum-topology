import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# The 2-category of the unit and `Z` as a monoidal 2-category

The 2-category with the two objects `1` and `Z` (`Canon.Lemmas.HigherCat.ZeroLineSquare`) is
symmetric monoidal, so its bar construction is a delooping: a 3-category with one object whose
1-morphisms are `1` and `Z`, composed by the product. This file regards the 2-category as the
levels `(1, a, b)` of that bar construction, which makes it a monoidal 2-category with a
1-tuply monoidal structure whose re-indexing is the identity, and computes the maps between
its levels. In it the unit object has two endomorphisms, the identity and an idempotent that is
not the identity, and the identity of the unit object has two endomorphisms as well.

## Main definitions and results

* `HigherCat.zeroSquareShift`: the 2-uple simplicial space of the levels `(1, a, b)`.
* `HigherCat.zeroSquareMonoidal`: its 1-tuply monoidal structure.
* `HigherCat.zeroSquareShift.map_app`: the maps between the levels restrict pasting diagrams.
* `HigherCat.zeroSquareMonoidal.degenerate_base`: the identity 1-morphism of the object of the
  delooping is the unit object.
* `HigherCat.zeroSquareMonoidal.identity_unit`: the identities of every dimension of the unit
  object are diagrams of identities of the object `1`.
* `HigherCat.ZeroLineSquare.twoArrow`: a 2-morphism with given objects, 1-morphisms and truth
  value.
* `HigherCat.zeroSquareShift.oneCell`, `HigherCat.zeroSquareShift.twoCell`: the 1-morphisms and
  the 2-morphisms as cells.
* `HigherCat.zeroSquareShift.source_oneCell_eq_unit_iff` and its three companions: when a face
  of a cell is the unit object or its identity.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The 2-category of the unit and the object `Z`, as the 2-uple simplicial space of the levels
`(1, a, b)` of its bar construction: the level `(a, b)` is the discrete space of pasting
diagrams of `b` composable 2-morphisms between chains of `a` composable 1-morphisms. -/
def zeroSquareShift : NUpleSimplicialSpace.{0} 2 :=
  (shiftIndexFunctor 1 2).op ⋙ deloopingSpace zeroSquareGamma

/-- The monoidal structure of the 2-category of the unit and the object `Z`: its bar
construction is the delooping, and the re-indexing is the identity. -/
def zeroSquareMonoidal : KTuplyMonoidalStructure 1 zeroSquareShift :=
  KTuplyMonoidalStructure.ofDelooping (n := 2) (deloopingSpace zeroSquareGamma)
    (isKMonoidal_one_deloopingSpace isSymmetricMonoidalComplete_zeroSquareGamma)

/-- The map between two levels of the 2-category induced by a morphism of multi-indices
restricts pasting diagrams along its two components. -/
theorem zeroSquareShift.map_app {K K' : Fin 2 → SimplexCategory} (g : K' ⟶ K)
    (c : MonoidChain (ZeroLineSquare (K 0).len (K 1).len) 1) :
    (zeroSquareShift.map g.op).app (op ⦋0⦌) c =
      MonoidChain.mapHom (ZeroLineSquare.reindex (g 0).toOrderHom (g 1).toOrderHom)
        (ZeroLineSquare.reindex_monotone _ _) 1 c := by
  show MonoidChain.mapHom (ZeroLineSquare.reindex (g 0).toOrderHom (g 1).toOrderHom)
      (ZeroLineSquare.reindex_monotone _ _) 1
      (MonoidChain.push (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom) c) = _
  rw [MonoidChain.push_cutIndex]
  rfl

/-- The maps between the levels send the diagram of identities of the unit object to the
diagram of identities of the unit object. -/
theorem zeroSquareShift.map_app_unit {K K' : Fin 2 → SimplexCategory} (g : K' ⟶ K) :
    (zeroSquareShift.map g.op).app (op ⦋0⦌)
        (MonoidChain.unit (ZeroLineSquare (K 0).len (K 1).len) 1) =
      MonoidChain.unit (ZeroLineSquare (K' 0).len (K' 1).len) 1 :=
  (zeroSquareShift.map_app g _).trans (Subtype.ext (funext fun _ => funext fun _ => rfl))

/-- The object of the delooping. -/
def zeroSquareMonoidal.base : zeroSquareMonoidal.delooping.Obj :=
  MonoidChain.unit (ZeroLineSquare 0 0) 0

/-- The delooping has only one object. -/
theorem zeroSquareMonoidal.eq_base (x : zeroSquareMonoidal.delooping.Obj) :
    x = zeroSquareMonoidal.base :=
  MonoidChain.ext_steps (M := ZeroLineSquare 0 0) fun j => j.elim0

/-- The identity 1-morphism of the object of the delooping is the unit object of the
2-category: the object `1`. -/
theorem zeroSquareMonoidal.degenerate_base :
    (zeroSquareMonoidal.delooping.map
        (toZero ((shiftIndexFunctor 1 2).obj (zeroIndex 2))).op).app (op ⦋0⦌)
        zeroSquareMonoidal.base = MonoidChain.unit (ZeroLineSquare 0 0) 1 := by
  have h : ∀ φ : Fin (0 + 1) → Fin (1 + 1),
      (MonoidChain.push φ (MonoidChain.unit (ZeroLineSquare 0 0) 0)).1 0 1 = 1 := fun φ =>
    congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => c.1 0 1)
      (MonoidChain.push_unit (ZeroLineSquare 0 0) φ)
  apply MonoidChain.ext_one (M := ZeroLineSquare 0 0)
  exact (congrArg (ZeroLineSquare.reindex _ _) (h _)).trans (map_one _)

/-- The identity of every dimension of the unit object: the degenerate cell at a multi-index
`L` on the unit object given by an object `x` of the delooping is the diagram of identities of
the object `1`. -/
theorem zeroSquareMonoidal.identity_unit (L : Fin 2 → SimplexCategory)
    (x : zeroSquareMonoidal.delooping.Obj) :
    (zeroSquareShift.map (toZero L).op).app (op ⦋0⦌)
        ((zeroSquareMonoidal.shiftIso.hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
          ((zeroSquareMonoidal.delooping.map
            (toZero ((shiftIndexFunctor 1 2).obj (zeroIndex 2))).op).app (op ⦋0⦌) x)) =
      MonoidChain.unit (ZeroLineSquare (L 0).len (L 1).len) 1 := by
  rw [zeroSquareMonoidal.eq_base x]
  exact (congrArg (fun y => (zeroSquareShift.map (toZero L).op).app (op ⦋0⦌) y)
    zeroSquareMonoidal.degenerate_base).trans (zeroSquareShift.map_app_unit (toZero L))

/-- The 2-morphism with truth value `t` from a 1-morphism with truth value `f` to a
1-morphism with truth value `g`, both from the object `x` to the object `y`; the truth values
are cut down so that the 1-morphisms are below the objects and the 2-morphism is below the
1-morphisms. -/
def ZeroLineSquare.twoArrow (x y f g t : Bool) : ZeroLineSquare 1 1 where
  val a b u v :=
    if a = b then (if a = 0 then x else y)
    else if u = v then (if u = 0 then f && x && y else g && x && y)
    else t && f && g && x && y
  symm₁ := by revert x y f g t; decide
  symm₂ := by revert x y f g t; decide
  and₁ := by revert x y f g t; decide
  and₂ := by revert x y f g t; decide
  glob := by revert x y f g t; decide

/-- The 1-morphism of the 2-category given by a diagram of one 1-morphism, as a cell of the
level `(1, 0)`. -/
def zeroSquareShift.oneCell (s : ZeroLineSquare 1 0) :
    ((zeroSquareShift.slice 0 (cellIndex 2 0)) _⦋1⦌) _⦋0⦌ :=
  (MonoidChain.ofList [s] 1 : MonoidChain (ZeroLineSquare 1 0) 1)

/-- The 2-morphism of the 2-category given by a diagram of one 2-morphism, as a cell of the
level `(1, 1)`. -/
def zeroSquareShift.twoCell (s : ZeroLineSquare 1 1) :
    ((zeroSquareShift.slice 1 (cellIndex 2 1)) _⦋1⦌) _⦋0⦌ :=
  (MonoidChain.ofList [s] 1 : MonoidChain (ZeroLineSquare 1 1) 1)

/-- A chain of length one is the chain of the unit when its entry is the unit. -/
theorem MonoidChain.eq_unit_one_iff {M : Type} [Monoid M] (c : MonoidChain M 1) :
    c = MonoidChain.unit M 1 ↔ c.1 0 1 = 1 :=
  ⟨fun h => h ▸ rfl, fun h => MonoidChain.ext_one h⟩

/-- An object is the unit when its truth value is `true`. -/
theorem ZeroLineSquare.eq_one_iff_of_zero (t : ZeroLineSquare 0 0) :
    t = 1 ↔ t.val 0 0 0 0 = true := by
  refine ⟨fun h => h ▸ rfl, fun h => ZeroLineSquare.ext (funext fun a => funext fun b =>
    funext fun u => funext fun v => ?_)⟩
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  exact h

/-- A 1-morphism is the identity of the unit when its truth value is `true`. -/
theorem ZeroLineSquare.eq_one_iff_of_one (t : ZeroLineSquare 1 0) :
    t = 1 ↔ t.val 0 1 0 0 = true := by
  refine ⟨fun h => h ▸ rfl, fun h => ZeroLineSquare.ext (funext fun a => funext fun b =>
    funext fun u => funext fun v => ?_)⟩
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  have h1 := t.and₁ 0 0 1 0 0 (by decide) (by decide)
  have h2 := t.and₁ 0 1 1 0 0 (by decide) (by decide)
  rw [h] at h1 h2
  simp only [Bool.and_true, Bool.true_and] at h1 h2
  fin_cases a <;> fin_cases b
  · exact h1
  · exact h
  · exact (t.symm₁ 1 0 0 0).trans h
  · exact h2

/-- The faces of a 1-morphism are its two objects. -/
theorem zeroSquareShift.δ_oneCell (k : Fin 2) (s : ZeroLineSquare 1 0) :
    (((zeroSquareShift.slice 0 (cellIndex 2 0)).δ k).app (op ⦋0⦌) (zeroSquareShift.oneCell s) :
        MonoidChain (ZeroLineSquare 0 0) 1).1 0 1 =
      ZeroLineSquare.reindex (SimplexCategory.δ k).toOrderHom OrderHom.id s :=
  (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => c.1 0 1) (zeroSquareShift.map_app
    ((sliceFunctor 0 (cellIndex 2 0)).map (SimplexCategory.δ k)) _)).trans
    (congrArg (ZeroLineSquare.reindex _ _) (MonoidChain.ofList_one_entry s))

/-- The faces of a 2-morphism are its two 1-morphisms. -/
theorem zeroSquareShift.δ_twoCell (k : Fin 2) (s : ZeroLineSquare 1 1) :
    (((zeroSquareShift.slice 1 (cellIndex 2 1)).δ k).app (op ⦋0⦌) (zeroSquareShift.twoCell s) :
        MonoidChain (ZeroLineSquare 1 0) 1).1 0 1 =
      ZeroLineSquare.reindex OrderHom.id (SimplexCategory.δ k).toOrderHom s :=
  (congrArg (fun c : MonoidChain (ZeroLineSquare 1 0) 1 => c.1 0 1) (zeroSquareShift.map_app
    ((sliceFunctor 1 (cellIndex 2 1)).map (SimplexCategory.δ k)) _)).trans
    (congrArg (ZeroLineSquare.reindex _ _) (MonoidChain.ofList_one_entry s))

/-- The source of a 1-morphism is the unit object exactly when its first object is `true`. -/
theorem zeroSquareShift.source_oneCell_eq_unit_iff (s : ZeroLineSquare 1 0) :
    ((zeroSquareShift.slice 0 (cellIndex 2 0)).δ 1).app (op ⦋0⦌) (zeroSquareShift.oneCell s) =
        MonoidChain.unit (ZeroLineSquare 0 0) 1 ↔ s.val 0 0 0 0 = true :=
  (MonoidChain.eq_unit_one_iff (M := ZeroLineSquare 0 0) _).trans
    ((Eq.congr_left (zeroSquareShift.δ_oneCell 1 s)).trans (ZeroLineSquare.eq_one_iff_of_zero _))

/-- The target of a 1-morphism is the unit object exactly when its second object is `true`. -/
theorem zeroSquareShift.target_oneCell_eq_unit_iff (s : ZeroLineSquare 1 0) :
    ((zeroSquareShift.slice 0 (cellIndex 2 0)).δ 0).app (op ⦋0⦌) (zeroSquareShift.oneCell s) =
        MonoidChain.unit (ZeroLineSquare 0 0) 1 ↔ s.val 1 1 0 0 = true :=
  (MonoidChain.eq_unit_one_iff (M := ZeroLineSquare 0 0) _).trans
    ((Eq.congr_left (zeroSquareShift.δ_oneCell 0 s)).trans (ZeroLineSquare.eq_one_iff_of_zero _))

/-- The source of a 2-morphism is the identity of the unit object exactly when its first
1-morphism is `true`. -/
theorem zeroSquareShift.source_twoCell_eq_unit_iff (s : ZeroLineSquare 1 1) :
    ((zeroSquareShift.slice 1 (cellIndex 2 1)).δ 1).app (op ⦋0⦌) (zeroSquareShift.twoCell s) =
        MonoidChain.unit (ZeroLineSquare 1 0) 1 ↔ s.val 0 1 0 0 = true :=
  (MonoidChain.eq_unit_one_iff (M := ZeroLineSquare 1 0) _).trans
    ((Eq.congr_left (zeroSquareShift.δ_twoCell 1 s)).trans (ZeroLineSquare.eq_one_iff_of_one _))

/-- The target of a 2-morphism is the identity of the unit object exactly when its second
1-morphism is `true`. -/
theorem zeroSquareShift.target_twoCell_eq_unit_iff (s : ZeroLineSquare 1 1) :
    ((zeroSquareShift.slice 1 (cellIndex 2 1)).δ 0).app (op ⦋0⦌) (zeroSquareShift.twoCell s) =
        MonoidChain.unit (ZeroLineSquare 1 0) 1 ↔ s.val 0 1 1 1 = true :=
  (MonoidChain.eq_unit_one_iff (M := ZeroLineSquare 1 0) _).trans
    ((Eq.congr_left (zeroSquareShift.δ_twoCell 0 s)).trans (ZeroLineSquare.eq_one_iff_of_one _))

end HigherCat
