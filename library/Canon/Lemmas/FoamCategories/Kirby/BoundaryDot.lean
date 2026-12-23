/-
The dot at a boundary point, on every summand of a complex.
-/
import Canon.FoamCategories.Kirby.TangleComplex
import Canon.Lemmas.FoamCategories.Kirby.DottedSlide
import Canon.Lemmas.FoamCategories.Kirby.StrandDot

/-!
# A dot at a boundary point

The curtain over a boundary point is part of every cobordism between smoothings with that boundary,
so a dot there commutes with every morphism.  It is a natural transformation from the shift by `q`
to the shift by `q + 2`, and it gives a chain map of every shifted complex.  Where two points are
joined by an arc in every summand, their dots agree.

## Main definitions

* `FoamCat.boundaryDot`: the dot at a boundary point, as a natural transformation.
* `FoamCat.matNatTrans`: a natural transformation on formal direct sums.
* `FoamCat.movedDot`: the dot at a boundary point of a shifted complex.

## Main results

* `FoamCat.movedDot_eq_of_pair`: the two ends of an arc.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable (k : Type) [CommRing k] {n : ℕ}

/-- The dot at the boundary point `x` of a shifted smoothing. -/
def boundaryDotApp (x : Fin n) (q : ℤ) (P : ShiftedDotted k n) :
    (ShiftedDotted.shiftBy k n q).obj P ⟶ (ShiftedDotted.shiftBy k n (q + 2)).obj P :=
  ShiftedDotted.homMk k (Cob3Dotl.homMk k (dotAt P.smoothing (Sum.inl x)))
    (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ ((deg_id_addDots _ _).trans
      (show (-2 : ℤ) = P.shift + q - (P.shift + (q + 2)) by ring)))

/-- A dot at a boundary point passes every morphism of dotted cobordisms. -/
theorem homMk_dotAt_comp {O O' : Smoothing n} (x : Fin n)
    (g : Cob3Dotl.of k O ⟶ Cob3Dotl.of k O') :
    Cob3Dotl.homMk k (dotAt O (Sum.inl x)) ≫ g =
      g ≫ Cob3Dotl.homMk k (dotAt O' (Sum.inl x)) := by
  refine Cob3Dotl.hom_induction k (P := fun g =>
    Cob3Dotl.homMk k (dotAt O (Sum.inl x)) ≫ g = g ≫ Cob3Dotl.homMk k (dotAt O' (Sum.inl x)))
    ?_ (fun C => ?_) ?_ ?_ g
  · rw [Limits.zero_comp, Limits.comp_zero]
  · rw [Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp, comp_dotAt, dotAt_comp]
    rfl
  · intro g g' h h'
    rw [Preadditive.add_comp, Preadditive.comp_add, h, h']
  · intro r g h
    rw [Linear.smul_comp, Linear.comp_smul, h]

/-- **A dot at a boundary point commutes with every morphism.** -/
theorem boundaryDotApp_naturality (x : Fin n) (q : ℤ) {P P' : ShiftedDotted k n} (f : P ⟶ P') :
    (ShiftedDotted.shiftBy k n q).map f ≫ boundaryDotApp k x q P' =
      boundaryDotApp k x q P ≫ (ShiftedDotted.shiftBy k n (q + 2)).map f :=
  WideSubcategory.hom_ext _ (homMk_dotAt_comp k x f.hom).symm

/-- The dot at a boundary point, from the shift `q` to the shift `q + 2`. -/
def boundaryDot (x : Fin n) (q : ℤ) :
    ShiftedDotted.shiftBy k n q ⟶ ShiftedDotted.shiftBy k n (q + 2) where
  app := boundaryDotApp k x q
  naturality _ _ f := boundaryDotApp_naturality k x q f

variable {k}

/-- The underlying cobordism of the dot at a boundary point. -/
theorem boundaryDot_app_hom (x : Fin n) (q : ℤ) (P : ShiftedDotted k n) :
    ((boundaryDot k x q).app P).hom = Cob3Dotl.homMk k (dotAt P.smoothing (Sum.inl x)) :=
  rfl

/-- At the two ends of an arc the dots agree. -/
theorem boundaryDot_app_eq_of_pair {x y : Fin n} (q : ℤ) (P : ShiftedDotted k n)
    (h : P.smoothing.pair x = y) : (boundaryDot k x q).app P = (boundaryDot k y q).app P := by
  subst h
  refine WideSubcategory.hom_ext _ (congrArg (Cob3Dotl.homMk k) ?_)
  exact addDots_congr _ ((Cobordism.id P.smoothing).rel_pair x) 1

section MatMap

universe v u u₁

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u₁} [Category.{v} D]
  [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- A natural transformation of additive functors, on formal direct sums. -/
def matNatTrans (α : F ⟶ G) : F.mapMat_ ⟶ G.mapMat_ where
  app M i j := F.map ((𝟙 M : M ⟶ M) i j) ≫ α.app (M.X j)
  naturality M N f := by
    funext i j
    refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ _ _).symm)
    change ∑ w, F.map (f i w) ≫ F.map ((𝟙 N : N ⟶ N) w j) ≫ α.app (N.X j) =
      ∑ w, (F.map ((𝟙 M : M ⟶ M) i w) ≫ α.app (M.X w)) ≫ G.map (f w j)
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [Category.assoc, ← NatTrans.naturality α]
    simp only [← Category.assoc, ← Functor.map_comp, ← Preadditive.sum_comp, ← Functor.map_sum]
    refine congrArg (fun g => F.map g ≫ α.app (N.X j)) ?_
    exact ((Mat_.comp_apply f (𝟙 N) i j).symm.trans
      (congrFun (congrFun (Category.comp_id f) i) j)).trans
      ((congrFun (congrFun (Category.id_comp f) i) j).symm.trans (Mat_.comp_apply (𝟙 M) f i j))

/-- Natural transformations that agree on all summands of a sum agree on it. -/
theorem matNatTrans_app_congr {α β : F ⟶ G} {M : Mat_ C} (h : ∀ j, α.app (M.X j) = β.app (M.X j)) :
    (matNatTrans α).app M = (matNatTrans β).app M :=
  funext fun i => funext fun j => congrArg (F.map ((𝟙 M : M ⟶ M) i j) ≫ ·) (h j)

end MatMap

/-- **The dot at the boundary point `x` of a shifted complex.** -/
def movedDot (X : TangleKom k n) (x : Fin n) (h q : ℤ) :
    (X.shift h q).1 ⟶ (X.shift h (q + 2)).1 where
  f r := (matNatTrans (boundaryDot k x q)).app (X.1.X (r - h))
  comm' _ _ _ := ((matNatTrans (boundaryDot k x q)).naturality _).symm

/-- **Where two points are joined in every summand, their dots agree.** -/
theorem movedDot_eq_of_pair (X : TangleKom k n) {x y : Fin n} (h q : ℤ)
    (hxy : ∀ (r : ℤ) (w : (X.1.X r).ι), ((X.1.X r).X w).smoothing.pair x = y) :
    movedDot X x h q = movedDot X y h q :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    matNatTrans_app_congr fun w => boundaryDot_app_eq_of_pair q _ (hxy _ w)

end FoamCat

end
