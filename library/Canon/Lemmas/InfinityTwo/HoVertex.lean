/-
Vertices of a simplicial set up to isomorphism in its homotopy category.
-/
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Vertices up to isomorphism in the homotopy category

For a vertex `a` of a simplicial set `X`, `(hoFunctor.obj.equiv X).symm a` is the object of the
homotopy category of `X` that `a` names. This file collects what tests of notions phrased through
such objects need, without naming those notions:

* a map of simplicial sets carries vertices that are isomorphic in the homotopy category to such
  vertices (`SSet.nonempty_hoIso_map`);
* in the nerve of a category, two vertices are isomorphic in the homotopy category exactly when
  the objects are isomorphic (`SSet.nonempty_hoIso_nerve_iff`);
* if composition with `f : X ⟶ Y` induces an equivalence on the homotopy categories of the
  simplicial sets of maps out of the point, then every vertex of `Y` is isomorphic, in the
  homotopy category of `Y`, to the image of a vertex of `X`
  (`SSet.exists_hoIso_of_isEquivalence_hoEHomMap`);
* composition with an isomorphism induces equivalences (`SSet.isEquivalence_hoEHomMap_of_isIso`),
  and these functors compose (`SSet.isEquivalence_hoEHomMap_comp`).
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

/-- A map of simplicial sets carries two vertices that are isomorphic in the homotopy category of
its source to vertices that are isomorphic in the homotopy category of its target. -/
theorem nonempty_hoIso_map {X Y : SSet.{u}} (f : X ⟶ Y) {a b : X _⦋0⦌}
    (h : Nonempty ((hoFunctor.obj.equiv X).symm a ≅ (hoFunctor.obj.equiv X).symm b)) :
    Nonempty ((hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) a) ≅
      (hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) b)) := by
  obtain ⟨e⟩ := h
  exact ⟨(hoFunctor.map f).toFunctor.mapIso e⟩

/-- Every object of the homotopy category of a simplicial set is named by a vertex. -/
theorem exists_hoFunctor_obj_eq (X : SSet.{u}) (c : hoFunctor.obj X) :
    ∃ a : X _⦋0⦌, (hoFunctor.obj.equiv X).symm a = c :=
  ⟨hoFunctor.obj.equiv X c, (hoFunctor.obj.equiv X).symm_apply_apply c⟩

section Nerve

variable {C : Type u} [SmallCategory C]

/-- The functor from the homotopy category of the nerve of `C` back to `C`; on the object named
by a vertex it is the object of `C` that the vertex is. -/
noncomputable def hoNerveTo (C : Type u) [SmallCategory C] : hoFunctor.obj (nerve C) ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))

/-- `hoNerveTo` sends the object named by the vertex of `x` to `x`. -/
theorem hoNerveTo_obj (x : C) :
    (hoNerveTo C).obj ((hoFunctor.obj.equiv (nerve C)).symm (nerveEquiv.symm x)) = x :=
  rfl

/-- `hoNerveTo` is the counit of the adjunction between the homotopy category and the nerve,
which is an isomorphism of categories. -/
theorem hoNerveTo_eq_counit :
    hoNerveTo C = (Truncated.nerve₂Adj.counit.app (Cat.of C)).toFunctor := by
  rfl

/-- `hoNerveTo` is an equivalence of categories. -/
instance isEquivalence_hoNerveTo : (hoNerveTo C).IsEquivalence := by
  rw [hoNerveTo_eq_counit]
  exact (Cat.equivOfIso (asIso (Truncated.nerve₂Adj.counit.app (Cat.of C)))).isEquivalence_functor

/-- In the nerve of a category, two vertices name isomorphic objects of the homotopy category
exactly when the objects of the category are isomorphic. -/
theorem nonempty_hoIso_nerve_iff (x y : C) :
    Nonempty ((hoFunctor.obj.equiv (nerve C)).symm (nerveEquiv.symm x) ≅
      (hoFunctor.obj.equiv (nerve C)).symm (nerveEquiv.symm y)) ↔ Nonempty (x ≅ y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(hoNerveTo C).mapIso e⟩
  · rintro ⟨e⟩
    exact ⟨(hoNerveTo C).preimageIso e⟩

end Nerve

section Point

/-- Evaluation at the vertex of the point: a map from the simplicial set of maps `Δ[0] ⟶ B`
back to `B`. -/
noncomputable def fromEHomStdSimplexZero (B : SSet.{u}) : sHom Δ[0] B ⟶ B where
  app n := TypeCat.ofHom fun h =>
    h.app n (𝟙 n) (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
  naturality n m φ := by
    ext h
    have hn : h.app m ((unop (coyoneda.rightOp.obj n)).map φ (𝟙 n)) ((Δ[0] : SSet.{u}).map φ
        (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))) =
        B.map φ (h.app n (𝟙 n) (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))) :=
      ConcreteCategory.congr_hom (h.naturality φ (𝟙 n))
        (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
    have hx : (Δ[0] : SSet.{u}).map φ
        (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0) :=
      (subsingleton_stdSimplex_zero m).elim _ _
    have hf : (ConcreteCategory.hom ((unop (coyoneda.rightOp.obj n)).map φ)) (𝟙 n) = φ := by
      simp
    rw [hf, hx] at hn
    have hm : ((sHom Δ[0] B).map φ h).app m (𝟙 m) = h.app m φ := by
      change h.app m (φ ≫ 𝟙 m) = _
      rw [Category.comp_id]
    exact (congrArg (fun k => (ConcreteCategory.hom k)
      (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))) hm).trans hn

/-- Evaluating at the vertex of the point the constant map at a simplex gives the simplex
back. -/
theorem toEHomStdSimplexZero_fromEHomStdSimplexZero (B : SSet.{u}) :
    B.toEHomStdSimplexZero ≫ B.fromEHomStdSimplexZero = 𝟙 B := by
  ext n b
  have h : (B.map (𝟙 n)) b = b := by simp
  exact h

/-- Evaluation at the vertex of the point is natural. -/
theorem fromEHomStdSimplexZero_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    eHomWhiskerLeft SSet Δ[0] f ≫ Y.fromEHomStdSimplexZero = X.fromEHomStdSimplexZero ≫ f := by
  ext n h
  rfl

/-- If composition with `f : X ⟶ Y` induces an equivalence from the homotopy category of the
simplicial set of maps `Δ[0] ⟶ X` to that of maps `Δ[0] ⟶ Y`, then every vertex of `Y` is
isomorphic, in the homotopy category of `Y`, to the image of a vertex of `X`. -/
theorem exists_hoIso_of_isEquivalence_hoEHomMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (hoEHomMap Δ[0] f).IsEquivalence) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, Nonempty ((hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) x) ≅
      (hoFunctor.obj.equiv Y).symm y) := by
  obtain ⟨v, hv⟩ := exists_hoFunctor_obj_eq _ ((hoEHomMap Δ[0] f).objPreimage
    ((hoFunctor.obj.equiv _).symm (Y.toEHomStdSimplexZero.app (op ⦋0⦌) y)))
  have e : (hoFunctor.obj.equiv _).symm ((eHomWhiskerLeft SSet Δ[0] f).app (op ⦋0⦌) v) ≅
      (hoFunctor.obj.equiv _).symm (Y.toEHomStdSimplexZero.app (op ⦋0⦌) y) := by
    have e' := (hoEHomMap Δ[0] f).objObjPreimageIso
      ((hoFunctor.obj.equiv _).symm (Y.toEHomStdSimplexZero.app (op ⦋0⦌) y))
    rw [← hv] at e'
    exact e'
  have h1 := nonempty_hoIso_map Y.fromEHomStdSimplexZero ⟨e⟩
  have h2 : Y.fromEHomStdSimplexZero.app (op ⦋0⦌)
      ((eHomWhiskerLeft SSet Δ[0] f).app (op ⦋0⦌) v) =
      f.app (op ⦋0⦌) (X.fromEHomStdSimplexZero.app (op ⦋0⦌) v) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) v) (fromEHomStdSimplexZero_naturality f)
  have h3 : Y.fromEHomStdSimplexZero.app (op ⦋0⦌) (Y.toEHomStdSimplexZero.app (op ⦋0⦌) y) = y :=
    congrArg (fun φ => φ.app (op ⦋0⦌) y) (toEHomStdSimplexZero_fromEHomStdSimplexZero Y)
  rw [h2, h3] at h1
  exact ⟨_, h1⟩

end Point

section Equivalence

/-- Composition with an isomorphism of simplicial sets induces an equivalence on the homotopy
categories of the simplicial sets of maps out of any `A`. -/
theorem isEquivalence_hoEHomMap_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (A : SSet.{u}) :
    (hoEHomMap A f).IsEquivalence := by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨eHomWhiskerLeft SSet A (inv f),
      by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

/-- If composition with `f` and composition with `g` induce equivalences on the homotopy
categories of the simplicial sets of maps out of `A`, so does composition with `f ≫ g`. -/
theorem isEquivalence_hoEHomMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : SSet.{u})
    (hf : (hoEHomMap A f).IsEquivalence) (hg : (hoEHomMap A g).IsEquivalence) :
    (hoEHomMap A (f ≫ g)).IsEquivalence := by
  have h : hoEHomMap A (f ≫ g) = hoEHomMap A f ⋙ hoEHomMap A g := by
    simp [hoEHomMap]
  rw [h]
  infer_instance

end Equivalence

end SSet
