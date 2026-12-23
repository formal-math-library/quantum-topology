/-
The homology of the dual of the image of a complex.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamSide
import Canon.Lemmas.FoamCategories.Invariance.KilledCarrier
import Mathlib.Algebra.Homology.Additive

/-!
# Dual complexes of images

* `FoamCat.opComplexHomotopyEquiv`: dualising keeps homotopy equivalences.
* `FoamCat.nonempty_dualFoamHomology_addEquiv`: the foam homology of the dual of any complex, by
  foams modulo foams.
* `FoamCat.IsFoamation.nonempty_dualFoamHomology_iso`: the foam homology of the dual of a complex
  that is the image of one without unbounded weights is computed by `IsFoamation.foamsTo`.
-/

universe v u

open CategoryTheory CategoryTheory.Bicategory HomologicalComplex

noncomputable section

namespace FoamCat

section General

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- Homotopy equivalent complexes have homotopy equivalent duals. -/
def opComplexHomotopyEquiv {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L) :
    HomotopyEquiv ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K))
      ((CochainComplex.opEquivalence C).functor.obj (Opposite.op L)) where
  hom := (CochainComplex.opEquivalence C).functor.map e.inv.op
  inv := (CochainComplex.opEquivalence C).functor.map e.hom.op
  homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    ((CochainComplex.homotopyOp e.homotopyHomInvId).trans
      (Homotopy.ofEq (by rw [op_id, CategoryTheory.Functor.map_id])))
  homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    ((CochainComplex.homotopyOp e.homotopyInvHomId).trans
      (Homotopy.ofEq (by rw [op_id, CategoryTheory.Functor.map_id])))

/-- The dual of the image of a complex is the image of the dual. -/
def opComplexMapIso (G : C ⥤ D) [G.Additive] (K : CochainComplex C ℤ) :
    (G.op.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K)) ≅
      (CochainComplex.opEquivalence D).functor.obj
        (Opposite.op ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm

end General

/-- **The foam homology of a dual complex, by foams.**  In the bidegree `(i, j)` it consists of the
foams of `nFoam•` from the term `K^{-i}` to `q^j 1` that vanish on composing with the differential
into `K^{-i}`, modulo those that factor through the differential out of `K^{-i}`. -/
theorem nonempty_dualFoamHomology_addEquiv {k : Type u} [CommRing k] {n : ℕ} {a : NFoam k n}
    (K : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ) (i j : ℤ) :
    Nonempty ((dualFoamHomology K i j : ModuleCat k) ≃+
      (Preadditive.leftComp ((toBullet a a).obj (qIdentity a j))
          ((toBullet a a).map (K.d (-(i + 1)) (-i)))).ker ⧸
        (Preadditive.leftComp ((toBullet a a).obj (qIdentity a j))
          ((toBullet a a).map (K.d (-i) (-(i - 1))))).range.addSubgroupOf
        (Preadditive.leftComp ((toBullet a a).obj (qIdentity a j))
          ((toBullet a a).map (K.d (-(i + 1)) (-i)))).ker) := by
  let : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  let : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  let L := (((linearYoneda k _).obj ((toBullet a a).obj (qIdentity a j))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj ((CochainComplex.opEquivalence _).functor.obj
      (Opposite.op (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
  let S := L.sc' (i - 1) i (i + 1)
  have e : dualFoamHomology K i j ≅ S.homology :=
    ShortComplex.homologyMapIso (L.isoSc' (i - 1) i (i + 1) (by simp) (by simp))
  refine ⟨(e ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toAddEquiv.trans
    (QuotientAddGroup.congr _ _ (AddEquiv.refl _) ?_)⟩
  ext ⟨f, hf⟩
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    exact ⟨g, congrArg Subtype.val h⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, ⟨g, rfl⟩, Subtype.ext hg⟩

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The foam homology of the dual of a complex with a homotopy equivalence to the image of one
without unbounded weights. -/
theorem IsFoamation.nonempty_dualFoamHomology_iso (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ lam))
    (L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam))
    (e : HomotopyEquiv K.1 (h.killedImage L).1) (i j : ℤ) :
    Nonempty (dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 i j ≅
      (((h.foamsTo lam j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj (Opposite.op L.1))).homology i) := by
  let _ := bulletLinear (Φ.obj (glWeight k lam))
  have := h.killedHomFunctor_additive lam lam
  let T : (completedObj Φ lam ⟶ completedObj Φ lam) ⥤
      Idempotents.Karoubi (bulletObj (Φ.obj (glWeight k lam)) ⟶
        bulletObj (Φ.obj (glWeight k lam))) :=
    toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))
  have : T.Additive := toBullet_additive _ _
  have : (h.killedHomFunctor lam lam ⋙ T).Additive := ⟨fun {_ _ f g} => by
    simp only [Functor.comp_map, Functor.map_add]⟩
  let Y := (linearYoneda k _).obj (T.obj (qIdentity (Φ.obj (glWeight k lam)) j))
  have e₁ : HomotopyEquiv
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1)
      (((h.killedHomFunctor lam lam ⋙ T).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.1) :=
    (T.mapHomotopyEquiv e).trans (.ofIso
      (Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
        (Category.id_comp _).trans (Category.comp_id _).symm))
  have e₂ := (Y.mapHomotopyEquiv ((opComplexHomotopyEquiv e₁).trans
    (.ofIso (opComplexMapIso (h.killedHomFunctor lam lam ⋙ T) L.1).symm))).toHomologyIso i
  exact ⟨e₂ ≪≫ (HomologicalComplex.homologyFunctor _ _ i).mapIso
    (Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
      (Category.id_comp _).trans (Category.comp_id _).symm)⟩

end FoamCat

end
