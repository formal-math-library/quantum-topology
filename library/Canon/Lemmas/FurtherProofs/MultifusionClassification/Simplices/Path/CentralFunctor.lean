/-
The squares between points over a braided category are functorial.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.CentralMap

/-!
# Functoriality of the squares between points

The action of morphisms on squares respects identities and composition, and the two projections are
natural.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj

variable {k : Type w} [Field k] {ι : Type} {t i j : ι} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {X Y Z : CentralCat.{w, u} k ι E} {p : ∀ i, X.toGrayCat.hom i t} {p' : ∀ i, Y.toGrayCat.hom i t}
  {p'' : ∀ i, Z.toGrayCat.hom i t}

variable (p) in
/-- The projection that forgets squares is the identity on the values of the central functors. -/
theorem cell_compatIso_fst (i : ι) (e : E) : Cells.cell (compatIso (pathCatFst X p) i e).hom = 1 :=
  cell_fstIso X p i e

/-- The second projection is the identity on the values of the central functors. -/
theorem cell_compatIso_snd (hp : ∀ i (x y : X.toGrayCat.hom t t),
    ((X.toGrayCat.left (l := t) (p i)).map x y).IsEquivalence) (i : ι) (e : E) :
    Cells.cell (compatIso (pathCatSnd X p hp) i e).hom = 1 :=
  cell_sndIso X p hp i e

/-- Morphisms to squares are equal if they are equal as strict functors and after forgetting
squares. -/
theorem pathCat_ext {f g : X ⟶ pathCat Y p'} (h : f.functor = g.functor)
    (h' : f ≫ pathCatFst Y p' = g ≫ pathCatFst Y p') : f = g := by
  refine centralHom_ext h fun i e => cell_of_fst rfl rfl ?_ HEq.rfl ?_
  · rw [h]
  · have h₁ := congrArg (fun f => Cells.cell (compatIso f i e).hom) h'
    rwa [cell_compatIso_comp, cell_compatIso_comp, cell_compatIso_fst, mul_one, mul_one] at h₁

section

variable (Φ : X ⟶ Y) (h : ∀ i, Φ.functor.obj i t (p i) = p' i)

/-- Forgetting squares is natural. -/
theorem pathCatMap_fst : pathCatMap Φ h ≫ pathCatFst Y p' = pathCatFst X p ≫ Φ :=
  centralHom_ext rfl fun i e => by
    rw [cell_compatIso_comp, cell_compatIso_comp, cell_compatIso_fst, cell_compatIso_fst, mul_one,
      map_one, one_mul]
    exact mapIso_fst Φ h i e

/-- The action of an identity. -/
theorem pathCatMap_id : pathCatMap (𝟙 X) (fun i => (rfl : p i = p i)) = 𝟙 (pathCat X p) :=
  pathCat_ext pathGrayMap_id ((pathCatMap_fst _ _).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The action of a composite. -/
theorem pathCatMap_comp (Ψ : Y ⟶ Z) (h' : ∀ i, Ψ.functor.obj i t (p' i) = p'' i)
    (h'' : ∀ i, (Φ ≫ Ψ).functor.obj i t (p i) = p'' i) :
    pathCatMap (Φ ≫ Ψ) h'' = pathCatMap Φ h ≫ pathCatMap Ψ h' :=
  pathCat_ext (pathGrayMap_comp Φ.functor Ψ.functor h h' h'') (by
    rw [pathCatMap_fst, Category.assoc, pathCatMap_fst, ← Category.assoc, ← Category.assoc,
      pathCatMap_fst])

/-- The second side of an endomorphism of a renamed square. -/
theorem snd_castEnd {D : LinearGrayCat.{w, u} k ι} {q : ∀ i, D.hom i t} {x y : squares D q i j}
    (h : x = y) (z : x ⟶ x) : Hom.snd ((LinearTwoCat.castEnd h).obj z) =
      (LinearTwoCat.castEnd (congrArg PathObj.snd h)).obj (Hom.snd z) := by
  subst h; rfl

/-- The isomorphisms on squares agree with those for the last object. -/
theorem matches_mapIso (i : ι) (e : E)
    {θ : Hom.snd (((pathGrayMap Φ.functor h).endMap i).obj (centralEnd p i X.central e)) ⟶
      (Y.central.fn t).obj e} (hθ : Cells.cell θ = Cells.cell (compatIso Φ t e).hom) :
    Hom.Matches (((pathGrayMap Φ.functor h).endMap i).obj (centralEnd p i X.central e))
      (central p' i Y.central e) (mapIso Φ h i e).hom θ := by
  refine Hom.matches_unit_iff.2 ?_
  have h₁ := compatIso_half Φ e (p i)
  rw [h] at h₁
  have h₂ : Cells.cell (Hom.iso (((pathGrayMap Φ.functor h).endMap i).obj
      (centralEnd p i X.central e))).hom =
        mapFun (Φ.functor.fn i t) (Cells.cell (X.central.halfBraiding e (p i)).hom) :=
    (Hom.cell_iso_castEnd _ _).trans ((Hom.cell_iso_map Φ.functor h (central p i X.central e)).trans
      (congrArg _ (central_iso X.central e)))
  refine (congrArg₂ (· * ·) (congrArg (tensorRight Y.toGrayCat (p' i)) (mapIso_fst Φ h i e))
    (central_iso Y.central e)).trans (h₁.symm.trans (congrArg₂ (· * ·) h₂
      (congrArg (tensorLeft Y.toGrayCat (p' i)) hθ)).symm)

/-- The projection to endomorphisms of the last object is natural. -/
theorem pathCatMap_snd
    (hp : ∀ i (x y : X.toGrayCat.hom t t),
      ((X.toGrayCat.left (l := t) (p i)).map x y).IsEquivalence)
    (hp' : ∀ i (x y : Y.toGrayCat.hom t t),
      ((Y.toGrayCat.left (l := t) (p' i)).map x y).IsEquivalence) :
    pathCatMap Φ h ≫ pathCatSnd Y p' hp' = pathCatSnd X p hp ≫ CentralCat.reindexHom _ Φ :=
  centralHom_ext (pathGrayMap_snd Φ.functor h hp hp') fun i e => by
    have h₁ : Hom.snd (((pathGrayMap Φ.functor h).endMap i).obj (centralEnd p i X.central e)) =
        (Φ.functor.endMap t).obj ((X.central.fn t).obj e) := snd_castEnd _ _
    have hθ := cell_eqToIso_trans h₁ (compatIso Φ t e) rfl
    rw [cell_compatIso_comp, cell_compatIso_comp, cell_compatIso_snd, cell_compatIso_snd, mul_one,
      map_one, one_mul]
    exact (congrArg Cells.cell (Hom.second_eq hp' (matches_mapIso Φ h i e hθ))).trans hθ

end

end FurtherProofs.MultifusionClassification
