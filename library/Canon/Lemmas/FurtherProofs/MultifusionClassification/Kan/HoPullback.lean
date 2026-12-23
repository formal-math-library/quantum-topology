import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent

/-!
# Homotopy fibre products of spaces of maps of superspaces

The maps of superspaces with a lift along a map form a homotopy fibre product of spaces of maps.
Up to weak equivalence it depends only on the map up to homotopy and weak equivalences.

## Main results

* `FurtherProofs.MultifusionClassification.areEquivalent_hoPullback_of_path`: homotopy fibre
  products do not change along a homotopy.
* `FurtherProofs.MultifusionClassification.areEquivalent_hoPullback`: nor do those of maps of
  superspaces that agree up to homotopy and weak equivalences.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat HigherFusion

universe u

namespace FurtherProofs.MultifusionClassification

/-- Homotopy fibre products of Kan complexes do not change along a homotopy. -/
theorem areEquivalent_hoPullback_of_path {A Y C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex Y]
    [SSet.KanComplex C] (H : A ⟶ pathSpace C) (g : Y ⟶ C) :
    AreEquivalent (hoPullback (H ≫ pathSpace.ev C 0) g) (hoPullback (H ≫ pathSpace.ev C 1) g) := by
  have := kanComplex_pathSpace C
  have h (i : Fin 2) : AreEquivalent (hoPullback H (g ≫ pathSpace.const C))
      (hoPullback (H ≫ pathSpace.ev C i) g) :=
    .of_map (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id A)
      (isWeakEquivalence_id Y) (isWeakEquivalence_pathSpace_ev C i) (Category.id_comp _).symm
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]))
  exact (h 0).symm.trans (h 1)

variable (X : Superspace.{u}) {Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]

/-- Composition of maps of superspaces. -/
noncomputable def mapSpaceComp :
    Superspace.mapSpace Y Z ⊗ Superspace.mapSpace X Y ⟶ Superspace.mapSpace X Z where
  app n := ↾fun x => ⟨{
      app := fun c b => ↾fun p => x.1.1.app c b (p.1, x.2.1.app c b p)
      naturality := fun {c d} φ b => by
        ext p
        exact (congrArg (fun q => x.1.1.app d (b ≫ φ) (_, q))
          (congrArg (fun m => m p) (x.2.1.naturality φ b))).trans
            (congrArg (fun m => m (p.1, x.2.1.app c b p)) (x.1.1.naturality φ b)) },
    fun c b z p => (congrArg (fun q => x.1.1.app c b (smulApp BZTwo.X _ z p.1, q))
      (x.2.2 c b z p)).trans (x.1.2 c b z (p.1, x.2.1.app c b p))⟩

/-- Composition with a fixed map. -/
private theorem lift_const_comp_mapSpaceComp {g : Y ⟶ Z} :
    lift (SSet.const (Superspace.toMapSpace g)) (𝟙 _) ≫ mapSpaceComp X =
      Superspace.mapSpacePost X g := rfl

/-- Homotopic maps of superspaces have the same homotopy fibre products. -/
theorem areEquivalent_hoPullback_of_homotopic {g g' : Y ⟶ Z} (h : Superspace.Homotopic g g')
    {V : SSet.{u}} [SSet.KanComplex V] (f : V ⟶ Superspace.mapSpace X Z) :
    AreEquivalent (hoPullback (Superspace.mapSpacePost X g) f)
      (hoPullback (Superspace.mapSpacePost X g') f) := by
  have := kanComplex_mapSpace X (Y := Y)
  have := kanComplex_mapSpace X (Y := Z)
  have := kanComplex_mapSpace Y (Y := Z)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let H : Superspace.mapSpace X Y ⟶ pathSpace (Superspace.mapSpace X Z) :=
    curry ((SSet.yonedaEquiv.symm e.edge ▷ _) ≫ mapSpaceComp X)
  have hH (i : Fin 2) {t : Y ⟶ Z} (ht : intervalVertex i ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const (Superspace.toMapSpace t)) :
      H ≫ pathSpace.ev _ i = Superspace.mapSpacePost X t := by
    rw [pathSpace.comp_ev, uncurry_curry, ← lift_const_comp_mapSpaceComp, ← Category.assoc]
    refine congrArg (· ≫ mapSpaceComp X) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · let p : Superspace.mapSpace X Y ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
      rw [lift_fst, ← SSet.comp_const p, ← ht, ← Category.assoc, SSet.comp_const]
      simp [pathSpace.incl]
    · simp [pathSpace.incl]
  rw [← hH 0 (intervalVertex_zero_comp_edge e), ← hH 1 (intervalVertex_one_comp_edge e)]
  exact areEquivalent_hoPullback_of_path H f

/-- A map of superspaces that agrees up to homotopy with an equivalent one has equivalent homotopy
fibre products. -/
theorem areEquivalent_hoPullback {B W B' W' : Superspace.{u}} [SSet.KanComplex B.X]
    [SSet.KanComplex W.X] [SSet.KanComplex B'.X] [SSet.KanComplex W'.X] {g : B ⟶ W} {g' : B' ⟶ W'}
    {b : B ⟶ B'} {w : W ⟶ W'} (hb : IsEquivariantWeakEquivalence b)
    (hw : IsEquivariantWeakEquivalence w) (h : Superspace.Homotopic (g ≫ w) (b ≫ g'))
    {X X' : Superspace.{u}} (f : X ⟶ X') :
    AreEquivalent (hoPullback (Superspace.mapSpacePost X g) (Superspace.mapSpacePre f W))
      (hoPullback (Superspace.mapSpacePost X g') (Superspace.mapSpacePre f W')) := by
  have := kanComplex_mapSpace X (Y := B)
  have := kanComplex_mapSpace X (Y := B')
  have := kanComplex_mapSpace X (Y := W)
  have := kanComplex_mapSpace X (Y := W')
  have := kanComplex_mapSpace X' (Y := W)
  have := kanComplex_mapSpace X' (Y := W')
  have h1 := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id (Superspace.mapSpace X B)) (isWeakEquivalence_mapSpacePost X' w hw)
    (isWeakEquivalence_mapSpacePost X w hw) (f := Superspace.mapSpacePost X g)
    (g := Superspace.mapSpacePre f W) (f' := Superspace.mapSpacePost X (g ≫ w))
    (g' := Superspace.mapSpacePre f W') rfl rfl
  have h2 := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_mapSpacePost X b hb) (isWeakEquivalence_id (Superspace.mapSpace X' W'))
    (isWeakEquivalence_id (Superspace.mapSpace X W')) (f := Superspace.mapSpacePost X (b ≫ g'))
    (g := Superspace.mapSpacePre f W') (f' := Superspace.mapSpacePost X g')
    (g' := Superspace.mapSpacePre f W') rfl rfl
  exact ((AreEquivalent.of_map h1).trans (areEquivalent_hoPullback_of_homotopic X h _)).trans
    (.of_map h2)

end FurtherProofs.MultifusionClassification
