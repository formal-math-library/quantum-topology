import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.SameImage
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Lifting
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Agree
import Canon.Lemmas.Supplements.IdentificationSpace.LiftHom

/-!
# Homotopic strict equivalences are joined by a path

A monoidal transformation between two strict compatible equivalences out of a resolution, with
equivalences as components, gives a strict compatible equivalence to the path object when it agrees
with their compatibilities.

## Main results

* `HigherFusion.StrictIdentified.exists_path`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace IdentifiedMultifusion

variable (X : IdentifiedMultifusion.{w, u} (k := k) π)

/-- The resolution of an identified multifusion 2-category, as another one. -/
abbrev res : IdentifiedMultifusion.{w, u} (k := k) π :=
  ⟨X.toCentralCat.resolution, identificationResolution X⟩

end IdentifiedMultifusion

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

/-- Isomorphisms that correspond to each other along a monoidal transformation differ by its
component. -/
theorem _root_.FurtherNotions.PathGray.Homotopy.Agree.endIso_comp {C D : LinearGrayCat.{w, u} k (Fin 1)}
    {Φ Ψ : C ⟶ D} {η : Homotopy Φ Ψ} {z : C.EndUnit 0} {z' : D.EndUnit 0}
    {a : (LinearGrayCat.Functor.endMap Φ 0).obj z ≅ z'}
    {b : (LinearGrayCat.Functor.endMap Ψ 0).obj z ≅ z'}
    (h : η.Agree a b) : (η.endIso 0 z).hom ≫ b.hom = a.hom := by
  obtain ⟨ζ, h₁, h₂⟩ := h
  let v := (η.unit_vertical 0).inv
  have hv : (constHom z' ≫ η.unit 0) ≫ v = constHom z' :=
    (Strict.assoc _ _ _).trans ((congrArg (_ ≫ ·) (η.unit_vertical 0).comp_inv).trans
      (Strict.comp_id _))
  let ξ : (LinearGrayCat.Functor.endMap η.lift 0).obj z ⟶ (constEnd D 0).obj z' :=
    castCell (ζ ▷ v) (FurtherNotions.PathGray.arr_endMap η.lift z).symm
      ((congrArg arr hv).trans (FurtherNotions.PathGray.arr_endMap (pathConstant D) z').symm)
  have hξ : cell ξ = cell (ζ ▷ v) := cell_castCell _ _ _
  have hs : mapCell ((pathSource D).fn 0 0) (cell ξ) = cell a.hom := by
    refine (congrArg (mapCell ((pathSource D).fn 0 0)) hξ).trans (Eq.trans ?_ h₁)
    refine (cell_whiskerRight_eq ζ.1.1 (Path.Hom.src v)).trans ?_
    rw [(η.unit_vertical 0).inv_vertical.1, rwhisker_id]
  have ht : mapCell ((pathTarget D).fn 0 0) (cell ξ) = cell b.hom := by
    refine (congrArg (mapCell ((pathTarget D).fn 0 0)) hξ).trans (Eq.trans ?_ h₂)
    refine (cell_whiskerRight_eq ζ.1.2 (Path.Hom.tgt v)).trans ?_
    rw [(η.unit_vertical 0).inv_vertical.2, rwhisker_id]
  refine (Iso.eq_inv_comp _).1 (eq_of_cell (ht.symm.trans ((η.mapCell_target_lift ξ).trans ?_)))
  exact (congrArg (vcomp _) hs).trans (cell_comp_eq _ _).symm

namespace StrictIdentified

variable {X Y : StrictIdentified.{w, u} (k := k) π}

/-- A monoidal transformation that agrees with the compatibilities of two strict equivalences, as a
strict equivalence from labelled objects to the path object. -/
theorem exists_path_labelObject {f g : X ⟶ Y} (θ : Homotopy f.toHom.functor g.toHom.functor)
    (h : ∀ i e, (θ.endIso i ((X.toCentralCat.central.fn i).obj e)).hom ≫
      (g.toHom.compat.iso i).hom.app e = (f.toHom.compat.iso i).hom.app e)
    (h' : ∀ z, (θ.endIso 0 (X.identification.centre.obj z)).hom ≫ g.centreIso.hom.app z =
      f.centreIso.hom.app z) :
    ∃ p : Homotopy.labelObject θ.labels θ.nonempty_label ⟶ pathObject Y,
      p ≫ pathObjectSource Y = Homotopy.labelObjectForget θ.labels θ.nonempty_label ≫ f ∧
        p ≫ pathObjectTarget Y = Homotopy.labelObjectForget θ.labels θ.nonempty_label ≫ g := by
  obtain ⟨p, hW, hp⟩ := Homotopy.exists_path f θ
  refine ⟨p, hp, ?_⟩
  obtain ⟨⟨W, c⟩, he, ci, hci, hc⟩ := p
  dsimp only at hW
  subst hW
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' θ.lift_pathTarget
    fun i e => heq_of_cell ?_) fun z => heq_of_cell ?_
  · have h₁ := (cell_comp_pullObjectHom _ i e).symm.trans ((congrArg (fun t => cell
      ((t.toHom.compat.iso i).hom.app e)) hp).trans (cell_pullObjectHom_comp _ i e))
    refine (cell_comp_pullObjectHom _ i e).trans (Eq.trans ?_ (cell_pullObjectHom_comp _ i e).symm)
    refine (θ.mapCell_target_lift _).trans ((congrArg (vcomp _) h₁).trans ?_)
    exact (cell_comp_eq _ _).symm.trans (congrArg cell ((Iso.inv_comp_eq _).2 (h i e).symm))
  · have h₁ := (cell_comp_pullObjectHom_centreIso _ z).symm.trans ((congrArg (fun t => cell
      (t.centreIso.hom.app z)) hp).trans (cell_pullObjectHom_comp_centreIso _ z))
    refine (cell_comp_pullObjectHom_centreIso _ z).trans
      (Eq.trans ?_ (cell_pullObjectHom_comp_centreIso _ z).symm)
    refine (θ.mapCell_target_lift _).trans ((congrArg (vcomp _) h₁).trans ?_)
    exact (cell_comp_eq _ _).symm.trans (congrArg cell ((Iso.inv_comp_eq _).2 (h' z).symm))

open IdentifiedMultifusion

/-- Forgetting labels has a section on a resolution. -/
theorem exists_section (X : IdentifiedMultifusion.{w, u} (k := k) π)
    (L : Labels (toStrict.obj X).toCentralCat.toGrayCat)
    (hL : ∀ i j (x : (toStrict.obj X).toCentralCat.toGrayCat.hom i j), Nonempty (L.label x)) :
    ∃ s : toStrict.obj X ⟶ Homotopy.labelObject L hL,
      s ≫ Homotopy.labelObjectForget L hL = 𝟙 (toStrict.obj X) := by
  let q : labelled (toStrict.obj X).toCentralCat.toGrayCat L ⟶
    (toStrict.obj X).toCentralCat.toGrayCat := forget _ L
  have : ∀ i j x y, ((LinearGrayCat.Functor.fn q i j).map x y).Full :=
    fun _ _ x y => inferInstanceAs (𝟭 (x.1 ⟶ y.1)).Full
  have : ∀ i j x y, ((LinearGrayCat.Functor.fn q i j).map x y).Faithful :=
    fun _ _ x y => inferInstanceAs (𝟭 (x.1 ⟶ y.1)).Faithful
  obtain ⟨G, hG⟩ := LinearGrayCat.exists_lift (D := X.toCentralCat.toGrayCat) q
    (fun i j x => ⟨⟨x, (hL i j x).some⟩, rfl⟩) (fun _ _ _ _ f => ⟨f, rfl⟩) (𝟙 _)
  obtain ⟨s, -, hs⟩ := Supplements.IdentificationSpace.exists_lift_hom
    (Homotopy.labelObjectForget L hL) (𝟙 (toStrict.obj X)) G hG.symm
  exact ⟨s, hs⟩

/-- Strict equivalences out of a resolution joined by a monoidal transformation that agrees with
their compatibilities are joined by a path. -/
theorem exists_path_of_endIso {X : IdentifiedMultifusion.{w, u} (k := k) π}
    {Y : StrictIdentified.{w, u} (k := k) π} {f g : toStrict.obj X ⟶ Y}
    (θ : Homotopy f.toHom.functor g.toHom.functor)
    (h : ∀ i e, (θ.endIso i (((toStrict.obj X).toCentralCat.central.fn i).obj e)).hom ≫
      (g.toHom.compat.iso i).hom.app e = (f.toHom.compat.iso i).hom.app e)
    (h' : ∀ z, (θ.endIso 0 ((toStrict.obj X).identification.centre.obj z)).hom ≫
      g.centreIso.hom.app z = f.centreIso.hom.app z) :
    ∃ t : toStrict.obj X ⟶ pathObject Y,
      t ≫ pathObjectSource Y = f ∧ t ≫ pathObjectTarget Y = g := by
  obtain ⟨p, hf, hg⟩ := exists_path_labelObject θ h h'
  obtain ⟨s, hs⟩ := exists_section X θ.labels (Homotopy.nonempty_label θ)
  refine ⟨s ≫ p, ?_, ?_⟩
  · rw [Category.assoc, hf, ← Category.assoc, hs, Category.id_comp]
  · rw [Category.assoc, hg, ← Category.assoc, hs, Category.id_comp]

/-- **Homotopic strict equivalences out of a resolution are joined by a path.** -/
theorem exists_path {X Y : IdentifiedMultifusion.{w, u} (k := k) π}
    (f g : StrictIdentified.Hom X.res Y) (η : Homotopy f.toHom.functor g.toHom.functor)
    (h₁ : ∀ e, η.Agree ((f.toHom.compat.iso 0).app e) ((g.toHom.compat.iso 0).app e))
    (h₂ : ∀ z, η.Agree (f.centreIso.app z) (g.centreIso.app z)) :
    ∃ t : toStrict.obj X ⟶ pathObject Y,
      t ≫ pathObjectSource Y = f ∧ t ≫ pathObjectTarget Y = g :=
  exists_path_of_endIso (f := f) (g := g) η (fun i e => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (h₁ e).endIso_comp) fun z => (h₂ z).endIso_comp

end StrictIdentified

end HigherFusion
