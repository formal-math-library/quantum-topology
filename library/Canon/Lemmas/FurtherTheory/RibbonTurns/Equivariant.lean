/-
Diagrams on framed pictures that are equivariant for the turns, and diagrams on all pictures.
-/
import Canon.Lemmas.FurtherTheory.RibbonTurns.Basic

/-!
# Equivariant diagrams on framed pictures

The turns act on framed pictures by conjugation.  An equivariance of a diagram on framed pictures
is an action of the turns on its values that is multiplicative, intertwines each framed picture
with its conjugate and agrees with the diagram on the turns that end at the identity.  Extensions
of the diagram to all pictures and equivariances are the same thing.

## Main definitions and results

* `FurtherTheory.RibbonTurns.Equivariance`: the equivariances.
* `FurtherTheory.RibbonTurns.Equivariance.ofExtension`: that of an extension.
* `FurtherTheory.RibbonTurns.Equivariance.extend`: the extension of an equivariance.
* `FurtherTheory.RibbonTurns.extension_ext`: an extension is determined by its equivariance.
-/

open CategoryTheory Opposite HigherBord HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

variable (H : FramedPictureCellᵒᵖ ⥤ SSet.{0})

/-- The value of a diagram on framed pictures at a cell. -/
abbrev valueAt (J : Cell) : SSet.{0} :=
  H.obj (op (FramedPictureCell.mk J))

/-- The map of a diagram at a picture whose rotations are the identity. -/
def mapFramed {J K : Cell} (g : Picture J K) (hg : g.rot = 1) : valueAt H K ⟶ valueAt H J :=
  H.map (Quiver.Hom.op (⟨g, hg⟩ : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K))

/-- The map of the identity picture. -/
theorem mapFramed_id (J : Cell) : mapFramed H (Picture.id J) rfl = 𝟙 (valueAt H J) :=
  H.map_id _

/-- The map of a composite of framed pictures. -/
theorem mapFramed_comp {J K N : Cell} (g : Picture J K) (hg : g.rot = 1) (g' : Picture K N)
    (hg' : g'.rot = 1) (h : (g.comp g').rot = 1) :
    mapFramed H (g.comp g') h = mapFramed H g' hg' ≫ mapFramed H g hg :=
  H.map_comp (Quiver.Hom.op (⟨g', hg'⟩ : FramedPictureCell.mk K ⟶ FramedPictureCell.mk N))
    (Quiver.Hom.op (⟨g, hg⟩ : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K))

/-- Equal framed pictures have equal maps. -/
theorem mapFramed_congr {J K : Cell} {g g' : Picture J K} (e : g = g') (hg : g.rot = 1)
    (hg' : g'.rot = 1) : mapFramed H g hg = mapFramed H g' hg' := by
  subst e
  rfl

/-- An equivariance of a diagram on framed pictures for the turns of frames: an action on the
values, multiplicative, natural for the conjugates of framed pictures, and given by the diagram
itself on the turns that end at the identity. -/
structure Equivariance where
  /-- The action of a turn on the value at a cell. -/
  act : ∀ J : Cell, turns J.dim → (valueAt H J ⟶ valueAt H J)
  /-- The action is multiplicative. -/
  act_mul : ∀ (J : Cell) (p q : turns J.dim), act J (q * p) = act J q ≫ act J p
  /-- Turns that end at the identity act as the framed pictures that they are. -/
  act_loop : ∀ (J : Cell) (p : turns J.dim) (h : endRotation p = 1),
    act J p = mapFramed H (turnPicture J p) h
  /-- The action intertwines a framed picture with its conjugate. -/
  act_natural : ∀ {J K : Cell} (g : Picture J K) (hg : g.rot = 1) (p : turns K.dim),
    act K p ≫ mapFramed H g hg =
      mapFramed H (conjugatePicture g p) (rot_conjugatePicture g hg p) ≫
        act J (reparam g.tube.param p)

namespace Equivariance

/-- A diagram on all pictures makes its restriction to framed pictures equivariant: a turn acts by
the map of its picture. -/
def ofExtension (G : PictureCellᵒᵖ ⥤ SSet.{0}) : Equivariance (FramedPictureCell.incl.op ⋙ G) where
  act J p := G.map (Quiver.Hom.op
    (turnPicture J p : PictureCell.mk J ⟶ PictureCell.mk J))
  act_mul J p q := by
    rw [← turnPicture_comp J p q]
    exact G.map_comp (Quiver.Hom.op (turnPicture J q : PictureCell.mk J ⟶ PictureCell.mk J))
      (Quiver.Hom.op (turnPicture J p : PictureCell.mk J ⟶ PictureCell.mk J))
  act_loop _ _ _ := rfl
  act_natural {J K} g _ p := by
    refine (G.map_comp (Quiver.Hom.op (turnPicture K p : PictureCell.mk K ⟶ PictureCell.mk K))
      (Quiver.Hom.op (g : PictureCell.mk J ⟶ PictureCell.mk K))).symm.trans ?_
    refine ((congrArg (fun u : PictureCell.mk J ⟶ PictureCell.mk K => G.map u.op)
      (comp_turn g p)).trans ?_)
    exact G.map_comp
      (Quiver.Hom.op (conjugatePicture g p : PictureCell.mk J ⟶ PictureCell.mk K))
      (Quiver.Hom.op
        (turnPicture J (reparam g.tube.param p) : PictureCell.mk J ⟶ PictureCell.mk J))

variable {H} (E : Equivariance H)

/-- The value of an equivariance at a picture, read through a factorisation. -/
def value {J K : Cell} (p : turns J.dim) (g : Picture J K) (hg : g.rot = 1) :
    valueAt H K ⟶ valueAt H J :=
  mapFramed H g hg ≫ E.act J p

/-- Two factorisations of a picture give the same value. -/
theorem value_eq {J K : Cell} {p p' : turns J.dim} {g g' : Picture J K} (hg : g.rot = 1)
    (hg' : g'.rot = 1) (h : (turnPicture J p).comp g = (turnPicture J p').comp g') :
    E.value p g hg = E.value p' g' hg' := by
  obtain ⟨hl, e⟩ := factorisation_unique hg hg' h
  have hlg : ((turnPicture J (p' * p⁻¹)).comp g').rot = 1 := e ▸ hg
  rw [value, value, mapFramed_congr H e hg hlg,
    mapFramed_comp H (turnPicture J (p' * p⁻¹)) hl g' hg' hlg, ← E.act_loop J _ hl,
    Category.assoc, ← E.act_mul, inv_mul_cancel_right]

/-- The value of an equivariance at a picture. -/
def mapPicture {J K : Cell} (f : Picture J K) : valueAt H K ⟶ valueAt H J :=
  E.value (exists_turn_factorisation f).choose
    (exists_turn_factorisation f).choose_spec.choose
    (exists_turn_factorisation f).choose_spec.choose_spec.1

/-- The value at a picture, through any factorisation. -/
theorem mapPicture_eq {J K : Cell} {f : Picture J K} (p : turns J.dim) (g : Picture J K)
    (hg : g.rot = 1) (h : (turnPicture J p).comp g = f) : E.mapPicture f = E.value p g hg :=
  E.value_eq _ hg ((exists_turn_factorisation f).choose_spec.choose_spec.2.trans h.symm)

/-- The value at a framed picture is the map of the diagram. -/
theorem mapPicture_framed {J K : Cell} (g : Picture J K) (hg : g.rot = 1) :
    E.mapPicture g = mapFramed H g hg := by
  rw [E.mapPicture_eq 1 g hg (by rw [turnPicture_one, Picture.id_comp]), value,
    E.act_loop J 1 (endRotation_one _)]
  exact (congrArg (mapFramed H g hg ≫ ·)
    ((mapFramed_congr H (turnPicture_one J) (endRotation_one _) rfl).trans
      (mapFramed_id H J))).trans (Category.comp_id _)

/-- The value at a turn is its action. -/
theorem mapPicture_turn (J : Cell) (p : turns J.dim) :
    E.mapPicture (turnPicture J p) = E.act J p :=
  (E.mapPicture_eq p (Picture.id J) rfl (Picture.comp_id _)).trans
    ((congrArg (· ≫ E.act J p) (mapFramed_id H J)).trans (Category.id_comp _))

/-- The values compose. -/
theorem mapPicture_comp {J K N : Cell} (f : Picture J K) (f' : Picture K N) :
    E.mapPicture (f.comp f') = E.mapPicture f' ≫ E.mapPicture f := by
  obtain ⟨p, g, hg, rfl⟩ := exists_turn_factorisation f
  obtain ⟨q, g', hg', rfl⟩ := exists_turn_factorisation f'
  have hc := rot_conjugatePicture g hg q
  have hcg : ((conjugatePicture g q).comp g').rot = 1 :=
    ContinuousMap.ext fun s => by
      change g'.rot _ * (conjugatePicture g q).rot s = 1
      rw [hg', hc]
      exact one_mul _
  have e : ((turnPicture J p).comp g).comp ((turnPicture K q).comp g') =
      (turnPicture J (reparam g.tube.param q * p)).comp ((conjugatePicture g q).comp g') := by
    rw [← turnPicture_comp J p (reparam g.tube.param q), Picture.comp_assoc (turnPicture J p) g,
      ← Picture.comp_assoc g (turnPicture K q) g', comp_turn, Picture.comp_assoc,
      Picture.comp_assoc]
  rw [E.mapPicture_eq _ _ hcg e.symm, E.mapPicture_eq p g hg rfl, E.mapPicture_eq q g' hg' rfl]
  simp only [value]
  rw [mapFramed_comp H (conjugatePicture g q) hc g' hg' hcg, E.act_mul, Category.assoc,
    Category.assoc]
  exact congrArg (mapFramed H g' hg' ≫ ·)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.act J p) (E.act_natural g hg q).symm)).trans
      (Category.assoc _ _ _))

/-- The diagram on all pictures of an equivariance. -/
def extend : PictureCellᵒᵖ ⥤ SSet.{0} where
  obj J := valueAt H J.unop.cell
  map f := E.mapPicture f.unop
  map_id J := (E.mapPicture_framed (Picture.id J.unop.cell) rfl).trans (mapFramed_id H _)
  map_comp f f' := E.mapPicture_comp f'.unop f.unop

/-- The diagram of an equivariance extends the diagram on framed pictures. -/
theorem incl_comp_extend : FramedPictureCell.incl.op ⋙ E.extend = H :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun J K f => by
    exact (E.mapPicture_framed f.unop.1 f.unop.2).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Equivariance

/-- Two diagrams on all pictures with the same values and the same maps at framed pictures and at
turns are equal. -/
theorem extension_ext {G G' : PictureCellᵒᵖ ⥤ SSet.{0}} (ho : ∀ J, G.obj J = G'.obj J)
    (hf : ∀ {J K : Cell} (g : Picture J K), g.rot = 1 →
      G.map (Quiver.Hom.op (g : PictureCell.mk J ⟶ PictureCell.mk K)) =
        eqToHom (ho _) ≫ G'.map (Quiver.Hom.op (g : PictureCell.mk J ⟶ PictureCell.mk K)) ≫
          eqToHom (ho _).symm)
    (ht : ∀ (J : Cell) (p : turns J.dim),
      G.map (Quiver.Hom.op (turnPicture J p : PictureCell.mk J ⟶ PictureCell.mk J)) =
        eqToHom (ho _) ≫
          G'.map (Quiver.Hom.op (turnPicture J p : PictureCell.mk J ⟶ PictureCell.mk J)) ≫
            eqToHom (ho _).symm) : G = G' :=
  CategoryTheory.Functor.ext ho fun K J f => by
    obtain ⟨p, g, hg, e⟩ := exists_turn_factorisation f.unop
    have e' : f = Quiver.Hom.op (g : PictureCell.mk J.unop.cell ⟶ PictureCell.mk K.unop.cell) ≫
        Quiver.Hom.op (turnPicture J.unop.cell p :
          PictureCell.mk J.unop.cell ⟶ PictureCell.mk J.unop.cell) :=
      congrArg Quiver.Hom.op e.symm
    subst e'
    rw [G.map_comp, G'.map_comp, hf g hg, ht _ p]
    simp

end FurtherTheory.RibbonTurns

end
