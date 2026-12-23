import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.DiscChart

/-!
# Frames of chains on discs in a torsor over parameters

A frame of a chain in a torsor on the disc of a tuple over parameters maps the parameters to the
algebra, the labels onto the tuple, and the bundle where all labels are punctured to the torsor.
A morphism of chains that is onto the labels carries frames forward, and back when it is bijective.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.FrameBase`, `LanglandsTheory.Hecke.Frame`: the parameters and the frames.
* `LanglandsTheory.Hecke.Frame.push`: the image of a frame along a morphism.

## Main results

* `LanglandsTheory.Hecke.Frame.push_comp`, `LanglandsTheory.Hecke.Frame.existsUnique_push_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

variable (X) in
set_option genInjectivity false in
/-- A torsor on the disc of a tuple over parameters, as an affine torsor. -/
structure FrameBase (H : Type u) [CommRing H] [HopfAlgebra k H] (I : Type u) [Fintype I] :
    Type (u + 1) where
  /-- The disc. -/
  disc : PuncturedDiscData X
  punctured_eq : disc.punctured = ∅
  /-- The tuple. -/
  tuple : I → (testScheme disc.algebra ⟶ X)
  mem : ∀ i, tuple i ∈ disc.points
  covers : ∀ p ∈ disc.points, ∃ i, tuple i = p
  /-- The torsor. -/
  bundle : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj disc))
  /-- The torsor on the disc of the tuple. -/
  restriction : AffineRestriction bundle
    (discChart (z := tuple) punctured_eq mem covers)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type u} [Fintype I]
  {A B C : ChainPoint.{u, w} X (hopfGroup k H)}

namespace FrameBase

variable (b : FrameBase X H I) {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {y : FactorisationOperation.Label ρ → (testScheme R ⟶ X)} (φ : b.disc.algebra ⟶ R)
  (σ : FactorisationOperation.Label ρ → I) (hy : ∀ j, y j = testHom φ ≫ b.tuple (σ j))

/-- The map of the parameters to the disc around all labels with given punctures. -/
@[reducible] def toDiscAt (n : ChainNode ρ) : b.disc ⟶ n.disc y where
  map := φ
  exists_eq q hq := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨b.tuple (σ j), b.mem _, (hy j).symm⟩
  mem_punctured p hp := absurd hp (b.punctured_eq ▸ Finset.notMem_empty p)

end FrameBase

set_option genInjectivity false in
/-- A frame of a chain. -/
structure Frame (b : FrameBase X H I) (A : ChainPoint.{u, w} X (hopfGroup k H)) where
  isHecke : (FactorisationOperation.colour A.operation).isHecke = true
  /-- The map of the parameters. -/
  map : b.disc.algebra ⟶ A.algebra
  /-- The labels. -/
  label : FactorisationOperation.Label A.operation → I
  surjective_label : Function.Surjective label
  points_eq : ∀ j, A.points j = testHom map ≫ b.tuple (label j)
  /-- The map of the bundle where all labels are punctured. -/
  top : MapOver (functionsTestHom X (b.toDiscAt map label points_eq (topNode isHecke)))
    (A.torsor (topNode isHecke)) b.bundle

namespace Frame

variable {b : FrameBase X H I}

/-- Frames with the same maps are equal. -/
theorem ext' {f g : Frame b A} (hm : f.map = g.map) (hl : f.label = g.label)
    (ht : f.top.hom = g.top.hom) : f = g := by
  obtain ⟨h, m, l, s, p, t⟩ := f
  obtain ⟨h', m', l', s', p', t'⟩ := g
  dsimp only at hm hl
  subst hm hl
  obtain rfl : t = t' := MapOver.ext ht
  rfl

variable (F : A ⟶ B) (hl : Function.Surjective (FactorisationOperation.labelMap F.operation))
  (hB : (FactorisationOperation.colour B.operation).isHecke = true)

omit [IsAlgClosed k] in
include hl in
/-- The node where all labels are punctured restricts to the lift of that one. -/
theorem topNode_le_lift (hA : (FactorisationOperation.colour A.operation).isHecke = true) :
    topNode hA ≤ (topNode hB).lift F.operation :=
  ⟨Set.subset_univ _, fun j _ _ => by
    obtain ⟨i, rfl⟩ := hl j
    exact ⟨i, Set.mem_univ i, rfl⟩, fun _ _ j _ _ => by
    obtain ⟨i, rfl⟩ := hl j
    exact ⟨i, Set.mem_univ i, rfl⟩⟩

/-- The map of the discs with all labels punctured along a morphism. -/
@[reducible] def topDiscHom (hA : (FactorisationOperation.colour A.operation).isHecke = true) :
    (topNode hA).disc A.points ⟶ (topNode hB).disc B.points :=
  ChainNode.discHom A.disjoint (topNode_le_lift F hl hB hA) ≫
    ChainPoint.liftDiscHom F.operation F.map F.points_eq (topNode hB)

/-- The map of the bundles where all labels are punctured along a morphism. -/
def topMap (hA : (FactorisationOperation.colour A.operation).isHecke = true) :
    MapOver (functionsTestHom X (topDiscHom F hl hB hA)) (B.torsor (topNode hB))
      (A.torsor (topNode hA)) :=
  (F.torsor (topNode hB)).compOver (A.restrict (topNode_le_lift F hl hB hA))
    (ChainPoint.functionsTestHom_comp _ _ _ rfl)

/-- The image of a frame. -/
def push (f : Frame b A) : Frame b B where
  isHecke := hB
  map := f.map ≫ F.map
  label := f.label ∘ FactorisationOperation.labelMap F.operation
  surjective_label := f.surjective_label.comp hl
  points_eq j := by
    rw [F.points_eq, f.points_eq, PuncturedDiscData.testHom_comp, Category.assoc]
    rfl
  top := (topMap F hl hB f.isHecke).compOver f.top
    (ChainPoint.functionsTestHom_comp _ _ _ (congrArg (f.map ≫ ·) (Category.id_comp F.map)))

theorem push_label (f : Frame b A) :
    (f.push F hl hB).label = f.label ∘ FactorisationOperation.labelMap F.operation :=
  rfl

theorem push_top (f : Frame b A) :
    (f.push F hl hB).top.hom = ((F.torsor (topNode hB)).hom ≫
      (A.restrict (topNode_le_lift F hl hB f.isHecke)).hom) ≫ f.top.hom :=
  rfl

/-- **Images of frames compose.** -/
theorem push_comp (G : B ⟶ C)
    (hl' : Function.Surjective (FactorisationOperation.labelMap G.operation))
    (hC : (FactorisationOperation.colour C.operation).isHecke = true)
    (hl'' : Function.Surjective (FactorisationOperation.labelMap (F ≫ G).operation))
    (f : Frame b A) : f.push (F ≫ G) hl'' hC = (f.push F hl hB).push G hl' hC := by
  refine ext' (Category.assoc f.map F.map G.map).symm (funext fun j => ?_) ?_
  · exact congrArg f.label (FactorisationOperation.labelMap_comp G.operation j)
  · rw [push_top, push_top, push_top]
    show ((((G.torsor (topNode hC)).hom ≫ (F.torsor _).hom) ≫ (A.restrict _).hom) ≫
      (A.restrict _).hom) ≫ f.top.hom = _
    have nat := F.naturality (topNode_le_lift G hl' hC hB)
    simp only [Category.assoc]
    rw [← Category.assoc (B.restrict _).hom, nat, Category.assoc,
      ← Category.assoc (A.restrict _).hom (A.restrict _).hom, A.restrict_trans,
      ← Category.assoc (A.restrict _).hom (A.restrict _).hom, A.restrict_trans]

include hl hB in
/-- **A bijective morphism carries exactly one frame to each.** -/
theorem existsUnique_push_eq (hl₂ : Function.Bijective (FactorisationOperation.labelMap F.operation))
    (hm : IsIso F.map) (hA : (FactorisationOperation.colour A.operation).isHecke = true)
    (g : Frame b B) : ∃! f : Frame b A, f.push F hl hB = g := by
  let e := Equiv.ofBijective _ hl₂
  let back : (topNode hB).disc B.points ⟶ (topNode hA).disc A.points :=
    { map := inv F.map
      exists_eq := fun q hq => by
        obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        obtain ⟨i, rfl⟩ := hl₂.2 j
        refine ⟨B.points i, (ChainNode.mem_pointsAt _).2 ⟨i, Set.mem_univ i, rfl⟩, ?_⟩
        rw [F.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
          PuncturedDiscData.testHom_id, Category.id_comp]
      mem_punctured := fun q hq => Or.inl (by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        refine (ChainNode.mem_pointsAt _).2 ⟨FactorisationOperation.labelMap F.operation i,
          Set.mem_univ _, ?_⟩
        rw [F.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
          PuncturedDiscData.testHom_id, Category.id_comp]) }
  have : IsIso (functionsTestHom X (topDiscHom F hl hB hA)) := by
    refine ⟨functionsTestHom X back, ?_, ?_⟩
    · refine (ChainPoint.functionsTestHom_comp _ _ (𝟙 _) ?_).trans ((congrArg testHom
        (PuncturedDiscData.functionsFunctor.map_id _)).trans (PuncturedDiscData.testHom_id _))
      exact IsIso.inv_hom_id _
    · refine (ChainPoint.functionsTestHom_comp _ _ (𝟙 _) ?_).trans ((congrArg testHom
        (PuncturedDiscData.functionsFunctor.map_id _)).trans (PuncturedDiscData.testHom_id _))
      show (𝟙 A.algebra ≫ F.map) ≫ inv F.map = 𝟙 _
      rw [Category.id_comp, IsIso.hom_inv_id]
  let a := topMap F hl hB hA
  have := a.isIso_hom
  have hmap : (g.map ≫ inv F.map) ≫ F.map = g.map := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hpts : ∀ j, A.points j = testHom (g.map ≫ inv F.map) ≫ b.tuple (g.label (e.symm j)) :=
    fun j => by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply, PuncturedDiscData.testHom_comp, Category.assoc, ← g.points_eq,
      F.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
    rfl
  have hbase : inv (functionsTestHom X (topDiscHom F hl hB hA)) ≫
      functionsTestHom X (b.toDiscAt g.map g.label g.points_eq (topNode g.isHecke)) =
        functionsTestHom X (b.toDiscAt _ _ hpts (topNode hA)) := by
    rw [IsIso.inv_comp_eq]
    exact (ChainPoint.functionsTestHom_comp _ _ _
      ((congrArg ((g.map ≫ inv F.map) ≫ ·) (Category.id_comp F.map)).trans hmap)).symm
  obtain ⟨t, ht, htu⟩ : ∃ t : MapOver
      (functionsTestHom X (b.toDiscAt _ _ hpts (topNode hA))) (A.torsor (topNode hA)) b.bundle,
      a.hom ≫ t.hom = g.top.hom ∧
        ∀ m : (A.torsor (topNode hA)).tot ⟶ b.bundle.tot, a.hom ≫ m = g.top.hom → m = t.hom := by
    have h₁ : a.hom ≫ (a.inverse.compOver g.top hbase).hom = g.top.hom := by
      show a.hom ≫ a.inverse.hom ≫ g.top.hom = _
      rw [← Category.assoc, show a.hom ≫ a.inverse.hom = 𝟙 _ from ?_, Category.id_comp]
      rw [← cancel_mono a.hom, Category.assoc, a.inverse_hom_comp, Category.comp_id,
        Category.id_comp]
    exact ⟨_, h₁, fun m hm => (cancel_epi a.hom).1 (hm.trans h₁.symm)⟩
  refine ⟨⟨hA, g.map ≫ inv F.map, g.label ∘ e.symm, g.surjective_label.comp e.symm.surjective,
    hpts, t⟩, ?_, fun f hf => ?_⟩
  · refine ext' hmap (funext fun i => congrArg g.label (e.symm_apply_apply i)) ?_
    rw [push_top]
    exact ht
  · subst hf
    refine ext' ?_ (funext fun j => ?_) (htu _ ?_)
    · exact ((Category.assoc f.map F.map (inv F.map)).trans
        ((congrArg (f.map ≫ ·) (IsIso.hom_inv_id F.map)).trans (Category.comp_id _))).symm
    · exact congrArg f.label (e.apply_symm_apply j).symm
    · rw [push_top]
      rfl

end Frame

end LanglandsTheory.Hecke
