import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.FrameLattice

/-!
# Morphisms of framed chains from their lattices

Over one map of operations that changes names only, a morphism of framed chains is determined by
the image of the frame, and exists as soon as the map of algebras carries the lattices at the cuts
of the one to those of the other.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Hecke.Frame.chainHom_ext_of_push`
* `LanglandsTheory.Hecke.Frame.exists_push_eq_of_cuts`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation (Label colour labelMap)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke.Frame

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I] {b : FrameBase X H I} {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- Equal morphisms carry a frame to one image. -/
theorem push_congr {F G : A ⟶ B} (h : F = G)
    (hl : Function.Surjective (labelMap F.operation))
    (hl' : Function.Surjective (labelMap G.operation))
    (hB : (colour B.operation).isHecke = true) (f : Frame b A) :
    f.push F hl hB = f.push G hl' hB := by
  subst h
  rfl

/-- **A morphism is determined by the image of a frame.** -/
theorem chainHom_ext_of_push {F G : A ⟶ B} (ho : F.operation = G.operation) (hm : F.map = G.map)
    (hl : Function.Surjective (labelMap F.operation))
    (hl' : Function.Surjective (labelMap G.operation))
    (hB : (colour B.operation).isHecke = true) (f : Frame b A)
    (h : f.push F hl hB = f.push G hl' hB) : F = G := by
  have ht : ((F.torsor (topNode hB)).hom ≫
      (A.restrict (topNode_le_lift F hl hB f.isHecke)).hom) ≫ f.top.hom =
      ((G.torsor (topNode hB)).hom ≫
        (A.restrict (topNode_le_lift G hl' hB f.isHecke)).hom) ≫ f.top.hom := by
    rw [← push_top F hl hB, ← push_top G hl' hB, h]
  obtain ⟨o, φ, hp, t, hn⟩ := F
  obtain ⟨o', φ', hp', t', hn'⟩ := G
  dsimp only at ho hm
  subst ho hm
  refine chainHom_ext_top hB rfl rfl ((ChainPoint.comp_restrict_self _ _).trans
    (congrArg MapOver.hom (MapOver.hom_ext_of_comp
      ((A.restrict (topNode_le_lift (F := (⟨o, φ, hp, t, hn⟩ : A ⟶ B)) hl hB f.isHecke)).compOver
        f.top rfl) ?_)))
  simp only [Category.assoc] at ht
  exact ht

variable {n : ℕ} {e : Fin n → Fin n → H}

/-- **Framed chains have a morphism that carries the one frame to the other** when, over a map of
operations that changes names only, the lattices at the cuts of the one go to those of the
other. -/
theorem exists_push_eq_of_cuts (hc : FDComod.IsComatrix (k := k) e)
    (hadj : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)
    (f : Frame b A) (f' : Frame b B) (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hφ : f.map ≫ φ = f'.map) (hlab : ∀ i, f.label (labelMap o i) = f'.label i)
    (htop : (topNode f'.isHecke).lift o = topNode f.isHecke)
    (hcut : ∀ U' : InputSet B.operation, ∃ U : InputSet A.operation,
      (fullNode f'.isHecke U' ∅).lift o = fullNode f.isHecke U ∅ ∧
        pushLattice b.affine (g := φ.hom) (f := f.map.hom) (f' := f'.map.hom)
          (congrArg CommAlgCat.Hom.hom hφ) (f.cutLattice e U) = f'.cutLattice e U') :
    ∃ F : A ⟶ B, F.operation = o ∧ F.map = φ ∧
      ∀ hl : Function.Surjective (labelMap F.operation), f.push F hl f'.isHecke = f' := by
  have hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i) := fun i => by
    rw [f'.points_eq, f.points_eq, hlab, ← Category.assoc, ← PuncturedDiscData.testHom_comp, hφ]
  let P := (A.restrict htop.ge).compOver f.top rfl
  let top : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp (topNode f'.isHecke)))
      (B.torsor (topNode f'.isHecke)) (A.torsor ((topNode f'.isHecke).lift o)) :=
    P.lift f'.top _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ChainPoint.functionsTestHom_comp _ _
        (ChainNode.discHom A.disjoint htop.ge ≫ ChainPoint.liftDiscHom o φ hp _) rfl)).trans
      (ChainPoint.functionsTestHom_comp _ _ _
        ((congrArg (f.map ≫ ·) (Category.id_comp φ)).trans hφ))))
  have htop' : top.hom ≫ P.hom = f'.top.hom := MapOver.lift_hom_fst _ _ _ _
  have key : ∀ U' : InputSet B.operation, ∃ M : MapOver
      (functionsTestHom X (ChainPoint.liftDiscHom o φ hp (fullNode f'.isHecke U' ∅)))
      (B.torsor (fullNode f'.isHecke U' ∅)) (A.torsor ((fullNode f'.isHecke U' ∅).lift o)),
      (B.restrict (le_topNode f'.isHecke (fullNode f'.isHecke U' ∅) ∅)).hom ≫ M.hom =
        top.hom ≫ (A.restrict (ChainNode.lift_monotone o
          (le_topNode f'.isHecke (fullNode f'.isHecke U' ∅) ∅))).hom := by
    intro U'
    obtain ⟨U, hn, hU⟩ := hcut U'
    let d : (fullNode f.isHecke U ∅).disc A.points ⟶ (fullNode f'.isHecke U' ∅).disc B.points :=
      ChainNode.discHom A.disjoint hn.ge ≫ ChainPoint.liftDiscHom o φ hp _
    let dK : (topNode f.isHecke).disc A.points ⟶ (topNode f'.isHecke).disc B.points :=
      ChainNode.discHom A.disjoint htop.ge ≫ ChainPoint.liftDiscHom o φ hp _
    let Q' := (A.torsor (fullNode f.isHecke U ∅)).pullback (functionsTestHom X d)
    let a : MapOver (functionsTestHom X d) Q' (A.torsor (fullNode f.isHecke U ∅)) :=
      MapOver.ofPullback _ _
    let aK : MapOver (functionsTestHom X dK) (B.torsor (topNode f'.isHecke))
        (A.torsor (topNode f.isHecke)) :=
      top.compOver (A.restrict htop.ge) (ChainPoint.functionsTestHom_comp _ _ dK rfl)
    let ι := functionsTestHom X (ChainNode.discHom B.disjoint
      (le_topNode f'.isHecke (fullNode f'.isHecke U' ∅) ∅))
    let q' : MapOver ι (B.torsor (topNode f'.isHecke)) Q' :=
      a.lift (aK.compOver (A.restrict (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)) rfl) ι
        ((ChainPoint.functionsTestHom_comp _ _
          (d ≫ ChainNode.discHom B.disjoint
            (le_topNode f'.isHecke (fullNode f'.isHecke U' ∅) ∅)) rfl).trans
          (ChainPoint.functionsTestHom_comp _ _ _
            ((Category.id_comp _).trans (Category.comp_id (𝟙 _ ≫ φ)).symm)).symm)
    obtain ⟨Λ, hΛ⟩ := exists_isTorsorLattice b.restriction (f'.topChart_comp U') f'.top e q'
      (j := (f'.isCutDisc U').chart) (discChart_map (D := (fullNode f'.isHecke U' ∅).disc B.points)
        (f'.isCutDisc U').nonpunctured (f'.isCutDisc U').mem (f'.isCutDisc U').covers _ rfl)
    have hy : ∀ i, b.tupleAt f'.map i = algHomEquivSpec d.map.hom ≫ b.tupleAt f.map i := fun i =>
      (paramTuple_comp (x := b.tuple) (g := φ.hom) (f := f.map.hom) (f' := f'.map.hom)
        (congrArg CommAlgCat.Hom.hom hφ) i).trans
        (congrArg (fun m : A.algebra ⟶ B.algebra => algHomEquivSpec m.hom ≫ b.tupleAt f.map i)
          (Category.id_comp φ).symm)
    have hΛU : Λ = f'.cutLattice e U' := by
      refine Eq.trans (Eq.symm ?_) hU
      refine (f.isTorsorLattice_cutLattice e U).push (y := functionsTestHom X d)
        (yK := functionsTestHom X dK) (congrArg CommAlgCat.Hom.hom hφ) hc ?_ ?_ a aK ?_
        (MapOver.lift_hom_fst _ _ _ _) hΛ
      · exact discChart_natural (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem
          (f.isCutDisc U).covers (f'.isCutDisc U').nonpunctured (f'.isCutDisc U').mem
          (f'.isCutDisc U').covers d hy
      · exact puncturedChart_natural (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem
          (f.isCutDisc U).covers (f'.isCutDisc U').nonpunctured (f'.isCutDisc U').mem
          (f'.isCutDisc U').covers d hy dK rfl
      · exact (Category.assoc _ _ _).trans htop'
    obtain ⟨m, hm⟩ := IsTorsorLattice.exists_hom hc hadj
      (injective_algebraMap_discRing (D := (fullNode f'.isHecke U' ∅).disc B.points)
        (f'.isCutDisc U').nonpunctured (f'.isCutDisc U').mem (f'.isCutDisc U').covers)
      hΛ (f'.isTorsorLattice_cutLattice e U') hΛU.le
    refine ⟨(m.compOver a (Category.id_comp _)).compOver (A.restrict hn.le)
      (ChainPoint.functionsTestHom_comp _ d _
        ((Category.id_comp d.map).trans (Category.id_comp φ))), ?_⟩
    · show (B.restrict _).hom ≫ (m.hom ≫ a.hom) ≫ (A.restrict hn.le).hom = _
      rw [← Category.assoc, ← Category.assoc, hm, show q'.hom ≫ a.hom =
        (top.hom ≫ (A.restrict htop.ge).hom) ≫ (A.restrict _).hom from MapOver.lift_hom_fst _ _ _ _,
        Category.assoc, Category.assoc, A.restrict_trans, A.restrict_trans]
  choose M hM using key
  obtain ⟨F, ho, hm, hF⟩ := exists_chainHom_of_cuts f'.isHecke o φ hp top
    (fun c => M (nodeInputs c)) fun c => hM (nodeInputs c)
  refine ⟨F, ho, hm, fun hl => ext' ((congrArg (f.map ≫ ·) hm).trans hφ)
    (funext fun i => (congrArg (fun p => f.label (labelMap p i)) ho).trans (hlab i)) ?_⟩
  rw [push_top, ← htop', ← hF]
  show (_ ≫ _) ≫ _ = (_ ≫ _) ≫ (A.restrict htop.ge).hom ≫ f.top.hom
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, A.restrict_trans]

end LanglandsTheory.Hecke.Frame
