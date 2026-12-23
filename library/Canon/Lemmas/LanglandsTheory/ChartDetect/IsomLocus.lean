import Canon.Lemmas.LanglandsTheory.ChartDetect.FrameMaps

/-!
# Isomorphisms of two pullbacks of a point form a closed locus

Let the end bundle of a point `A` of the Grassmannian have a section and let a map `g` of algebras
carry the points of `A` to those of a point `Q`.  The pushes of `A` and `Q` to one algebra, along
maps that agree after `g`, have chains related by a morphism that respects the trivialisations
exactly when finitely many parameters of `Q` vanish: those for the extension of the section.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Theorem 3.1.3.

## Main results

* `LanglandsTheory.FrameMaps.exists_finset_exists_chainHom`: the parameters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory.FrameMaps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

section Proper

variable [IsProper X.hom] {A B C : RootedGrassmannianPoint k H X n}

/-- A map of algebras carrying the points to the points is a map of discs off the points. -/
theorem exists_offDiscHom (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) :
    ∃ d : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points,
      d.map = g := by
  obtain ⟨-, -, e⟩ := lift_nodes_of_eqToHom
    (f := eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (A.operation_eq.trans B.operation_eq.symm) rfl A.isHecke B.isHecke
  exact ⟨ChainNode.discHom A.point.chain.disjoint e.ge ≫
    ChainPoint.liftDiscHom _ g hp (endOff B), Category.id_comp g⟩

/-- The points of `C` come from those of `B` along the second map of two equal composites. -/
theorem points_eq_of_comp {D : RootedGrassmannianPoint k H X n}
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (μ : A.point.chain.algebra ⟶ C.point.chain.algebra)
    (χ : B.point.chain.algebra ⟶ D.point.chain.algebra)
    (g' : C.point.chain.algebra ⟶ D.point.chain.algebra) (h : g ≫ χ = μ ≫ g')
    (hg : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hμ : ∀ i, C.point.chain.points i = testHom μ ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans C.operation_eq.symm)) i))
    (hχ : ∀ i, D.point.chain.points i = testHom χ ≫ B.point.chain.points
      (labelMap (eqToHom (B.operation_eq.trans D.operation_eq.symm)) i))
    (i : Label D.point.chain.operation) :
    D.point.chain.points i = testHom g' ≫ C.point.chain.points
      (labelMap (eqToHom (C.operation_eq.trans D.operation_eq.symm)) i) := by
  rw [hχ, hg, hμ, ← Category.assoc, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
    ← PuncturedDiscData.testHom_comp, h]
  refine congrArg (fun j => testHom (μ ≫ g') ≫ A.point.chain.points j) ?_
  rw [← labelMap_comp, ← labelMap_comp, eqToHom_trans, eqToHom_trans]

/-- The image of a section of the end bundle, read off the points. -/
theorem sectionAt_nodePush (f : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (s : ChainMoves.Disc A.point.chain (endAround A) ⟶ (A.point.chain.torsor (endAround A)).tot)
    (hs : s ≫ (A.point.chain.torsor (endAround A)).proj = 𝟙 _)
    (t : ChainMoves.Disc B.point.chain (endAround B) ⟶ (B.point.chain.torsor (endAround B)).tot)
    (ht : t ≫ (B.point.chain.torsor (endAround B)).proj = 𝟙 _)
    (hts : t ≫ (UnitLocus.nodePush f (le_lift f ho).2.1).hom =
      functionsTestHom X (UnitLocus.nodeDiscHom f (le_lift f ho).2.1) ≫ s) :
    ChainMoves.sectionAt (endAround_le_endOff B) t ht ≫
        (UnitLocus.nodePush f (le_lift f ho).2.2).hom =
      functionsTestHom X (UnitLocus.nodeDiscHom f (le_lift f ho).2.2) ≫
        ChainMoves.sectionAt (endAround_le_endOff A) s hs := by
  let hA := endAround_le_endOff A
  let hB := endAround_le_endOff B
  let hl₁ := (le_lift f ho).2.1
  let hl := (le_lift f ho).2.2
  apply (A.point.chain.restrict hA).isPullback.hom_ext
  · rw [Category.assoc, ← UnitLocus.restrict_nodePush f hA hB hl₁ hl, ← Category.assoc,
      ChainMoves.sectionAt_restrict, Category.assoc, hts, Category.assoc,
      ChainMoves.sectionAt_restrict, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s) ?_
    rw [ChainPoint.functionsTestHom_comp (UnitLocus.nodeDiscHom f hl₁)
      (ChainNode.discHom B.point.chain.disjoint hB)
      (UnitLocus.nodeDiscHom f hl₁ ≫ ChainNode.discHom B.point.chain.disjoint hB) rfl]
    exact (ChainPoint.functionsTestHom_comp _ _ _
      ((Category.id_comp f.map).trans (Category.comp_id f.map).symm)).symm
  · rw [Category.assoc, (UnitLocus.nodePush f hl).isPullback.w, ← Category.assoc,
      ChainMoves.sectionAt_proj, Category.id_comp, Category.assoc, ChainMoves.sectionAt_proj,
      Category.comp_id]

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (A Q : RootedGrassmannianPoint k H X n)

/-- **Isomorphisms of pullbacks are cut out by finitely many parameters.** -/
theorem exists_finset_exists_chainHom (g : A.point.chain.algebra ⟶ Q.point.chain.algebra)
    (hp : ∀ i, Q.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans Q.operation_eq.symm)) i))
    (s : ChainMoves.Disc A.point.chain (endAround A) ⟶ (A.point.chain.torsor (endAround A)).tot)
    (hs : s ≫ (A.point.chain.torsor (endAround A)).proj = 𝟙 _) :
    ∃ T : Finset Q.point.chain.algebra, ∀ (A' B : RootedGrassmannianPoint k H X n)
      (μ : ChainPoint.Hom A.point.chain A'.point.chain)
      (hoμ : μ.operation = eqToHom (A.operation_eq.trans A'.operation_eq.symm))
      (_ : RespectsFrames μ hoμ) (χ : ChainPoint.Hom Q.point.chain B.point.chain)
      (hoχ : χ.operation = eqToHom (Q.operation_eq.trans B.operation_eq.symm))
      (_ : RespectsFrames χ hoχ) (g' : A'.point.chain.algebra ⟶ B.point.chain.algebra),
      g ≫ χ.map = μ.map ≫ g' →
        ((∃ f : ChainPoint.Hom A'.point.chain B.point.chain, f.map = g' ∧
          ∃ ho : f.operation = eqToHom (A'.operation_eq.trans B.operation_eq.symm),
            RespectsFrames f ho) ↔ ∀ t ∈ T, χ.map.hom t = 0) := by
  obtain ⟨d, hd⟩ := exists_offDiscHom g hp
  obtain ⟨θ, hθ⟩ := exists_isFrameMap (A := A) (B := Q) d
  let hA₁ := endAround_le_endOff A
  let σ := θ.isPullback.lift (functionsTestHom X d ≫ ChainMoves.sectionAt hA₁ s hs) (𝟙 _)
    (by rw [Category.assoc, ChainMoves.sectionAt_proj, Category.comp_id, Category.id_comp])
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_sectionExtends Q.point.chain (le_refl (endOff Q))
    (endAround_le_endOff Q) rfl rfl rfl σ (IsPullback.lift_snd _ _ _ _)
  refine ⟨T, fun A' B μ hoμ hμ χ hoχ hχ g' hg => ?_⟩
  obtain ⟨-, hl₁, hl⟩ := le_lift χ hoχ
  obtain ⟨-, hk₁, hk⟩ := le_lift μ hoμ
  obtain ⟨-, -, -, hsub⟩ := UnitLocus.le_lift_eqToHom _ hoχ Q.isHecke B.isHecke
  let s' := (UnitLocus.nodePush μ hk₁).isPullback.lift
    (functionsTestHom X (UnitLocus.nodeDiscHom μ hk₁) ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  let σB := (UnitLocus.nodePush χ hl).isPullback.lift
    (functionsTestHom X (UnitLocus.nodeDiscHom χ hl) ≫ σ) (𝟙 _)
    (by rw [Category.assoc, IsPullback.lift_snd, Category.comp_id, Category.id_comp])
  refine (exists_chainHom_iff_sectionExtends g'
    (points_eq_of_comp g μ.map χ.map g' hg hp
      (fun i => hoμ ▸ μ.points_eq i) (fun i => hoχ ▸ χ.points_eq i))
    s' (IsPullback.lift_snd _ _ _ _) σB (IsPullback.lift_snd _ _ _ _) fun d' θ' hd' hθ' => ?_).trans
    (hT B.point.chain χ (le_refl (endOff B)) (endAround_le_endOff B) hl hl₁ hl rfl rfl rfl hsub σB
      (IsPullback.lift_snd _ _ _ _) (IsPullback.lift_fst _ _ _ _))
  apply (UnitLocus.nodePush μ hk).isPullback.hom_ext
  · have e := IsFrameMap.hom_eq ((isFrameMap_nodePush hμ).comp hθ')
      (hθ.comp (isFrameMap_nodePush hχ))
      (show μ.map ≫ d'.map = d.map ≫ χ.map by rw [hd', hd, hg])
    replace e : θ'.hom ≫ (UnitLocus.nodePush μ hk).hom =
      (UnitLocus.nodePush χ hl).hom ≫ θ.hom := e
    rw [Category.assoc, e, ← Category.assoc, IsPullback.lift_fst, Category.assoc,
      IsPullback.lift_fst, Category.assoc,
      sectionAt_nodePush μ hoμ s hs s' _ (IsPullback.lift_fst _ _ _ _), ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ ChainMoves.sectionAt hA₁ s hs) ?_
    rw [ChainPoint.functionsTestHom_comp d (UnitLocus.nodeDiscHom χ hl)
      (d ≫ UnitLocus.nodeDiscHom χ hl) rfl]
    exact (ChainPoint.functionsTestHom_comp _ _ _
      (show μ.map ≫ d'.map = d.map ≫ χ.map by rw [hd', hd, hg])).symm
  · rw [Category.assoc, θ'.isPullback.w, ← Category.assoc, IsPullback.lift_snd, Category.id_comp,
      Category.assoc, ChainMoves.sectionAt_proj, Category.comp_id]

end LanglandsTheory.FrameMaps
