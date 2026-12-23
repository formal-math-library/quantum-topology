import Canon.Bridge.Proofs.FactorizationHomology.GridValues.ChiralValueOf
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.BoxSection
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.CellValues
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.CommonEnd
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.InteriorGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorEdges

/-!
# The chiral homology of a bordism

Composite algebras on a framed bordism formed by topological chiral homology can be described in
two ways: by its values on families of open boxes with sides in the cutting intervals of the
bordism, or by the values of the functor of chiral homology on the pieces of the bordism over
grids.  For a composite algebra and slice sections that give a cell of the Morita category the two
agree, once the maps of the cell along the last index are equivalences; a cell of
`n`-morphisms has no such maps.

Interior boxes are grids, which gives the values of the functor there, and chiral homology does
not change when interior boxes grow to boxes with sides at the ends of the intervals.

## Main results

* `Published2.Links.FactorizationHomology.isChiralHomologyOfBordism_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.Rectification
open _root_.FactorizationHomology (FrFam FrOp Grid cubeFamilies IsChiralHomologyFunctor)
open HigherBord HigherBord.PBordFrGamma
open Canon.Bordism (CutBoxes)
open Canon (MultiSimplex NerveSection)

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} (x : LevelVertex K)

/-- Interior boxes in the cutting intervals of a framed bordism. -/
abbrev Interior : Type :=
  (CutBoxes.IsInterior (k := (K : MultiSimplex n)) (I := restrictedIntervals x)).FullSubcategory

/-- The shapes of interior boxes. -/
abbrev interiorShape : Interior x ⥤ (Over (K : MultiSimplex n))ᵒᵖ :=
  (CutBoxes.IsInterior (k := (K : MultiSimplex n)) (I := restrictedIntervals x)).ι ⋙
    CutBoxes.toOver (K : MultiSimplex n) (restrictedIntervals x)

/-- The open pieces of a framed bordism over interior boxes. -/
abbrev interiorPieces : Interior x ⥤ Canon.OpenTuple (restrictedManifold x).carrier :=
  (CutBoxes.IsInterior (k := (K : MultiSimplex n)) (I := restrictedIntervals x)).ι ⋙
    CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n) (restrictedIntervals x)

/-- The open pieces over interior boxes as families of framed manifolds. -/
def interiorFamilies : SSet.uliftFunctor.{u, 0}.obj (nerve (Interior x)) ⟶ FrOp.{u} n :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap (interiorPieces x) ≫
      (Canon.DiscsAndOpens.ofOpens _).ofNerve) ≫
    Canon.DiscsAndOpens.upToFrOp.{u} (restrictedManifold x) (ContinuousLinearMap.id ℝ _)
      Function.injective_id

/-- Chains of interior boxes as chains of grids. -/
def interiorChain : SSet.uliftFunctor.{u, 0}.obj (nerve (Interior x)) ⟶
    nerve (Grid.{u} K (leftEnd x) (rightEnd x)) where
  app _ := ↾fun σ => σ.down ⋙ ofInterior (leftEnd_eq_lo x) (rightEnd_eq_hi x)
  naturality _ _ _ := rfl

/-- The pieces over interior boxes are those over grids. -/
theorem interiorChain_pieces : interiorFamilies.{u} x =
    interiorChain.{u} x ≫ nerveMap (restrictedPieces.{u} x) ≫ FrOp.ofNerve n := by
  rw [← gridChainMap_pieces.{u} x]
  rfl

/-- The shapes of interior boxes are those of grids. -/
theorem interiorChain_toOver :
    interiorChain.{u} x ≫ nerveMap Grid.toOver =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (interiorShape x)) ≫
        (HigherCat.Bridge.overChainIso K).inv :=
  rfl

variable {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n}
  {t : C ⟶ V}

/-- If a composite algebra has the values of a functor on the pieces over grids, then slice
sections reading it have those values at interior boxes, with the cells renumbered. -/
theorem areNaturallyEquivalentOver_interior [Quasicategory V] {F : FrOp.{u} n ⟶ V}
    (hF : F ≫ q = FrOp.proj n) {𝒜 : NDelta.over.{u} K ⟶ C}
    (L : NDelta.over.{u} K ⟶ (gammaSections q n).obj (1 : ℕ))
    (hL : L ≫ gammaSections.proj q n (1 : ℕ) = NDelta.overProj.{u} K)
    (hV : AreNaturallyEquivalentOver q (𝒜 ≫ t)
      (L ≫ alongToTotal q ((gammaIndex.{u} n).obj (1 : ℕ))))
    (hE : AreNaturallyEquivalentOver q
      (nerveMap (Grid.toOver : Grid.{u} K (leftEnd x) (rightEnd x) ⥤ _) ≫ 𝒜 ≫ t)
      (nerveMap (pieces x) ≫ FrOp.ofNerve n ≫ F)) :
    AreNaturallyEquivalentOver q (interiorFamilies x ≫ F)
      (cellLift (interiorShape x) L ≫ elementsToTotal q) := by
  let ν := interiorChain.{u} x
  let j := SSet.uliftFunctor.{u, 0}.map (nerveMap (interiorShape x)) ≫
    (HigherCat.Bridge.overChainIso K).inv
  obtain ⟨H₂, f₀, f₁, hH₂, hv₂⟩ := exists_transformation_pieces.{u} x F hF
  obtain ⟨hH₂', hv₂'⟩ := isInvertibleTransformation_precomp ν H₂ hH₂
  obtain ⟨H₃, g₀, g₁, hH₃, hv₃⟩ :=
    exists_transformation_alongMap (q := q) (cellIndexIso.{u} n) (j ≫ L)
  refine areNaturallyEquivalentOver_of_ends (ν ▷ _ ≫ H₂) H₃ ?_ ?_ ?_ hH₂' hH₃ fun v => ?_
  · refine (congrArg (ν ≫ ·) f₀ :).trans ?_
    rw [interiorChain_pieces]
    exact ((Category.assoc _ _ _).trans (congrArg (ν ≫ ·) (Category.assoc _ _ _))).symm
  · refine g₀.trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  · have e₁ : ι₁ ≫ ν ▷ _ ≫ H₂ = ν ≫ nerveMap (pieces.{u} x) ≫ FrOp.ofNerve n ≫ F :=
      congrArg (ν ≫ ·) f₁
    have e₂ : ν ≫ nerveMap (Grid.toOver : Grid.{u} K (leftEnd x) (rightEnd x) ⥤ _) ≫ 𝒜 ≫ t =
        j ≫ 𝒜 ≫ t := by
      rw [← Category.assoc]
      exact congrArg (· ≫ 𝒜 ≫ t) (interiorChain_toOver x)
    have h₁ := hE.precomp_of_quasicategory ν
    have h₂ := hV.precomp_of_quasicategory j
    rw [e₁, g₁.trans (Category.assoc _ _ _)]
    rw [e₂] at h₁
    exact h₁.symm_of_nerve.trans_of_nerve h₂
  · refine (congrArg (q.app (op ⦋1⦌)) (hv₂' v)).trans ((hv₂ _).trans (Eq.trans ?_ (hv₃ v).symm))
    let g := ((ν.app _ v : ComposableArrows (Grid.{u} K (leftEnd x) (rightEnd x)) 0)).obj 0
    have key : ∀ a : (DeltaN.{u} n)ᵒᵖ, a = op (DeltaN.of.{u} g.shape) →
        ComposableArrows.mk₁ ((cellIndexIso.{u} n).inv.app a) = ComposableArrows.mk₁
          (FrFam.Hom.index ((piecesIso.{u} x).hom.app g) :
            (FrFam.indexFunctor n).obj _ ⟶ (FrFam.indexFunctor n).obj _) := by
      rintro _ rfl
      refine mk₁_eq_mk₁_of_card (Nat.one_mul _) _ _ fun i => ?_
      exact (congrArg (Option.map (Fin.cast (Nat.one_mul _)))
        (cellIndexIso_inv_app_apply (op (DeltaN.of.{u} g.shape)) i)).trans rfl
    refine (key _ ?_).symm
    exact congrArg (fun k : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0 => k.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) (j.app (op ⦋0⦌) v) :)

/-- Slice sections with the values of a functor of chiral homology at interior boxes come from a
section equivalent there to the section of the functor. -/
theorem isEquivalentTo_interior {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsGood q)
    {F : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
    {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)
    (s : NerveSection (nerveMap (Over.forget (K : MultiSimplex n)).op)
      (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
    (L : NDelta.over.{u + 1} K ⟶ (gammaSections q n).obj (1 : ℕ))
    (hs : AreNaturallyEquivalentOver
      (HigherCat.Bridge.diagramBase
        (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
        ((gammaDiagramsIso hq.isSymmetricMonoidal n).inv.app (1 : ℕ)))
      ((HigherCat.Bridge.overChainIso K).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1))
    (h : AreNaturallyEquivalentOver q (interiorFamilies x ≫ F)
      (cellLift (interiorShape x) L ≫ elementsToTotal q)) :
    ((Canon.DiscsAndOpens.sectionOfFrOpLift (restrictedManifold x) (ContinuousLinearMap.id ℝ _)
        Function.injective_id hF hl).pullback (nerveMap (interiorPieces x) ≫
          (Canon.DiscsAndOpens.ofOpens _).ofNerve)).IsEquivalentTo fun {m} c =>
      ((symmetricMonoidal hq.isSymmetricMonoidal).diagram.map (Canon.SegalGamma.oneSmash _)).app m
        (s.app (m := m) (c ⋙ interiorShape x)) := by
  have hb : (nerveMap (interiorPieces x) ≫ (Canon.DiscsAndOpens.ofOpens _).ofNerve) ≫
      (Canon.DiscsAndOpens.toGamma (restrictedManifold x)).toNerve =
        nerveMap (boxCells (interiorShape x)) :=
    congrArg (nerveMap (CutBoxes.IsInterior (k := (K : MultiSimplex n))
      (I := restrictedIntervals x)).ι ≫ ·)
        (Canon.DiscsAndOpens.pieces_ofOpens_toNerve (restrictedManifold x) _ _)
  have hp : interiorFamilies x ≫ FrOp.proj n =
      SSet.uliftFunctor.map (nerveMap (boxCells (interiorShape x))) ≫ segalNerve := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Canon.DiscsAndOpens.upToFrOp_proj (restrictedManifold x) (ContinuousLinearMap.id ℝ _)
        Function.injective_id)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ segalNerve) ?_)
    exact (Functor.map_comp _ _ _).symm.trans (congrArg SSet.uliftFunctor.{u + 1, 0}.map hb)
  have h₁ := isEquivalentTo_of_cellSection hq.isSymmetricMonoidal s (interiorShape x) L hs
    (interiorFamilies x ≫ Fl) (Canon.lift_comp_base hF hl hp)
    ((Canon.lift_comp_total hl (interiorFamilies x)).symm ▸ h)
  exact h₁.congr hb.symm (fun {m} σ => valueAtLast_heq (G := straighten q)
    ((elementsToRelativeNerve q).app m ((interiorFamilies x ≫ Fl).app m (upSimplex σ))) _ _)
    (fun {m} σ => HEq.rfl)

/-- If the values of topological chiral homology at the open pieces over interior boxes are those
of a section over the maps into the index of a bordism, then so are those over all boxes. -/
theorem exists_isEquivalentTo_pieces {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsGood q)
    {D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal)}
    (s : NerveSection (nerveMap (Over.forget (K : MultiSimplex n)).op)
      (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
    {G : NerveSection (Canon.DiscsAndOpens.toGamma (restrictedManifold x)).toNerve
      (symmetricMonoidal hq.isSymmetricMonoidal).diagram}
    (hG : D.IsChiralHomologyExtension (restrictedManifold x) G)
    (h : (G.pullback (nerveMap (interiorPieces x) ≫
      (Canon.DiscsAndOpens.ofOpens _).ofNerve)).IsEquivalentTo fun {m} c =>
        ((symmetricMonoidal hq.isSymmetricMonoidal).diagram.map (Canon.SegalGamma.oneSmash _)).app m
          (s.app (m := m) (c ⋙ interiorShape x))) :
    ∃ H : NerveSection (Canon.DiscsAndOpens.toGamma (restrictedManifold x)).toNerve
        (symmetricMonoidal hq.isSymmetricMonoidal).diagram,
      D.IsChiralHomologyExtension (restrictedManifold x) H ∧
      (H.pullback (nerveMap (CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n)
        (restrictedIntervals x)) ≫ (Canon.DiscsAndOpens.ofOpens _).ofNerve)).IsEquivalentTo
        fun {m} c => ((symmetricMonoidal hq.isSymmetricMonoidal).diagram.map
          (Canon.SegalGamma.oneSmash _)).app m (s.app (m := m)
            (c ⋙ CutBoxes.toOver (K : MultiSimplex n) (restrictedIntervals x))) := by
  obtain ⟨Φ, hr, hc⟩ := Canon.DiscsAndFamilies.exists_universalExtension hq.isGood_straighten D
  have hF := (symmetricMonoidal hq.isSymmetricMonoidal).isQuasicategory
  refine ⟨Canon.DiscsAndOpens.restrictSection Φ.toNerveSection (restrictedManifold x),
    Canon.DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder hr hc _, ?_⟩
  refine CutBoxes.isEquivalentTo_pieces_of_interior (fun f hf => ?_) ?_
  · exact CutBoxes.isEquivalenceEdge_restrictSection_pieces
      (b := (((framedComparison n).app (1 : ℕ)).app (op K)).app (op ⦋0⦌) x) Φ.toNerveSection
      (fun φ _ => Canon.DiscsAndFamilies.invertsTupleMap_of_isWeakEquivalence hc φ) f hf
  · exact (((Canon.DiscsAndOpens.isEquivalentTo_restrictSection hr hc hG).symm hF).pullback
      _).trans hF h

/-- Let a composite algebra be read by slice sections that give a cell of the Morita category. The
cell is the chiral homology of a framed bordism exactly when the algebra is formed by the values
of the functor of chiral homology on the pieces of the bordism and the maps of the cell along the
last index are equivalences. -/
theorem isChiralHomologyOfBordism_iff {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ V} (hq : IsGood q) (ht : IsCutPullback q p t)
    {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V} {F : FrOp.{u + 1} n ⟶ V}
    (hF : IsSymMonFunctor (FrOp.proj n) q F ∧
      ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
        F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
          IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁)
    (hA : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸)
    {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)
    {D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal)}
    (hext : ∀ {N : ℕ} (M : Canon.FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
      D.IsChiralHomologyExtension M (Canon.DiscsAndOpens.sectionOfFrOpLift M
        (ContinuousLinearMap.id ℝ _) Function.injective_id hF.1 hl))
    (K : Fin (n + 1) → SimplexCategory)
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌)
    (c : (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj
      (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
    (𝒜 : NDelta.over.{u + 1} ((HigherCat.initFunctor n).obj K) ⟶ C)
    (L : NDelta.over.{u + 1} ((HigherCat.initFunctor n).obj K) ⟶ (gammaSections q n).obj (1 : ℕ))
    (hcomp : DeltaAlg.IsComposite p ((HigherCat.initFunctor n).obj K) 𝒜)
    (hL : L ≫ gammaSections.proj q n (1 : ℕ) =
      NDelta.overProj.{u + 1} ((HigherCat.initFunctor n).obj K))
    (hV : AreNaturallyEquivalentOver q (𝒜 ≫ t)
      (L ≫ alongToTotal q ((gammaIndex.{u + 1} n).obj (1 : ℕ))))
    (hS : AreNaturallyEquivalentOver
      (HigherCat.Bridge.diagramBase
        (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
        ((gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1)))
      ((HigherCat.Bridge.overChainIso ((HigherCat.initFunctor n).obj K)).hom ≫
        (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1)) :
    D.IsChiralHomologyOfBordism K
      ((((framedComparison n).app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app
        (op ⦋0⦌) x) c ↔
    IsChiralHomologyBimodule (K := fun d => K d.castSucc) q p t 𝔸 F n x 𝒜 ∧
      InvertsParameter (Canon.BimoduleFamily.ofCell c) := by
  have hQ := (symmetricMonoidal hq.isSymmetricMonoidal).isQuasicategory
  refine ⟨fun h => ⟨isChiralValue_of_isChiralHomologyOfBordism hq ht hF hA hl hext K x c 𝒜 L h hcomp
    hL hV hS, ?_⟩, fun ⟨hB, hc⟩ => ?_⟩
  · obtain ⟨H, -, h⟩ := h
    let r : NerveSection (nerveMap (boxCells (CutBoxes.toOver ((MultiSimplex.firstIndices n).obj K)
        (restrictedIntervals x)))) (symmetricMonoidal hq.isSymmetricMonoidal).diagram :=
      NerveSection.pullback H (nerveMap (CutBoxes.pieces (restrictedManifold x) _ _) ≫
        (Canon.DiscsAndOpens.ofOpens _).ofNerve)
    exact (forall_invertsPair_boxSection_iff (restrictedIntervals x) _).1
      (invertsPair_of_isEquivalentTo hQ (r := r) h)
  · have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) :=
      hq.isSymmetricMonoidal.isCoCartesianFibration.1
    have : SSet.Quasicategory V :=
      SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
    rw [show (gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1) =
      (gammaDiagramsIso hq.isSymmetricMonoidal n).inv.app (1 : ℕ) from Category.comp_id _] at hS
    obtain ⟨H, hH, h⟩ := exists_isEquivalentTo_pieces x hq (c.1.atVertex 0 0) (hext _)
      (isEquivalentTo_interior x hq hF.1 hl (c.1.atVertex 0 0) L hS
        (areNaturallyEquivalentOver_interior x hF.1.1 L hL hV hB.2.2.2.2))
    refine ⟨H, hH, ?_⟩
    have h₁ := isEquivalentTo_of_invertsPair
      (boxSection (restrictedIntervals x) (Canon.BimoduleFamily.ofCell c))
      ((forall_invertsPair_boxSection_iff (restrictedIntervals x) _).2 hc)
    exact (h.pullback (CartesianMonoidalCategory.fst _ _)).trans hQ h₁

end Published2.Links.FactorizationHomology
