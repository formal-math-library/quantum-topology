import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.LittleDiscs
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.LittleDiscsInert
import Canon.Lemmas.Links3.Proofs.InfinityCat.CoCartesianUniverse
import Canon.Lemmas.Links3.Proofs.InfinityCat.NerveSections
import Canon.Lemmas.Links3.Proofs.Quasicategory.RelativeNerveProjection
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra

/-!
# Algebras over little discs

The proofs take an algebra over little discs in a symmetric monoidal infinity-category, given by a
diagram on finite pointed sets, to be a section of the diagram over little discs that sends every
edge over an inert map to an equivalence.  Officially it is a map of `∞`-operads to the relative
nerve of the diagram, and the algebras are the vertices of a simplicial set.  All edges of little
discs over inert maps are coCartesian, so the two notions agree.

## Main definitions

* `Published3.Links.DiscAlgebras.discsProj`: little discs over finite pointed sets.
* `Published3.Links.DiscAlgebras.diagramProj`: the relative nerve over finite pointed sets.
* `Published3.Links.DiscAlgebras.vertexEquiv`: the algebras correspond.

## Main results

* `Published3.Links.DiscAlgebras.nerveIso_hom_comp_littleDiscsProj`: the `∞`-operad of little discs
  is the official one.
* `Published3.Links.DiscAlgebras.isInertEdgeOver_discsProj_iff`: its inert edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Rectification
open Canon (DiscAlgebra SegalGamma SymmetricMonoidalQuasicategory)
open Published3.Links.NerveSection (smallDiagram mapEquiv lastValue_mapEquiv)

noncomputable section

namespace Published3.Links.DiscAlgebras

variable {n : ℕ}

/-- The nerve of the finite pointed sets of the proofs is the official one. -/
def pointedIso : SSet.uliftFunctor.{u, 0}.obj (nerve SegalGamma) ≅ NFin.{u} where
  hom := segalNerve
  inv := { app := fun _ => ↾fun c => ⟨c ⋙ FinPtd.toSegal⟩ }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- An isomorphism of the base does not change the coCartesian edges. -/
theorem isCoCartesianEdge_comp_iso_iff {X S T : SSet.{u}} (p : X ⟶ S) (i : S ≅ T) (e : X _⦋1⦌) :
    IsCoCartesianEdge (p ≫ i.hom) e ↔ IsCoCartesianEdge p e :=
  ⟨IsCoCartesianEdge.of_isPullback (t := 𝟙 X) (g := i.hom)
      (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩),
    IsCoCartesianEdge.of_isPullback (t := 𝟙 X) (g := i.inv)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)⟩

/-- An edge of little discs over an inert map is coCartesian. -/
theorem isCoCartesianEdge_toGamma {e : (Canon.LittleDiscs.nerve n) _⦋1⦌}
    (he : SegalGamma.IsInert (Canon.NerveSection.chain (Canon.LittleDiscs.toGamma n) e).hom) :
    IsCoCartesianEdge (Canon.LittleDiscs.toGamma n) e := by
  refine (CoCartesianUniverse.isCoCartesianEdge_uliftFunctor_map_iff.{1} _ e).1 ?_
  refine IsCoCartesianEdge.of_isPullback (p := littleDiscsProj n)
    (t := (DiscOperators.nerveIso n).hom) (g := DiscOperators.gammaIso.hom)
    (IsPullback.of_horiz_isIso ⟨DiscOperators.nerveIso_hom_comp_littleDiscsProj_eq_toGamma⟩) ?_
  have h : (littleDiscsProj n).app (op ⦋1⦌) ((DiscOperators.nerveIso n).hom.app (op ⦋1⦌) ⟨e⟩) =
      DiscOperators.gammaIso.hom.app (op ⦋1⦌) ⟨(Canon.LittleDiscs.toGamma n).app (op ⦋1⦌) e⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (DiscOperators.nerveIso_hom_comp_littleDiscsProj_eq_toGamma (n := n)) (op ⦋1⦌)) ⟨e⟩
  refine ((LittleDiscsInert.isInertEdgeOver_iff _).2 ?_).2
  rw [h]
  exact he

variable (n) in
/-- The structure map of little discs to the nerve of finite pointed sets, in the universe `u`. -/
def discsProj : SSet.uliftFunctor.{u, 0}.obj (Canon.LittleDiscs.nerve n) ⟶ NFin.{u} :=
  SSet.uliftFunctor.map (Canon.LittleDiscs.toGamma n) ≫ pointedIso.hom

/-- In the universe of the official `∞`-operad of little discs this is its structure map. -/
theorem nerveIso_hom_comp_littleDiscsProj :
    (DiscOperators.nerveIso n).hom ≫ littleDiscsProj n = discsProj.{1} n :=
  DiscOperators.nerveIso_hom_comp_littleDiscsProj_eq_toGamma

/-- An edge of little discs is inert exactly when it lies over an inert map. -/
theorem isInertEdgeOver_discsProj_iff (e : (Canon.LittleDiscs.nerve n) _⦋1⦌) :
    IsInertEdgeOver (discsProj.{u} n) ⟨e⟩ ↔
      SegalGamma.IsInert (Canon.NerveSection.chain (Canon.LittleDiscs.toGamma n) e).hom :=
  ⟨fun h => h.1, fun h => ⟨h, (isCoCartesianEdge_comp_iso_iff _ _ _).2
    ((CoCartesianUniverse.isCoCartesianEdge_uliftFunctor_map_iff.{u} _ e).2
      (isCoCartesianEdge_toGamma h))⟩⟩

/-- The nerve of finite pointed sets lifted to the universe `u` is the official one. -/
def smallPointedIso : nerve (AsSmall.{u} SegalGamma) ≅ NFin.{u} :=
  RelativeNerveProjection.nerveIso SegalGamma ≪≫ pointedIso

variable (F : SegalGamma ⥤ SSet.{u})

/-- The official relative nerve of a diagram on finite pointed sets, over their nerve. -/
def diagramProj : Export.relativeNerve (smallDiagram F) ⟶ NFin.{u} :=
  Export.relativeNerve.proj (smallDiagram F) ≫ smallPointedIso.hom

variable {F} {X : SSet.{0}} {p : X ⟶ nerve SegalGamma}

/-- Maps over the chains of finite pointed sets are maps over their official nerve. -/
theorem comp_diagramProj_iff
    (σ : SSet.uliftFunctor.{u, 0}.obj X ⟶ Export.relativeNerve (smallDiagram F)) :
    σ ≫ diagramProj F = SSet.uliftFunctor.map p ≫ pointedIso.hom ↔
      σ ≫ Export.relativeNerve.proj (smallDiagram F) = NerveSection.liftedChains p := by
  rw [diagramProj, ← Category.assoc, show SSet.uliftFunctor.map p ≫ pointedIso.hom =
    NerveSection.liftedChains p ≫ smallPointedIso.hom from rfl, cancel_mono]

variable (hF : ∀ X, Quasicategory (F.obj X))
include hF

/-- The map of a section sends an edge to a coCartesian edge exactly when the value of the section
there is an equivalence. -/
theorem isCoCartesianEdge_mapEquiv_iff (s : Canon.NerveSection p F) (e : X _⦋1⦌) :
    IsCoCartesianEdge (diagramProj F) ((mapEquiv s).1.app _ ⟨e⟩) ↔
      IsEquivalenceEdge_o (Edge.mk' (s.app e)) := by
  refine (isCoCartesianEdge_comp_iso_iff _ _ _).trans ?_
  have h := (Monadicity.lastValue_rfl (show Export.RelativeNerveSimplex (smallDiagram F) ⦋1⦌ from
    (mapEquiv s).1.app _ ⟨e⟩)).trans (lastValue_mapEquiv s e)
  have h' : (F.obj _).IsInvertibleEdge (Monadicity.lastValue
      (show Export.RelativeNerveSimplex (smallDiagram F) ⦋1⦌ from (mapEquiv s).1.app _ ⟨e⟩) rfl) ↔
      IsEquivalenceEdge_o (Edge.mk' (s.app e)) := iff_of_eq (congrArg _ h)
  exact ⟨fun he => h'.1 (Monadicity.isInvertibleEdge_lastValue (fun _ => hF _) he rfl),
    fun he => Monadicity.isCoCartesianEdge_proj (fun _ => hF _) _ (h'.2 he)⟩

omit hF

/-- The maps of `∞`-operads are the vertices of the simplicial set of algebras. -/
def operadVertexEquiv {O P : SSet.{u}} (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u}) :
    {A : O ⟶ P // IsOperadMap p q A} ≃ (operadAlgebras p q : SSet.{u}) _⦋0⦌ :=
  (homVertexEquiv O P).subtypeEquiv fun A => by
    have hA : IsOperadMap p q ((homVertexEquiv O P).symm (homVertexEquiv O P A)) ↔
        IsOperadMap p q A := by rw [Equiv.symm_apply_apply]
    exact ⟨fun h => ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv O _) h.1),
      (vertex_mem_fullSubcomplex_iff _).2 (hA.2 h)⟩,
      fun h => hA.1 ((vertex_mem_fullSubcomplex_iff _).1 h.2)⟩

/-- The map of a section over little discs is an algebra exactly when the section is one. -/
theorem isOperadMap_mapEquiv_iff (S : SymmetricMonoidalQuasicategory.{u})
    (s : Canon.NerveSection (Canon.LittleDiscs.toGamma n) S.diagram) :
    IsOperadMap (discsProj n) (diagramProj S.diagram) (mapEquiv s).1 ↔
      ∀ e : (Canon.LittleDiscs.nerve n) _⦋1⦌,
        SegalGamma.IsInert (Canon.NerveSection.chain (Canon.LittleDiscs.toGamma n) e).hom →
          IsEquivalenceEdge_o (Edge.mk' (s.app e)) := by
  have hs : (mapEquiv s).1 ≫ diagramProj S.diagram = discsProj n :=
    (comp_diagramProj_iff _).2 (mapEquiv s).2
  exact ⟨fun h e he => (isCoCartesianEdge_mapEquiv_iff S.isQuasicategory s e).1
      (h.2 ⟨e⟩ ((isInertEdgeOver_discsProj_iff e).2 he)).2,
    fun h => ⟨hs, fun ⟨e⟩ he =>
      ⟨(congrArg (fun σ => NFin.IsInertEdge (σ.app (op ⦋1⦌) ⟨e⟩)) hs).mpr he.1,
        (isCoCartesianEdge_mapEquiv_iff S.isQuasicategory s e).2
          (h e ((isInertEdgeOver_discsProj_iff e).1 he))⟩⟩⟩

/-- Algebras over little discs are maps of `∞`-operads. -/
def operadMapEquiv (S : SymmetricMonoidalQuasicategory.{u}) : DiscAlgebra n S ≃
    {A // IsOperadMap (discsProj n) (diagramProj S.diagram) A} where
  toFun A := ⟨(mapEquiv A.toSection).1, (isOperadMap_mapEquiv_iff S _).2 A.inert⟩
  invFun A := ⟨mapEquiv.symm ⟨A.1, (comp_diagramProj_iff _).1 A.2.1⟩,
    (isOperadMap_mapEquiv_iff S _).1 (by rw [Equiv.apply_symm_apply]; exact A.2)⟩
  left_inv A := by simp
  right_inv A := by simp

/-- **Algebras over little discs** in a symmetric monoidal infinity-category, given by a diagram on
finite pointed sets, are the algebras over the `∞`-operad of little discs in the relative nerve of
the diagram. -/
def vertexEquiv (S : SymmetricMonoidalQuasicategory.{u}) : DiscAlgebra n S ≃
    (operadAlgebras (discsProj n) (diagramProj S.diagram) : SSet.{u}) _⦋0⦌ :=
  (operadMapEquiv S).trans (operadVertexEquiv _ _)

end Published3.Links.DiscAlgebras
