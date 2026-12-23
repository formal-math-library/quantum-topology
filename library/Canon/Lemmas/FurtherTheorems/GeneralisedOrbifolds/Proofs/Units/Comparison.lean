/-
The maps of a theory depend only on what a strict model shows.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ErasedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ErasedValue

/-!
# What a strict model shows

Let `F : V ⥤ C` be a ribbon equivalence from a strict modular category in which the unit has no
factors.  A decorated cobordism coloured by the triples of `F` has an image coloured by `C` and one
coloured by `V`.  From the latter the ribbons of trivial colour can be erased.  If this gives two
cobordisms one map, then so does the image in `C`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.visibleMarks`, `visible`: what is left in `V`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.map_snd_eq_of_visible`: the comparison.
-/

open CategoryTheory DefectTQFT DefectTQFT.RT DGGPR MonoidalCategory Set
open DefectTQFT.RT.Recolour (mark marks_empty surfaceWith)
open LatticeConjectures.Skein (IsStrictOnObjects mapFigure)
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue (HasPrimeUnit)

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type (v + 1)} [Category.{v} V] [MonoidalCategory V]
  {C : Type u} [Category.{v} C] {F : V ⥤ C}

/-- The marked points that are visible in `V`. -/
def visibleMarks (S : DecoratedSurface (IsoGraph F)) : Set (MarkedPoint V S.surface) :=
  {p ∈ mark IsoGraph.fst '' S.marks | p.colour ≠ 𝟙_ V}

/-- No marked point of the empty surface is visible. -/
theorem visibleMarks_empty :
    (DecoratedSurface.empty : DecoratedSurface V).marks =
      visibleMarks (DecoratedSurface.empty : DecoratedSurface (IsoGraph F)) :=
  (eq_empty_of_forall_notMem fun _ h => (marks_empty IsoGraph.fst).ge h.1).symm

variable [MonoidalCategory C] [BraidedCategory V] [RigidCategory V] [IsStrict V] [HasPrimeUnit V]
  [BraidedCategory C] [RigidCategory C] [F.Braided] {S S' S'' : DecoratedSurface (IsoGraph F)}
  {A : Set (MarkedPoint V S.surface)} {A' : Set (MarkedPoint V S'.surface)}
  {A'' : Set (MarkedPoint V S''.surface)}

omit [IsStrict V] [HasPrimeUnit V] in
/-- The first objects of triples carry products, the unit and duals. -/
theorem isStrictOnObjects_fst : IsStrictOnObjects (IsoGraph.fst : IsoGraph F ⥤ V) :=
  (IsoGraph.isRecolouring_fst (Iso.refl _)).toIsStrictOnObjects

/-- What is visible in `V` of a cobordism coloured by triples. -/
def visible (M : DecoratedCobordism S S') (hA : A = visibleMarks S) (hA' : A' = visibleMarks S') :
    DecoratedCobordism (eraseSurface (surfaceWith IsoGraph.fst S _ rfl) A hA)
      (eraseSurface (surfaceWith IsoGraph.fst S' _ rfl) A' hA') :=
  eraseCobordism hA hA' (Recolour.cobordism isStrictOnObjects_fst M rfl rfl)

/-- The figure of what is visible. -/
theorem figure_visible (M : DecoratedCobordism S S') (hA : A = visibleMarks S)
    (hA' : A' = visibleMarks S') :
    (visible M hA hA').graph.figure = eraseFigure (mapFigure IsoGraph.fst M.graph.figure) :=
  (figure_eraseGraph (S := surfaceWith IsoGraph.fst S _ rfl)
    (S' := surfaceWith IsoGraph.fst S' _ rfl) (A := A) (A' := A') hA hA'
      (Recolour.graph isStrictOnObjects_fst M.graph rfl rfl)).trans
    (congrArg eraseFigure (Recolour.figure_graph isStrictOnObjects_fst M.graph))

/-- What is visible of a composite. -/
theorem isGluing_visible {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) (hA : A = visibleMarks S)
    (hA' : A' = visibleMarks S') (hA'' : A'' = visibleMarks S'') :
    (visible M₁ hA hA').IsGluing (visible M₂ hA' hA'') (visible X hA hA'') :=
  isGluing_erase hA hA' hA'' (Recolour.isGluing _ h)

section Theories

variable {k : Type v} [Field k] [IsAlgClosed k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] [Preadditive C] [Linear k C] [F.Additive]
  [F.Linear k] [F.IsEquivalence] {θV : 𝟭 V ≅ 𝟭 V} {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (hθV : TensorCat.IsModular k θV) (hr : r ^ 2 = TensorCat.premodularDim k θV)
  (h : TensorCat.PreservesTwist F θV θ) (ZV : RTTheory k θV r) (Z : RTTheory k θ r)

include hθV hr

/-- The number of a closed cobordism is that of what is visible. -/
theorem closedValue_visible
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) :
    ZV.unit.hom ≫ ZV.map (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
        (visible X visibleMarks_empty visibleMarks_empty) ≫ ZV.unit.inv =
      Z.unit.hom ≫ Z.map (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
        (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects X
          (marks_empty _) (marks_empty _)) ≫ Z.unit.inv := by
  let R₁ : IsStrictOnObjects (IsoGraph.fst : IsoGraph F ⥤ V) := isStrictOnObjects_fst
  have e := closedValue_fst_snd hθV hr h ZV Z X
  rw [Recolour.pullε_pullMap, Recolour.pullε_pullMap] at e
  refine Eq.trans (congrArg (fun f => ZV.unit.hom ≫ f ≫ ZV.unit.inv) ?_) e
  exact closed_map_eq_of_eraseFigure hθV hr ZV
    (Recolour.cobordism R₁ X (marks_empty _) (marks_empty _)) _ ((figure_visible X _ _).trans
      (congrArg eraseFigure (Recolour.figure_graph R₁ X.graph).symm))

/-- **The map in `C` depends only on what is visible in `V`.** -/
theorem map_snd_eq_of_visible {s : C → IsoGraph F} (hs : ∀ c, IsoGraph.snd.obj (s c) = c)
    (hS : ∀ p ∈ S.marks, p.colour = s (IsoGraph.snd.obj p.colour))
    (hS' : ∀ p ∈ S'.marks, p.colour = s (IsoGraph.snd.obj p.colour))
    {B : Set (MarkedPoint C S.surface)} (hB : B = mark IsoGraph.snd '' S.marks)
    {B' : Set (MarkedPoint C S'.surface)} (hB' : B' = mark IsoGraph.snd '' S'.marks)
    (hA : A = visibleMarks S) (hA' : A' = visibleMarks S') {M M' : DecoratedCobordism S S'}
    (e : ZV.map (visible M hA hA') = ZV.map (visible M' hA hA')) :
    Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects M hB hB') =
      Z.map (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects M' hB hB') := by
  subst hA hA'
  have hZ := Z.isGraphTQFT.1
  have hU := Z.isGraphTQFT.2.1
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU _) ?_)
  rintro _ ⟨P, rfl⟩
  refine sub_eq_zero.1
    (SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _ fun K => ?_)
  rw [map_sub, sub_eq_zero]
  obtain ⟨N, hN⟩ := Recolour.exists_lift_of_section R₂ hs (S := DecoratedSurface.empty) (T := S)
    (fun _ hp => hp.elim) hS (marks_empty _) hB P
  obtain ⟨L, hL⟩ := Recolour.exists_lift_of_section R₂ hs (S := S') (T := DecoratedSurface.empty)
    hS' (fun _ hp => hp.elim) hB' (marks_empty _) K
  have key (M : DecoratedCobordism S S') : Z.unit.hom ≫ (Z.map P ≫
      Z.map (Recolour.cobordism R₂ M hB hB') ≫ Z.map K) ≫ Z.unit.inv =
        ZV.unit.hom ≫ (ZV.map (visible N visibleMarks_empty rfl) ≫ ZV.map (visible M rfl rfl) ≫
          ZV.map (visible L rfl visibleMarks_empty)) ≫ ZV.unit.inv := by
    obtain ⟨A, hA⟩ := DecoratedCobordism.exists_isGluing N M
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A L
    have e₁ : Z.map (Recolour.cobordism R₂ X (marks_empty _) (marks_empty _)) =
        (Z.map P ≫ Z.map (Recolour.cobordism R₂ M hB hB')) ≫ Z.map K :=
      (hZ.map_comp _ _ _ (Recolour.isGluing R₂ hX)).trans (congr (congrArg CategoryStruct.comp
        ((hZ.map_comp _ _ _ (Recolour.isGluing R₂ hA)).trans
          (congrArg (· ≫ _) (hZ.map_congr _ _ hN)))) (hZ.map_congr _ _ hL))
    have e₂ : ZV.map (visible X visibleMarks_empty visibleMarks_empty) =
        (ZV.map (visible N visibleMarks_empty rfl) ≫ ZV.map (visible M rfl rfl)) ≫
          ZV.map (visible L rfl visibleMarks_empty) :=
      (ZV.isGraphTQFT.1.map_comp _ _ _ (isGluing_visible hX _ _ _)).trans
        (congrArg (· ≫ _) (ZV.isGraphTQFT.1.map_comp _ _ _ (isGluing_visible hA _ _ _)))
    exact ((congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv)
      ((Category.assoc _ _ _).symm.trans e₁.symm)).trans
        (closedValue_visible hθV hr h ZV Z X).symm).trans
          (congrArg (fun f => ZV.unit.hom ≫ f ≫ ZV.unit.inv) (e₂.trans (Category.assoc _ _ _)))
  have e' := (key M).trans ((congrArg (fun f => ZV.unit.hom ≫ (ZV.map
    (visible N visibleMarks_empty rfl) ≫ f ≫ ZV.map (visible L rfl visibleMarks_empty)) ≫
      ZV.unit.inv) e).trans (key M').symm)
  exact congrArg (fun f => (Z.unit.hom ≫ f).hom (1 : k))
    ((cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1 e'))

/-- Composites have one map in `C` if what is visible of them has one map in `V`. -/
theorem comp_snd_eq_of_visible {s : C → IsoGraph F} (hs : ∀ c, IsoGraph.snd.obj (s c) = c)
    (hS : ∀ p ∈ S.marks, p.colour = s (IsoGraph.snd.obj p.colour))
    (hS' : ∀ p ∈ S'.marks, p.colour = s (IsoGraph.snd.obj p.colour))
    {S₁ S₂ : DecoratedSurface (IsoGraph F)}
    {B : Set (MarkedPoint C S.surface)} (hB : B = mark IsoGraph.snd '' S.marks)
    {B' : Set (MarkedPoint C S'.surface)} (hB' : B' = mark IsoGraph.snd '' S'.marks)
    {B₁ : Set (MarkedPoint C S₁.surface)} (hB₁ : B₁ = mark IsoGraph.snd '' S₁.marks)
    {B₂ : Set (MarkedPoint C S₂.surface)} (hB₂ : B₂ = mark IsoGraph.snd '' S₂.marks)
    (hA : A = visibleMarks S) (hA' : A' = visibleMarks S')
    {A₁ : Set (MarkedPoint V S₁.surface)} (hA₁ : A₁ = visibleMarks S₁)
    {A₂ : Set (MarkedPoint V S₂.surface)} (hA₂ : A₂ = visibleMarks S₂)
    {M₁ : DecoratedCobordism S S₁} {M₂ : DecoratedCobordism S₁ S'} {N₁ : DecoratedCobordism S S₂}
    {N₂ : DecoratedCobordism S₂ S'}
    (e : ZV.map (visible M₁ hA hA₁) ≫ ZV.map (visible M₂ hA₁ hA') =
      ZV.map (visible N₁ hA hA₂) ≫ ZV.map (visible N₂ hA₂ hA')) :
    let R₂ := (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects
    Z.map (Recolour.cobordism R₂ M₁ hB hB₁) ≫ Z.map (Recolour.cobordism R₂ M₂ hB₁ hB') =
      Z.map (Recolour.cobordism R₂ N₁ hB hB₂) ≫ Z.map (Recolour.cobordism R₂ N₂ hB₂ hB') := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M₁ M₂
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing N₁ N₂
  have hZ := Z.isGraphTQFT.1
  have hZV := ZV.isGraphTQFT.1
  exact (hZ.map_comp _ _ _ (Recolour.isGluing _ hX)).symm.trans
    ((map_snd_eq_of_visible hθV hr h ZV Z hs hS hS' hB hB' hA hA'
      ((hZV.map_comp _ _ _ (isGluing_visible hX hA hA₁ hA')).trans
        (e.trans (hZV.map_comp _ _ _ (isGluing_visible hY hA hA₂ hA')).symm))).trans
      (hZ.map_comp _ _ _ (Recolour.isGluing _ hY)))

end Theories

end FurtherTheorems.GeneralisedOrbifolds

end
