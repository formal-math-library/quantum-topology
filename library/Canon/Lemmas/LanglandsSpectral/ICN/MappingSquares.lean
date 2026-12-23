import Canon.Lemmas.DerivedGeometry.MappingPrestack.CurryingNatural
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre
import Canon.Lemmas.DerivedGeometry.MappingPrestack.OpenGluing
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural

/-!
# Fibres of maps out of a left fibration as spaces of maps into a slice

For left fibrations `N` and `W` over a quasicategory and a vertex `s`, the fibre at `s` of the
mapping object of `N` and `W` is, by two natural weak equivalences, the space of maps from `N` to
the mapping object of the arrows out of `s` and `W`.  So restriction along a square of left
fibrations gives homotopy pullback squares on fibres as soon as restriction to it of maps into
left fibrations does.

## Main definitions

* `LanglandsSpectral.fibreToPairs`, `LanglandsSpectral.sliceMapsToPairs`: the two equivalences.

## Main results

* `LanglandsSpectral.isHomotopyPullback_fibre_precomp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (overFibreMap leftFibrations)
open HigherCat (IsWeakEquivalence IsHomotopyPullback)

noncomputable section

namespace LanglandsSpectral

variable {S : SSet.{u}} (W : Over S) (s : S _⦋0⦌) {N N' : Over S}

/-- The maps into `W` from pairs of a point of `N` and an arrow out of `s` to its image. -/
abbrev pairMaps (N : Over S) : SSet.{u} :=
  mapOver (pullback.snd N.hom (sliceEnd s) ≫ sliceEnd s) W.hom

/-- Maps of pairs restrict. -/
abbrev pairMapsRestrict (f : N' ⟶ N) : pairMaps W s N ⟶ pairMaps W s N' :=
  mapOver.precomp (pairsMap f.left (Over.w f) (sliceEnd s))
    (pairsMap_hom f.left (Over.w f) (sliceEnd s)) W.hom

/-- Pairs as triples over the vertex. -/
def pairsToTriples (N : Over S) : pullback N.hom (sliceEnd s) ⟶
    arrowTriples (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) N.hom :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

/-- They lie over the base. -/
theorem pairsToTriples_hom (N : Over S) :
    pairsToTriples s N ≫ arrowTriples.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) N.hom =
      pullback.snd N.hom (sliceEnd s) ≫ sliceEnd s :=
  (pullback.lift_snd_assoc _ _ _ _).trans pullback.condition

instance (N : Over S) : IsIso (pairsToTriples s N) :=
  ⟨pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm,
    pullback.hom_ext
      ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_snd _ _ _)).trans (Category.id_comp _).symm))
      ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_fst _ _ _)).trans (Category.id_comp _).symm)),
    pullback.hom_ext
      ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_snd _ _ _)).trans (Category.id_comp _).symm))
      ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_fst _ _ _)).trans (Category.id_comp _).symm))⟩

/-- Pairs as triples are natural. -/
theorem pairsMap_pairsToTriples (f : N' ⟶ N) :
    pairsMap f.left (Over.w f) (sliceEnd s) ≫ pairsToTriples s N =
      pairsToTriples s N' ≫
        endMap (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) f.left (Over.w f) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans
      (((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    have e : endMap (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) f.left (Over.w f) ≫
        pullback.fst _ _ = pullback.fst _ _ := by
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans (endMap_point _ _ _)
      · exact (Category.assoc _ _ _).trans (endMap_arrow _ _ _)
    exact (congrArg (_ ≫ ·) e).trans (pullback.lift_fst _ _ _)
  · refine (Category.assoc _ _ _).trans
      (((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (endMap_end _ _ _)).trans (pullback.lift_snd_assoc _ _ _ _)

/-- The fibre at `s` of the mapping object as maps out of pairs. -/
def fibreToPairs (N : Over S) :
    pullback (mappingFibration N W).hom (SSet.const (X := Δ[0]) s) ⟶ pairMaps W s N :=
  (mapOver.pointIso (mappingFibration N W).hom s).inv ≫
    curriedMap (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) N W ≫
      mapOver.precomp (pairsToTriples s N) (pairsToTriples_hom s N) W.hom

/-- It is a weak equivalence. -/
theorem isWeakEquivalence_fibreToPairs (N : Over S) :
    IsWeakEquivalence (fibreToPairs W s N) := by
  have := mappingFibration.isIso_precomp (pairsToTriples s N) (pairsToTriples_hom s N) W.hom
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.isWeakEquivalence_of_isIso (curriedMap (Over.mk (SSet.const s)) N W)).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

/-- It is natural. -/
theorem fibreToPairs_natural (f : N' ⟶ N) :
    overFibreMap (precomp f W) s ≫ fibreToPairs W s N' =
      fibreToPairs W s N ≫ pairMapsRestrict W s f := by
  let T : Over S := Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have h₁ : overFibreMap (precomp f W) s ≫ (mapOver.pointIso (mappingFibration N' W).hom s).inv =
      (mapOver.pointIso (mappingFibration N W).hom s).inv ≫
        mapOver.postcomp T.hom (precomp f W).left (Over.w (precomp f W)) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    refine ((congrArg (_ ≫ ·)
      (mapOver.pointIso_hom_naturality s (precomp f W).left (Over.w (precomp f W)))).trans
        (Iso.inv_hom_id_assoc _ _)).symm
  simp only [fibreToPairs, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (curriedMap_precomp_ends T f W)]
  refine congrArg (fun g => _ ≫ _ ≫ g) ?_
  rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
  exact precomp_congr (pairsMap_pairsToTriples s f).symm _ _

/-- Maps to the mapping object of the arrows out of `s` as maps out of pairs. -/
def sliceMapsToPairs (N : Over S) :
    mapOver N.hom (mappingFibration (Over.mk (sliceEnd s)) W).hom ⟶ pairMaps W s N :=
  curriedMap N (Over.mk (sliceEnd s)) W ≫
    mapOver.precomp (constTriple N.hom (sliceEnd s)) (constTriple_hom N.hom (sliceEnd s)) W.hom

/-- It is a weak equivalence for a left fibration. -/
theorem isWeakEquivalence_sliceMapsToPairs {N : Over S} (hN : leftFibrations N.hom) :
    IsWeakEquivalence (sliceMapsToPairs W s N) :=
  (HigherCat.isWeakEquivalence_of_isIso (curriedMap N (Over.mk (sliceEnd s)) W)).comp
    (isWeakEquivalence_precomp_constTriple N.hom hN (sliceEnd s) W.hom)

/-- It is natural. -/
theorem sliceMapsToPairs_natural (f : N' ⟶ N) :
    mapOver.precomp f.left (Over.w f) (mappingFibration (Over.mk (sliceEnd s)) W).hom ≫
        sliceMapsToPairs W s N' =
      sliceMapsToPairs W s N ≫ pairMapsRestrict W s f := by
  simp only [sliceMapsToPairs, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [curriedMap_precomp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
  exact precomp_congr (constTriple_naturality f.left (Over.w f) (sliceEnd s)) _ _

variable {W} [SSet.Quasicategory S]

/-- **Squares of mapping objects on fibres.** A square of left fibrations whose restriction of
maps into left fibrations gives homotopy pullback squares gives homotopy pullback squares on the
fibres of mapping objects. -/
theorem isHomotopyPullback_fibre_precomp {N N₁ N₂ N₀ : Over S} (hW : leftFibrations W.hom)
    (hN : leftFibrations N.hom) (hN₁ : leftFibrations N₁.hom) (hN₂ : leftFibrations N₂.hom)
    (hN₀ : leftFibrations N₀.hom) (c : N₁ ⟶ N) (d : N₂ ⟶ N) (a : N₀ ⟶ N₁) (b : N₀ ⟶ N₂)
    (w : a ≫ c = b ≫ d)
    (h : ∀ V : Over S, leftFibrations V.hom → IsHomotopyPullback
      (mapOver.precomp c.left (Over.w c) V.hom) (mapOver.precomp d.left (Over.w d) V.hom)
      (mapOver.precomp a.left (Over.w a) V.hom) (mapOver.precomp b.left (Over.w b) V.hom)) :
    IsHomotopyPullback (overFibreMap (precomp c W) s) (overFibreMap (precomp d W) s)
      (overFibreMap (precomp a W) s) (overFibreMap (precomp b W) s) := by
  have hsq := h _ (mappingFibration.leftFibrations_hom (N := Over.mk (sliceEnd s)) hW)
  have w' : pairMapsRestrict W s c ≫ pairMapsRestrict W s a =
      pairMapsRestrict W s d ≫ pairMapsRestrict W s b := by
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    refine precomp_congr ?_ _ _
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pairsMap, pullback.lift_fst, pullback.lift_fst_assoc]
      exact congrArg (pullback.fst _ _ ≫ ·) (congrArg CommaMorphism.left w)
    · simp only [Category.assoc, pairsMap, pullback.lift_snd]
  have hT := (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_sliceMapsToPairs W s hN) (isWeakEquivalence_sliceMapsToPairs W s hN₁)
    (isWeakEquivalence_sliceMapsToPairs W s hN₂) (isWeakEquivalence_sliceMapsToPairs W s hN₀)
    (sliceMapsToPairs_natural W s c) (sliceMapsToPairs_natural W s d)
    (sliceMapsToPairs_natural W s a) (sliceMapsToPairs_natural W s b) hsq.1 w').1 hsq
  exact (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_fibreToPairs W s N) (isWeakEquivalence_fibreToPairs W s N₁)
    (isWeakEquivalence_fibreToPairs W s N₂) (isWeakEquivalence_fibreToPairs W s N₀)
    (fibreToPairs_natural W s c) (fibreToPairs_natural W s d) (fibreToPairs_natural W s a)
    (fibreToPairs_natural W s b)
    (by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← Over.comp_left, ← Over.comp_left, ← precomp_comp', ← precomp_comp', w]) w').2 hT

end LanglandsSpectral

end
