import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RetractExtension
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.OneCluster

/-!
# The spectral spaces over a Hecke colour

Over an operation whose output is a Hecke colour with one cluster the spaces of
`LanglandsStatement.localSystemPoints` restrict to the maps to `W` out of the relative de Rham
stacks of the formal neighbourhoods of tuples, and the restriction is a trivial fibration.  Along
the map that takes the entries of a tuple these are pulled back from the Ran space.

## Main definitions and results

* `LanglandsStatement.LocalSystemPoints.neighbourhoodRestriction X hρ hs W`: the restriction, with
  `LanglandsStatement.LocalSystemPoints.trivialFibrations_neighbourhoodRestriction`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat SSet ClassicalLanglands
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration SatakeTheory
open LanglandsSpectral (isPullback_spreadRange ranIncidence targetOverRan tupleRange)

noncomputable section

namespace LanglandsStatement.LocalSystemPoints

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

section Retraction

open SSet.ArrowRetraction InfinityCat.LocalComma

variable {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ)) {K M : SSet.{u + 1}}
  (τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points)

/-- The triples of a tuple, a map of algebras and a point in the graphs. -/
abbrev GraphTriples : SSet.{u + 1} :=
  arrowTriples τ (incidenceDeRham X (OutputLabels ρ)).hom

/-- A triple of the graphs, as a triple over the operations. -/
abbrev graphTriples : GraphTriples X τ ⟶ Triples (τ ≫ outputTuples X hρ) :=
  pushTriples (incidenceSupport_hom X hρ hs) τ

/-- The triples of the graphs are among those over the operations. -/
theorem mono_graphTriples : Mono (graphTriples X hρ hs τ) := by
  have : Mono (outputTuples X hρ) := mono_labelledTuples X hρ _
  have : Mono (incidenceSupport X hρ hs) := (isPullback_incidenceSupport X hρ hs).mono_fst_of_mono
  refine ⟨fun a b h => triples_ext ?_ (toHomotopy_injective ?_) ?_⟩
  · simpa only [Category.assoc, pushTriples_point] using h =≫ triplePoint _ _
  · have h' := congrArg toHomotopy (h =≫ tripleArrow _ _)
    simp only [Category.assoc, pushTriples_arrow, comp_toArrows, toHomotopy_toArrows] at h'
    rw [← cancel_mono (outputTuples X hρ), toHomotopy_comp, toHomotopy_comp, Category.assoc,
      Category.assoc]
    exact h'
  · have h' := h =≫ tripleEnd _ _
    simp only [Category.assoc, pushTriples_end] at h'
    rw [← cancel_mono (incidenceSupport X hρ hs)]
    simpa only [Category.assoc] using h'

/-- The operations of the triples of the graphs are constant. -/
theorem graphTriples_operations :
    toHomotopy (graphTriples X hρ hs τ ≫ tripleArrow _ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm ρ) := by
  rw [pushTriples_arrow, toHomotopy_toArrows, Category.assoc, labelledTuples_operations]
  exact SSet.comp_const _ _

/-- **Triples without change of operation are triples of the graphs.** -/
theorem exists_graphTriples (P : M ⟶ Triples (τ ≫ outputTuples X hρ))
    (h : toHomotopy (P ≫ tripleArrow _ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm ρ)) :
    ∃ r : M ⟶ GraphTriples X τ, r ≫ graphTriples X hρ hs τ = P := by
  have : Mono (outputTuples X hρ) := mono_labelledTuples X hρ _
  obtain ⟨H, hH⟩ := exists_eq_labelledTuples X hρ Equiv.ulift.symm _ h
  have h₀ : (P ≫ triplePoint _ _) ≫ τ = toArrows H ≫ source _ := by
    rw [comp_source, toHomotopy_toArrows, ← cancel_mono (outputTuples X hρ), Category.assoc ι₀, hH,
      ← comp_source]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (P ≫ ·) (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm))
  have h₁ : (P ≫ tripleEnd _ _) ≫ (heckeSupport X).hom = (ι₁ ≫ H) ≫ outputTuples X hρ := by
    rw [Category.assoc, Category.assoc ι₁, hH, ← comp_target, Category.assoc, tripleArrow_comp]
  refine ⟨triplesLift τ _ (P ≫ triplePoint _ _) (toArrows H)
    ((isPullback_incidenceSupport X hρ hs).lift (P ≫ tripleEnd _ _) (ι₁ ≫ H) h₁) h₀
      (by rw [comp_target, toHomotopy_toArrows, IsPullback.lift_snd]), triples_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, pushTriples_point, triplesLift_point]
  · rw [Category.assoc, pushTriples_arrow, comp_toArrows, ← Category.assoc, ← toHomotopy_comp,
      triplesLift_arrow, toHomotopy_toArrows, hH]
    exact toHomotopy_injective (toHomotopy_toArrows _)
  · rw [Category.assoc, pushTriples_end, ← Category.assoc, triplesLift_end, IsPullback.lift_fst]

/-- Maps through the triples of the graphs have their images in them. -/
theorem range_le_of_fac {A B C : SSet.{u + 1}} {i : A ⟶ B} {f : C ⟶ B} (r : C ⟶ A)
    (h : r ≫ i = f) : Subcomplex.range f ≤ Subcomplex.range i := by
  subst h
  rintro d _ ⟨y, rfl⟩
  exact ⟨r.app d y, rfl⟩

/-- **All triples over a tuple at a Hecke colour deform onto those of the graphs**, over constant
algebras. -/
theorem exists_graphDeformation :
    ∃ Φ : Triples (τ ≫ outputTuples X hρ) ⊗ Δ[1] ⟶ Triples (τ ≫ outputTuples X hρ),
      ι₁ ≫ Φ = 𝟙 _ ∧
      Subcomplex.range (ι₀ ≫ Φ) ≤ Subcomplex.range (graphTriples X hρ hs τ) ∧
      Subcomplex.range (graphTriples X hρ hs τ ▷ Δ[1] ≫ Φ) ≤
        Subcomplex.range (graphTriples X hρ hs τ) ∧
      Φ ≫ tripleEnd _ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X =
        fst _ _ ≫ tripleEnd _ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X ∧
      Φ ≫ triplePoint _ _ = fst _ _ ≫ triplePoint _ _ := by
  let σ := τ ≫ outputTuples X hρ
  have hσ : σ ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (labelledTuples_operations X hρ _)).trans
      (SSet.comp_const _ _))
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := exists_transfer σ σ (𝟙 K) (Category.id_comp _) fun v =>
    ⟨eqToHom (by rw [Category.id_comp]), IsTupleRelabelling.of_eqToHom _⟩
  rw [Category.id_comp] at hR₂
  obtain ⟨Φ, h₀, h₁, hend, hpoint, hop⟩ :=
    exists_transfer_homotopy σ R (hR₁.trans (Category.comp_id _)) hR₂ hR₃
  refine ⟨Φ, h₁, ?_, ?_, hend, hpoint⟩
  · rw [h₀]
    obtain ⟨r, hr⟩ := exists_graphTriples X hρ hs τ R (by
      rw [← Category.assoc, hR₂, lift_fst, Category.assoc, hσ]
      exact (congrArg (fst _ _ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    exact range_le_of_fac r hr
  · obtain ⟨r, hr⟩ := exists_graphTriples X hρ hs τ (graphTriples X hρ hs τ ▷ Δ[1] ≫ Φ) (by
      rw [Category.assoc, toHomotopy_comp, Category.assoc, hop, ← Category.assoc (_ ▷ Δ[1]),
        MonoidalCategory.associator_naturality_left, Category.assoc, ← whisker_exchange_assoc,
        ← Category.assoc (_ ▷ Δ[1]), ← toHomotopy_comp, graphTriples_operations]
      exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    exact range_le_of_fac r hr

end Retraction

section Restriction

open SSet.ArrowRetraction InfinityCat.LocalComma InfinityCat.mappingFibration
  LanglandsTheory.ModuleLabels

variable {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ)) (W : Prestack k)

/-- The target over the tuples of all operations, pulled back to those of one of them. -/
def outputTarget : (Over.pullback (outputTuples X hρ)).obj
      ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) ⟶
    targetOverTuples X W (OutputLabels ρ) :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras X)
          pullback.condition).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (labelledTuples_toAlgebras X hρ _))))))))
    (pullback.lift_snd _ _ _)

/-- The incidences over the tuples of all operations. -/
def incidenceOver : (Over.map (outputTuples X hρ)).obj (incidenceDeRham X (OutputLabels ρ)) ⟶
    heckeSupport X :=
  Over.homMk (incidenceSupport X hρ hs) (incidenceSupport_hom X hρ hs)

/-- **Restriction to the formal neighbourhood**: the spaces over a Hecke colour with one cluster
restrict to the maps out of the de Rham stacks of the formal neighbourhoods of the tuples. -/
def neighbourhoodRestriction :
    (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W) ⟶
      mappingFibration (incidenceDeRham X (OutputLabels ρ))
        (targetOverTuples X W (OutputLabels ρ)) :=
  comap _ (incidenceOver X hρ hs) _ ≫
    postcomp _ (outputTarget X hρ W)

variable {T : Over (tuplesDeRham X (OutputLabels ρ)).points}

/-- The triples along the map of bases are those of the graphs. -/
theorem alongTriples_eq (τ : T.left ⟶ (tuplesDeRham X (OutputLabels ρ)).points) :
    alongTriples (outputTuples X hρ) (incidenceOver X hρ hs) τ _ rfl =
      graphTriples X hρ hs τ := by
  refine triples_ext ?_ ?_ ?_
  · refine Eq.trans ?_ (pushTriples_point (incidenceSupport_hom X hρ hs) τ).symm
    exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))
  · refine Eq.trans ?_ (pushTriples_arrow (incidenceSupport_hom X hρ hs) τ).symm
    refine Eq.trans ?_ (toHomotopy_injective ((toHomotopy_comp_ihom_map (tripleArrow τ _) _).trans
      (toHomotopy_toArrows _).symm))
    exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))
  · refine Eq.trans ?_ (pushTriples_end (incidenceSupport_hom X hρ hs) τ).symm
    exact pullback.lift_snd _ _ _

/-- A restricted map is the map on the triples of the graphs. -/
theorem adjunctMap_neighbourhoodRestriction {K : SSet.{u + 1}}
    (τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points)
    (f : Over.mk τ ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W))
    (g : Over.mk (τ ≫ outputTuples X hρ) ⟶ localSystemPoints X W)
    (h : g.left = f.left ≫ pullback.fst _ _) :
    adjunctMap (f ≫ neighbourhoodRestriction X hρ hs W) ≫ pullback.fst _ _ =
      graphTriples X hρ hs τ ≫ adjunctMap g ≫ pullback.fst _ _ := by
  have hg : overOld (N := heckeSupport X)
      (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) (outputTuples X hρ) f = g :=
    Over.OverMorphism.ext h.symm
  have e₁ : adjunctMap (f ≫ neighbourhoodRestriction X hρ hs W) =
      adjunctMap (f ≫ comap _ (incidenceOver X hρ hs) _) ≫ (outputTarget X hρ W).left :=
    congrArg CommaMorphism.left (adjunct_postcomp (f ≫ comap _ (incidenceOver X hρ hs) _) _)
  have e₂ := adjunctMap_comap (N := heckeSupport X)
    (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) _ (incidenceOver X hρ hs) f
  have e₃ : (comapAdjunct (outputTuples X hρ) (incidenceOver X hρ hs) f).left ≫ pullback.fst _ _ =
      graphTriples X hρ hs τ ≫ adjunctMap g :=
    (pullback.lift_fst _ _ _).trans (congrArg₂ (· ≫ ·) (alongTriples_eq X hρ hs (T := Over.mk τ) τ)
      (congrArg adjunctMap hg))
  refine (congrArg (· ≫ pullback.fst _ _) (e₁.trans (congrArg (· ≫ _) e₂))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) e₃).trans
    (Category.assoc _ _ _))

/-- Maps to the mapping object agree if their maps to the target do. -/
theorem hom_ext_value {K : SSet.{u + 1}} {τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points}
    {a b : Over.mk τ ⟶ mappingFibration (incidenceDeRham X (OutputLabels ρ))
      (targetOverTuples X W (OutputLabels ρ))}
    (h : adjunctMap a ≫ pullback.fst _ _ = adjunctMap b ≫ pullback.fst _ _) : a = b :=
  hom_ext_adjunctMap (pullback.hom_ext h ((adjunctMap_hom a).trans (adjunctMap_hom b).symm))

/-- **Local systems on formal neighbourhoods lift**, relatively to any subcomplex, to the spaces
over the operations. -/
theorem exists_neighbourhood_lift {K : SSet.{u + 1}} (C : K.Subcomplex)
    (τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points)
    (b : Over.mk (C.ι ≫ τ) ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W))
    (y : Over.mk τ ⟶ mappingFibration (incidenceDeRham X (OutputLabels ρ))
      (targetOverTuples X W (OutputLabels ρ)))
    (h : b ≫ neighbourhoodRestriction X hρ hs W =
      (Over.homMk C.ι rfl : Over.mk (C.ι ≫ τ) ⟶ Over.mk τ) ≫ y) :
    ∃ l : Over.mk τ ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W),
      (Over.homMk C.ι rfl : Over.mk (C.ι ≫ τ) ⟶ Over.mk τ) ≫ l = b ∧
        l ≫ neighbourhoodRestriction X hρ hs W = y := by
  let s := outputTuples X hρ
  let π := tripleEnd (τ ≫ s) (heckeSupport X).hom ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X
  let b' : Over.mk ((C.ι ≫ τ) ≫ s) ⟶ localSystemPoints X W :=
    Over.homMk (b.left ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s) (Over.w b)))))
  let F := adjunctMap b' ≫ pullback.fst _ _
  let a := adjunctMap y ≫ pullback.fst _ _
  have hF : F ≫ W.proj = subTriples (heckeSupport X).hom ≫ π :=
    (adjunctMap_fst_proj b').trans ((congrArg (· ≫ _) (arrowTriplesMap_end C.ι _ _)).symm.trans
      (Category.assoc _ _ _))
  have ha : a ≫ W.proj = graphTriples X hρ hs τ ≫ π := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (adjunctMap_hom y)).trans ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pushTriples_end (incidenceSupport_hom X hρ hs) τ)).trans
        (Category.assoc _ _ _))).symm)
    refine congrArg (tripleEnd _ _ ≫ ·) (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (incidenceSupport_hom X hρ hs)).trans (Category.assoc _ _ _))).symm)
    exact congrArg (_ ≫ ·) (labelledTuples_toAlgebras X hρ _).symm
  have hFa : graphTriples X hρ hs (C.ι ≫ τ) ≫ F = arrowTriplesMap C.ι rfl _ ≫ a :=
    (adjunctMap_neighbourhoodRestriction X hρ hs W (C.ι ≫ τ) b b' rfl).symm.trans
      ((congrArg (fun f => adjunctMap f ≫ pullback.fst _ _) h).trans
        ((congrArg (· ≫ pullback.fst _ _) (adjunctMap_comp _ y)).trans (Category.assoc _ _ _)))
  have := mono_graphTriples X hρ hs τ
  obtain ⟨Φ, h₁, h₀, hi, hπ, hpoint⟩ := exists_graphDeformation X hρ hs τ
  obtain ⟨g, hg, hgF, hga⟩ := exists_extension_pushTriples (incidenceSupport_hom X hρ hs) W.property
    π F hF a ha hFa Φ h₁ h₀ hi hπ hpoint
  let G : (arrowsOut (heckeSupport X)).obj (Over.mk (τ ≫ s)) ⟶
      (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj :=
    Over.homMk (pullback.lift g (tripleEnd _ _ ≫ (heckeSupport X).hom)
      (hg.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
  let l' : Over.mk (τ ≫ s) ⟶ localSystemPoints X W := ofAdjunct G
  let l : Over.mk τ ⟶ (Over.pullback s).obj (localSystemPoints X W) :=
    Over.homMk (pullback.lift l'.left τ (Over.w l')) (pullback.lift_snd _ _ _)
  let k : Over.mk ((C.ι ≫ τ) ≫ s) ⟶ Over.mk (τ ≫ s) := Over.homMk C.ι (Category.assoc _ _ _).symm
  have hb : k ≫ l' = b' := by
    refine hom_ext_adjunctMap ((adjunctMap_comp k l').trans
      ((congrArg (_ ≫ ·) (adjunctMap_ofAdjunct G)).trans (pullback.hom_ext ?_ ?_)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hgF)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (arrowTriplesMap_end _ _ _)).trans
          (adjunctMap_hom b').symm)))
  refine ⟨l, Over.OverMorphism.ext (pullback.hom_ext ?_ ?_), hom_ext_value X W ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_fst _ _ _)).trans
      (congrArg CommaMorphism.left hb))
  · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Over.w b).symm)
  · refine (adjunctMap_neighbourhoodRestriction X hρ hs W τ l l'
      (pullback.lift_fst _ _ _).symm).trans ?_
    refine (congrArg (fun f => graphTriples X hρ hs τ ≫ f ≫ pullback.fst _ _)
      (adjunctMap_ofAdjunct G)).trans ?_
    exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hga

/-- **Restriction to the formal neighbourhood is a trivial fibration**: over a Hecke colour with one
cluster the spaces are the maps out of the de Rham stacks of the formal neighbourhoods. -/
theorem trivialFibrations_neighbourhoodRestriction :
    trivialFibrations (neighbourhoodRestriction X hρ hs W).left := by
  refine trivialFibrations_of_exists_lift fun C u v h => ?_
  let τ := v ≫ (mappingFibration (incidenceDeRham X (OutputLabels ρ))
    (targetOverTuples X W (OutputLabels ρ))).hom
  let y : Over.mk τ ⟶ mappingFibration (incidenceDeRham X (OutputLabels ρ))
    (targetOverTuples X W (OutputLabels ρ)) := Over.homMk v rfl
  let b : Over.mk (C.ι ≫ τ) ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W) :=
    Over.homMk u ((congrArg (u ≫ ·) (Over.w (neighbourhoodRestriction X hρ hs W)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))
  obtain ⟨l, hl, hl'⟩ := exists_neighbourhood_lift X hρ hs W C τ b y (Over.OverMorphism.ext h)
  exact ⟨l.left, congrArg CommaMorphism.left hl, congrArg CommaMorphism.left hl'⟩

/-- **Restriction to the formal neighbourhood of a finite subset**: the same maps, over the set of
the entries of a tuple. -/
def ranRestriction [Nonempty (OutputLabels ρ)] :
    (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W) ⟶
      (Over.pullback (Prestack.Hom.points (tupleRange X (OutputLabels ρ)))).obj
        (mappingFibration (ranIncidence X) (targetOverRan X W)) :=
  neighbourhoodRestriction X hρ hs W ≫
    Over.homMk (isPullback_spreadRange X W (OutputLabels ρ)).isoPullback.hom
      (IsPullback.isoPullback_hom_snd _)

/-- **The spaces over a Hecke colour with one cluster are pulled back from the Ran space.** -/
theorem trivialFibrations_ranRestriction [Nonempty (OutputLabels ρ)] :
    trivialFibrations (ranRestriction X hρ hs W).left :=
  trivialFibrations_comp (trivialFibrations_neighbourhoodRestriction X hρ hs W)
    (trivialFibrations_of_isIso (isPullback_spreadRange X W (OutputLabels ρ)).isoPullback.hom)

end Restriction

end LanglandsStatement.LocalSystemPoints

end
