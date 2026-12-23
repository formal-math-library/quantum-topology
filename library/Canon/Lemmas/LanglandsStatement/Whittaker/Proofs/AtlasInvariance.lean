import Canon.Lemmas.InfinityCat.MappingSpaceInvertible
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsRestriction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SliceScheme

/-!
# Maps out of a pulled back section are computed on the atlas

Let `U` be a coCartesian section over all semifree algebras, such as the algebras as modules over
themselves.  If maps out of it into crystals on the affine schemes of points do not change along
the maps of a class `Q` generating coproducts with `a₀`, they are computed on the atlas of `a₀`.

## Main results

* `DerivedGeometry.ClassicalPrestack.isHomotopyEquivalence_restriction_slicePoints`;
* `DerivedGeometry.ClassicalPrestack.exists_atlasMap`: the same on the dg points of the scheme of
  `a₀`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat InfinityCat.MarkedPair
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} [Quasicategory (DGAlgebra k)]
  [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})]
  {M : SSet.{u + 1}} {q : M ⟶ DGAlgebra k}

/-- The affine scheme of a point. -/
abbrev pointSpec (a : X.obj) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (X.p.obj a))

variable (hq : IsCoCartesianFibration q) {U : DGAlgebra k ⟶ M} (hU : U ≫ q = 𝟙 _)
  (hUc : ∀ e, IsCoCartesianEdge q (U.app _ e))

variable {a₀ : X.obj} (R : ObjectProperty X.obj) (ha₀ : R a₀) (Q : MorphismProperty X.obj)
  (hpairs : ∀ a : X.obj, R a → ∃ (b : X.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b), R b ∧ Q m₁ ∧
    ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y), ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
  (ha : ∀ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
    Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0))
  (hinv : ∀ {a b : X.obj} (m : a ⟶ b), R a → Q m →
    ∀ u G : (sectionsOver q (Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)))) _⦋0⦌,
      InfinityCat.sectionsAt.value q _ _ u =
          Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)) ≫ U →
        InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q
          (Prestack.dgPointsMap (schemeDeRhamPrestackMap
            ((algSpec (CommRingCat.of k)).map (X.p.map m).op)))
          (Prestack.dgPointsMap_algebra _)) u G))

include hq hU hUc hinv in
omit [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})] in
/-- Along the maps of `Q` the sections of arrows out of the section are local. -/
theorem isLocalAlong_sliceMap_of_hinv {A A' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ M}
    (hA : A = Prestack.dgPoints.algebra X.deRham ≫ U) (hA' : A' ≫ q = Prestack.dgPoints.algebra _)
    (hc' : ∀ e, IsCoCartesianEdge q (A'.app _ e)) {a b : X.obj} (m : a ⟶ b) (hRa : R a)
    (hm : Q m) :
    IsLocalAlong (sliceMap X m) (Over.mk (sectionArrows.proj q A A')) := by
  subst hA
  let c := (nerveElements (classicalPoints X) (X.mapsFrom a)).hom
  let r := (sliceMap X m).left
  let e := 𝟙 (pointSpec a)
  let e' := 𝟙 (pointSpec b)
  let f : pointSpec b ⟶ pointSpec a := (algSpec (CommRingCat.of k)).map (X.p.map m).op
  let τ := sliceScheme X e
  let τ' := sliceScheme X e'
  let v := c ≫ Prestack.dgPoints.algebra X.deRham
  have hτ : τ ≫ Prestack.dgPoints.algebra _ = v := sliceScheme_algebra X e
  have hτ' : τ' ≫ Prestack.dgPoints.algebra _ =
      (nerveElements (classicalPoints X) (X.mapsFrom b)).hom ≫
        Prestack.dgPoints.algebra X.deRham := sliceScheme_algebra X e'
  have hrv : r ≫ v = (nerveElements (classicalPoints X) (X.mapsFrom b)).hom ≫
      Prestack.dgPoints.algebra X.deRham := Over.w_assoc (sliceMap X m) _
  have hτT := (descends_iff_isEquivalence hτ).1
    (descends_of_trivialFibration hq.1 (trivialFibrations_sliceScheme X e))
  have hτT' := (descends_iff_isEquivalence hτ').1
    (descends_of_trivialFibration hq.1 (trivialFibrations_sliceScheme X e'))
  have hf := Prestack.dgPointsMap_algebra (schemeDeRhamPrestackMap f)
  have hsq : restriction q τ hτ ≫ restriction q r hrv =
      restriction q (Prestack.dgPointsMap (schemeDeRhamPrestackMap f)) hf ≫
        restriction q τ' hτ' := by
    rw [restriction_comp, restriction_comp]
    exact restriction_congr _ _ (sliceMap_sliceScheme X e m e' f
      ((Category.id_comp f).trans (Category.comp_id f).symm))
  have := quasicategory_sectionsOver hq.1 v
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)))
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra (schemeDeRham (pointSpec b)))
  have := quasicategory_sectionsOver hq.1 ((nerveElements (classicalPoints X) (X.mapsFrom b)).hom ≫
    Prestack.dgPoints.algebra X.deRham)
  obtain ⟨s, hs⟩ := exists_value_eq (q := q)
    (Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)) ≫ U)
    (by rw [Category.assoc, hU, Category.comp_id]) (fun e => hUc _)
  obtain ⟨G', hG'⟩ := exists_value_eq (q := q) (v := v) (c ≫ A')
    (by rw [Category.assoc, hA']) (fun e => hc' _)
  obtain ⟨-, -, T, -, H, hH₀, hH₁, hH⟩ := id hτT
  let eG := InfinityCat.MapEdge.component H hH₀ hH₁ G'
  have heG : IsInvertibleEdge eG := (isInvertibleEdge_iff_edge eG).2
    ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hH G'))
  have h₁ := isHomotopyEquivalence_mapSpaceMap_comp (hinv m hRa hm s (T.app _ G') hs)
    (isFullyFaithful_iff.1 hτT'.isFullyFaithful_mapSpace _ _)
  rw [← hsq] at h₁
  have h₂ := InfinityCat.MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left
    (isFullyFaithful_iff.1 hτT.isFullyFaithful_mapSpace _ _) h₁
  have h₃ := InfinityCat.MappingClass.isHomotopyEquivalence_of_isInvertibleEdge _ heG h₂
  have hloc := (isLocalAlong_sectionArrows_iff hq
    (A := Prestack.dgPoints.algebra X.deRham ≫ U) (A' := A')
    (by rw [Category.assoc, hU, Category.comp_id, hA']) (fun e => hUc _) hc' r c hrv
    (a := (restriction q τ hτ).app _ s) (b := G') ((value_restriction τ hτ s).trans
      ((congrArg (τ ≫ ·) hs).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ U) hτ).trans (Category.assoc _ _ _))))) hG').2 h₃
  let W : Over (Prestack.dgPoints X.deRham : SSet.{u + 1}) :=
    Over.mk (sectionArrows.proj q (Prestack.dgPoints.algebra X.deRham ≫ U) A')
  have hW : SSet.leftFibrations W.hom := sectionArrows.leftFibrations_proj hq
    (by rw [Category.assoc, hU, Category.comp_id, hA']) (fun e => hUc _) hc'
  let g : nerveElements (classicalPoints X) (X.mapsFrom b) ⟶ Over.mk (r ≫ c) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (sliceMap X m)))
  have : IsIso g :=
    have : IsIso ((Over.forget _).map g) := inferInstanceAs (IsIso (𝟙 _))
    isIso_of_reflects_iso g (Over.forget _)
  convert (isLocalAlong_of_isIso hW g).comp hloc using 1
  · rfl
  · exact Over.OverMorphism.ext (Category.id_comp _).symm

include hq hU hUc ha₀ hpairs ha hinv in
/-- **Maps out of the section are computed on the atlas.** -/
theorem isHomotopyEquivalence_restriction_slicePoints
    (u G : (sectionsOver q (Prestack.dgPoints.algebra X.deRham)) _⦋0⦌)
    (hu : InfinityCat.sectionsAt.value q _ _ u = Prestack.dgPoints.algebra X.deRham ≫ U) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (restriction q (slicePoints X a₀) rfl) u G) := by
  let A' := InfinityCat.sectionsAt.value q _ _ G
  have hA' : A' ≫ q = Prestack.dgPoints.algebra X.deRham :=
    (InfinityCat.sectionsAt.value_comp G).trans (baseAt_fst _)
  have hc' : ∀ e, IsCoCartesianEdge q (A'.app _ e) :=
    InfinityCat.sectionsAt.isCoCartesianEdge_value G
  have hA : (Prestack.dgPoints.algebra X.deRham ≫ U) ≫ q = A' ≫ q := by
    rw [Category.assoc, hU, Category.comp_id, hA']
  have hloc := isLocalAlong_slicePoints R ha₀ Q hpairs hq hA (fun e => hUc _) hc' ha
    fun {a b} m hRa hm => isLocalAlong_sliceMap_of_hinv hq hU hUc R Q hinv rfl hA' hc' m hRa hm
  refine (isLocalAlong_sectionArrows_iff hq hA (fun e => hUc _) hc' (slicePoints X a₀) (𝟙 _) rfl
    (hu.trans (Category.id_comp _).symm) (Category.id_comp A').symm).1 ?_
  convert hloc using 2
  exact Category.comp_id _

include hq hU hUc ha₀ hpairs ha hinv in
/-- **The atlas as a map of dg points** of the affine scheme of `a₀`, over the algebras, on which
maps out of the section are computed. -/
theorem exists_atlasMap :
    ∃ (σ : (Prestack.dgPoints (schemeDeRham (pointSpec a₀)) : SSet.{u + 1}) ⟶
        (Prestack.dgPoints X.deRham : SSet.{u + 1}))
      (hσ : σ ≫ Prestack.dgPoints.algebra X.deRham = Prestack.dgPoints.algebra _),
      ∀ u G : (sectionsOver q (Prestack.dgPoints.algebra X.deRham)) _⦋0⦌,
        InfinityCat.sectionsAt.value q _ _ u = Prestack.dgPoints.algebra X.deRham ≫ U →
          InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q σ hσ) u G) := by
  let e := 𝟙 (pointSpec a₀)
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations (trivialFibrations_sliceScheme X e)
  have hτ : sliceScheme X e ≫ Prestack.dgPoints.algebra _ =
      slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham := sliceScheme_algebra X e
  have hs' : s ≫ slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham =
      Prestack.dgPoints.algebra _ := by rw [← hτ, reassoc_of% hs]
  refine ⟨s ≫ slicePoints X a₀, (Category.assoc _ _ _).trans hs', fun u G hu => ?_⟩
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra X.deRham)
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra (schemeDeRham (pointSpec a₀)))
  have := quasicategory_sectionsOver hq.1 (slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham)
  have hd : Descends q (slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham) s := by
    rw [← hτ]
    exact (descends_of_trivialFibration hq.1 (trivialFibrations_sliceScheme X e)).of_comp_left
      (by rw [hs]; exact descends_id hq.1 _)
  rw [← restriction_comp (rfl : slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham = _) hs']
  have hse := (descends_iff_isEquivalence hs').1 hd
  have := hse.1
  exact isHomotopyEquivalence_mapSpaceMap_comp
    (isHomotopyEquivalence_restriction_slicePoints hq hU hUc R ha₀ Q hpairs ha hinv u G hu)
    (isFullyFaithful_iff.1 hse.isFullyFaithful_mapSpace _ _)

end DerivedGeometry.ClassicalPrestack

end
