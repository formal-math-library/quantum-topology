import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.MappingFibrationPaths
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSections

/-!
# Naturality of the map to sections

The map from maps into a mapping object to sections over a diagram is strictly natural in the
target.  For a map `f : N' ⟶ N` of generated left fibrations that carries the diagram of `N'` to
that of `N`, restriction of the ends along `f` corresponds to restriction of sections up to
homotopy: two transports of `N'` followed by `f` agree on constant arrows, and so are homotopic
over the base.

## Main results

* `InfinityCat.mappingFibration.curriedMap_postcomp`,
  `InfinityCat.mappingFibration.curriedMap_precomp_ends`: naturality of currying.
* `InfinityCat.mappingFibration.toSections_postcomp`: naturality in the target.
* `InfinityCat.mappingFibration.toSections_natural_of_eq`: naturality in the family.
* `InfinityCat.mappingFibration.exists_homotopy_toSections_precomp`: naturality in the
  generated fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W W' T : Over S}

/-- The triples of a cylinder are natural in the ends. -/
theorem cylinderTriple_endMap (T : Over S) (f : N' ⟶ N) (A : SSet.{u}) :
    cylinderTriple T.hom N'.hom A ≫ endMap (fst T.left A ≫ T.hom) f.left (Over.w f) =
      (endMap T.hom f.left (Over.w f) ▷ A) ≫ cylinderTriple T.hom N.hom A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, endMap_point, cylinderTriple_point, Category.assoc, cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp [endMap_point]
  · rw [Category.assoc, endMap_arrow, cylinderTriple_arrow, Category.assoc, cylinderTriple_arrow,
      whiskerRight_fst_assoc, endMap_arrow]
  · rw [Category.assoc, endMap_end, ← Category.assoc, cylinderTriple_end, Category.assoc,
      Category.assoc, cylinderTriple_end, whiskerRight_fst_assoc, endMap_end]

/-- Maps out of cylinders of triples are natural in the ends. -/
theorem cylinderAdjunct_precomp {A : SSet.{u}} (f : N' ⟶ N)
    (h : cylinderOver T A ⟶ mappingFibration N W) (h' : cylinderOver T A ⟶ mappingFibration N' W)
    (hh : h'.left = h.left ≫ (precomp f W).left) :
    cylinderAdjunct h' = (endMap T.hom f.left (Over.w f) ▷ A) ≫ cylinderAdjunct h := by
  obtain rfl : h' = h ≫ precomp f W := Over.OverMorphism.ext hh
  refine (congrArg (cylinderTriple T.hom N'.hom A ≫ ·) (adjunctMap_precomp f h)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ adjunctMap h) (cylinderTriple_endMap T f A)).trans (Category.assoc _ _ _))

/-- Currying is natural in the target. -/
theorem curriedMap_postcomp (T N : Over S) (g : W ⟶ W') :
    mapOver.postcomp T.hom (postcomp N g).left (Over.w (postcomp N g)) ≫ curriedMap T N W' =
      curriedMap T N W ≫ mapOver.postcomp (arrowTriples.hom T.hom N.hom) g.left (Over.w g) :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext
    (cylinderAdjunct_postcomp g (cylinderHom h) (cylinderHom
      ((mapOver.postcomp T.hom (postcomp N g).left (Over.w (postcomp N g))).app n h)) rfl)

/-- Currying takes restriction of the ends to restriction along the map of triples. -/
theorem curriedMap_precomp_ends (T : Over S) (f : N' ⟶ N) (W : Over S) :
    mapOver.postcomp T.hom (precomp f W).left (Over.w (precomp f W)) ≫ curriedMap T N' W =
      curriedMap T N W ≫
        mapOver.precomp (endMap T.hom f.left (Over.w f)) (endMap_hom _ _ _) W.hom :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext
    (cylinderAdjunct_precomp f (cylinderHom h) (cylinderHom
      ((mapOver.postcomp T.hom (precomp f W).left (Over.w (precomp f W))).app n h)) rfl)

variable {K K' : Over S}
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)

/-- **The map to sections is natural in the target.** -/
theorem toSections_postcomp (g : W ⟶ W') :
    mapOver.postcomp T.hom (postcomp N g).left (Over.w (postcomp N g)) ≫
        toSections W' ρ hρ u α β hα hβ hαβ =
      toSections W ρ hρ u α β hα hβ hαβ ≫
        mapOver.postcomp (α ≫ arrowTarget S) g.left (Over.w g) := by
  rw [toSections, toSections, ← Category.assoc, curriedMap_postcomp, Category.assoc,
    Category.assoc, mapOver.postcomp_precomp]

/-- **The map to sections is natural in the family**, for arrows given up to equality. -/
theorem toSections_natural_of_eq {T' : Over S} (k : T' ⟶ T)
    (α' β' : T'.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (hkα : (k.left ▷ K.left) ≫ α = α') (hkβ : (k.left ▷ K.left) ≫ β = β')
    (hα' : α' ≫ arrowSource S = fst T'.left K.left ≫ T'.hom)
    (hβ' : β' ≫ arrowSource S = snd T'.left K.left ≫ K.hom)
    (hαβ' : β' ≫ arrowTarget S = α' ≫ arrowTarget S) :
    mapOver.precomp k.left (Over.w k) (mappingFibration N W).hom ≫
        toSections W ρ hρ u α' β' hα' hβ' hαβ' =
      toSections W ρ hρ u α β hα hβ hαβ ≫
        mapOver.precomp (k.left ▷ K.left) (by rw [← hkα, Category.assoc]) W.hom := by
  subst hkα hkβ
  exact toSections_natural ρ hρ u α β hα hβ hαβ k

variable (ρ' : arrowTriples N'.hom (𝟙 S) ⟶ N'.left)
  (hρ' : ρ' ≫ N'.hom = arrowTriples.hom N'.hom (𝟙 S)) (u' : K' ⟶ N')

/-- Two transports followed by a map of fibrations agree on constant arrows. -/
theorem constTriple_transport_comp (f : N' ⟶ N)
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (hρc' : constTriple N'.hom (𝟙 S) ≫ ρ' = pullback.fst N'.hom (𝟙 S)) :
    constTriple N'.hom (𝟙 S) ≫ ρ' ≫ f.left =
      constTriple N'.hom (𝟙 S) ≫ arrowTriplesMap f.left (Over.w f) (𝟙 S) ≫ ρ := by
  let m : pullback N'.hom (𝟙 S) ⟶ pullback N.hom (𝟙 S) :=
    pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w f, pullback.condition])
  have e : constTriple N'.hom (𝟙 S) ≫ arrowTriplesMap f.left (Over.w f) (𝟙 S) =
      m ≫ constTriple N.hom (𝟙 S) := by
    refine triples_ext ?_ ?_ ?_
    · simp only [m, Category.assoc, arrowTriplesMap, triplesLift_point, constTriple_point,
        pullback.lift_fst, reassoc_of% (constTriple_point N'.hom (𝟙 S))]
    · simp only [m, Category.assoc, arrowTriplesMap, triplesLift_arrow, constTriple_arrow,
        pullback.lift_fst_assoc, reassoc_of% (Over.w f)]
    · simp only [m, Category.assoc, arrowTriplesMap, triplesLift_end, constTriple_end,
        pullback.lift_snd]
  rw [reassoc_of% hρc', reassoc_of% e, hρc, pullback.lift_fst]

/-- **The map to sections is natural in the generated fibration, up to homotopy.**  If `f`
carries the diagram `u'` to the restriction of `u` along `j`, restriction of the ends along `f`
followed by the sections over `K'` is homotopic to the sections over `K` restricted along `j`. -/
theorem exists_homotopy_toSections_precomp [SSet.Quasicategory S]
    (hN' : SSet.leftFibrations N'.hom) (hW : SSet.leftFibrations W.hom)
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (hρc' : constTriple N'.hom (𝟙 S) ≫ ρ' = pullback.fst N'.hom (𝟙 S))
    (f : N' ⟶ N) (j : K' ⟶ K) (hf : u' ≫ f = j ≫ u)
    (α' β' : T.left ⊗ K'.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (hjα : (T.left ◁ j.left) ≫ α = α') (hjβ : (T.left ◁ j.left) ≫ β = β')
    (hα' : α' ≫ arrowSource S = fst T.left K'.left ≫ T.hom)
    (hβ' : β' ≫ arrowSource S = snd T.left K'.left ≫ K'.hom)
    (hαβ' : β' ≫ arrowTarget S = α' ≫ arrowTarget S) :
    Nonempty (SSet.Homotopy
      (mapOver.postcomp T.hom (precomp f W).left (Over.w (precomp f W)) ≫
        toSections W ρ' hρ' u' α' β' hα' hβ' hαβ')
      (toSections W ρ hρ u α β hα hβ hαβ ≫
        mapOver.precomp (T.left ◁ j.left) (by rw [← hjα, Category.assoc]) W.hom)) := by
  let g : T.left ⊗ K'.left ⟶ arrowTriples N'.hom (𝟙 S) :=
    triplesLift N'.hom (𝟙 S) (snd _ _ ≫ u'.left) β' (α' ≫ arrowTarget S)
      (by rw [Category.assoc, Over.w u']; exact hβ'.symm)
      (hαβ'.trans (Category.comp_id _).symm)
  have hg : g ≫ arrowTriples.hom N'.hom (𝟙 S) = α' ≫ arrowTarget S :=
    (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (Category.comp_id _)
  obtain ⟨r, H, hr, -, h₀, h₁, hH⟩ := exists_deformation N'.hom (𝟙 S) hN'
  -- a map out of the triples of `N'` gives a homotopy of triples
  let Φ (a : arrowTriples N'.hom (𝟙 S) ⟶ N.left)
      (ha : a ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S)) :
      (T.left ⊗ K'.left) ⊗ Δ[1] ⟶ arrowTriples T.hom N.hom :=
    triplesLift T.hom N.hom (fst _ _ ≫ fst _ _) (fst _ _ ≫ α') ((g ▷ Δ[1]) ≫ H ≫ a)
      (by rw [Category.assoc, Category.assoc, hα'])
      (by
        simp only [Category.assoc, ha, hH, whiskerRight_fst_assoc, hg])
  let mid (a : arrowTriples N'.hom (𝟙 S) ⟶ N.left)
      (ha : a ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S)) :
      T.left ⊗ K'.left ⟶ arrowTriples T.hom N.hom :=
    triplesLift T.hom N.hom (fst _ _) α' (g ≫ a) hα'.symm
      ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ha).trans hg)).symm
  have hmid : ∀ a ha, mid a ha ≫ arrowTriples.hom T.hom N.hom = α' ≫ arrowTarget S := by
    intro a ha
    refine (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ha).trans hg)
  let a₁ : arrowTriples N'.hom (𝟙 S) ⟶ N.left := ρ' ≫ f.left
  let a₂ : arrowTriples N'.hom (𝟙 S) ⟶ N.left :=
    arrowTriplesMap f.left (Over.w f) (𝟙 S) ≫ ρ
  have ha₁ : a₁ ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S) := by
    rw [Category.assoc, Over.w f, hρ']
  have ha₂ : a₂ ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S) := by
    rw [Category.assoc, hρ, arrowTriplesMap_hom]
  have hra : ∀ a, a ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S) →
      (r ≫ constTriple N'.hom (𝟙 S) ≫ a) ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S) := fun a ha ↦ by
    rw [Category.assoc, Category.assoc, ha, constTriple_hom, hr]
  have hom : ∀ a ha, Nonempty (SSet.Homotopy
      (mapOver.precomp (mid a ha) (hmid a ha) W.hom)
      (mapOver.precomp (mid (r ≫ constTriple N'.hom (𝟙 S) ≫ a) (hra a ha))
        (hmid _ (hra a ha)) W.hom)) := by
    intro a ha
    refine exists_homotopy_precomp W.hom _ _ (Φ a ha) ?_ ?_ ?_
    · refine triples_ext ?_ ?_ ?_
      · simp only [Φ, mid, Category.assoc, triplesLift_point, SSet.ι₀_fst_assoc]
      · simp only [Φ, mid, Category.assoc, triplesLift_arrow, SSet.ι₀_fst_assoc]
      · simp only [Φ, mid, Category.assoc, triplesLift_end, SSet.ι₀_comp_assoc]
        rw [reassoc_of% h₀]
    · refine triples_ext ?_ ?_ ?_
      · simp only [Φ, mid, Category.assoc, triplesLift_point, SSet.ι₁_fst_assoc]
      · simp only [Φ, mid, Category.assoc, triplesLift_arrow, SSet.ι₁_fst_assoc]
      · simp only [Φ, mid, Category.assoc, triplesLift_end, SSet.ι₁_comp_assoc]
        rw [reassoc_of% h₁]
    · refine (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans ?_
      rw [Category.assoc, Category.assoc, ha, hH, whiskerRight_fst_assoc, hg]
  have hm : mid (r ≫ constTriple N'.hom (𝟙 S) ≫ a₁) (hra a₁ ha₁) =
      mid (r ≫ constTriple N'.hom (𝟙 S) ≫ a₂) (hra a₂ ha₂) := by
    simp only [mid, a₁, a₂, constTriple_transport_comp ρ ρ' f hρc hρc']
  have := hW.kanComplex_mapOver (α' ≫ arrowTarget S)
  obtain ⟨H₁⟩ := hom a₁ ha₁
  obtain ⟨H₂⟩ := hom a₂ ha₂
  have key : Nonempty (SSet.Homotopy (mapOver.precomp (mid a₁ ha₁) (hmid a₁ ha₁) W.hom)
      (mapOver.precomp (mid a₂ ha₂) (hmid a₂ ha₂) W.hom)) :=
    SSet.KanHomotopy.homotopy_trans ⟨H₁⟩ (SSet.KanHomotopy.homotopy_symm
      ⟨by
        refine cast (congrArg (SSet.Homotopy _) ?_) H₂
        exact precomp_congr hm.symm _ _⟩)
  obtain ⟨Hk⟩ := key
  have e₁ : sectionsTriple ρ' hρ' u' α' β' hα' hβ' hαβ' ≫ endMap T.hom f.left (Over.w f) =
      mid a₁ ha₁ := by
    refine triples_ext ?_ ?_ ?_
    · simp only [Category.assoc, endMap_point, sectionsTriple, mid, triplesLift_point]
    · simp only [Category.assoc, endMap_arrow, sectionsTriple, mid, triplesLift_arrow]
    · simp only [Category.assoc, endMap_end, sectionsTriple, mid, triplesLift_end_assoc,
        triplesLift_end, movedPoint, a₁, g]
  have e₂ : (T.left ◁ j.left) ≫ sectionsTriple ρ hρ u α β hα hβ hαβ = mid a₂ ha₂ := by
    refine triples_ext ?_ ?_ ?_
    · simp only [Category.assoc, sectionsTriple, mid, triplesLift_point, whiskerLeft_fst]
    · simp only [Category.assoc, sectionsTriple, mid, triplesLift_arrow, hjα]
    · simp only [Category.assoc, sectionsTriple, mid, triplesLift_end, movedPoint, a₂]
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ρ) (triples_ext ?_ ?_ ?_))).trans (Category.assoc _ _ _)
      · simp only [g, Category.assoc, arrowTriplesMap, triplesLift_point, triplesLift_point_assoc,
          whiskerLeft_snd_assoc]
        exact congrArg (snd _ _ ≫ ·) (congrArg CommaMorphism.left hf).symm
      · simp only [g, ← hjβ, Category.assoc, arrowTriplesMap, triplesLift_arrow]
      · simp only [g, ← hjα, Category.assoc, arrowTriplesMap, triplesLift_end]
  refine ⟨cast (congrArg₂ SSet.Homotopy ?_ ?_)
    (SSet.KanHomotopy.homotopyPrecomp (curriedMap T N W) Hk)⟩
  · rw [toSections]
    refine Eq.trans ?_ ((congrArg (· ≫ _) (curriedMap_precomp_ends T f W)).symm.trans
      (Category.assoc _ _ _))
    exact ((congrArg (curriedMap T N W ≫ ·) (precomp_congr e₁.symm _ _)).trans
      (congrArg (curriedMap T N W ≫ ·) (precomp_comp _ _ _ _ _).symm)).trans
        (Category.assoc _ _ _).symm
  · rw [toSections]
    exact ((congrArg (curriedMap T N W ≫ ·) (precomp_congr e₂.symm _ _)).trans
      (congrArg (curriedMap T N W ≫ ·) (precomp_comp _ _ _ _ _).symm)).trans
        (Category.assoc _ _ _).symm

end InfinityCat.mappingFibration

end
