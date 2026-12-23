import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints

/-!
# Local systems glue along two charts

An open immersion of schemes over `k` gives a Zariski open of de Rham prestacks.  So for a scheme
covered by two opens, maps out of its de Rham prestack into a left fibration with descent along
basic covers form the fibre product by paths of maps out of those of the opens over that of the
intersection.

## Main definitions

* `LanglandsStatement.chartDeRhamMap f`: the map of de Rham prestacks of a morphism of schemes.

## Main results

* `LanglandsStatement.isEquivalenceOver_chartGluing`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat Simplicial

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X U U₁ U₂ : Over (Spec (CommRingCat.of k))}

/-- The map of de Rham prestacks of a morphism of schemes over `k`. -/
def chartDeRhamMap (f : U ⟶ X) : (schemeDeRham U).obj ⟶ (schemeDeRham X).obj :=
  (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
    ((Scheme.schemePoints (CommRingCat.of k)).map f))).hom

/-- The map of de Rham prestacks of a composite. -/
theorem chartDeRhamMap_comp (f : U ⟶ U₁) (g : U₁ ⟶ X) :
    chartDeRhamMap (f ≫ g) = chartDeRhamMap f ≫ chartDeRhamMap g := by
  unfold chartDeRhamMap
  rw [Functor.map_comp]
  rfl

/-- The points of the de Rham prestack in the image of an open form a Zariski open. -/
theorem isZariskiOpen_chart (c : U ⟶ X) [IsOpenImmersion c.left] :
    IsZariskiOpen (animatedAlgebras.piZero k) (schemeDeRham X).obj.hom
      (deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map c)) :=
  isZariskiOpen_deRhamImage _ fun R _ p ↦
    (Scheme.exists_open_schemePoints c R p).imp fun _ hV _ g _ ↦ hV.2 g

/-- A point over the reduced quotient of a field lies in one of two covering opens. -/
theorem mem_chart_of_isField (c : U₁ ⟶ X) (d : U₂ ⟶ X) [IsOpenImmersion c.left]
    [IsOpenImmersion d.left] (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    (x : (schemeDeRham X).points _⦋0⦌)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (schemeDeRham X).obj.hom x)) :
    x ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map c) ∨
      x ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map d) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let R := (deRhamPointAt F x).1
  let p := (deRhamPointAt F x).2
  have hR : R = (CommAlgCat.nilradicalReduction k).obj
      (pointRing (animatedAlgebras.piZero k) (schemeDeRham X).obj.hom x) := deRhamPointAt_fst F x
  have : Subsingleton (PrimeSpectrum R) := by
    rw [hR]
    let := hx.toField
    exact (PrimeSpectrum.comap_injective_of_surjective
      (Ideal.Quotient.mk (nilradical (pointRing (animatedAlgebras.piZero k)
        (schemeDeRham X).obj.hom x))) Ideal.Quotient.mk_surjective).subsingleton
  have key : ∀ {Y : Over (Spec (CommRingCat.of k))} (e : Y ⟶ X) [IsOpenImmersion e.left]
      (q : PrimeSpectrum R), p.left q ∈ Set.range e.left →
      x ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map e) := by
    intro Y e _ q hq
    let z : ((algSpec (CommRingCat.of k)).obj (Opposite.op R)) ⟶ X := p
    have hr : Set.range z.left ⊆ Set.range e.left := by
      rintro _ ⟨q', rfl⟩
      obtain rfl : q' = q := Subsingleton.elim (α := PrimeSpectrum R) _ _
      exact hq
    refine ⟨Over.homMk (IsOpenImmersion.lift e.left z.left hr) ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    rw [← Over.w e, IsOpenImmersion.lift_fac_assoc, Over.w z]
    rfl
  rcases isEmpty_or_nonempty (PrimeSpectrum R) with hE | ⟨⟨q⟩⟩
  · left
    let z : ((algSpec (CommRingCat.of k)).obj (Opposite.op R)) ⟶ X := p
    have hr : Set.range z.left ⊆ Set.range c.left := by
      rintro _ ⟨q', rfl⟩
      exact (hE.false q').elim
    refine ⟨Over.homMk (IsOpenImmersion.lift c.left z.left hr) ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w z]
    rfl
  · exact (Set.eq_univ_iff_forall.1 hcov (p.left q)).imp (key c q) (key d q)

/-- **Local systems glue along two charts.** For a scheme covered by two opens, maps out of its
de Rham prestack into a left fibration with descent along basic covers are pairs of maps out of
the de Rham prestacks of the opens with a path on that of their intersection. -/
theorem isEquivalenceOver_chartGluing {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) W) :
    IsEquivalenceOver (mappingFibration (schemeDeRham X).obj W).hom
      (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) W)
        (mappingFibration.precomp (chartDeRhamMap b) W)).hom
      (pathFibreProduct.lift (mappingFibration.precomp (chartDeRhamMap c) W)
        (mappingFibration.precomp (chartDeRhamMap d) W)
        (by rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp',
          ← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w])).left := by
  have := animatedAlgebras.quasicategory k
  have : Mono c.left := inferInstance
  have : Mono c := (Over.forget _).mono_of_mono_map this
  have : Mono d := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono d.left))
  have : Mono a := hab.mono_fst_of_mono
  have : Mono (chartDeRhamMap c).left :=
    mono_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map c)
  have : Mono (chartDeRhamMap d).left :=
    mono_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map d)
  refine isEquivalenceOver_zariskiGluing (animatedAlgebras.piZero k) hW hbasic
    exists_edge_field (schemeDeRham X).property ?_ ?_ (isZariskiOpen_chart c) (isZariskiOpen_chart d)
    (range_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map c))
    (range_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map d)) (mem_chart_of_isField c d hcov)
  · rw [← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w]
  · refine isPullback_deRhamMap_ofFunctorMap ?_ (Scheme.injective_schemePoints_map a)
      (Scheme.injective_schemePoints_map c) (Scheme.injective_schemePoints_map d) fun R p q h ↦
        ⟨hab.lift p q h, hab.lift_fst p q h, hab.lift_snd p q h⟩
    rw [← Functor.map_comp, ← Functor.map_comp, hab.w]

end LanglandsStatement
