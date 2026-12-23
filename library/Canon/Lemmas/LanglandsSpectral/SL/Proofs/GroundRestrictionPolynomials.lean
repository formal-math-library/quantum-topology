import Canon.Bridge.Proofs.DerivedGeometry.PolynomialDensity
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.FullPart
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionLift
import Canon.DerivedGeometry.AlgebrasAgree
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras

/-!
# Restricting polynomial algebras to the ground ring

A natural transformation from the algebra objects of polynomial algebras to the algebras over
themselves with quasi-isomorphisms as components is Cartesian, so restriction to the ground ring
carries polynomial algebras to their algebra objects.

## Main results

* `LanglandsSpectral.comp_algebraFamilyFibreIso_polynomial`: the algebra objects.
* `LanglandsSpectral.areNaturallyEquivalent_polynomial_groundRestriction`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- Naturally equivalent composites with a full inclusion come from natural equivalences. -/
theorem areNaturallyEquivalent_of_comp_fullInclusion {W P P' : SSet.{u}} {i : P ⟶ P'}
    (hi : IsFullInclusion i) {a b : W ⟶ P} (h : AreNaturallyEquivalent (a ≫ i) (b ≫ i)) :
    AreNaturallyEquivalent a b := by
  have := hi.mono
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨H', hH'⟩ := hi.exists_lift_cylinder H h₀ h₁
  refine ⟨H', ?_, ?_, fun w => ?_⟩
  · rw [← cancel_mono i, Category.assoc, hH', h₀]
  · rw [← cancel_mono i, Category.assoc, hH', h₁]
  · refine Generation.isInvertibleEdge_of_isFullInclusion hi _
      (isInvertibleEdge_of_edge_eq ?_ (hH w))
    show _ = i.app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH']
    rfl

/-- The sources of the comparison, as algebra objects of complexes, are the algebra objects of
the polynomial algebras. -/
theorem comp_algebraFamilyFibreIso_polynomial [Algebra ℚ k]
    {θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hθt : NFin.{u + 1} ◁ (ι₀ ≫ θ) ≫ algebraTuples k =
      NFin.{u + 1} ◁ polynomialIncl k ≫ algebraDiagramLift k ≫ (connectiveVect k).ι ≫
        (Mod (algebraVertex (groundSemifree k))).ι)
    {b : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ (groundAlgebras k : SSet.{u + 1})}
    (hb : b ≫ (groundAlgebras k).ι = ι₀ ≫ θ) :
    b ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom =
      (polynomialIncl k ≫ toAlgebraObjects k) ≫ connectiveAlgebrasMap k := by
  refine commutativeAlgebras_mod_hom_ext _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, algebraFamilyFibreIso_tuples,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb, hθt, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (NFin.{u + 1} ◁ polynomialIncl k ≫ ·) ?_
  rw [← Category.assoc (algebraDiagramLift k),
    ← Category.assoc (NFin.{u + 1} ◁ _) (commutativeAlgebraTuples _)]
  refine congrArg (· ≫ (Mod (algebraVertex (groundSemifree k))).ι) ?_
  rw [commutativeAlgebraTuples, ← MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.curry_eq_iff, Category.assoc]
  have hJ : connectiveAlgebrasMap k ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k)).ι =
      (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι ≫
        (ihom NFin.{u + 1}).map (connectiveVect k).ι := by
    dsimp only [connectiveAlgebrasMap, algebrasMap, sectionsPostcomposition]
    exact Subcomplex.lift_ι _ _
  refine Eq.trans ?_ (congrArg (toAlgebraObjects k ≫ ·) hJ).symm
  rw [← Category.assoc, toAlgebraObjects_ι, algebraDiagram, ← MonoidalClosed.curry_natural_right]
  rfl

/-- **Restriction to the ground ring carries polynomial algebras to their algebra objects.** -/
theorem areNaturallyEquivalent_polynomial_groundRestriction [Algebra ℚ k]
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
    (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
    {θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hθt : NFin.{u + 1} ◁ (ι₀ ≫ θ) ≫ algebraTuples k =
      NFin.{u + 1} ◁ polynomialIncl k ≫ algebraDiagramLift k ≫ (connectiveVect k).ι ≫
        (Mod (algebraVertex (groundSemifree k))).ι)
    (hθ₀ : ι₀ ≫ θ ≫ algebraFamilyProj k = SSet.const (algebraVertex (groundSemifree k)))
    (hθ₁ : ι₁ ≫ θ = polynomialYoneda k ≫ unitAlgebras k)
    (hθ : ∀ a, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace θ a)))
    {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
    (hG : G ≫ connectiveAlgebrasMap k =
      (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom) :
    AreNaturallyEquivalent (polynomialYoneda k ≫ G)
      (polynomialIncl k ≫ toAlgebraObjects k) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  let P := smallNerve.{u} (PolynomialAlgebraCat k)
  let Φ := algebraFamilyFibreIso (algebraVertex (groundSemifree k))
  let s := polynomialYoneda k ≫ unitAlgebras k
  let b : P ⟶ (groundAlgebras k : SSet.{u + 1}) :=
    Subcomplex.lift (ι₀ ≫ θ) (range_le_fibre _ _ _ (by rw [Category.assoc]; exact hθ₀))
  have hb : b ≫ (groundAlgebras k).ι = ι₀ ≫ θ := Subcomplex.lift_ι _ _
  -- both transformations are Cartesian and end at the algebras over themselves
  have h : AreNaturallyEquivalent (s ≫ U) b := by
    refine areNaturallyEquivalent_of_cartesian_coreflection (p := algebraFamilyProj k)
      (isStronglyInitial_groundSemifree k) (h₁ := s ▷ Δ[1] ≫ K) (h₂ := θ) ?_ hb.symm ?_
      (fun z => ?_) fun z => (isCartesianEdge_algebraFamilyProj_iff k _).2 (hθ z)
    · rw [ι₀_comp_assoc, hK₀]
      rfl
    · rw [ι₁_comp_assoc, hK₁, hθ₁, Category.comp_id]
    · rw [homotopyTrace_whiskerRight]
      exact (isCartesianEdge_algebraFamilyProj_iff k _).2 (hK _)
  have e : b ≫ Φ.hom = (polynomialIncl k ≫ toAlgebraObjects k) ≫ connectiveAlgebrasMap k :=
    comp_algebraFamilyFibreIso_polynomial hθt hb
  refine areNaturallyEquivalent_of_comp_fullInclusion (isFullInclusion_connectiveAlgebrasMap k) ?_
  rw [← e, Category.assoc, hG, ← Category.assoc, ← Category.assoc]
  exact h.comp_right Φ.hom

end LanglandsSpectral

end
