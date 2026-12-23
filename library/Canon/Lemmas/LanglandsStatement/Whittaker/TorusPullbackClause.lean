import Canon.ClassicalLanglands.Pinning
import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusExponential
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback

/-!
# The coefficient of a torus is pullback to the point

On a prestack with contractible spaces of points pullback from the point is an equivalence, so
cohomology without shift, twisted by a sheaf isomorphic to the structure sheaf, reads a functor at
the point.  For a torus `Bun_{N,ρ(ω)}` is such a prestack and the exponential crystal pulls back to
the structure sheaf.

## Main results

* `LanglandsStatement.isPullbackToPoint_of_isTwistedCohomology`: the general statement.
* `LanglandsStatement.isPullbackToPoint_of_injective_torus`: the case of a torus.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- On a prestack with contractible spaces of points, cohomology without shift twisted by a sheaf
isomorphic to the structure sheaf is pullback to the point. -/
theorem isPullbackToPoint_of_isTwistedCohomology {X : SSet.{u + 1}} {Z : Prestack k}
    (hZ : SSet.trivialFibrations Z.proj) {Q : X ⟶ Prestack.QCoh Z}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : Nonempty (SSet.hoObj x ≅ SSet.hoObj (Prestack.structureSheaf Z)))
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x 0 c) :
    IsPullbackToPoint Q c := by
  have := quasicategory_dgAlgebra k
  have hπ := Prestack.isEquivalence_underlyingPullback_toPoint Z hZ
  have := hπ.1
  have := hπ.2.1
  have hp : IsSymmetricMonoidal (Prestack.qcohProj Z) :=
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨T, c₀, ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩, ⟨ε, hε₀, hε₁, hε⟩, hshift⟩ :=
    isTwistedCohomology_iff.1 hc
  obtain ⟨φ⟩ := hx
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq φ.hom
  have hconst : AreNaturallyEquivalent (SSet.const (X := X) x)
      (SSet.const (Prestack.structureSheaf Z)) :=
    areNaturallyEquivalent_const_of_edge e
      ((isInvertibleEdge_iff_isIso_class e).2 (he ▸ φ.isIso_hom))
  have hTQ : AreNaturallyEquivalent T Q :=
    hT.symm.trans (hp.areNaturallyEquivalent_fold_unit hF hG₀ hG₁
      (Prestack.isUnitVertex_structureSheaf Z) h₀ (h₁.trans hconst))
  have hc₀ : AreNaturallyEquivalent (c₀ ≫ Prestack.underlyingPullback (Prestack.toPoint Z)) T := by
    refine ⟨ε, hε₀, hε₁, fun z => ?_⟩
    obtain ⟨v, hv, -, hhom⟩ := hε z
    have h := isInvertibleEdge_homotopy_of_isHomTerminal hπ hv
    refine isInvertibleEdge_of_edge_eq (f := _) ?_ h
    change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
    rw [hhom, lift_whiskerRight_assoc, const_comp]
    exact congrArg (fun w => SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ ε))
      (InitialVertex.const_app_zero z _)
  have hcc₀ : AreNaturallyEquivalent c c₀ :=
    (areNaturallyEquivalent_iff_vertexIso.2 hshift).symm
  exact (hcc₀.comp_right _).trans (hc₀.trans hTQ)

open AlgebraicGeometry ClassicalLanglands HopfAlgebra

/-- For a torus the vacuum coefficient is pullback of crystals to the point. -/
theorem isPullbackToPoint_of_injective_torus {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X]
    {P : Pinning k H X} (hinj : Function.Injective P.torus)
    {C : Over (Spec (CommRingCat.of k))}
    {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {A : SSet.{u + 1}} {Q : A ⟶ Prestack.QCoh (bunUnipotentStack P.toBorelTorus C F).deRham}
    {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {d : ℤ}
    (hd : (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
      (F := F)).IsSmoothOfDimension d)
    {c : A ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology Q
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        (X := bunUnipotentStack P.toBorelTorus C F) (Y := ClassicalPrestack.affineLine k) χ)).app _ e)
      (2 * d) c) :
    IsPullbackToPoint Q c := by
  obtain rfl : d = 0 := BorelTorus.BunFixedTorus.eq_zero_of_isSmoothOfDimension hinj hd
  have := isEquivalence_bunUnipotentStack (P := P.toBorelTorus) (C := C) (F := F) hinj
  have hN : SSet.trivialFibrations (bunUnipotentStack P.toBorelTorus C F).deRham.proj :=
    ClassicalPrestack.trivialFibrations_deRham_proj _ fun R => by
      obtain ⟨a, ha⟩ := exists_point_of_injective hinj R
      exact ⟨a, ha⟩
  exact isPullbackToPoint_of_isTwistedCohomology hN (he.1.nonempty_iso_structureSheaf hN χ)
    (mul_zero (2 : ℤ) ▸ hc)

end LanglandsStatement

end
