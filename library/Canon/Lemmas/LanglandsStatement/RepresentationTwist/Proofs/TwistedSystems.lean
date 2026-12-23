/-
The local systems of twisted bundles with connection.
-/
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.InducedConnections
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.SystemFamilies
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.TwistedFamilies

/-!
# The local systems of twisted bundles with connection

The centre `Z` of a group `G` acts on the classifying stack of `G`, so a local system of `Z` on a
curve twists those of `G`.  Here a bundle with connection of `G × Z` gives bundles of `G` and of `Z`
along the projections and a third one, of `G`, along multiplication: its local system is the twist
of the first by that of the second.

## Main results

* `LanglandsStatement.IsSystemFamily.comp_curveTwist`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  InfinityCat InfinityCat.mappingFibration LanglandsSpectral SSet SSet.ArrowRetraction
  SatakeTheory SatakeTheory.DerivedFoundations ClassicalPrestack
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {C : Type (u + 1)} [Category.{u} C]
  {r : C ⥤ CommAlgCat.{u} k}

section Induced

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
  (P : C ⥤ LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))))

/-- Induced bundles are over the same algebras. -/
theorem comp_inducedSystems_toAlgebra :
    (P ⋙ inducedSystems π X) ⋙ LocalSystemPoint.toAlgebra X _ =
      P ⋙ LocalSystemPoint.toAlgebra X _ :=
  rfl

variable [CharZero k] [IsAlgClosed k] [Algebra.FinitePresentation k H'] {π P} {BG : Prestack k}
  {ψ : (torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}

/-- The torsors of induced bundles with connection are the induced torsors. -/
theorem isClassifyingFamily_inducedSystems_iff (hP : P ⋙ LocalSystemPoint.toAlgebra X _ = r) :
    IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
        (systemTorsors (P ⋙ inducedSystems π X)) f ↔
      IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
        (systemTorsors P ⋙ inducedTorsorFunctor π) f := by
  have h₁ := systemTorsors_forget (Φ := P ⋙ inducedSystems π X) hP
  have h₂ : (systemTorsors P ⋙ inducedTorsorFunctor π) ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    systemTorsors_forget hP
  refine ⟨fun h => h.of_natTrans h₁ h₂
      (Functor.whiskerLeft (P.prod (𝟭 _)) (inducedConnectionTorsors π X).hom)
      fun _ => inducedConnectionTorsors_base π X _,
    fun h => h.of_natTrans h₂ h₁
      (Functor.whiskerLeft (P.prod (𝟭 _)) (inducedConnectionTorsors π X).inv) fun a => ?_⟩
  have e := congrArg (LocallyTrivialTorsor.forget k H).map
    ((inducedConnectionTorsors π X).inv_hom_id_app ((P.prod (𝟭 _)).obj a))
  exact (Category.comp_id _).symm.trans (((LocallyTrivialTorsor.forget k H).map_comp _ _).symm.trans
    (e.trans ((LocallyTrivialTorsor.forget k H).map_id _)))

end Induced

variable [CharZero k] [IsAlgClosed k] {H Hz : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k Hz]
  {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
  {P : C ⥤ LocalSystemPoint X ((Spec (.of (H ⊗[k] Hz))).asOver (Spec (.of k)))}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {τ : schemeDeRham X ⟶ BZ}

/-- **The local systems of twisted bundles.**  Let `P` be a family of bundles with connection of
`G × Z` on the curve.  Twisting the local systems of the `G`-bundles that it induces along the first
projection by the local system of the `Z`-bundle that it induces along the second one gives the
local systems of the `G`-bundles that it induces along multiplication. -/
theorem IsSystemFamily.comp_curveTwist (hm : IsCentralAction η ηZ hi m)
    (hf : IsSystemFamily η (P ⋙ inducedSystems (FDComod.includeLeftBialgHom k H Hz) X) f)
    (hτ : IsSystemFamily ηZ (P ⋙ inducedSystems (FDComod.includeRightBialgHom k H Hz) X)
      (constantSystem r τ)) :
    IsSystemFamily η (P ⋙ inducedSystems (centreComul hi) X) (f ≫ (curveTwist X m τ).hom) := by
  obtain ⟨hP, ψ, ρ, hρ, hψ, hρc, h⟩ := hf
  have hP' := (comp_inducedSystems_toAlgebra _ P).symm.trans hP
  obtain ⟨ψZ, hψZ⟩ := exists_torsorsMap_isClassifyingStack hm.2.1
  exact ⟨(comp_inducedSystems_toAlgebra _ P).trans hP', ψ, ρ, hρ, hψ, hρc,
    (isClassifyingFamily_inducedSystems_iff hP').2
      (isClassifyingFamily_curveTwist hm hψ hψZ ((isClassifyingFamily_inducedSystems_iff hP').1 h)
        ((isClassifyingFamily_inducedSystems_iff hP').1
          (hτ.isClassifyingFamily hm.2.1 hψZ (hρ := hρ) hρc)))⟩

end LanglandsStatement

end
