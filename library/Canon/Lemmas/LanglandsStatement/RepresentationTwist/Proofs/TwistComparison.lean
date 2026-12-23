/-
The twist of bundles on formal neighbourhoods and the twist of bundles on the curve.
-/
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.CentreTwist
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.NeighbourhoodTwist
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.ProductParts
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.TorsorsOfSystems
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.TwistedSystems

/-!
# Twists on formal neighbourhoods and on the curve

A torsor `E` with connection of the centre `Z` of a group `G` twists the `G`-bundles `P` with
connection on a curve: the twisted bundle `P ×^Z E` is induced from `P × E` along multiplication.
Its local system is the one of `P`, twisted by that of `E`, and on the formal neighbourhoods of
points of the curve it restricts to the twist of the restriction of `P`.

For finite `Z` these are the twists by all `Z`-torsors: each of them has a connection, and all maps
of torsors preserve it (`AlgebraicGeometry.SchemeTorsor.nonempty_connection_of_etale`,
`AlgebraicGeometry.SchemeTorsor.commutes_of_etale`).

## Main definitions

* `LanglandsStatement.IsLocalSystemOf ηZ E τ`: the map `τ` is the local system of `E`.

## Main results

* `LanglandsStatement.IsSystemFamily.centreTwist`: the local systems of the twisted bundles.
* `LanglandsStatement.representationTwist_centreTwist`: their restrictions to the formal
  neighbourhoods.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  ClassicalLanglands DerivedGeometry InfinityCat LanglandsTheory LanglandsSpectral SSet SatakeTheory
open scoped TensorProduct

namespace LanglandsStatement

/-- A twist is induced from the product with the torsor that twists. -/
theorem exists_pairSystems_hom_systemTwist {k : CommRingCat.{u}} {X H G F : Over (Spec k)}
    [GrpObj H] [GrpObj G] [GrpObj F] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {π₁ : H ⟶ G} {π₂ : H ⟶ F}
    [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)] (E : TorsorWithConnection F X) {ρ : G ⊗ F ⟶ G}
    [IsMonHom ρ] {π : H ⟶ G} [IsMonHom π] (h : lift π₁ π₂ ≫ ρ = π) :
    ∃ α : pairSystems π₁ π₂ E ⋙ LocalSystemPoint.induced X π ⟶ systemTwist ρ E,
      ∀ A, (LocalSystemPoint.toAlgebra X G).map (α.app A) = 𝟙 _ := by
  subst h
  exact ⟨(pairSystemsTwist π₁ π₂ E ρ).inv, fun _ => rfl⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Hz : Type u} [CommRing Hz] [HopfAlgebra k Hz] [Algebra.FinitePresentation k Hz]
  {BZ : Prestack k} {ηZ : classifyingPoints k Hz ⟶ BZ.obj} {τ : schemeDeRham X ⟶ BZ}
  {C : Type (u + 1)} [Category.{u} C]

/-- The local system of a torsor with connection over every algebra of a family. -/
theorem IsSystemFamily.comp_constantSystem
    {Θ : CommAlgCat.{u} k ⥤ LocalSystemPoint X ((Spec (.of Hz)).asOver (Spec (.of k)))}
    (hτ : IsSystemFamily ηZ Θ (constantSystem (𝟭 _) τ)) (r : C ⥤ CommAlgCat.{u} k) :
    IsSystemFamily ηZ (r ⋙ Θ) (constantSystem r τ) := by
  obtain ⟨hΘ, ψ, ρ, hρ, hψ, hρc, h⟩ := hτ
  exact ⟨congrArg (r ⋙ ·) hΘ, ψ, ρ, hρ, hψ, hρc,
    isClassifyingFamily_constantSystem (systemTorsors_forget hΘ) h⟩

variable (ηZ τ) in
/-- The map `τ` out of the de Rham prestack of the curve is the local system of the torsor `E` with
connection: over every algebra its values are the fibres of `E`. -/
def IsLocalSystemOf (E : TorsorWithConnection ((Spec (.of Hz)).asOver (Spec (.of k))) X) : Prop :=
  IsSystemFamily ηZ E.constantFamily (constantSystem (𝟭 _) τ)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}

/-- **The local systems of twisted bundles**: twisting bundles with connection by a torsor `E` of
the centre twists their local systems by that of `E`. -/
theorem IsSystemFamily.centreTwist {r : C ⥤ CommAlgCat.{u} k}
    {P : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hf : IsSystemFamily η P f) (hm : IsCentralAction η ηZ hi m)
    {E : TorsorWithConnection ((Spec (.of Hz)).asOver (Spec (.of k))) X}
    (hτ : IsLocalSystemOf ηZ τ E) :
    IsSystemFamily η (P ⋙ centreTwist hi E) (f ≫ (curveTwist X m τ).hom) := by
  obtain rfl := hf.1
  have := isIso_lift_includeBialgHom k H Hz
  have := isMonHom_centralMul_algHomEquivSpec hi
  let p₁ := algHomEquivSpec (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz)
  let p₂ := algHomEquivSpec (FDComod.includeRightBialgHom k H Hz : Hz →ₐ[k] H ⊗[k] Hz)
  let Q := P ⋙ pairSystems p₁ p₂ E
  have h₁ : IsSystemFamily η (Q ⋙ inducedSystems (FDComod.includeLeftBialgHom k H Hz) X) f :=
    hf.of_natTrans rfl (Functor.whiskerLeft P (pairSystemsFst p₁ p₂ E).hom) fun _ => rfl
  have h₂ : IsSystemFamily ηZ (Q ⋙ inducedSystems (FDComod.includeRightBialgHom k H Hz) X)
      (constantSystem (P ⋙ LocalSystemPoint.toAlgebra X _) τ) :=
    (IsSystemFamily.comp_constantSystem hτ _).of_natTrans rfl
      (Functor.whiskerLeft P (pairSystemsSnd p₁ p₂ E).hom) fun _ => rfl
  obtain ⟨α, hα⟩ := exists_pairSystems_hom_systemTwist E (lift_centralMul hi)
  exact (IsSystemFamily.comp_curveTwist hm h₁ h₂).of_natTrans rfl (Functor.whiskerLeft P α)
    fun c => hα (P.obj c)

/-- **The twists on formal neighbourhoods are the twists of bundles on the curve.**  Let the centre
`Z` of `G` act on the classifying stack of `G`.  The maps `τ` from the de Rham prestack of the curve
to `pt/Z` are the local systems of the `Z`-torsors `E` with connection on the curve.  For every
family `P` of `G`-bundles with connection on the curve, such as that of all of them, the restriction
of the twisted bundles `P ×^Z E` to the formal neighbourhoods of tuples of points is the twist by
`τ` of the restriction of `P`. -/
theorem representationTwist_centreTwist (hm : IsCentralAction η ηZ hi m) :
    (∀ τ : schemeDeRham X ⟶ BZ,
        ∃ E : TorsorWithConnection ((Spec (.of Hz)).asOver (Spec (.of k))) X,
          IsLocalSystemOf ηZ τ E) ∧
      ∀ E : TorsorWithConnection ((Spec (.of Hz)).asOver (Spec (.of k))) X,
        (∃ τ : schemeDeRham X ⟶ BZ, IsLocalSystemOf ηZ τ E) ∧
          ∀ τ, IsLocalSystemOf ηZ τ E →
            ∀ {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
              {P : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
              {f f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
                (localSystems X BG).obj},
              IsSystemFamily η P f → IsSystemFamily η (P ⋙ centreTwist hi E) f' →
                AreNaturallyEquivalentOver (representationPoints X BG).hom
                  (neighbourhoodFamily f ≫ representationTwist X m τ).left
                  (neighbourhoodFamily f').left := by
  refine ⟨exists_isSystemFamily_constantFamily hm.2.1, fun E =>
    ⟨exists_isSystemFamily_constantSystem hm.2.1 rfl, fun τ hτ C _ r P f f' hf hf' => ?_⟩⟩
  rw [neighbourhoodFamily_representationTwist]
  exact areNaturallyEquivalentOver_neighbourhoodFamily
    ((hf.centreTwist hm hτ).areNaturallyEquivalentOver hf' hm.1)

end LanglandsStatement

end
