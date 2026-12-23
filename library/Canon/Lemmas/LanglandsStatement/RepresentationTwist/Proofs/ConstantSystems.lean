/-
The local system on a curve of a torsor with connection.
-/
import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.SystemFamilies
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.TwistedFamilies

/-!
# The local system of a torsor with connection

A torsor with connection on a curve `X` has inverse images over all algebras.  There is a map from
the de Rham prestack of `X` to the classifying stack whose values are their fibres.

## Main results

* `LanglandsStatement.exists_isSystemFamily_constantSystem`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat InfinityCat.mappingFibration
open LanglandsSpectral SSet SSet.ArrowRetraction

/-- Maps that are equivalent over the algebras classify the same torsors. -/
theorem DerivedGeometry.IsClassifyingFamily.of_equivalent {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]
    {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k} {BG : Prestack k}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {N : Over (animatedAlgebras k : SSet.{u + 1})} {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
    {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
    {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
    {Φ : C × J ⥤ LocallyTrivialTorsor k H}
    {f f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}
    (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f)
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (h : AreNaturallyEquivalentOver (mappingFibration N BG.obj).hom f.left f'.left) :
    IsClassifyingFamily r q ψ ρ hρ u' Φ f' := by
  obtain ⟨K, h₀, h₁, hK, -⟩ := h.exists_invertibleTransformation
  have e : SSet.π₀.mk (vertexOfMap f'.left (Over.w f')) =
      SSet.π₀.mk (vertexOfMap f.left (Over.w f)) :=
    (SSet.π₀.sound (mapOverEdge _ _ K (hK.trans (congrArg (fst _ _ ≫ ·) (Over.w f))) h₀ h₁)).symm
  rw [isClassifyingFamily_iff_π₀ hΦ] at hf ⊢
  refine Eq.trans ?_ hf
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **A torsor with connection has a local system**: if `Θ` is a torsor with connection over every
algebra, natural in the algebra, there is a map out of the de Rham prestack of the curve that is the
local system of `Θ` over every algebra. -/
theorem exists_isSystemFamily_constantSystem (hη : IsClassifyingStack k H η)
    {Θ : CommAlgCat.{u} k ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hΘ : Θ ⋙ LocalSystemPoint.toAlgebra X _ = 𝟭 _) :
    ∃ τ : schemeDeRham X ⟶ BG, IsSystemFamily η Θ (constantSystem (𝟭 _) τ) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := exists_isSystemFamily hη hΘ
  obtain ⟨h, h₀, h₁, hs⟩ := (isStronglyInitial_ofAlgebraFunctor_ground k).exists_contraction
  let o : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  obtain ⟨L, -, -, hL, hLo⟩ := exists_map_of_contraction (π := 𝟙 (animatedAlgebras k))
    (π' := (localSystems X BG).proj) (localSystems X BG).property (m := g.left.app _ o)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) _) o).symm h h₀ h₁ hs
  let c : Over.mk (𝟙 (animatedAlgebras k)) ⟶ mappingFibration (schemeDeRham X).obj BG.obj :=
    Over.homMk (SSet.ι₁ ≫ L) hL
  obtain ⟨G, K, hK, hK₀, hK₁⟩ := exists_homotopy_composeSection c
  have : Quasicategory (mappingFibration (schemeDeRham X).obj BG.obj).left :=
    quasicategory_points (localSystems X BG)
  have hp : leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  have := hp.innerFibration
  let w := animatedAlgebras.ofAlgebraFunctor k
  have hw : (w ≫ c.left) ≫ (localSystems X BG).proj = w :=
    (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (Over.w c)).trans (Category.comp_id _))
  have e₁ : AreNaturallyEquivalentOver (localSystems X BG).proj g.left (w ≫ c.left) := by
    refine areNaturallyEquivalentOver_of_initial hp
      CommAlgCat.isInitialSelf (hw.trans (Over.w g).symm) ?_
    have e : SSet.const (X := Δ[0]) o ≫ g.left = SSet.const (X := Δ[0]) o ≫ w ≫ c.left := by
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hLo.symm
    rw [e]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have e₂ : AreNaturallyEquivalentOver (localSystems X BG).proj (w ≫ c.left)
      (w ≫ (composeSection G).left) :=
    CatTransfer.areNaturallyEquivalentOver_comp_left w
      (areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (𝟙 _))
        (Q := (localSystems X BG).obj) hp K hK₀ hK₁ (hK.trans (Category.comp_id _).symm))
  obtain ⟨-, ψ, ρ, hρ, hψ, hρc, hf⟩ := hg
  exact ⟨ObjectProperty.homMk G, hΘ, ψ, ρ, hρ, hψ, hρc,
    hf.of_equivalent (systemTorsors_forget hΘ) (areNaturallyEquivalentOver_trans e₁ e₂)⟩

end LanglandsStatement

end
