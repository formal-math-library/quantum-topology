import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExtension

/-!
# The root character at a point with given transitions

On the two charts of a coordinate of the curve a point of `Bun_{N,F}` is given by a point of the
unipotent radical on the overlap. The character of `Bun_{N,F}` given by extension classes is a sum
over the simple roots of functionals of the coordinates of this point.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCover.ReadsCoordinates`: characters of `Bun_{N,F}` evaluate the
  coordinates of transitions by functionals.
* `LanglandsStatement.HasRootFunctionals`: functionals that vanish on Čech differences.

## Main results

* `LanglandsStatement.IsRootCharacter.exists_hasRootFunctionals`: the root character.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands.CurveBridge HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra AlgebraicGeometry.SplitTorus
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

variable (D) in
/-- A character of `Bun_{N,F}` evaluates the coordinates `a` of transitions on two charts by the
functionals `l` on the overlap, one for every simple root. -/
def _root_.ClassicalLanglands.Picard.TwoChartCover.ReadsCoordinates
    (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)
    (l : P.simpleRoots → Module.Dual k (chartAlg X.hom (D.U₀ ⊓ D.U₁)))
    (a : P.simpleRoots → H ⧸ P.radical) : Prop :=
  ∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (_ : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {A : CommAlgCat.{u} k} {g : Points k (H ⧸ P.radical) (chartAlg X.hom (D.U₀ ⊓ D.U₁) ⊗[k] A)}
    {E : SchemeTorsor P.toBorelTorus.borelGroup (X ⊗ affineBase A)} {u : E.tot ⟶ F.tot}
    {x₀ : (c.frame A).piece₀ ⟶ E.tot} {x₁ : (c.frame A).piece₁ ⟶ E.tot}
    (_ : (c.frame A).IsTransition (borelProjection r) P.toBorelTorus.torusInclusion
      P.toBorelTorus.radicalInclusion E u x₀ x₁
        (radicalPoint ((chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).obj A) g))
    (hu : InducesTorusTorsor (fst X _) E F u)
    {G : SchemeTorsor P.toBorelTorus.ambientGroup (X ⊗ affineBase A)} {w : E.tot ⟶ G.tot}
    (hw : InducesGroupTorsor (𝟙 _) E G w),
    lineValue ψ (⟨⟨A, E⟩, u, hu, G, w, hw⟩ : BunUnipotentPoint P.toBorelTorus X F) =
      ∑ᶠ α, TensorProduct.lid k A ((l α).rTensor A (pointHom g (a α)))

/-- A character of `Bun_{N,F}` given by functionals on the overlap of two charts, one for every
simple root `α`, that vanish on the Čech differences of the line of `α`: where a bundle has a
transition, they evaluate its coordinates of the simple roots. -/
def HasRootFunctionals
    (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)
    (l : P.simpleRoots → Module.Dual k (chartAlg X.hom (D.U₀ ⊓ D.U₁))) : Prop :=
  (∀ α, LinearMap.range (lineDifference
      (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀))
      (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁))
        (c.point (Multiplicative.ofAdd α.1))) ≤ LinearMap.ker (l α)) ∧
    ∃ a : P.simpleRoots → H ⧸ P.radical,
      (∀ α, a α ∈ (CharacterAction.conjugation P.isNormalised_radical).grading α.1 ∧ a α ≠ 0) ∧
        D.ReadsCoordinates c ψ l a

include hG hc₀ hc₁ in
/-- **The root character at a point with given transitions**: the coordinates of the simple
roots are evaluated by functionals on the overlap, none of which is zero. -/
theorem IsRootCharacter.exists_hasRootFunctionals [IsSmoothProjectiveCurve X.hom]
    {ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hψ : IsRootCharacter P F ψ) : ∃ l, HasRootFunctionals c ψ l ∧ ∀ α, l α ≠ 0 := by
  classical
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨s, hs, hsum⟩ := hψ.exists_isExtensionMultiple hG
  choose ξ a W i π hz ha hS hsplit hext using hs
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  choose l hl0 hl hval using fun α : P.simpleRoots ↦ exists_rootFunctional hG hρ D.isAffineOpen₀
    D.isAffineOpen₁ h₀₁ D.sup_eq_top c hc₀ hc₁ α.2 (ha α) (hS α) (hsplit α) (hext α)
  refine ⟨l, ⟨fun α ↦ (hl α).ge, fun α ↦ P.toBorelTorus.radicalRestriction (a α),
    fun α ↦ ⟨(ha α).radicalRestriction_mem_grading, fun h ↦ ?_⟩, fun {r} hr _ _ _ _ _ _ hE _ _ _ _ ↦
      ?_⟩, hl0⟩
  · obtain ⟨v, hv⟩ := (ha α).exists_toForm_eq_one hG α.2
    exact zero_ne_one ((map_zero _).symm.trans ((congrArg _ h.symm).trans hv))
  · obtain rfl : r = ρ := DFunLike.ext _ _ fun f ↦ hinj ((hr f).trans (hρ f).symm)
    exact (hsum _).trans (finsum_congr fun α ↦ hval α hE)

end LanglandsStatement
