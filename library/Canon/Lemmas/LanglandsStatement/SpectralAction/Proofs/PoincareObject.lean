import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.CorepresentingArrow
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.OppositeCharacter
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.Coefficient

/-!
# The vacuum Poincaré object corepresents the vacuum coefficient

The vacuum coefficient of a half-twisted crystal is its cohomology on the stack of `N`-bundles with
the torus bundle `ρ(ω)`, twisted by the exponential crystal of the character `χ`.  The source's
object `p_! (χ^* exp)` corepresents the cohomology twisted by the opposite character.  This is the
same functor, as the torus moves `χ` to its opposite.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.7 and 1.3.8, with
footnote 6.

## Main results

* `LanglandsStatement.isCorepresentedBy_iff_isPoincareObject`: the comparison.
* `LanglandsStatement.exists_isPoincareObject`: the vacuum Poincaré object exists.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat
  SSet Simplicial Opposite SatakeTheory.CoarseFunctor MainEquivalence.VacuumUnique
  DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf toPoint point)

namespace LanglandsStatement

/-- The product of a sheaf with an inverse and a shift is a shifted inverse -/
theorem isShiftedInverse_of_isShift {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
    {x x' y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)))
    (hy : IsShift (QCoh Z : SSet.{u + 1}) (-n) x' y) : IsShiftedInverse x n y := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh Z
  have hZ := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨v, hv⟩ := exists_isShift_of_isStableCategory hS (-n) (structureSheaf Z)
  obtain ⟨y', hy'⟩ := exists_isTensorWith_const v x'
  exact isShiftedInverse_of_isTensorWith hx hv (isTensorWith_const_congr hy' ⟨.refl _⟩ ⟨.refl _⟩
    ((isShift_tensor_unit hv (hy'.comm hZ)).nonempty_iso hS (.refl _) hy))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {P : Pinning k H Λ} {θ : X.left.Modules}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **The universal arrow to an object that corepresents the vacuum coefficient**, from the
exponential crystal of any root character. -/
theorem _root_.SatakeTheory.CoarseFunctor.IsVacuumCoefficient.exists_isUniversalArrow
    (hH : IsReductive k H) (hc : IsVacuumCoefficient P θ coeff) (hA : IsCorepresentedBy coeff A)
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {d : ℤ}
    (hd : (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
      (F := F)).IsSmoothOfDimension d) {V : ModuleCat.{u} k} [hV : Module.Invertible k V]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
    {E : (QCoh (bunUnipotentStack P.toBorelTorus X F).deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : IsShift (QCoh _ : SSet.{u + 1}) (-(2 * d))
      ((underlyingPullback (deRhamMap χ)).app _ e) E) :
    ∃ a : Edge E (((halfTwisted L).ι ≫ underlyingPullback (deRhamMap
        (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))).app _ A),
      IsUniversalArrow ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap
        (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) a := by
  -- the cohomology twisted by the opposite character
  obtain ⟨c, h⟩ := (coefficient_clauses hH
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)
    (BasedFunctor.comp χ (lineNegation k)) he (2 * d)).1
  have hc' : IsRootCoefficient P θ c :=
    ⟨F, BasedFunctor.comp χ (lineNegation k), e, d, V, hV, i, hF, hχ.neg hH, he, hd, h⟩
  have hx : IsTensorWith ((underlyingPullback (deRhamMap χ)).app _ e)
      (SSet.const
        ((underlyingPullback (deRhamMap (BasedFunctor.comp χ (lineNegation k)))).app _ e) :
        Δ[0] ⟶ QCoh (bunUnipotentStack P.toBorelTorus X F).deRham)
      (SSet.const (structureSheaf _)) := by
    have := quasicategory_dgAlgebra k
    exact (isTensorWith_twist_neg (isCoCartesianFamily_moduleFamilyProj k)
      he.1.isTensorWith_lineNegation (deRhamMap χ)).comm
        (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
  exact (hA.of_areNaturallyEquivalent
    (hc'.areNaturallyEquivalent hH hc.isRootCoefficient)).exists_isUniversalArrow _
      ((isShiftedInverse_of_isShift hx hE).isMapsAlong
        (hasSmallFillers_bunUnipotentStack hH F) hx h)

/-- **The vacuum Poincaré object corepresents the vacuum coefficient**, and every object that
corepresents it is a vacuum Poincaré object. -/
theorem isCorepresentedBy_iff_isPoincareObject (hH : IsReductive k H)
    (hc : IsVacuumCoefficient P θ coeff) : IsCorepresentedBy coeff A ↔ IsPoincareObject P θ A := by
  refine ⟨fun hA => ?_, fun ⟨F, χ, e, d, V, hV, i, E, hF, hχ, he, hd, hE, a, ha⟩ => ?_⟩
  · obtain ⟨F, χ, e, d, V, hV, i, hF, hχ, he, hd, -⟩ := id hc
    obtain ⟨E, hE⟩ := exists_isShift_of_isStableCategory (Prestack.isStableCategory_qcoh _)
      (-(2 * d)) ((underlyingPullback (deRhamMap χ)).app _ e)
    exact ⟨F, χ, e, d, V, hV, i, E, hF, hχ, he, hd, hE,
      hc.exists_isUniversalArrow hH hA hF hχ.isRootCharacter he hd i hE⟩
  · obtain ⟨A₀, Ψ, -, hΨ, hR⟩ :=
      SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hH hc
    have hA₀ : IsCorepresentedBy coeff A₀ := ⟨Ψ, hΨ, hR⟩
    obtain ⟨a₀, ha₀⟩ := hc.exists_isUniversalArrow hH hA₀ hF hχ.isRootCharacter he hd i hE
    have := (isStableCategory_halfTwisted L).quasicategory
    have := (Prestack.isStableCategory_qcoh
      (bunUnipotentStack P.toBorelTorus X F).deRham).quasicategory
    obtain ⟨γ, hγ, -⟩ := ha₀.exists_iso ha
    exact hA₀.of_iso (@asIso _ _ _ _ _ hγ)

/-- **The vacuum Poincaré object exists.** -/
theorem exists_isPoincareObject (hH : IsReductive k H) (hc : IsVacuumCoefficient P θ coeff) :
    ∃ A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, IsPoincareObject P θ A :=
  have ⟨A, Ψ, _, hΨ, hR⟩ :=
    SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hH hc
  ⟨A, (isCorepresentedBy_iff_isPoincareObject hH hc).1 ⟨Ψ, hΨ, hR⟩⟩

end LanglandsStatement

end
