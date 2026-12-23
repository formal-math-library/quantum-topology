import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HasDegree
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# The stalks of perverse complexes on irreducible closed substacks

On an open part of every irreducible closed substack, of dimension `m` in the variety, the stalks of
a complex with a perverse shift `d` vanish in the degrees above `d - m`. Those of the sections with
support in the closed substack vanish in the degrees below `d - m`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasGenericBounds S F E d v X`: bounds for the degrees and weights of
  the stalks of the complex `X`, on an open part of every irreducible closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isZero_largeCohomology`: the stalks.
* `FurtherNotions.WebsterWilliamson.exists_isZero_largeSupport`: the sections with support.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {U U' V : OpenPart S} {P : GeometricPoint S F} {n : ℕ}
  (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)

/-- A projective system that is torsion on an open substack has torsion stalks at its points. -/
theorem isTorsion_systemStalk_of_restriction {ℓ : ℕ} (hP : P.point ∈ V.1 F) {A : WeilSystem S F R}
    (hA : IsTorsion ℓ ((Weil.restriction F V R).obj A)) :
    IsTorsion ℓ ((systemStalk f ⋙ productRep R).obj A) :=
  ((hA.map (Weil.restriction F V R).leftAdjoint).map (systemStalk f ⋙ productRep R)).of_iso
    ((productRep R).mapIso ((extendedStalkIso R f hP).symm.app A))

variable {ℓ : ℕ} {L : Plus (WeilSystem S F R)} {e j : ℤ}

/-- The stalks of a complex at the points of a closed substack are torsion in large degrees. -/
theorem HasDegree.isTorsion_systemStalk (h : HasDegree ℓ U V e L) (hP : P.point ∈ V.1 F)
    (hP' : P.point ∉ U.1 F) (hj : e < j) :
    IsTorsion ℓ ((systemStalk f ⋙ productRep R).obj ((Plus.homologyFunctor _ j).obj L)) :=
  have := isIso_systemStalk_map f ((cokernel.π (Adjunction.ofIsRightAdjoint
    (Weil.restriction F U R)).counit).app ((Plus.homologyFunctor _ j).obj L))
      (isIso_memberStalk_cokernel_π hP' _)
  (isTorsion_systemStalk_of_restriction f hP (h.isTorsion_cokernel j hj)).of_iso
    ((productRep R).mapIso (@asIso _ _ _ _ _ this))

/-- The stalks of the sections with support in a closed substack are torsion in small degrees. -/
theorem HasDegree.isTorsion_systemStalk_support (h : HasDegree ℓ U' V e L) (hU : U.1 ≤ U'.1)
    (hV : V.1 ⊓ U'.1 ≤ U.1) (hP : P.point ∈ V.1 F) (hj : j < e) :
    IsTorsion ℓ ((systemStalk f ⋙ productRep R).obj ((Plus.homologyFunctor _ j).obj
      ((supportPart F R U).rightDerivedFunctorPlus.obj L))) :=
  have ⟨i⟩ := nonempty_restriction_support_iso hU hV (F := F) L
  isTorsion_systemStalk_of_restriction f hP ((h.isTorsion_support j hj).of_iso
    (((Weil.restriction F V R).mapDerivedPlusHomologyIso j).symm.app _ ≪≫
      (Plus.homologyFunctor _ j).mapIso i ≪≫
        ((Weil.restriction F V R).mapDerivedPlusHomologyIso j).app _))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {X : Weil.RationalComplex S F E} {d : ℤ}

/-- The degrees of a shifted complex. -/
theorem hasPerverseDegrees_shift (h : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧)) {a b : ℤ}
    (hab : a + b = d) : Weil.HasLattice (HasPerverseDegrees ℓ) ((X⟦a⟧)⟦b⟧) :=
  ObjectProperty.prop_of_iso _ ((shiftFunctorAdd' _ a b d hab).app X) h

variable {U : OpenPart S} {m : ℕ} (hU : Adic.IsIrreducibleComplement U)
  (hm : Adic.IsComplementDim U m)

include hU hm

/-- The stalks of a complex with a perverse shift, at the points of an open part of an irreducible
closed substack. -/
theorem exists_isZero_largeCohomology (h : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧)) :
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
      ∀ {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ}, d - m < j →
        IsZero ((largeCohomology φ j).obj ((toLarge S F E).obj X)) := by
  obtain ⟨L, ⟨s⟩, hL⟩ := exists_hasDegree h
  obtain ⟨V, hV, hL⟩ := hL U m hU hm
  exact ⟨V, hV, fun P hP hP' _ φ _ hj ↦ prop_largeCohomology (A := IsZero) s φ
    (((hL.isTorsion_systemStalk φ hP hP' hj).map (extendRep _ _ _)).isZero (AlgebraicClosure ℚ_[ℓ])
      (Fact.out : ℓ.Prime).ne_zero)⟩

/-- The stalks of the sections of a complex with a perverse shift that have support in a closed
substack, at the points of an open part of an irreducible one. -/
theorem exists_isZero_largeSupport (h : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧)) :
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ V' U' : OpenPart S, V'.1 ≤ V.1 → U'.1 ≤ U.1 →
      V'.1 ⊓ U.1 ≤ U'.1 → ∀ P : GeometricPoint S F, P.point ∈ V'.1 F →
        ∀ {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ}, j < d - m →
          IsZero ((largeSupport E U' ⋙ largeCohomology φ j).obj ((toLarge S F E).obj X)) := by
  obtain ⟨L, ⟨s⟩, hL⟩ := exists_hasDegree h
  obtain ⟨V, hV, hL⟩ := hL U m hU hm
  exact ⟨V, hV, fun V' U' hV' hU' hVU P hP _ φ _ hj ↦ prop_largeSupport (A := IsZero) s φ U'
    ((((hL.mono hV').isTorsion_systemStalk_support φ hU' hVU hP hj).map (extendRep _ _ _)).isZero
      (AlgebraicClosure ℚ_[ℓ]) (Fact.out : ℓ.Prime).ne_zero)⟩

omit hU hm

variable (S F E) in
/-- On an open part of every irreducible closed substack, of dimension `m` in the variety, the
stalks of the complex vanish in the degrees larger than `d - m`, and in degree `j` they have weights
at most `v + j`. -/
def HasGenericBounds (d v : ℤ) : ObjectProperty (Weil.RationalComplex S F E) := fun X ↦
  ∀ (U : OpenPart S) (m : ℕ), Adic.IsIrreducibleComplement U → Adic.IsComplementDim U m →
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
      HasStalkBounds P (d - m) v X

variable {v : ℤ}

theorem HasGenericBounds.of_distTriang {T : Triangle (Weil.RationalComplex S F E)}
    (hT : T ∈ distTriang _) (h₁ : HasGenericBounds S F E d v T.obj₁)
    (h₃ : HasGenericBounds S F E d v T.obj₃) : HasGenericBounds S F E d v T.obj₂ :=
  fun U m hU hm ↦ by
    obtain ⟨V₁, hV₁, h₁⟩ := h₁ U m hU hm
    obtain ⟨V₃, hV₃, h₃⟩ := h₃ U m hU hm
    obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₃
    exact ⟨V, hVU, fun P hP hP' ↦ .of_distTriang hT (h₁ P (hV _ _ _ hP) hP')
      (h₃ P (hV' _ _ _ hP) hP')⟩

/-- The stalks of a complex with a perverse shift and bounded weights. -/
theorem HasGenericBounds.of_hasPerverseDegrees (h : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧))
    {u : ℤ} (h' : Weil.HasWeightLE u X) (hu : u ≤ v) : HasGenericBounds S F E d v X :=
  fun U m hU hm ↦ by
    obtain ⟨V₁, hV₁, h₁⟩ := exists_isZero_largeCohomology hU hm h
    obtain ⟨V₂, hV₂, h₂⟩ := exists_isZero_largeCohomology hU hm
      (hasPerverseDegrees_shift h (a := 1) (b := d - 1) (by lia))
    obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₂
    refine ⟨V, hVU, fun P hP hP' ↦ ⟨fun φ _ hj ↦ h₁ P (hV _ _ _ hP) hP' φ hj,
      fun φ _ hj ↦ h₂ P (hV' _ _ _ hP) hP' φ (by lia), fun φ hr j ↦ ?_⟩⟩
    have huv : u + j ≤ v + j := by lia
    obtain ⟨p, hp, h₃, h₄⟩ := isKilledBy_of_hasWeightLE h' φ hr j
    exact ⟨p, hp, fun α hα ↦ (h₃ α hα).imp fun _ h ↦ ⟨h.1.trans huv, h.2⟩, h₄⟩

end FurtherNotions.WebsterWilliamson
