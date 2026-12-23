import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GenericDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.InverseImageStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# Generic duality on the target of a smooth map

Let the complement of an open part of the source of a smooth map be given by smooth coordinates.
Near one of its points, the stalks of a complex on the target at the images of the points are dual
to those of the dual complex, with their Frobenius automorphisms.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isOpen_hasEigenvaluesIn`
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite WebsterWilliamson QuotientStack Weil
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The values of isomorphic functors have the same properties. -/
theorem prop_obj_of_iso {C D V : Type*} [Category* C] [Category* D] [Category* V]
    {P : ObjectProperty V} [P.IsStableUnderRetracts] {M M₁ : C ⥤ D} {U U₁ : D ⥤ V} {X : C}
    (h : P (U.obj (M.obj X))) (m : M ≅ M₁) (u : U ≅ U₁) : P (U₁.obj (M₁.obj X)) :=
  P.prop_of_retract (.ofIso (U.mapIso (m.app X) ≪≫ u.app _).symm) h

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic]
  {φ : Map S T} (hφ : φ.IsSmooth) {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {U V : OpenPart S} {r : ℕ} {c : Fin r → SemiInvariant S}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
    (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤))
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {x : S.Points A} (hx : IsAtlas x)
  (hVU : ¬ V.1 ≤ U.1)
  (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))

include hU hx hVU hc

/-- **Generic duality** on the target of a smooth map. Let the complex `C` have no stalks at the
images of the points of `U`, and stalks in degree `e` only at those of `V`. Let the points of `V`
outside `U` be the zeros of smooth coordinates. Near one of these points, every eigenvalue on the
stalks of `C` gives an eigenvalue on the stalks of the dual complex. -/
theorem exists_isOpen_hasEigenvaluesIn {C : Weil.RationalComplex T F E} {e : ℤ}
    (hC : ∀ P : GeometricPoint S F, P.point ∈ U.1 F →
      IsZeroAt ((pointMap hφ).obj P) ((toLarge _ F E).obj C))
    (hC' : ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F → ∀ {s : ℕ}
      (g : frobeniusPoint^[s] ((pointMap hφ).obj P).toPoint ≅ ((pointMap hφ).obj P).toPoint),
      ∀ j ≠ e, IsZero ((largeCohomology g j).obj ((toLarge _ F E).obj C))) :
    ∃ (O : Set (PrimeSpectrum (hx.1.scheme F).ring)) (x₀ : A →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx.1 x₀).prime ∈ O ∧ (atlasPoint F hx.1 x₀).point ∈ V.1 F ∧
      (atlasPoint F hx.1 x₀).point ∉ U.1 F ∧
      ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ hx.1.scheme F),
        Weil.spectrumMap f P.prime ∈ O → P.point ∈ V.1 F → P.point ∉ U.1 F →
        ∀ {s : ℕ} {i : frobeniusPoint^[s] P.toPoint ≅ P.toPoint}
          {g : frobeniusPoint^[s] ((pointMap hφ).obj P).toPoint ≅ ((pointMap hφ).obj P).toPoint},
          Nonempty (Weil.inverseImage F hφ (IntegerRing E) ⋙ systemStalk i ≅ systemStalk g) →
          s ≠ 0 → ∀ {B},
          HasEigenvaluesIn B ((largeDual E g (2 * r - e)).obj ((toLarge _ F E).obj C)).unop →
          HasEigenvaluesIn {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ r}
            ((largeCohomology g e).obj ((toLarge _ F E).obj C)) := by
  obtain ⟨Y, ⟨y⟩⟩ := exists_toLarge_iso hφ C
  have key {P : GeometricPoint S F} {s : ℕ} (i : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (j : ℤ) :
      ∃ g : frobeniusPoint^[s] ((pointMap hφ).obj P).toPoint ≅ ((pointMap hφ).obj P).toPoint,
        Nonempty ((largeCohomology g j).obj ((toLarge _ F E).obj C) ≅
          (largeCohomology i j).obj ((toLarge _ F E).obj Y)) := by
    obtain ⟨ε, hε⟩ := exists_toPoint_hom hφ P
    obtain ⟨g, ⟨a⟩⟩ := exists_iso_inverseImage hφ hε (R := IntegerRing E) i
    obtain ⟨b⟩ := nonempty_largeCohomology_iso hφ a j y
    exact ⟨g, ⟨b.symm⟩⟩
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h⟩ := RefinedNotions.exists_isOpen_hasEigenvaluesIn hU hx hVU hc
    (C := Y) (e := e) (fun P hP s i hs j v hv ↦ by
      obtain ⟨g, ⟨b⟩⟩ := key i j
      exact eq_zero_of_iso b (hC P hP s g hs j) hv) fun P hP s i hs j hj v hv ↦ by
      obtain ⟨g, ⟨b⟩⟩ := key i j
      by_cases hPU : P.point ∈ U.1 F
      · exact eq_zero_of_iso b (hC P hPU s g hs j) hv
      · exact eq_zero_of_isZero ((hC' P hP hPU g j hj).of_iso b.symm) v
  refine ⟨O, x₀, hO, h₁, h₂, h₃, fun P f hf hV hPU s i g ⟨a⟩ hs B hB ↦ ?_⟩
  obtain ⟨b⟩ := nonempty_largeCohomology_iso hφ a e y
  obtain ⟨b'⟩ := nonempty_largeDual_iso hφ a (2 * r - e) y
  refine (HasEigenvaluesIn _).prop_of_retract (.ofIso b.symm) (h P f hf hV hPU i hs (B := B) ?_)
  apply prop_obj_of_iso (P := (HasEigenvaluesIn B).op)
  case h => exact (HasEigenvaluesIn B).op.prop_of_retract (.ofIso b') hB
  all_goals exact Iso.refl _

end FurtherNotions.WebsterWilliamson
