import Canon.Lemmas.GeometricCanonicalBasis.FlagLine
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineClass
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup

/-!
# The complex `L_ν` for a sequence that repeats a vertex

For a graph without arrows let `ν` be the sequence of the pairs `(i, 1)`, `(i, 1)`. Then the variety
of stable flags of type `ν` is a projective line, and `L_ν` is its cohomology.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- An object with a basis is the sum of the other object and a shift of it. -/
theorem IsShiftedBasis.nonempty_iso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {S P : C} {n : ℤ}
    {u : S ⟶ P} {x : ShiftedHom S P n} (h : IsShiftedBasis u x) {m : ℤ} (hm : n + m = 0) :
    Nonempty (P ≅ S ⊞ S⟦m⟧) := by
  have : IsIso (biprod.desc (u⟦n⟧' ) x) := h
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor C m)
  exact ⟨((shiftFunctorCompIsoId C n m hm).app P).symm ≪≫
    (shiftFunctor C m).mapIso (asIso (biprod.desc (u⟦n⟧' ) x)).symm ≪≫
      (shiftFunctor C m).mapBiprod _ _ ≪≫
        biprod.mapIso ((shiftFunctorCompIsoId C n m hm).app S) (Iso.refl _)⟩

/-- For a graph without arrows let `ν` be the sequence of the pairs `(i, 1)`, `(i, 1)`. Then `L_ν`
is the sum of two copies of the constant sheaf, placed in the degrees `0` and `2`. -/
theorem nonempty_flagDirectImage_iso_biprod {I Ω : Type u} [Finite I] [IsEmpty Ω] {out inn : Ω → I}
    {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {d : I → ℕ}
    {i : I} (hd : ∑ r, flagType ![(i, 1), (i, 1)] r = d) :
    Nonempty (flagDirectImage out inn k ℓ d ![(i, 1), (i, 1)] ≅
      AdicComplex.constant ℓ _ ⊞ (AdicComplex.constant ℓ _)⟦(-2 : ℤ)⟧) := by
  classical
  let e : I → ℕ := Pi.single i 1
  have hν : ![e, e] = flagType ![(i, 1), (i, 1)] := by
    funext r
    fin_cases r <;> simp [flagType, e]
  obtain rfl : e + e = d := by
    rw [← hd, ← hν, Fin.sum_univ_two]
    rfl
  obtain ⟨L⟩ := nonempty_projectiveLine_flagMap (out := out) (inn := inn) (k := k) (e := e) (i := i)
    (by simp [e]) fun j hj => by simp [e, hj]
  let s := repSpace out inn k (e + e) ↘ Spec (.of k)
  have : IsIso s := isIso_repSpace_over isEmptyElim
  let f := flagMap out inn k (e + e) ![e, e]
  have sq : IsPullback (𝟙 _) (f ≫ s) f (inv s) := .of_horiz_isIso ⟨by simp⟩
  obtain ⟨x, hx⟩ := exists_isClassBasis hℓ (L.baseChange sq)
  have key : Nonempty ((AdicComplex.pushforward ℓ (flagMap out inn k (e + e) ![e, e])).obj
      (AdicComplex.constant ℓ _) ≅ AdicComplex.constant ℓ _ ⊞ (AdicComplex.constant ℓ _)⟦-2⟧) :=
    (hx s f (𝟙 _) (.of_horiz_isIso ⟨by simp⟩)).nonempty_iso (by norm_num)
  rwa [hν] at key

end ComparisonTheorems.GeometricCanonicalBasis
