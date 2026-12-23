/-
The characters of the sections of the centralisers with values in the functions on a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.CartanRing
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Top

/-!
# Characters of the sections of the centralisers

Let `S` be the Kostant slice of a principal triple of a connected semisimple group and let `v` be a
vector in the Lie algebra of a torus.  The symmetric algebra of the sections of the centralisers
over `S` has a character with values in the functions on this Lie algebra: it takes the gradient of
an invariant function to the derivative of its restriction to the torus along `v`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.character hehf φ v`: the character.

## Main results

* `FurtherTheory.GinzburgKazhdan.character_gradientSection`: its values at the gradients.
* `FurtherTheory.GinzburgKazhdan.conjChar_character`: the Weyl group permutes the characters.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]

/-- The gradient of a product of invariants. -/
theorem gradientSection_mul {S : Set (Dual ℂ G.LieAlg)} (P P' : InvariantRing G) :
    gradientSection S (P * P').2 = sliceRestriction S P.2.1 • gradientSection S P'.2 +
      sliceRestriction S P'.2.1 • gradientSection S P.2 := by
  refine Subtype.ext (ext_valueAt fun s ↦ ?_)
  change valueAt s (gradientSection S (P * P').2).1 = valueAt s
    (sliceRestriction S P.2.1 • (gradientSection S P'.2).1 +
      sliceRestriction S P'.2.1 • (gradientSection S P.2).1)
  simp only [map_add, valueAt_smul, valueAt_gradientSection, sliceEval_sliceRestriction]
  have h : differential (P * P').1 = _ := differential_eq
    ((isDifferential_differential P.2.1).mul (isDifferential_differential P'.2.1))
  simp only [gradient, h, map_add, map_smul]

/-- The gradient of a sum of invariants. -/
theorem gradientSection_add {S : Set (Dual ℂ G.LieAlg)} (P P' : InvariantRing G) :
    gradientSection S (P + P').2 = gradientSection S P.2 + gradientSection S P'.2 := by
  refine Subtype.ext (ext_valueAt fun s ↦ ?_)
  change valueAt s (gradientSection S (P + P').2).1 = valueAt s
    ((gradientSection S P.2).1 + (gradientSection S P'.2).1)
  simp only [map_add, valueAt_gradientSection]
  have h : differential (P + P').1 = _ := differential_eq
    ((isDifferential_differential P.2.1).add (isDifferential_differential P'.2.1))
  simp only [gradient, h, Pi.add_apply, map_add]

/-- The gradient of a constant. -/
theorem gradientSection_algebraMap {S : Set (Dual ℂ G.LieAlg)} (r : ℂ) :
    gradientSection S (algebraMap ℂ (InvariantRing G) r).2 = 0 := by
  refine Subtype.ext (ext_valueAt fun s ↦ ?_)
  rw [valueAt_gradientSection]
  have h : differential (algebraMap ℂ (InvariantRing G) r).1 = 0 :=
    differential_eq (isDifferential_const r)
  rw [gradient, h, Pi.zero_apply, map_zero]
  exact (map_zero _).symm

variable [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

/-- The invariant function that is a coordinate on the Kostant slice. -/
def coordinateInvariant (j : Fin (rank ℂ G.LieAlg)) : InvariantRing G :=
  ⟨_, sliceInvariant_mem hehf.1 hehf.2 (sliceCoord hehf j)⟩

/-- **The coordinates on the slice generate the invariants.** -/
theorem adjoin_range_coordinateInvariant :
    Algebra.adjoin ℂ (Set.range (coordinateInvariant hehf)) = ⊤ := by
  refine eq_top_iff.2 fun P _ ↦ ?_
  have hq : (fun v : LinearMap.ker (ad ℂ G.LieAlg f) ↦ P.1 (e + v)) ∈ polynomialFunctions ℂ _ :=
    ((isPolynomialMap_const e).add (isPolynomialMap_linear (Submodule.subtype _))).comp_mem P.2.1
  obtain ⟨p, hp⟩ := (sliceBasis hehf).exists_polynomialFunctionHom_eq hq
  rw [Algebra.adjoin_range_eq_range_aeval]
  refine ⟨p, (restrictSlice_bijective hehf).1 (ext_sliceEval fun s ↦ ?_)⟩
  obtain ⟨v, hv, hs⟩ := exists_killingVector_eq hehf s.2
  obtain ⟨n, rfl⟩ : ∃ n : LinearMap.ker (ad ℂ G.LieAlg f), (n : G.LieAlg) = v := ⟨⟨v, hv⟩, rfl⟩
  have h1 : sliceEval s (restrictSlice hehf P) = P.1 (e + n) := congrArg P.1 hs
  have h2 : (((sliceEval s).comp (restrictSlice hehf)).comp
      (MvPolynomial.aeval (coordinateInvariant hehf))) =
        MvPolynomial.aeval ((sliceBasis hehf).equivFun n) := MvPolynomial.algHom_ext fun j ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    refine (congrArg _ hs).trans ((sliceInvariant_apply hehf.1 hehf.2 _ hv).trans ?_)
    exact sliceCoord_apply hehf j n
  rw [h1, ← congrFun hp n, Basis.polynomialFunctionHom_apply]
  exact DFunLike.congr_fun h2 p

variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X)

/-- The character that takes the gradient of an invariant function to the derivative of its
restriction to the torus along a vector. -/
def character (v : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    CentraliserAlgebra (kostantSlice hehf) →ₐ[SliceRing (kostantSlice hehf)] CartanRing hehf φ :=
  SymmetricAlgebra.lift ((centraliserBasis hehf).constr (SliceRing (kostantSlice hehf)) fun j ↦
    CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ (coordinateInvariant hehf j)))

/-- **The value at the gradient of an invariant function.** -/
theorem character_gradientSection (v) (P : InvariantRing G) :
    character hehf φ v (SymmetricAlgebra.ι _ _ (gradientSection _ P.2)) =
      CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ P) := by
  have hP : P ∈ Algebra.adjoin ℂ (Set.range (coordinateInvariant hehf)) :=
    adjoin_range_coordinateInvariant hehf ▸ Algebra.mem_top
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨j, rfl⟩ := hP
    have h : gradientSection _ (coordinateInvariant hehf j).2 = centraliserBasis hehf j :=
      (centraliserBasis_apply hehf j).symm
    rw [h, character, SymmetricAlgebra.lift_ι_apply, Basis.constr_basis]
  | algebraMap r =>
    rw [gradientSection_algebraMap, map_zero, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
  | add P P' _ _ hP hP' => rw [gradientSection_add, map_add, map_add, hP, hP', map_add, map_add]
  | mul P P' _ _ hP hP' =>
    have h (Q Q' : InvariantRing G) : sliceRestriction (kostantSlice hehf) Q.2.1 •
        CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ Q') =
          CartanRing.restrict hehf φ Q •
            CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ Q') := by
      rw [Algebra.smul_def, smul_eq_mul]
      exact congrArg (· * _) (CartanRing.algebraMap_restrictSlice hehf φ Q)
    rw [gradientSection_mul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hP, hP', h,
      h, map_mul, Derivation.leibniz]

/-- Two characters are equal if they agree at the gradients of the invariant functions. -/
theorem character_ext {A : Type*} [CommRing A] [Algebra (SliceRing (kostantSlice hehf)) A]
    {χ χ' : CentraliserAlgebra (kostantSlice hehf) →ₐ[SliceRing (kostantSlice hehf)] A}
    (h : ∀ P : InvariantRing G, χ (SymmetricAlgebra.ι _ _ (gradientSection _ P.2)) =
      χ' (SymmetricAlgebra.ι _ _ (gradientSection _ P.2))) : χ = χ' := by
  refine SymmetricAlgebra.algHom_ext ((centraliserBasis hehf).ext fun j ↦ ?_)
  rw [centraliserBasis_apply]
  exact h (coordinateInvariant hehf j)

/-- The Weyl group permutes the characters. -/
theorem conjChar_character (w : torusWeylGroup φ) (v) :
    conjChar w (character hehf φ v) = character hehf φ (w • v) :=
  character_ext hehf fun P ↦ by
    rw [conjChar_apply, character_gradientSection, character_gradientSection,
      CartanRing.smul_derivative, CartanRing.smul_restrict]

/-- Every function that the Weyl group fixes has a gradient. -/
theorem exists_forall_character_eq {ι Y : Type*} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y}
    {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : RootDecomposition φ R)
    {a : CartanRing hehf φ} (ha : ∀ w : torusWeylGroup φ, w • a = a) :
    ∃ x, ∀ v, character hehf φ v x = CartanRing.derivative hehf φ v a := by
  have := CartanRing.isInvariant hehf F
  obtain ⟨r, rfl⟩ := Algebra.IsInvariant.isInvariant (A := SliceRing (kostantSlice hehf)) a ha
  obtain ⟨P, rfl⟩ := (restrictSlice_bijective hehf).2 r
  exact ⟨_, fun v ↦ by
    rw [character_gradientSection hehf φ v P, CartanRing.algebraMap_restrictSlice]⟩

end FurtherTheory.GinzburgKazhdan
