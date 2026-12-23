import Canon.Lemmas.LambdaLattice.Associated.SelfTail
import Canon.Lemmas.LambdaLattice.Associated.SelfTrace

/-!
# The λ-lattice associated with an object of a monoidal category acting on itself

For a monoidal category `C` with a dagger, acting on itself, the conditions of
`LambdaLattice.IsAssociated` for an object `X`, the functor `c ↦ c ⊗ Y` and the families made
from `R̄ : 𝟙 ⟶ X ⊗ Y` and `R : 𝟙 ⟶ Y ⊗ X` can be checked in the tensor product of `C` alone:
this is `LambdaLattice.IsAssociated.of_self`. The homomorphisms `φ j` are the given `ψ j`
composed with the identifications `TensorCat.toSelfEnd X Y j`.
-/

universe v u

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- For a monoidal category acting on itself, a λ-lattice `L` is associated with `X`, the
functor `c ↦ c ⊗ Y` and the families made from `R̄` and `R` as soon as the conditions of
`LambdaLattice.IsAssociated` hold in the form written with the tensor product of `C` alone:
for the alternating products `selfObj X Y j`, the inclusions `f ↦ f ▷ Z`, the algebras
`1 ⊗ End (selfTail X Y i n)` carried along `selfSplit X Y i n`, the iterated partial trace
`selfTrace` and the morphisms `selfCupAt`. -/
theorem IsAssociated.of_self {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] {X Y : C} (Rbar : 𝟙_ C ⟶ X ⊗ Y)
    (R : 𝟙_ C ⟶ Y ⊗ X)
    (hsol : IsStandardSolution C X (selfConj C Y) (selfCup Rbar) (selfCap R) L.modulus)
    (ψ : ∀ j : ℕ, End (selfObj X Y j) →ₐ[ℂ] 𝔄)
    (hinj : ∀ j, Function.Injective (ψ j))
    (hstar : ∀ j (f : selfObj X Y j ⟶ selfObj X Y j), ψ j (dagger f) = star (ψ j f))
    (hincl : ∀ j (f : End (selfObj X Y j)), ψ (j + 1) (f ▷ selfFactor X Y j) = ψ j f)
    (halg : ∀ i n, (L.alg i (i + n) : Set 𝔄) = ψ (i + n) '' {h | ∃ g : End (selfTail X Y i n),
      h = (selfSplit X Y i n).hom ≫ selfObj X Y i ◁ g ≫ (selfSplit X Y i n).inv})
    (htr : ∀ j (f : End (selfObj X Y j)),
      selfTrace Rbar R j f = ((L.modulus : ℂ) ^ j * L.tr (ψ j f)) • 𝟙 (𝟙_ C))
    (hjones : ∀ j, L.e (j + 1) = ψ (j + 2) ((L.modulus : ℂ)⁻¹ •
      (dagger (selfCupAt Rbar R j) ≫ selfCupAt Rbar R j))) :
    L.IsAssociated X (selfConj C Y) (selfCup Rbar) (selfCap R) := by
  refine ⟨hsol, fun j => (ψ j).comp (toSelfEnd X Y j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (hinj j).comp (toSelfEnd_injective X Y j)
  · intro j f
    change ψ j (toSelfEnd X Y j (dagger f)) = star (ψ j (toSelfEnd X Y j f))
    rw [toSelfEnd_dagger, hstar]
  · intro j f
    change ψ (j + 1) (toSelfEnd X Y (j + 1) ((altFactor C X (selfConj C Y) j).map f)) =
      ψ j (toSelfEnd X Y j f)
    rw [toSelfEnd_map_altFactor, hincl]
  · intro i n
    rw [halg]
    exact (congrArg (ψ (i + n) '' ·) (toSelfEnd_image_altTailEnd X Y i n).symm).trans
      (Set.image_image _ _ _)
  · intro j f
    rw [altTrace_eq_selfTrace, htr]
    rfl
  · intro j
    rw [hjones j]
    exact congrArg (ψ (j + 2)) (toSelfEnd_smul_dagger_altCup_comp Rbar R j _).symm

end LambdaLattice
