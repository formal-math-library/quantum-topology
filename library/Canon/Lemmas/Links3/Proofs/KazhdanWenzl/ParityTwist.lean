/-
The braided categorification with a negated braiding is the official parity twist.
-/
import Canon.KazhdanWenzl.ParityTwist
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist

/-!
# The twist along a parity by the sign

The braided categorification `𝒞.negate γ` has the objects, the morphisms and the tensor product of
`𝒞`, and the braiding of two odd objects is negated.  This is the official twist
`TubaWenzl.ParityTwist γ ξ` for `ξ = -1`, whose associativity and unit isomorphisms do not change.

## Main results

* `Published3.Links.ParityTwist.parityTwist_eq_negate`: the official twist by `-1` is the type of
  objects of `𝒞.negate γ` with its structures.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology TubaWenzl

universe w' w v u

namespace Published3.Links.ParityTwist

/-- Two monoidal structures are equal when their data are. -/
theorem monoidal_ext {C : Type u} [Category.{v} C] {M N : MonoidalCategory C}
    (h : M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- Two monoidal structures with a braiding are equal when the monoidal structures and the braiding
isomorphisms are. -/
theorem sigma_ext {C : Type u} [Category.{v} C] {M N : MonoidalCategory C}
    {β : @BraidedCategory C _ M} {β' : @BraidedCategory C _ N} (h : M = N)
    (hβ : ∀ X Y, β.braiding X Y ≍ β'.braiding X Y) :
    (⟨M, β⟩ : (M : MonoidalCategory C) × @BraidedCategory C _ M) = ⟨N, β'⟩ := by
  subst h
  cases β
  cases β'
  congr
  funext X Y
  exact eq_of_heq (hβ X Y)

section Trivial

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The trivial scalars multiply an object by the identity. -/
theorem scale_one (X : C) : γ.scale (fun _ => (1 : k)) X = 𝟙 X := by
  simp only [Grading.scale, one_smul]
  exact Grading.sum_degrees_proj γ X

/-- The twist by the trivial cocycle has the same monoidal structure. -/
theorem twistMonoidal_one (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) (h : ω = 1) :
    γ.twistMonoidal ω hω = inferInstanceAs (MonoidalCategory C) := by
  subst h
  refine monoidal_ext ?_
  have hl : (fun X : C => γ.twistLeftUnitor (1 : G → G → G → kˣ) X) = fun X => λ_ X :=
    funext fun X => Iso.ext (by simp [Grading.twistLeftUnitor, scale_one])
  have hr : (fun X : C => γ.twistRightUnitor (1 : G → G → G → kˣ) X) = fun X => ρ_ X :=
    funext fun X => Iso.ext (by simp [Grading.twistRightUnitor, scale_one])
  have ha : (fun X Y Z : C => γ.twistAssociator (1 : G → G → G → kˣ) X Y Z) =
      fun X Y Z => α_ X Y Z :=
    funext fun X => funext fun Y => funext fun Z => γ.twistAssociator_one X Y Z
  change MonoidalCategoryStruct.mk _ _ _ _ _ _ _ _ = MonoidalCategoryStruct.mk _ _ _ _ _ _ _ _
  congr

end Trivial

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- **The official twist along a parity by `-1`** is the type of objects of the braided
categorification with the negated braiding, with its structures. -/
theorem parityTwist_eq_negate (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (h : (-1 : kˣ) ^ 4 = 1) :
    TubaWenzl.ParityTwist γ (-1 : kˣ) h = ⟨(𝒞.negate γ).C, inferInstance, inferInstance,
      inferInstance, (𝒞.negate γ).monoidal, (𝒞.negate γ).braided⟩ := by
  have hs := sigma_ext (M := γ.twistMonoidal (cyclicAssoc (-1 : kˣ))
      (isAbelianMulCocycle₃_cyclic (n := 2) (-1 : kˣ) h h).1) (N := (𝒞.negate γ).monoidal)
    (β := γ.twistBraided (isAbelianMulCocycle₃_cyclic (n := 2) (-1 : kˣ) h h))
    (β' := (𝒞.negate γ).braided)
    (twistMonoidal_one γ _ _ (funext fun a => funext fun b => funext fun c =>
      cyclicAssoc_eq_one (n := 2) (-1 : kˣ) neg_one_sq a b c)) fun _ _ => HEq.rfl
  exact congrArg (fun p : (M : MonoidalCategory 𝒞.C) × @BraidedCategory 𝒞.C _ M =>
    (⟨𝒞.C, inferInstance, inferInstance, inferInstance, p.1, p.2⟩ :
      (D : Type u) × (_ : Category.{v} D) × (_ : Preadditive D) × (_ : Linear k D) ×
        (_ : MonoidalCategory D) × BraidedCategory D)) hs

end Published3.Links.ParityTwist
