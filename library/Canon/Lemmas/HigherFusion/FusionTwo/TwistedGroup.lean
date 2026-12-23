/-
The linearised group with the pentagonator of a 4-cocycle.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal

/-!
# The twisted linearised group

The linearisation of a group `G` over a field `k` has the elements of `G` as objects, one
1-morphism at each of them and the scalars as 2-morphisms.  Multiplication in `G` and in `k` makes
it a monoidal bicategory, and a normalised 4-cocycle `ω` of `G` with values in the units of `k`
gives it another pentagonator: the one that multiplies by the values of `ω`.

## Main definitions

* `HigherFusion.twistedGroup`: the monoidal bicategory with this pentagonator.
-/

universe u v w

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

/-- The invertible 2-cell with scalar `c` between two 1-cells over one morphism. -/
def Linearisation.scaledCell {R : Type u} [CommRing R] {C : Type w} [Category.{v} C]
    {a b : Linearisation R C} {f g : a ⟶ b} (h : f.as = g.as) (c : Rˣ) : f ≅ g where
  hom := ⟨c, Or.inr h⟩
  inv := ⟨↑c⁻¹, Or.inr h.symm⟩
  hom_inv_id := hom_ext c.mul_inv
  inv_hom_id := hom_ext c.inv_mul

private theorem mul_congr {R : Type*} [Mul R] {r s r' s' : R} (hr : r = r') (hs : s = s') :
    r * s = r' * s' :=
  congrArg₂ (· * ·) hr hs

private theorem eq_of_eq_of_eq {R : Type*} {r s r' s' : R} (hr : r = r') (hs : s = s')
    (h : r' = s') : r = s :=
  hr.trans (h.trans hs.symm)

private theorem units_val_eq {R : Type*} [Monoid R] (u : Rˣ) : (u : R) = u := rfl

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- The pentagonator with the values of `ω` as scalars. -/
def twistedPentagonator (ω : (Fin 4 → G) → kˣ) :
    Pentagonator (Linearisation.tensorAssociator k (Discrete G)) where
  app A B C D := Linearisation.scaledCell (Subsingleton.elim _ _)
    (ω ![A.as.as, B.as.as, C.as.as, D.as.as])
  naturality {A B C D A' B' C' D'} f g h l := by
    obtain ⟨⟨A⟩⟩ := A
    obtain ⟨⟨B⟩⟩ := B
    obtain ⟨⟨C⟩⟩ := C
    obtain ⟨⟨D⟩⟩ := D
    obtain ⟨⟨A'⟩⟩ := A'
    obtain ⟨⟨B'⟩⟩ := B'
    obtain ⟨⟨C'⟩⟩ := C'
    obtain ⟨⟨D'⟩⟩ := D'
    obtain rfl : A = A' := f.as.1.1
    obtain rfl : B = B' := g.as.1.1
    obtain rfl : C = C' := h.as.1.1
    obtain rfl : D = D' := l.as.1.1
    refine hom_ext (Eq.trans (b := (ω ![A, B, C, D] : k) * 1) (mul_congr rfl ?_)
      (Eq.trans (b := 1 * (ω ![A, B, C, D] : k)) (mul_comm _ _) (mul_congr (Eq.symm ?_) rfl)))
    all_goals
      repeat first
        | exact rfl
        | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_

theorem scalar_twistedPentagonator (ω : (Fin 4 → G) → kˣ)
    (A B C D : Linearisation k (Discrete G)) :
    scalar ((twistedPentagonator ω).app A B C D).hom =
      (ω ![A.as.as, B.as.as, C.as.as, D.as.as] : k) :=
  rfl

theorem scalar_tensorIso3 {a b c d a' b' c' d' x y : Linearisation k (Discrete G)}
    {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {g₁ : a ⟶ x} {g₂ : x ⟶ d}
    {h₁ : a' ⟶ b'} {h₂ : b' ⟶ c'} {h₃ : c' ⟶ d'} {l₁ : a' ⟶ y} {l₂ : y ⟶ d'}
    (e : f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂) (e' : h₁ ≫ h₂ ≫ h₃ ≅ l₁ ≫ l₂) :
    scalar ((Linearisation.tensorAssociator k (Discrete G)).tensorIso3 e e').hom =
      scalar e.hom * scalar e'.hom := by
  have h : scalar ((Linearisation.tensorAssociator k (Discrete G)).tensorIso3 e e').hom =
    1 * (1 * (scalar e.hom * scalar e'.hom * 1)) := rfl
  simp only [h, one_mul, mul_one]

theorem twistedPentagonator_associahedron (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    (twistedPentagonator ω).Associahedron := by
  intro A B C D E
  refine hom_ext ?_
  simp only [bicategoricalComp, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
    scalar_tensorIso3, scalar_twistedPentagonator]
  apply eq_of_eq_of_eq
  case hr | hs =>
    repeat first
      | (with_reducible apply mul_congr)
      | (with_reducible exact units_val_eq _)
      | exact Eq.trans (b := 1) (by
          repeat first
            | exact rfl
            | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_) rfl
  case h =>
    simp only [one_mul, mul_one, ← mul_assoc]
    exact_mod_cast congrArg Units.val
      (hω.cocycle_eq A.as.as B.as.as C.as.as D.as.as E.as.as)

/-- The linearisation of a group, with the product of the group as tensor product and the
pentagonator of a normalised 4-cocycle. -/
def twistedGroup (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    MonoidalBicategory (Linearisation k (Discrete G)) where
  toTensorAssociator := Linearisation.tensorAssociator k (Discrete G)
  pentagonator := twistedPentagonator ω
  associahedron := twistedPentagonator_associahedron ω hω
  tensorUnit := Linearisation.tensorUnit k (Discrete G)
  twoUnitors := Linearisation.twoUnitors k (Discrete G)
  unitPrism₂ A B C := by
    refine hom_ext ?_
    simp only [bicategoricalComp, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_twistedPentagonator]
    apply eq_of_eq_of_eq
    case hr | hs =>
      repeat first
        | (with_reducible apply mul_congr)
        | (with_reducible exact units_val_eq _)
        | exact Eq.trans (b := 1) (by
            repeat first
              | exact rfl
              | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_) rfl
    case h =>
      simp only [one_mul, mul_one]
      exact (congrArg Units.val (hω.apply_eq_one _ ⟨1, rfl⟩)).trans Units.val_one
  unitPrism₃ A B C := by
    refine hom_ext ?_
    simp only [bicategoricalComp, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_twistedPentagonator]
    apply eq_of_eq_of_eq
    case hr | hs =>
      repeat first
        | (with_reducible apply mul_congr)
        | (with_reducible exact units_val_eq _)
        | exact Eq.trans (b := 1) (by
            repeat first
              | exact rfl
              | refine Linearisation.mul_eq_one_of_eq_one ?_ ?_) rfl
    case h =>
      simp only [one_mul, mul_one]
      exact (congrArg Units.val (hω.apply_eq_one _ ⟨2, rfl⟩)).trans Units.val_one

end HigherFusion
