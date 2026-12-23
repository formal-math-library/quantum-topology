/-
Interchange lemmas for the operator of the sideways crossing.
-/
import Canon.Lemmas.KacMoody.CalcSwap
import Canon.Lemmas.KacMoody.CalcInv

/-!
# Interchange of sideways crossings with the other generators

The lemmas `KacMoody.sw_K₁_K₂_g` of `Canon.Lemmas.KacMoody.CalcSwap` for the operator
`KacMoody.Zsigma` of the sideways crossing against dots, crossings, units and counits, with
`g ≤ 2` letters between them: the instances that the proofs use.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- Interchange: a dot and, on its right next to it, a sideways crossing can be applied in either
order. -/
theorem sw_dot_sigma_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ ((1, i₂) :: (-1, j₂) :: v) (Zsigma a ((1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma a ((1, i₁) :: ur) i₂ j₂ v (Zdot a ur i₁ ((-1, j₂) :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_dot_unit_0, sw_dot_cross_1, sw_dot_counit_2]

/-- Interchange: a sideways crossing and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_sigma_dot_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ ((1, i₂) :: v) (Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v f) =
      Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v (Zsigma a ur i₁ j₁ ((1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_dot_0, sw_cross_dot_1, sw_unit_dot_2]

/-- Interchange: a sideways crossing and, on its right next to it, a crossing
    can be applied in either
order. -/
theorem sw_sigma_cross_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ ((1, i₂) :: (1, j₂) :: v) (Zcross a ((1, i₁) :: (-1, j₁) :: ur) i₂ j₂ v f) =
      Zcross a ((-1, j₁) :: (1, i₁) :: ur) i₂ j₂ v (Zsigma a ur i₁ j₁ ((1, j₂) ::
          (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_cross_0, sw_cross_cross_1, sw_unit_cross_2]

/-- Interchange: a sideways crossing and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_sigma_unit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ v (Zunit a ((1, i₁) :: (-1, j₁) :: ur) i₂ v f) =
      Zunit a ((-1, j₁) :: (1, i₁) :: ur) i₂ v (Zsigma a ur i₁ j₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_unit_0, sw_cross_unit_1, sw_unit_unit_2]

/-- Interchange: a counit and, on its right next to it, a sideways crossing can be applied in either
order. -/
theorem sw_counit_sigma_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ ((1, i₂) :: (-1, j₂) :: v) (Zsigma a ur i₂ j₂ v f) =
      Zsigma a ((-1, i₁) :: (1, i₁) :: ur) i₂ j₂ v (Zcounit a ur i₁ ((-1, j₂) :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_unit_0, sw_counit_cross_1, sw_counit_counit_2]

/-- Interchange: a power of a dot and, on its right next to it, a sideways crossing
    can be applied in either
order. -/
theorem sw_dots_sigma_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ ((1, i₂) :: (-1, j₂) :: v) ^ m₁) (Zsigma a ((1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma a ((1, i₁) :: ur) i₂ j₂ v ((Zdot a ur i₁ ((-1, j₂) :: (1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_sigma_0 a ur i₁ i₂ j₂ v g) m₁ f

/-- Interchange: a sideways crossing and, on its right next to it, a power of a dot
    can be applied in either
order. -/
theorem sw_sigma_dots_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ ((1, i₂) :: v) ((Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v ^ m₂) (Zsigma a ur i₁ j₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_sigma_dot_0 a ur i₁ j₁ i₂ v g) m₂ f

/-- Interchange: a dot and, on its right behind one letter, a sideways crossing
    can be applied in either
order. -/
theorem sw_dot_sigma_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: (1, i₂) :: (-1, j₂) :: v) (Zsigma a (p :: (1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma a (p :: (1, i₁) :: ur) i₂ j₂ v (Zdot a ur i₁ (p :: (-1, j₂) :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_dot_unit_1, sw_dot_cross_2, sw_dot_counit_3]

/-- Interchange: a sideways crossing and, on its right behind one letter, a dot
    can be applied in either
order. -/
theorem sw_sigma_dot_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ (p :: (1, i₂) :: v) (Zdot a (p :: (1, i₁) :: (-1, j₁) :: ur) i₂ v f) =
      Zdot a (p :: (-1, j₁) :: (1, i₁) :: ur) i₂ v (Zsigma a ur i₁ j₁ (p :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_dot_1, sw_cross_dot_2, sw_unit_dot_3]

/-- Interchange: a sideways crossing and, on its right behind one letter, a counit
    can be applied in either
order. -/
theorem sw_sigma_counit_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ (p :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (p :: (1, i₁) ::
        (-1, j₁) :: ur) i₂ v f) =
      Zcounit a (p :: (-1, j₁) :: (1, i₁) :: ur) i₂ v (Zsigma a ur i₁ j₁ (p :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_counit_1, sw_cross_counit_2, sw_unit_counit_3]

/-- Interchange: a power of a dot and, on its right behind one letter, a sideways crossing
    can be applied in either
order. -/
theorem sw_dots_sigma_1 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ (p :: (1, i₂) :: (-1, j₂) :: v) ^ m₁) (Zsigma a (p :: (1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma a (p :: (1, i₁) :: ur) i₂ j₂ v ((Zdot a ur i₁ (p :: (-1, j₂) ::
          (1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_sigma_1 a ur i₁ p i₂ j₂ v g) m₁ f

/-- Interchange: a sideways crossing and, on its right behind one letter, a power of a dot
    can be applied in either
order. -/
theorem sw_sigma_dots_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur i₁ j₁ (p :: (1, i₂) :: v) ((Zdot a (p :: (1, i₁) :: (-1, j₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a (p :: (-1, j₁) :: (1, i₁) :: ur) i₂ v ^ m₂) (Zsigma a ur i₁ j₁ (p ::
          (1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_sigma_dot_1 a ur i₁ j₁ p i₂ v g) m₂ f

end KacMoody
