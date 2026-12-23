/-
Interchange lemmas for the operators of dots, crossings, units and counits.
-/
import Canon.Lemmas.KacMoody.Calc

/-!
# Interchange of dots, crossings, units and counits

For two of the operators `KacMoody.Zdot` (and its powers), `KacMoody.Zcross`,
`KacMoody.Zunit`, `KacMoody.Zcounit` and a number `g ≤ 4` of letters between them, the lemma
`KacMoody.sw_K₁_K₂_g` says that the generator `K₁` and, on its right behind `g` letters, the
generator `K₂` can be applied in either order. All of them are instances of
`KacMoody.Zgen_exch`; the file holds the instances that the proofs use.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- Interchange: a dot and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_dot_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ ((1, i₂) :: v) (Zdot a ((1, i₁) :: ur) i₂ v f) =
      Zdot a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a dot and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_dot_unit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ v (Zunit a ((1, i₁) :: ur) i₂ v f) =
      Zunit a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_unit i₂) a ur [] v f

/-- Interchange: a dot and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_dot_counit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ((1, i₁) :: ur) i₂ v f) =
      Zcounit a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ v f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_counit i₂) a ur [] v f

/-- Interchange: a crossing and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_cross_unit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ v (Zunit a ((1, i₁) :: (1, j₁) :: ur) i₂ v f) =
      Zunit a ((1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_unit i₂) a ur [] v f

/-- Interchange: a crossing and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_cross_counit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ((1, i₁) :: (1, j₁) :: ur) i₂ v f) =
      Zcounit a ((1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ v f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_counit i₂) a ur [] v f

/-- Interchange: a unit and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_unit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ ((1, i₂) :: v) (Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zdot a ur i₂ v (Zunit a ur i₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a unit and, on its right next to it, a crossing can be applied in either
order. -/
theorem sw_unit_cross_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ ((1, i₂) :: (1, j₂) :: v) (Zcross a ((1, i₁) :: (-1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a ur i₂ j₂ v (Zunit a ur i₁ ((1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_cross i₂ j₂) a ur [] v f

/-- Interchange: a unit and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_unit_unit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ v (Zunit a ((1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zunit a ur i₂ v (Zunit a ur i₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_unit i₂) a ur [] v f

/-- Interchange: a unit and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_unit_counit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ((1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zcounit a ur i₂ v (Zunit a ur i₁ v f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_counit i₂) a ur [] v f

/-- Interchange: a counit and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_counit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ ((1, i₂) :: v) (Zdot a ur i₂ v f) =
      Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a counit and, on its right next to it, a crossing can be applied in either
order. -/
theorem sw_counit_cross_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ ((1, i₂) :: (1, j₂) :: v) (Zcross a ur i₂ j₂ v f) =
      Zcross a ((-1, i₁) :: (1, i₁) :: ur) i₂ j₂ v (Zcounit a ur i₁ ((1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_cross i₂ j₂) a ur [] v f

/-- Interchange: a counit and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_counit_unit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ v (Zunit a ur i₂ v f) =
      Zunit a ((-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_unit i₂) a ur [] v f

/-- Interchange: a counit and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_counit_counit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ur i₂ v f) =
      Zcounit a ((-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ v f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_counit i₂) a ur [] v f

/-- Interchange: a power of a dot and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_dots_unit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ v ^ m₁) (Zunit a ((1, i₁) :: ur) i₂ v f) =
      Zunit a ((1, i₁) :: ur) i₂ v ((Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_unit_0 a ur i₁ i₂ v g) m₁ f

/-- Interchange: a power of a dot and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_dots_counit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) ^ m₁) (Zcounit a ((1, i₁) :: ur) i₂ v f) =
      Zcounit a ((1, i₁) :: ur) i₂ v ((Zdot a ur i₁ v ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_counit_0 a ur i₁ i₂ v g) m₁ f

/-- Interchange: a dot and, on its right next to it, a power of a dot can be applied in either
order. -/
theorem sw_dot_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ ((1, i₂) :: v) ((Zdot a ((1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: ur) i₂ v ^ m₂) (Zdot a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_dot_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a unit and, on its right next to it, a power of a dot can be applied in either
order. -/
theorem sw_unit_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ ((1, i₂) :: v) ((Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ur i₂ v ^ m₂) (Zunit a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_unit_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a counit and, on its right next to it, a power of a dot can be applied in either
order. -/
theorem sw_counit_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ ((1, i₂) :: v) ((Zdot a ur i₂ v ^ m₂) f) =
      (Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v ^ m₂) (Zcounit a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_counit_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a power of a dot and, on its right next to it, a power of a dot
    can be applied in either
order. -/
theorem sw_dots_dots_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ ((1, i₂) :: v) ^ m₁) ((Zdot a ((1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: ur) i₂ v ^ m₂) ((Zdot a ur i₁ ((1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_dots_0 a ur i₁ i₂ m₂ v g) m₁ f

/-- Interchange: a dot and, on its right behind one letter, a dot can be applied in either
order. -/
theorem sw_dot_dot_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: (1, i₂) :: v) (Zdot a (p :: (1, i₁) :: ur) i₂ v f) =
      Zdot a (p :: (1, i₁) :: ur) i₂ v (Zdot a ur i₁ (p :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_dot i₂) a ur [p] v f

/-- Interchange: a dot and, on its right behind one letter, a crossing can be applied in either
order. -/
theorem sw_dot_cross_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: (1, i₂) :: (1, j₂) :: v) (Zcross a (p :: (1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a (p :: (1, i₁) :: ur) i₂ j₂ v (Zdot a ur i₁ (p :: (1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_cross i₂ j₂) a ur [p] v f

/-- Interchange: a dot and, on its right behind one letter, a unit can be applied in either
order. -/
theorem sw_dot_unit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: v) (Zunit a (p :: (1, i₁) :: ur) i₂ v f) =
      Zunit a (p :: (1, i₁) :: ur) i₂ v (Zdot a ur i₁ (p :: (-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_unit i₂) a ur [p] v f

/-- Interchange: a dot and, on its right behind one letter, a counit can be applied in either
order. -/
theorem sw_dot_counit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (p :: (1, i₁) :: ur) i₂ v f) =
      Zcounit a (p :: (1, i₁) :: ur) i₂ v (Zdot a ur i₁ (p :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_counit i₂) a ur [p] v f

/-- Interchange: a crossing and, on its right behind one letter, a dot can be applied in either
order. -/
theorem sw_cross_dot_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ (p :: (1, i₂) :: v) (Zdot a (p :: (1, i₁) :: (1, j₁) :: ur) i₂ v f) =
      Zdot a (p :: (1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ (p :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_dot i₂) a ur [p] v f

/-- Interchange: a crossing and, on its right behind one letter, a crossing can be applied in either
order. -/
theorem sw_cross_cross_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ (p :: (1, i₂) :: (1, j₂) :: v) (Zcross a (p :: (1, i₁) ::
        (1, j₁) :: ur) i₂ j₂ v f) =
      Zcross a (p :: (1, j₁) :: (1, i₁) :: ur) i₂ j₂ v (Zcross a ur i₁ j₁ (p :: (1, j₂) ::
          (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_cross i₂ j₂) a ur [p] v f

/-- Interchange: a crossing and, on its right behind one letter, a unit can be applied in either
order. -/
theorem sw_cross_unit_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ (p :: v) (Zunit a (p :: (1, i₁) :: (1, j₁) :: ur) i₂ v f) =
      Zunit a (p :: (1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ (p :: (-1, i₂) ::
          (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_unit i₂) a ur [p] v f

/-- Interchange: a unit and, on its right behind one letter, a dot can be applied in either
order. -/
theorem sw_unit_dot_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: (1, i₂) :: v) (Zdot a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zdot a (p :: ur) i₂ v (Zunit a ur i₁ (p :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_dot i₂) a ur [p] v f

/-- Interchange: a unit and, on its right behind one letter, a unit can be applied in either
order. -/
theorem sw_unit_unit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: v) (Zunit a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zunit a (p :: ur) i₂ v (Zunit a ur i₁ (p :: (-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_unit i₂) a ur [p] v f

/-- Interchange: a unit and, on its right behind one letter, a counit can be applied in either
order. -/
theorem sw_unit_counit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (p :: (1, i₁) ::
        (-1, i₁) :: ur) i₂ v f) =
      Zcounit a (p :: ur) i₂ v (Zunit a ur i₁ (p :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_counit i₂) a ur [p] v f

/-- Interchange: a counit and, on its right behind one letter, a dot can be applied in either
order. -/
theorem sw_counit_dot_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ (p :: (1, i₂) :: v) (Zdot a (p :: ur) i₂ v f) =
      Zdot a (p :: (-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ (p :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_dot i₂) a ur [p] v f

/-- Interchange: a counit and, on its right behind one letter, a crossing can be applied in either
order. -/
theorem sw_counit_cross_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ (p :: (1, i₂) :: (1, j₂) :: v) (Zcross a (p :: ur) i₂ j₂ v f) =
      Zcross a (p :: (-1, i₁) :: (1, i₁) :: ur) i₂ j₂ v (Zcounit a ur i₁ (p :: (1, j₂) ::
          (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_cross i₂ j₂) a ur [p] v f

/-- Interchange: a counit and, on its right behind one letter, a counit can be applied in either
order. -/
theorem sw_counit_counit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (p :: ur) i₂ v f) =
      Zcounit a (p :: (-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ (p :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_counit i₂) a ur [p] v f

/-- Interchange: a power of a dot and, on its right behind one letter, a dot
    can be applied in either
order. -/
theorem sw_dots_dot_1 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ (p :: (1, i₂) :: v) ^ m₁) (Zdot a (p :: (1, i₁) :: ur) i₂ v f) =
      Zdot a (p :: (1, i₁) :: ur) i₂ v ((Zdot a ur i₁ (p :: (1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_dot_1 a ur i₁ p i₂ v g) m₁ f

/-- Interchange: a power of a dot and, on its right behind one letter, a counit
    can be applied in either
order. -/
theorem sw_dots_counit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) ^ m₁) (Zcounit a (p :: (1, i₁) :: ur) i₂ v f) =
      Zcounit a (p :: (1, i₁) :: ur) i₂ v ((Zdot a ur i₁ (p :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_counit_1 a ur i₁ p i₂ v g) m₁ f

/-- Interchange: a dot and, on its right behind one letter, a power of a dot
    can be applied in either
order. -/
theorem sw_dot_dots_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: (1, i₂) :: v) ((Zdot a (p :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a (p :: (1, i₁) :: ur) i₂ v ^ m₂) (Zdot a ur i₁ (p :: (1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_dot_dot_1 a ur i₁ p i₂ v g) m₂ f

/-- Interchange: a unit and, on its right behind one letter, a power of a dot
    can be applied in either
order. -/
theorem sw_unit_dots_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: (1, i₂) :: v) ((Zdot a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a (p :: ur) i₂ v ^ m₂) (Zunit a ur i₁ (p :: (1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_unit_dot_1 a ur i₁ p i₂ v g) m₂ f

/-- Interchange: a power of a dot and, on its right behind one letter, a power of a dot
    can be applied in either
order. -/
theorem sw_dots_dots_1 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (p : Letter I) (i₂ : I)
    (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i₁ (p :: (1, i₂) :: v) ^ m₁) ((Zdot a (p :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a (p :: (1, i₁) :: ur) i₂ v ^ m₂) ((Zdot a ur i₁ (p :: (1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_dots_1 a ur i₁ p i₂ m₂ v g) m₁ f

/-- Interchange: a dot and, on its right behind two letters, a crossing can be applied in either
order. -/
theorem sw_dot_cross_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: q :: (1, i₂) :: (1, j₂) :: v) (Zcross a (q :: p ::
        (1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a (q :: p :: (1, i₁) :: ur) i₂ j₂ v (Zdot a ur i₁ (p :: q :: (1, j₂) ::
          (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_cross i₂ j₂) a ur [p, q] v f

/-- Interchange: a dot and, on its right behind two letters, a counit can be applied in either
order. -/
theorem sw_dot_counit_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: q :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (q :: p :: (1, i₁) :: ur) i₂ v f) =
      Zcounit a (q :: p :: (1, i₁) :: ur) i₂ v (Zdot a ur i₁ (p :: q :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_counit i₂) a ur [p, q] v f

/-- Interchange: a crossing and, on its right behind two letters, a dot can be applied in either
order. -/
theorem sw_cross_dot_2 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ (p :: q :: (1, i₂) :: v) (Zdot a (q :: p :: (1, i₁) ::
        (1, j₁) :: ur) i₂ v f) =
      Zdot a (q :: p :: (1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ (p :: q ::
          (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_dot i₂) a ur [p, q] v f

/-- Interchange: a crossing and, on its right behind two letters, a counit can be applied in either
order. -/
theorem sw_cross_counit_2 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i₁ j₁ (p :: q :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (q :: p :: (1, i₁) ::
        (1, j₁) :: ur) i₂ v f) =
      Zcounit a (q :: p :: (1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ (p :: q :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_counit i₂) a ur [p, q] v f

/-- Interchange: a unit and, on its right behind two letters, a dot can be applied in either
order. -/
theorem sw_unit_dot_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: q :: (1, i₂) :: v) (Zdot a (q :: p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zdot a (q :: p :: ur) i₂ v (Zunit a ur i₁ (p :: q :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_dot i₂) a ur [p, q] v f

/-- Interchange: a unit and, on its right behind two letters, a crossing can be applied in either
order. -/
theorem sw_unit_cross_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: q :: (1, i₂) :: (1, j₂) :: v) (Zcross a (q :: p :: (1, i₁) ::
        (-1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a (q :: p :: ur) i₂ j₂ v (Zunit a ur i₁ (p :: q :: (1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_cross i₂ j₂) a ur [p, q] v f

/-- Interchange: a unit and, on its right behind two letters, a unit can be applied in either
order. -/
theorem sw_unit_unit_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: q :: v) (Zunit a (q :: p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      Zunit a (q :: p :: ur) i₂ v (Zunit a ur i₁ (p :: q :: (-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_unit i₂) a ur [p, q] v f

/-- Interchange: a counit and, on its right behind two letters, a counit can be applied in either
order. -/
theorem sw_counit_counit_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcounit a ur i₁ (p :: q :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (q :: p :: ur) i₂ v f) =
      Zcounit a (q :: p :: (-1, i₁) :: (1, i₁) :: ur) i₂ v (Zcounit a ur i₁ (p :: q :: v) f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_counit i₂) a ur [p, q] v f

/-- Interchange: a dot and, on its right behind three letters, a counit can be applied in either
order. -/
theorem sw_dot_counit_3 (a : X) (ur : List (Letter I)) (i₁ : I) (p q r : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i₁ (p :: q :: r :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (r :: q :: p ::
        (1, i₁) :: ur) i₂ v f) =
      Zcounit a (r :: q :: p :: (1, i₁) :: ur) i₂ v (Zdot a ur i₁ (p :: q :: r :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_counit i₂) a ur [p, q, r] v f

/-- Interchange: a unit and, on its right behind three letters, a dot can be applied in either
order. -/
theorem sw_unit_dot_3 (a : X) (ur : List (Letter I)) (i₁ : I) (p q r : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: q :: r :: (1, i₂) :: v) (Zdot a (r :: q :: p :: (1, i₁) ::
        (-1, i₁) :: ur) i₂ v f) =
      Zdot a (r :: q :: p :: ur) i₂ v (Zunit a ur i₁ (p :: q :: r :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_dot i₂) a ur [p, q, r] v f

/-- Interchange: a unit and, on its right behind three letters, a counit can be applied in either
order. -/
theorem sw_unit_counit_3 (a : X) (ur : List (Letter I)) (i₁ : I) (p q r : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i₁ (p :: q :: r :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (r :: q :: p :: (1, i₁) ::
        (-1, i₁) :: ur) i₂ v f) =
      Zcounit a (r :: q :: p :: ur) i₂ v (Zunit a ur i₁ (p :: q :: r :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_counit i₂) a ur [p, q, r] v f

end KacMoody
