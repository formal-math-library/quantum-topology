/-
Two nested cups or caps carry a crossing from one side to the other.
-/
import Canon.Lemmas.KacMoody.Spanning.HalfPitchfork

/-!
# Crossings slide around nested cups and caps

For one colour `i`, a crossing on the two left legs of two nested cups is the crossing on the two
right legs, for the cups of both dualities; the same holds for nested caps. The crossing of two
strands `F_i` is `KacMoody.ZcrossF`, the mate of the crossing of two strands `E_i` under the first
duality; for the second duality the cyclicity of the crossing is used.
-/

universe u v w w'

open PresentedBicategory KacMoody

namespace FoamCat.NestedCups

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Core

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R]

include hcore

/-- On two nested cups `η`, the crossing of the left legs is the crossing of the right legs. -/
theorem unit_unit_crossF (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i v (Zunit a ((-1, i) :: ur) i ((1, i) :: v)
        (ZcrossF a ur i i ((1, i) :: (1, i) :: v) f)) =
      Zunit a ur i v (Zunit a ((-1, i) :: ur) i ((1, i) :: v)
        (Zcross a ((-1, i) :: (-1, i) :: ur) i i v f)) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zunit a ur i v (Zunit a ur i ((-1, i) :: (1, i) :: v) g) =
        Zunit a ur i v (Zunit a ((1, i) :: (-1, i) :: ur) i v g) :=
    fun g => ((isCellOp_unit a i).exch (isCellOp_unit a i) ur [] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zunit a ((1, i) :: (-1, i) :: ur) i v
          (Zunit a ((-1, i) :: ur) i ((1, i) :: (-1, i) :: (1, i) :: v) g) =
        Zunit a ((-1, i) :: ur) i ((1, i) :: v)
          (Zunit a ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: ur) i v g) :=
    fun g => ((isCellOp_unit a i).exch (isCellOp_unit a i) ((-1, i) :: ur) [(1, i)] v g).symm
  have e3 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zunit a ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: ur) i v
          (Zcross a ((-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (1, i) :: v) g) =
        Zcross a ((-1, i) :: (-1, i) :: ur) i i v
          (Zunit a ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: ur) i v g) :=
    fun g => ((isCellOp_cross a i i).exch (isCellOp_unit a i) ((-1, i) :: (-1, i) :: ur) [] v
      g).symm
  rw [Zunit_ZcrossF, e1, Zsigma_apply, e2, e3, Zunit_Zcounit, Zcross_P a _ _ _ _ _ _ (by simp)]

/-- On two nested caps `ε`, the crossing of the left legs is the crossing of the right legs. -/
theorem cross_counit_counit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i i ((-1, i) :: (-1, i) :: v)
        (Zcounit a ((1, i) :: ur) i ((-1, i) :: v) (Zcounit a ur i v f)) =
      ZcrossF a ((1, i) :: (1, i) :: ur) i i v
        (Zcounit a ((1, i) :: ur) i ((-1, i) :: v) (Zcounit a ur i v f)) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcounit a ((-1, i) :: (1, i) :: ur) i v (Zcounit a ur i v g) =
        Zcounit a ur i ((1, i) :: (-1, i) :: v) (Zcounit a ur i v g) :=
    fun g => ((isCellOp_counit a i).exch (isCellOp_counit a i) ur [] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcounit a ((1, i) :: (-1, i) :: (1, i) :: ur) i ((-1, i) :: v)
          (Zcounit a ur i ((1, i) :: (-1, i) :: v) g) =
        Zcounit a ur i ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v)
          (Zcounit a ((1, i) :: ur) i ((-1, i) :: v) g) :=
    fun g => ((isCellOp_counit a i).exch (isCellOp_counit a i) ur [(1, i)] ((-1, i) :: v) g).symm
  have e3 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcross a ((-1, i) :: (1, i) :: ur) i i ((-1, i) :: (-1, i) :: v)
          (Zcounit a ur i ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v) g) =
        Zcounit a ur i ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v)
          (Zcross a ur i i ((-1, i) :: (-1, i) :: v) g) :=
    fun g => ((isCellOp_counit a i).exch (isCellOp_cross a i i) ur []
      ((-1, i) :: (-1, i) :: v) g).symm
  rw [← Zsigma_Zcounit', Zsigma_apply, e1, e2, e3, Zunit_Zcounit,
    P_Zcross a _ _ _ _ _ _ (by simp)]

end Core

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [hleft : HasLeftRel α h Q c R]

include hleft

/-- On two nested cups `η'`, the crossing of the left legs is the crossing of the right legs. -/
theorem lunit_lunit_cross (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : UFam k α R a) :
    Zlunit a ur i v (Zlunit a ((1, i) :: ur) i ((-1, i) :: v)
        (Zcross a ur i i ((-1, i) :: (-1, i) :: v) f)) =
      Zlunit a ur i v (Zlunit a ((1, i) :: ur) i ((-1, i) :: v)
        (ZcrossF a ((1, i) :: (1, i) :: ur) i i v f)) := by
  have e1 : ∀ g : UFam k α R a,
      Zlunit a ur i v (Zlunit a ((-1, i) :: (1, i) :: ur) i v g) =
        Zlunit a ur i v (Zlunit a ur i ((1, i) :: (-1, i) :: v) g) :=
    fun g => (isCellOp_lunit a i).exch (isCellOp_lunit a i) ur [] v g
  have e2 : ∀ g : UFam k α R a,
      Zlunit a ((1, i) :: ur) i ((-1, i) :: v)
          (Zlunit a ((-1, i) :: (-1, i) :: (1, i) :: (1, i) :: ur) i v g) =
        Zlunit a ((-1, i) :: (1, i) :: ur) i v
          (Zlunit a ((1, i) :: ur) i ((-1, i) :: (1, i) :: (-1, i) :: v) g) :=
    fun g => (isCellOp_lunit a i).exch (isCellOp_lunit a i) ((1, i) :: ur) [(-1, i)] v g
  have e3 : ∀ g : UFam k α R a,
      Zlunit a ((1, i) :: ur) i ((-1, i) :: (1, i) :: (-1, i) :: v)
          (Zsigma' a ((-1, i) :: (1, i) :: (1, i) :: ur) i i ((-1, i) :: v) g) =
        Zsigma' a ((1, i) :: ur) i i ((-1, i) :: v)
          (Zlunit a ((1, i) :: ur) i ((1, i) :: (-1, i) :: (-1, i) :: v) g) :=
    fun g => (isCellOp_lunit a i).exch (isCellOp_sigma' a i i) ((1, i) :: ur) []
      ((-1, i) :: v) g
  rw [← Zlunit_Zsigma', ZcrossF_eq_Zlunit_Zsigma'_Zlcounit, e2, e3, Zlunit_Zlcounit,
    Zsigma'_apply, Zsigma'_apply, Zlcounit_P a _ _ _ _ _ (by simp), e1]

/-- On two nested caps `ε'`, the crossing of the left legs is the crossing of the right legs. -/
theorem crossF_lcounit_lcounit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : UFam k α R a) :
    ZcrossF a ur i i ((1, i) :: (1, i) :: v)
        (Zlcounit a ((-1, i) :: ur) i ((1, i) :: v) (Zlcounit a ur i v f)) =
      Zcross a ((-1, i) :: (-1, i) :: ur) i i v
        (Zlcounit a ((-1, i) :: ur) i ((1, i) :: v) (Zlcounit a ur i v f)) := by
  have e1 : ∀ g : UFam k α R a,
      Zlcounit a ur i ((-1, i) :: (1, i) :: v) (Zlcounit a ur i v g) =
        Zlcounit a ((1, i) :: (-1, i) :: ur) i v (Zlcounit a ur i v g) :=
    fun g => (isCellOp_lcounit a i).exch (isCellOp_lcounit a i) ur [] v g
  rw [← Zsigma'_Zlcounit', ← Zsigma'_Zlcounit, e1]

end FoamCat.NestedCups
