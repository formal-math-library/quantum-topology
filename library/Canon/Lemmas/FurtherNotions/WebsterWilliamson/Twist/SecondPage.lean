import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Twist.Scale
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle

/-!
# The second page of a twisted complex

To twist a complex of sheaves with Frobenius maps changes the degree and the weight of the
hypercohomology on the second page of the spectral sequence.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_twistedConstant_iso`: the twisted constant sheaf.
* `FurtherNotions.WebsterWilliamson.nonempty_secondPage_twistedConstant_iso`: its second page.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X : TopCat.{0}} {φ : X ⟶ X}

variable (φ) in
/-- The constant sheaf that is shifted by `m` and twisted by `m / 2` is a twist of the constant
sheaf. -/
theorem exists_twistedConstant_iso (m : ℤ) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ ^ 2 = 2 ^ (-m) ∧ Nonempty (twistedConstant φ m ≅
      (twistPlus φ c m).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))) := by
  let c : ℂˣ :=
    Units.mk0 (√2 ^ (-m) : ℝ) (Complex.ofReal_ne_zero.2 (zpow_pos (Real.sqrt_pos.2 two_pos) _).ne')
  have h₂ : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.sq_sqrt zero_le_two)
  refine ⟨c, ?_, ⟨(shiftFunctor _ m).mapIso ((singlePlusIso (scale _ c)).symm.app _)⟩⟩
  rw [Units.val_mk0, Complex.ofReal_zpow]
  exact norm_zpow_sq h₂ (-m)

variable (L : List (InvariantClosed φ × Bool))

/-- Isomorphic complexes have isomorphic second pages. -/
def secondPageIso {E E' : DerivedCategory.Plus (FrobeniusSheaf φ)} (e : E ≅ E') (i r l : ℤ) :
    secondPage L E i r l ≅ secondPage L E' i r l :=
  (HomologicalComplex.homologyFunctor _ _ (-l)).mapIso
    (((hypercohomology φ i ⋙ weightPart r).mapHomologicalComplex _).mapIso
      ((localComplex L).mapIso e))

/-- A functor that commutes with the weight pieces and changes the degrees and weights of
hypercohomology changes those of the second page. -/
theorem nonempty_secondPage_iso_of
    {T : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DerivedCategory.Plus (FrobeniusSheaf φ)}
    [T.Additive] (k : T ⋙ localComplex L ≅ localComplex L ⋙ T.mapHomologicalComplex _)
    {i r i' r' : ℤ} (θ : T ⋙ hypercohomology φ i ⋙ weightPart r ≅
      hypercohomology φ i' ⋙ weightPart r') (E : DerivedCategory.Plus (FrobeniusSheaf φ)) (l : ℤ) :
    Nonempty (secondPage L (T.obj E) i r l ≅ secondPage L E i' r' l) := by
  let H := hypercohomology φ i ⋙ weightPart r
  have e : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((localComplex L).obj (T.obj E)) ≅
      ((T ⋙ H).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((localComplex L).obj E) :=
    (H.mapHomologicalComplex _).mapIso (k.app E)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ (-l)).mapIso
    (e ≪≫ (NatIso.mapHomologicalComplex θ (ComplexShape.up ℤ)).app ((localComplex L).obj E))⟩

/-- **Twist and shift.** The second page of the constant sheaf, shifted by `m` and twisted by
`m / 2`, is the second page of the constant sheaf with degree and weight raised by `m`. -/
theorem nonempty_secondPage_twistedConstant_iso (m i r l : ℤ) :
    Nonempty (secondPage L (twistedConstant φ m) i r l ≅
      secondPage L ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))
        (i + m) (r + m) l) := by
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_twistedConstant_iso φ m
  obtain ⟨k⟩ := nonempty_localComplex_twist_iso c m L
  obtain ⟨e'⟩ := nonempty_secondPage_iso_of L k
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (twistHypercohomologyIso c m i)
      (weightPart r) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (hypercohomology φ (i + m)) (scaleWeightPartIso hc r)) _ l
  exact ⟨secondPageIso L e i r l ≪≫ e'⟩

end FurtherNotions.WebsterWilliamson
