import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# The zero map to the `Γ`-object of a diagram of commutative monoids

Every functor from Segal's category to n-uple simplicial spaces has a map to the `Γ`-object of
a diagram of commutative monoids that sends every cell to the zero tuple
(`gammaMonoid.zeroTrans`).  As a symmetric monoidal functor it is the trivial theory, constant
at the unit object.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- Pushing forward the zero tuple gives the zero tuple. -/
theorem gammaPush_zero {M : Type u} [AddCommMonoid M] {m k : ℕ}
    (f : Fin (m + 1) → Fin (k + 1)) : gammaPush f (fun _ => (0 : M)) = fun _ => 0 := by
  funext j
  simp [gammaPush]

/-- The zero map from any functor on Segal's category to the `Γ`-object of a diagram of
commutative monoids: every cell goes to the zero tuple.  As a symmetric monoidal functor it is
the trivial theory, constant at the unit object. -/
def gammaMonoid.zeroTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (𝓜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u}) : A ⟶ gammaMonoid.obj 𝓜 where
  app m :=
    { app := fun l => SSet.const (Y := ((gammaMonoid.obj 𝓜).obj m).obj l)
        (fun _ => 0 : Fin m → 𝓜.obj l)
      naturality := fun l l' θ =>
        (SSet.comp_const _ _).trans (Eq.trans
          (congrArg (SSet.const (Y := ((gammaMonoid.obj 𝓜).obj m).obj l'))
            (funext fun _ => (map_zero (𝓜.map θ).hom).symm))
          (SSet.const_comp (Y := ((gammaMonoid.obj 𝓜).obj m).obj l)
            (fun _ => 0 : Fin m → 𝓜.obj l) (((gammaMonoid.obj 𝓜).obj m).map θ)).symm) }
  naturality m m' f := by
    ext l : 2
    exact (SSet.comp_const _ _).trans (Eq.trans
      (congrArg (SSet.const (Y := ((gammaMonoid.obj 𝓜).obj m').obj l))
        (gammaPush_zero (M := 𝓜.obj l) f.hom.toFun).symm)
      (SSet.const_comp (Y := ((gammaMonoid.obj 𝓜).obj m).obj l)
        (fun _ => 0 : Fin m → 𝓜.obj l) (((gammaMonoid.obj 𝓜).map f).app l)).symm)

end HigherCat
