import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Leading
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Presentation.Cover

/-!
# Bases of a covering linking

A covering linking has the components and relations of the linking that it covers, so the same
algebras of components; their bases and leading bases carry over.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases.cover`: the bases.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.LeadingBases.cover`: the leading bases.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.cover_componentMk_eq_zero_iff`: the kernels of
  the components, and `cover_componentMk_leftD_eq_zero_iff`, `cover_componentMk_rightD_eq_zero_iff`
  for derivatives.
-/

noncomputable section

open Submodule

namespace GarsideBaxter.FiniteGeneration.Pointed.Linking

variable {k ι Γ L G : Type*} [Field k] [CommGroup Γ] [CommGroup L] [Group G] [DecidableEq ι]
  {q : Γ →* G} {p : L →* G} {D : Datum k Γ ι} {D' : Datum k L ι} {S : Linking D}
  (h : D.IsCover q p D') (hq : Function.Surjective q)

/-- A class of a component vanishes for the covering linking exactly when it does for the
linking. -/
theorem cover_componentMk_eq_zero_iff (m : ℕ) (u : FreeAlgebra k ι) :
    (S.cover h hq).componentMk m u = 0 ↔ S.componentMk m u = 0 :=
  Iff.rfl

/-- The same for a left derivative. -/
theorem cover_componentMk_leftD_eq_zero_iff (m : ℕ) (i : ι) (u : FreeAlgebra k ι) :
    (S.cover h hq).componentMk m (leftD D'.braiding i u) = 0 ↔
      S.componentMk m (leftD D.braiding i u) = 0 := by
  rw [h.braiding_eq, cover_componentMk_eq_zero_iff]

/-- The same for a right derivative. -/
theorem cover_componentMk_rightD_eq_zero_iff (m : ℕ) (i : ι) (u : FreeAlgebra k ι) :
    (S.cover h hq).componentMk m (rightD D'.braiding i u) = 0 ↔
      S.componentMk m (rightD D.braiding i u) = 0 := by
  rw [h.braiding_eq, cover_componentMk_eq_zero_iff]

variable [Fintype ι] {σ : Type*} [Fintype σ]

/-- The bases of the components of a covering linking. -/
def ComponentBases.cover (P : ComponentBases S σ) : ComponentBases (S.cover h hq) σ where
  part := P.part
  deg := P.deg
  comp_eq := P.comp_eq
  deg_ne_zero := P.deg_ne_zero
  mono := P.mono
  mono_zero := P.mono_zero
  scale_mono := P.scale_mono
  linearIndependent := P.linearIndependent
  span_eq_top := P.span_eq_top

/-- The leading bases of the components of a covering linking. -/
def LeadingBases.cover {O : ℕ → Type*} [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)]
    (P : LeadingBases S σ O) : LeadingBases (S.cover h hq) σ O where
  toComponentBases := P.toComponentBases.cover h hq
  ord := P.ord
  ord_injective := P.ord_injective
  mono_mul := P.mono_mul

end GarsideBaxter.FiniteGeneration.Pointed.Linking

end
