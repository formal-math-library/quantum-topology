/-
With direct sums added, Blanchet's category is the whole purified completion.
-/
import Canon.Homfly.GraphBasis.Proofs.Category.Modular
import Canon.Lemmas.CategoryTheory.MatMonoidal.MapMat
import Canon.Lemmas.CategoryTheory.MatMonoidal.MapMatEquivalence
import Canon.Lemmas.Homfly.SUNSkein.WordRetract

/-!
# `H^{N,K}` with direct sums is the purified completion with direct sums

The purified completion is the idempotent completion of the skein category with coupons modulo its
negligible morphisms.  Of its objects `H^{N,K}` keeps the labelled rows.  At the parameters of
level `K` nothing is lost by this: once direct sums are added, the inclusion of the labelled rows
is an equivalence, linear and braided, that preserves the twists.

## Main results

* `Homfly.SUNSkeinCategory.additiveInclusion`: the inclusion, with its braided structure and
  `Homfly.SUNSkeinCategory.additiveInclusion_preservesTwist`.
* `Homfly.SUNSkeinCategory.isEquivalence_additiveInclusion`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w

noncomputable section

namespace Homfly.SUNSkeinCategory

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

variable {k : Type w} [Field k] {N K : ℕ} (x s : kˣ)

/-- The inclusion of `H^{N,K}` with direct sums in the purified completion with direct sums. -/
def additiveInclusion : additiveCompletion (SUNSkeinCategory k N x s) ⥤
    additiveCompletion (purifiedCouponSkein k N x s) :=
  (toPurified k N x s).mapMat_

/-- The inclusion is braided. -/
instance additiveInclusionBraided : (additiveInclusion (k := k) (N := N) x s).Braided :=
  inferInstanceAs (toPurified k N x s).mapMat_.Braided

/-- The inclusion is additive. -/
instance additiveInclusion_additive : (additiveInclusion (k := k) (N := N) x s).Additive :=
  inferInstanceAs (toPurified k N x s).mapMat_.Additive

/-- The inclusion is linear. -/
instance additiveInclusion_linear : (additiveInclusion (k := k) (N := N) x s).Linear k :=
  inferInstanceAs ((toPurified k N x s).mapMat_.Linear k)

/-- The inclusion preserves the twists. -/
theorem additiveInclusion_preservesTwist :
    PreservesTwist (additiveInclusion x s) (additiveTwist (twist (k := k) (N := N) x s))
      (additiveTwist (purifiedTwist x s)) :=
  fun _ => CategoryTheory.Mat_.mapMat_map_mono (toPurified k N x s) _ _

/-- **With direct sums added, `H^{N,K}` is the idempotent completion of the skein category with
coupons modulo negligible morphisms**: over a field of characteristic zero with a primitive root
`x` of order `2N(N+K)`, and `s = x ^ (-N)`, the inclusion of the labelled rows is an equivalence. -/
theorem isEquivalence_additiveInclusion [CharZero k] (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    (additiveInclusion (k := k) (N := N) x s).IsEquivalence := by
  obtain ⟨a, -⟩ :=
    (SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein hN hK x s hx hs).1.1.1.abelian
  have : IsIdempotentComplete (Mat_ (SUNSkeinCategory k N x s).carrier) :=
    Idempotents.isIdempotentComplete_of_abelian (additiveCompletion (SUNSkeinCategory k N x s))
  exact Mat_.isEquivalence_mapMat (toPurified k N x s) (exists_retract x s)

end Homfly.SUNSkeinCategory

end
