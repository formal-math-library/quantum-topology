import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.FiniteSums
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.GrassmannianPrestack

/-!
# Direct sums of intermediate extensions

A finite direct sum of perverse crystals is perverse, and it is an intermediate extension if the
summands are.

## Main results

* `LanglandsStatement.isPerverse_of_isBilimit`
* `LanglandsStatement.isIntermediateExtensionFrom_of_isBilimit`
-/

universe u w

open CategoryTheory Limits DerivedGeometry InfinityCat SatakeTheory

noncomputable section

/-- There is only one map from a direct sum if there is only one from each summand. -/
theorem CategoryTheory.Limits.subsingleton_of_isBilimit {C : Type*} [Category* C]
    [HasZeroMorphisms C] {J : Type*} {M : J → C} {b : Bicone M} (hb : b.IsBilimit) {K : C}
    (h : ∀ j, Subsingleton (M j ⟶ K)) : Subsingleton (b.pt ⟶ K) :=
  ⟨fun f g => hb.isColimit.hom_ext fun j => (h j.as).elim (b.ι j.as ≫ f) (b.ι j.as ≫ g)⟩

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : ClassicalPrestack k} {J : Type w}
  [Finite J] {M : J → StableHomotopy (Prestack.isStableCategory_qcoh Y.deRham)} {b : Bicone M}
  (hb : b.IsBilimit)

include hb

/-- **A finite direct sum of perverse crystals is perverse.** -/
theorem isPerverse_of_isBilimit (h : ∀ j, IsPerverse Y (M j).as.as) : IsPerverse Y b.pt.as.as :=
  ⟨fun G hG G' hs => subsingleton_of_isBilimit hb fun j => (h j).1 G hG G' hs,
    fun d y hy n hn => valueVanishes_of_isBilimit hb fun j => (h j).2 d y hy n hn⟩

/-- **A finite direct sum of intermediate extensions is one.** -/
theorem isIntermediateExtensionFrom_of_isBilimit {Z : Set Y.obj}
    (h : ∀ j, IsIntermediateExtensionFrom Y Z (M j).as.as) :
    IsIntermediateExtensionFrom Y Z b.pt.as.as :=
  ⟨isPerverse_of_isBilimit hb fun j => (h j).1,
    fun G hG hs => subsingleton_of_isBilimit hb fun j => (h j).2.1 G hG hs,
    fun d y hy hZ n hn => valueVanishes_of_isBilimit hb fun j => (h j).2.2 d y hy hZ n hn⟩

end LanglandsStatement
