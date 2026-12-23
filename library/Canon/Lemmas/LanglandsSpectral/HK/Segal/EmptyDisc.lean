import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs

/-!
# The disc around no points

Around no points there is no disc: the ring of its functions is zero and their scheme is empty.

## Main results

* `LanglandsSpectral.isEmpty_functionsScheme`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

/-- The functions on the disc around no points vanish. -/
theorem subsingleton_discRing {B : Scheme.{u}} {X S : Over B} [IsSeparated X.hom] {ι : Type*}
    [Fintype ι] [IsEmpty ι] (x : ι → (S ⟶ X)) : Subsingleton (discRing x) := by
  refine ⟨fun a b => Concrete.limit_ext _ _ _ fun n => ?_⟩
  have : IsEmpty ((graphsNeighbourhood x).obj n.unop) := by
    refine ⟨fun q => ?_⟩
    have hq : (graphsIdeal x ^ (n.unop + 1)).subschemeι q ∈
        ((graphsIdeal x ^ (n.unop + 1)).support : Set ↑(pullback X.hom S.hom)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q, rfl⟩
    rw [Scheme.IdealSheafData.support_pow _ _ (Nat.succ_ne_zero _), coe_support_graphsIdeal,
      Set.iUnion_of_empty] at hq
    exact hq
  have : Subsingleton Γ((graphsNeighbourhood x).obj n.unop, ⊤) :=
    CommRingCat.subsingleton_of_isTerminal
      (((graphsNeighbourhood x).obj n.unop).sheaf.isTerminalOfEqEmpty (Subsingleton.elim _ _))
  exact this.elim _ _

/-- The scheme of the functions on the disc around no points is empty. -/
theorem isEmpty_functionsScheme {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {D : PuncturedDiscData X} (hD : D.points = ∅) :
    IsEmpty (testScheme (PuncturedDiscData.functionsFunctor.obj D)).left := by
  have : IsEmpty {p // p ∈ D.points} := ⟨fun p => by simpa [hD] using p.2⟩
  have := subsingleton_discRing D.tuple
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve D.tuple
  exact Function.isEmpty (β := PrimeSpectrum (discRing D.tuple))
    fun q => (PuncturedDiscData.toDisc hi).left q

end LanglandsSpectral

end
