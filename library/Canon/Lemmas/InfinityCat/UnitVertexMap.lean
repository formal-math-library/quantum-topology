import Canon.InfinityCat.SymmetricMonoidal
import Canon.InfinityCat.UnitVertex

/-!
# Images of units

## Main results

* `InfinityCat.IsUnitVertex.map`: a map over pointed finite sets that preserves coCartesian
  edges preserves units.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {V W : SSet.{u}} {p : V ⟶ NFin.{u}} {q : W ⟶ NFin.{u}} {F : V ⟶ W}

/-- A map that preserves coCartesian edges preserves units. -/
theorem IsUnitVertex.map (hF : IsSymMonFunctor p q F) {t : V _⦋0⦌} (h : IsUnitVertex p t) :
    IsUnitVertex q (F.app _ t) := by
  obtain ⟨e, he, hc, h0⟩ := h
  exact ⟨F.app _ e, (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) e).trans he,
    hF.2 _ hc, (SSet.δ_naturality_apply F 0 e).symm.trans (congrArg (F.app _) h0)⟩

end InfinityCat
