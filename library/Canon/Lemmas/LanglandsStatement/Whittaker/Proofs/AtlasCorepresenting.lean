import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction

/-!
# Corepresenting objects are found on an atlas

Let `h : Z ⟶ N` and `f : N ⟶ W` be maps of prestacks and `y` a sheaf on `N` such that pullback
along `h` is bijective on maps out of `y`.  If `h^* y` is compact and a sheaf `B` on `W` has a
universal arrow from `h^* y` to its pullback along `h ≫ f`, then `B` has a universal arrow from
`y` to its pullback along `f` and is compact.

## Main results

* `DerivedGeometry.Prestack.exists_isUniversalArrow_isCardinalCompact_of_atlas`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

/-- Pullback preserves small filtered colimits. -/
theorem preservesFilteredColimits_underlyingPullback_field {k : Type u} [Field k] [CharZero k]
    {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.PreservesFilteredColimits.{u} (underlyingPullback f) :=
  fun K hK p c _ hc => preservesSmallColimits_underlyingPullback_field f K hK p c hc

/-- **A corepresenting object found on an atlas** corepresents on the prestack and is compact. -/
theorem exists_isUniversalArrow_isCardinalCompact_of_atlas {k : Type u} [Field k] [CharZero k]
    {Z N W : Prestack k} (h : Z ⟶ N) (f : N ⟶ W) {y : (QCoh N : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ G : (QCoh N : SSet.{u + 1}) _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback h) y G))
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} ((underlyingPullback h).app _ y))
    {B : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hB : ∃ e : Edge ((underlyingPullback h).app _ y) ((underlyingPullback (h ≫ f)).app _ B),
      IsUniversalArrow (underlyingPullback (h ≫ f)) e) :
    (∃ e : Edge y ((underlyingPullback f).app _ B), IsUniversalArrow (underlyingPullback f) e) ∧
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} B := by
  have := (isStableCategory_qcoh Z).quasicategory
  have := (isStableCategory_qcoh N).quasicategory
  have := (isStableCategory_qcoh W).quasicategory
  rw [underlyingPullback_comp] at hB
  obtain ⟨e', he'⟩ := hB
  obtain ⟨e, he⟩ := IsUniversalArrow.exists_isUniversalArrow_of_comp (fun z => hy _) he'
  exact ⟨⟨e, he⟩, he.isCardinalCompact (preservesFilteredColimits_underlyingPullback_field f)
    (isCardinalCompact_of_isHomotopyEquivalence_mapSpaceMap hy
      (preservesFilteredColimits_underlyingPullback_field h) hc)⟩

end DerivedGeometry.Prestack

end
