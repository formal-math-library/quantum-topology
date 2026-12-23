/-
Closed three-orbifolds without flat connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideDetects
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists

/-!
# Slices without flat connections

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_detects`: countably many slice terms detect one-forms.
* `FurtherProofs.Orbifold.SliceDatum.isMorse_of_isEmpty`: a slice without flat connections is
  regular.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Countably many slice terms** detect the coclosed one-forms. -/
theorem SliceDatum.exists_detects (N : SliceDatum (𝓡 3)) [ConnectedSpace N.Slice] :
    ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣 := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization
    (N.frame.isSlight_compl_regular (by simp)) fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  obtain ⟨𝓣, h1, -, h2⟩ := (V.isWide hU).exists_countable_detects
  exact ⟨𝓣, h1, h2⟩

/-- A slice without critical connections is regular. -/
theorem SliceDatum.isMorse_of_isEmpty {N : SliceDatum (𝓡 3)} [h : IsEmpty N.CriticalClass]
    [ConnectedSpace N.Slice] : N.IsMorse where
  connectedSpace := ‹_›
  finite := inferInstance
  isRegular _ hA := h.elim (Quotient.mk _ ⟨_, hA⟩)
  isRegularTo := h.elim

end FurtherProofs.Orbifold
