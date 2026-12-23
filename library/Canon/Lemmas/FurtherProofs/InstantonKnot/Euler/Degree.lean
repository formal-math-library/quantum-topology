/-
The degree of the map of a bordism for the canonical gradings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.UnitSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.UnitIndex

/-!
# The degree of a bordism for the canonical gradings

If the bundle of a bordism has a section of imaginary units, then the map of the bordism has a
degree for the canonical gradings modulo two of its ends: the index of real one-forms and the number
of the ends.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.HasFormIndex.hasShiftFor`: the degree.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold GaugeAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The degree of the map of a bordism** for the canonical gradings modulo two. -/
theorem Bordism.HasFormIndex.hasShiftFor {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} {i : ℤ} (hi : X.HasFormIndex i) {s : X.Space → ℍ[ℝ]}
    (hs : X.bundle.IsUnitSection s) {ε : ∀ e, (Sum.elim N N' e).data.CriticalClass → ZMod 2}
    (hε : ∀ e, IsCanonicalParity (Sum.elim N N' e).orientation (ε e)) :
    X.HasShiftFor ε (i + Fintype.card (ι ⊕ κ)) := by
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  intro m P A C R hA hb hC x hP hx
  choose B hB hBA using hx
  have h1 := m.ends.isEndSystem.intCast_index_sliceDeriv (Φ := m.ends.toEnd) hP hA hb hC
    (fun e => (B e).2.1) hBA (fun e => (Sum.elim N N' e).isRegular _ (B e).2) (hi m)
    (hs.comp m.agreesAlong.symm rfl) (p := fun e => ε e ((Sum.elim N N' e).classEquiv (x e)) + 1)
    fun e a σ ha hσ => hB e ▸ (Sum.elim N N' e).eventually_intCast_eq_add_one (hε e) (B e) ha hσ
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one]
  ring

end FurtherProofs.InstantonKnot
