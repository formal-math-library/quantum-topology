/-
Simple curves of normal loops from disjoint chords.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.ChordDisplacement

/-!
# Joined chords

Chords of the steps of a normal loop which are joined by the gluings and do not meet inside the
triangles form a simple closed curve, here on the truncation surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open SpineCalculus SpineCalculus.Peripheral
open scoped unitInterval

namespace FurtherProofs.StokesIntegrality

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **Joined chords that do not meet are a simple curve.** -/
theorem exists_path_of_chords (L : T.CuspLoop) (a b : Fin (L.n + 1) → Ioo (0 : ℝ) 1)
    (hjoin : ∀ i, (a (i + 1) : ℝ) =
      if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1
        then (b i : ℝ) else 1 - b i)
    (hdisj : ∀ i j s s', (L.step i).1 = (L.step j).1 →
      chordPoint (L.step i).2 (a i) (b i) s = chordPoint (L.step j).2 (a j) (b j) s' → i = j) :
    ∃ (x : M) (γ : Path x x), InjOn γ {s | (s : ℝ) < 1} ∧
      ∀ i s, γ (time i s) = chordSpot L a b i s :=
  let ⟨x, γ, hinj, hγ⟩ := exists_injOn_of_chords L a b hjoin hdisj
  ⟨x, γ, hinj, fun i s => (hγ i s).trans (chordSpot_eq L a b i s).symm⟩

end FurtherProofs.StokesIntegrality

end
