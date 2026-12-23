/-
Shells around a point meet no labels of points.
-/
import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints

/-!
# The labels of a shell

* `FurtherNotions.PointDefects.label_ne_point_of_isShell`: for all defect data, also those with labels
  of points, no simplex of a shell has such a label.
* `FurtherNotions.PointDefects.label_ne_point`: over the data of the trivial theory without points no
  simplex of any bordism has one.
-/

universe u

namespace FurtherNotions.PointDefects

open DefectTQFT StratifiedComplex

/-- A shell has no point inside: it is the product of a sphere with an interval. -/
theorem label_ne_point_of_isShell {n : ℕ} {D : DefectData.{u} n} {S' S : DefectObj D}
    {W : DefectBordism S' S} (hW : IsShell W) (s : Finset ℕ) (x : D.Label 0) :
    W.complex.label s ≠ some ⟨0, x⟩ := fun h => by
  obtain ⟨-, e, -⟩ := hW
  obtain ⟨t, ht⟩ := e.exists_label_eq h
  obtain ⟨-, ht⟩ := Option.ite_none_right_eq_some.1 ht
  have h0 : t.image (· / 3) = ∅ := Finset.card_eq_zero.1 (by simpa using S.complex.card_le ht)
  rw [h0, S.complex.label_empty] at ht
  exact nomatch ht

/-- No bordism of the trivial theory without points has a point inside, so the framings of its lines
need no condition that excludes such points. -/
theorem label_ne_point {k : Type u} [Field k] {S' S : DefectObj (eulerRTData k)}
    (W : DefectBordism S' S) (s : Finset ℕ) (x : (eulerRTData k).Label 0) :
    W.complex.label s ≠ some ⟨0, x⟩ :=
  isEmptyElim x

end FurtherNotions.PointDefects
