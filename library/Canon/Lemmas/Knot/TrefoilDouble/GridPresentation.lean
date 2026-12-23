/-
Grid presentations of the twice twisted double of the trefoil.
-/
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Grid.PictureCode
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TrefoilDouble.Drawing
import Canon.Lemmas.Knot.TrefoilDouble.GridMoves

/-!
# Grid presentations of the twice twisted double of the trefoil

The picture of `Knot.TrefoilDouble.codeGrid` has the code of the double with its direction, that of
`Knot.TrefoilDouble.codeGridSwap` with the opposite direction, as finite tables show; one code
gives one link.

## Main results

* `Knot.TrefoilDouble.codeGrid_presents`: the first presents every double.
* `Knot.TrefoilDouble.codeGridSwap_presents`: the second presents every knot whose reversal is a
  double.
-/

open scoped Manifold

namespace Knot.TrefoilDouble

open Grid Grid.Diagram

/-- The other passage through the crossing of a passage, for both diagrams. -/
def passPartner : Fin 32 → Fin 32 :=
  ![21, 26, 29, 18, 17, 30, 9, 24, 23, 6, 31, 16, 19, 28, 27, 20, 11, 4, 3, 12, 15, 0, 25, 8, 7,
    22, 1, 14, 13, 2, 5, 10]

/-- The passages through the crossings of the picture of `codeGrid`, along the knot. -/
def codeGridPass : Fin 32 → Bool × Fin 11 × Fin 11 :=
  ![(false, 7, 0), (false, 9, 0), (true, 1, 9), (true, 1, 6), (false, 6, 1), (false, 10, 1),
    (false, 3, 1), (false, 8, 2), (true, 3, 7), (true, 3, 1), (false, 10, 3), (false, 6, 3),
    (true, 4, 6), (true, 4, 9), (false, 9, 4), (false, 7, 4), (true, 6, 3), (true, 6, 1),
    (false, 1, 6), (false, 4, 6), (true, 7, 4), (true, 7, 0), (false, 9, 7), (false, 3, 7),
    (true, 8, 2), (true, 9, 7), (true, 9, 0), (true, 9, 4), (false, 4, 9), (false, 1, 9),
    (true, 10, 1), (true, 10, 3)]

/-- The position of a dart of the code among the passages of `codeGrid`. -/
def codeGridSlot (d : code.Dart) : Fin 32 :=
  if d.2.val % 2 = 0 then
    (![5, 4, 10, 11, 1, 0, 14, 15, 29, 28, 18, 19, 25, 9, 24, 8] : Fin 16 → Fin 32) d.1
  else
    (![30, 17, 31, 16, 26, 21, 27, 20, 2, 13, 3, 12, 22, 6, 7, 23] : Fin 16 → Fin 32) d.1

/-- The passages through the crossings of the picture of `codeGridSwap`, along the knot. -/
def codeGridSwapPass : Fin 32 → Bool × Fin 11 × Fin 11 :=
  ![(true, 1, 7), (true, 1, 9), (false, 10, 1), (false, 7, 1), (true, 2, 6), (true, 2, 10),
    (true, 2, 3), (true, 3, 8), (false, 8, 3), (false, 2, 3), (true, 4, 10), (true, 4, 6),
    (false, 7, 4), (false, 10, 4), (true, 5, 9), (true, 5, 7), (false, 4, 6), (false, 2, 6),
    (true, 7, 1), (true, 7, 4), (false, 5, 7), (false, 1, 7), (true, 8, 9), (true, 8, 3),
    (false, 3, 8), (false, 8, 9), (false, 1, 9), (false, 5, 9), (true, 10, 4), (true, 10, 1),
    (false, 2, 10), (false, 4, 10)]

/-- The position of a dart of the code among the passages of `codeGridSwap`. -/
def codeGridSwapSlot (d : code.Dart) : Fin 32 :=
  if d.2.val % 2 = 0 then
    (![26, 27, 21, 20, 30, 31, 17, 16, 2, 3, 13, 12, 6, 22, 7, 23] : Fin 16 → Fin 32) d.1
  else
    (![1, 14, 0, 15, 5, 10, 4, 11, 29, 18, 28, 19, 9, 25, 24, 8] : Fin 16 → Fin 32) d.1

/-- The code directed against `Knot.TrefoilDouble.direction`. -/
def oppositeDirection : code.Orientation :=
  ⟨fun d => !direction.out d, by decide +kernel, by decide +kernel, fun k => k.elim0⟩

/-- One column marks a diagram whose columns lie on one cycle. -/
theorem bijective_start {G : Grid.Diagram 11}
    (h : ∀ j : Fin 11, ∃ k : Fin 11, (G.next ^ (k : ℕ)) 0 = j) :
    Function.Bijective (G.comp ∘ ![0]) := by
  refine ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, ?_⟩⟩
  obtain ⟨j, rfl⟩ := G.comp_surjective y
  obtain ⟨k, hk⟩ := h j
  exact Quotient.sound ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩

/-- A diagram with the code of a knot presents the knot. -/
theorem presents_of_isDiagramOf {G : Grid.Diagram 11}
    (hb : Function.Bijective (G.comp ∘ ![0])) {o : code.Orientation}
    (hG : code.IsDiagramOf o (G.gridLink ![0] hb.1))
    {D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : code.IsDiagramOfSphere o D) : G.Presents D := by
  obtain ⟨L, hDL, hL⟩ := hD
  obtain ⟨σ, hσ⟩ := _root_.Diagram.PD.IsDiagramOf.equivalent hG hL
  exact (((presentsAt_toSphere hb (isGridCurve_gridLink G ![0] hb.1)).reindex σ).of_isotopic
    (hσ.toSphere.trans hDL.symm)).presents

/-- **`Knot.TrefoilDouble.codeGrid` presents every double.** -/
theorem codeGrid_presents (h : Int.gcd 2 3 = 1)
    {D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) :
    codeGrid.Presents D := by
  have hper : Function.minimalPeriod codeGrid.next (0 : Fin 11) = 11 :=
    @Function.minimalPeriod_eq_prime _ _ _ 11 ⟨by norm_num⟩
      (by decide +kernel) (by decide +kernel)
  have hl : codeGrid.IsPictureList 0 codeGridPass passPartner :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine presents_of_isDiagramOf (bijective_start (by decide +kernel))
    (hl.isDiagramOf hper _ (slot := codeGridSlot) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (isDiagramOfSphere_code h hD) <;> decide +kernel

/-- **`Knot.TrefoilDouble.codeGridSwap` presents every knot whose reversal is a double.** -/
theorem codeGridSwap_presents (h : Int.gcd 2 3 = 1)
    {D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D.reverse) :
    codeGridSwap.Presents D := by
  have hper : Function.minimalPeriod codeGridSwap.next (0 : Fin 11) = 11 :=
    @Function.minimalPeriod_eq_prime _ _ _ 11 ⟨by norm_num⟩
      (by decide +kernel) (by decide +kernel)
  have hl : codeGridSwap.IsPictureList 0 codeGridSwapPass passPartner :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hD' := (isDiagramOfSphere_code h hD).reverse (o' := oppositeDirection) fun _ => rfl
  rw [Link.reverse_reverse] at hD'
  refine presents_of_isDiagramOf (bijective_start (by decide +kernel))
    (hl.isDiagramOf hper _ (slot := codeGridSwapSlot) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    hD' <;> decide +kernel

end Knot.TrefoilDouble
