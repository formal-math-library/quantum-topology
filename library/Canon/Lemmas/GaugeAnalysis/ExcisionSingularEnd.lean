/-
Cylindrical ends of the bifold of four-space along a plane.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularPlane

/-!
# A cylindrical end with a singular line

Space with a singular line, in the chart `(x, z) ↦ (x, z²)`, times the line of times is four-space
with a singular plane.  With charts for the whole and for the two ends this has cylindrical ends
over the singular bifold: the axes of the slices are moved up by one, and the singular plane over
an end is the half line times the singular line.

## Main results

* `GaugeAnalysis.Excision.nonempty_singularEarlyEnd`, `nonempty_singularLateEnd`: the two ends.
* `GaugeAnalysis.Excision.plane_eq_collar_axisLine`: their singular loci.
* `GaugeAnalysis.Excision.succ_axes_ne_castSucc`: the other way to embed the axes is another one.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Matrix Topology
open Set InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.PlaneModel

/-- **A cylindrical end over a bifold with a singular line, before the time `-1`.** -/
theorem nonempty_singularEarlyEnd :
    ∃ e : CylindricalEnd planeEndsMetric singularLineMetric timeCollar (Iio (-1)),
      e.index () = (1 : Fin 3) :=
  ⟨{ index := fun _ => (1 : Fin 3)
     index_injective := fun _ _ _ => rfl
     injOn := fun p _ q _ h => Prod.ext
       (by simpa [timeCollar, timeCons] using congrArg (fun z : Coord 4 => z 0) h)
       (by simpa [timeCollar, spacePart_timeCons_eq] using congrArg spacePart h)
     axes_index := fun _ => by
       show ({2, 3} : Finset (Fin 4)) = ({1, 2} : Finset (Fin 3)).map (Fin.succEmb 3)
       decide
     domain_index := fun _ => Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
     chart_index := fun _ t _ x _ => square_timeCons t x
     gram_index := fun _ _ _ x _ => by
       show (1 : Matrix (Fin 4) (Fin 4) ℝ) = productGram 1
       ext a b
       cases a using Fin.cases <;> cases b using Fin.cases <;>
         simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
     isHalfLine := ⟨_, .inl rfl⟩ }, rfl⟩

/-- **And one after the time `1`.** -/
theorem nonempty_singularLateEnd :
    ∃ e : CylindricalEnd planeEndsMetric singularLineMetric timeCollar (Ioi 1),
      e.index () = (2 : Fin 3) :=
  ⟨{ index := fun _ => (2 : Fin 3)
     index_injective := fun _ _ _ => rfl
     injOn := fun p _ q _ h => Prod.ext
       (by simpa [timeCollar, timeCons] using congrArg (fun z : Coord 4 => z 0) h)
       (by simpa [timeCollar, spacePart_timeCons_eq] using congrArg spacePart h)
     axes_index := fun _ => by
       show ({2, 3} : Finset (Fin 4)) = ({1, 2} : Finset (Fin 3)).map (Fin.succEmb 3)
       decide
     domain_index := fun _ => Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
     chart_index := fun _ t _ x _ => square_timeCons t x
     gram_index := fun _ _ _ x _ => by
       show (1 : Matrix (Fin 4) (Fin 4) ℝ) = productGram 1
       ext a b
       cases a using Fin.cases <;> cases b using Fin.cases <;>
         simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
     isHalfLine := ⟨_, .inr rfl⟩ }, rfl⟩

/-- The singular plane is the line times the singular line, which is not empty. -/
theorem plane_eq_collar_axisLine :
    plane = timeCollar '' (univ ×ˢ axisLine) ∧ axisLine.Nonempty := by
  refine ⟨Set.ext fun z => ⟨fun h => ⟨(z 0, spacePart z), ⟨trivial, ?_⟩,
    timeCons_spacePart_eq z⟩, ?_⟩, 0, by simp [axisLine]⟩
  · simpa [axisLine, spacePart_one, spacePart_two] using h
  · rintro ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    simpa [timeCollar, timeCons_two, timeCons_three] using hx

/-- The axes of the ends are those of space moved up by one: the embedding that keeps the indices
gives other axes, one of them the time. -/
theorem succ_axes_ne_castSucc (i : planeEndsAtlas.Index) :
    planeEndsAtlas.axes i ≠ (singularLineAtlas.axes ()).map Fin.castSuccEmb := by
  show ({2, 3} : Finset (Fin 4)) ≠ ({1, 2} : Finset (Fin 3)).map Fin.castSuccEmb
  decide

end GaugeAnalysis.Excision

end
