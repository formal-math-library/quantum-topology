import Canon.Lemmas.HigherFusion.Ribbon.Regions.CellMaps
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Homotopies

/-!
# Fat and thin walls give the same spaces of framed maps

The inclusion of the stratified space of a cell in its strand region and the collapse of the slabs
are inverse to each other up to paths of framed maps.

## Main definitions

* `HigherFusion.Cell.inclusionMap`, `HigherFusion.Cell.collapseMap`: the two framed maps.

## Main results

* `HigherFusion.isFibreHomotopyEquivalence_thin`: the framed maps of strand regions are those of the
  stratified spaces, up to homotopy over the parameters.
-/

open CategoryTheory HigherBord Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex line)

namespace Region.Map

variable {P : ParameterSpace} {R K N : Region P} {h h' g g' : ℝ → P.Point → ℝ}

/-- The values of a vertical map. -/
theorem vertical_ψ (H : IsVertical R K h h') {x : P.Space} (hx : x ∈ R.space) :
    (vertical H).ψ x = liftPoint h x :=
  indicator_of_mem hx _

/-- The frames of a vertical map. -/
theorem vertical_frame (H : IsVertical R K h h') {x : P.Space} (hx : x ∈ R.space)
    (t : unitInterval) : (vertical H).frame x t = slopeFrame h' x t :=
  congrFun (indicator_of_mem hx (slopeFrame h')) t

/-- A framed map with the values and the frames of a composite of vertical maps is the composite. -/
theorem eq_vertical_comp_vertical (H : IsVertical R K h h') (G : IsVertical K N g g') {f : Map R N}
    (hU : f.U = R.space)
    (hψ : ∀ x ∈ R.space, f.ψ x = liftPoint (fun y s => g (h y s) s) x)
    (hF : ∀ x ∈ R.space, ∀ t, f.frame x t = Matrix.diagonal ![1, 1,
      ((1 - (t : ℝ)) * g' (h (x.1 2) x.2) x.2 + t) * ((1 - (t : ℝ)) * h' (x.1 2) x.2 + t)]) :
    f = (vertical H).comp (vertical G) := by
  have hx' : ∀ x ∈ R.space, (vertical H).toTarget x = (liftPoint h x, x.2) := fun x hx =>
    Prod.ext (vertical_ψ H hx) rfl
  have hK : ∀ x ∈ R.space, (vertical H).toTarget x ∈ K.space := (vertical H).isFramedMap.mapsTo
  refine ext_of_mem (hU.trans (Set.ext fun x => ⟨fun hx => ⟨hx, hK x hx⟩, fun hx => hx.1⟩))
    (fun x hx => ?_) fun x hx t => ?_
  all_goals replace hx := hU.le hx
  · rw [hψ x hx, comp_ψ _ _ ⟨hx, hK x hx⟩, vertical_ψ G (hK x hx), hx' x hx]
    rfl
  · rw [hF x hx, comp_frame _ _ ⟨hx, hK x hx⟩, vertical_frame G (hK x hx), vertical_frame H hx,
      hx' x hx, slopeFrame, slopeFrame, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [liftPoint]

end Region.Map

namespace Cell

variable (J : Cell)

/-- The inclusion of the stratified space in the strand region. -/
def inclusionMap : Map J.region J.fatRegion := Map.vertical J.isVertical_inclusion

/-- The collapse of the slabs to their middles. -/
def collapseMap : Map J.fatRegion J.region := Map.vertical J.isVertical_collapse

/-- A path from the identity to the collapse is at the identity at the time zero. -/
theorem slide_atTime_zero {R : Region (simplex J.dim)} (H : IsVertical
    (P := (simplex J.dim).prod line) (R.pull Prod.fst) (R.pull Prod.fst) J.slide J.slideSlope) :
    (Map.vertical H).atTime 0 = Map.id R := by
  refine Map.ext_of_mem rfl (fun x hx => ?_) fun x hx t => ?_
  · refine (Map.vertical_ψ H (x := (x.1, (x.2, 0))) hx).trans (Eq.trans ?_ (Map.id_ψ hx).symm)
    funext i
    fin_cases i <;> simp [liftPoint, slide]
  · refine (Map.vertical_frame H (x := (x.1, (x.2, 0))) hx t).trans
      (Eq.trans ?_ (Map.id_frame hx t).symm)
    rw [slopeFrame, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [slideSlope]

/-- In the strand region the path ends at the collapse. -/
theorem slide_atTime_one_fat : (Map.vertical J.isVertical_slide_fat).atTime 1 =
    J.collapseMap.comp J.inclusionMap := by
  refine Map.eq_vertical_comp_vertical _ _ rfl (fun x hx => ?_) fun x hx t => ?_
  · refine (Map.vertical_ψ J.isVertical_slide_fat (x := (x.1, (x.2, 1))) hx).trans ?_
    simp [liftPoint, slide]
  · refine (Map.vertical_frame J.isVertical_slide_fat (x := (x.1, (x.2, 1))) hx t).trans ?_
    simp [slopeFrame, slideSlope]

/-- In the stratified space the path ends at the collapse. -/
theorem slide_atTime_one : (Map.vertical J.isVertical_slide).atTime 1 =
    J.inclusionMap.comp J.collapseMap := by
  refine Map.eq_vertical_comp_vertical _ _ rfl (fun x hx => ?_) fun x hx t => ?_
  · refine (Map.vertical_ψ J.isVertical_slide (x := (x.1, (x.2, 1))) hx).trans ?_
    simp [liftPoint, slide]
  · refine (Map.vertical_frame J.isVertical_slide (x := (x.1, (x.2, 1))) hx t).trans ?_
    simp [slopeFrame, slideSlope]

end Cell

/-- **Fat and thin walls give the same spaces of framed maps**, up to homotopy over the
parameters. -/
theorem isFibreHomotopyEquivalence_thin (J : Cell) (len : Fin 3 → ℕ) (E : ParameterSpace) :
    IsFibreHomotopyEquivalence (mapProj J.fatRegion (Cell.standard len).fatRegion E)
      (mapProj J.region (Cell.standard len).region E)
      (precomp J.inclusionMap ≫ postcomp (Cell.standard len).collapseMap) :=
  (isFibreHomotopyEquivalence_precomp (J.slide_atTime_zero J.isVertical_slide_fat)
      J.slide_atTime_one_fat (J.slide_atTime_zero J.isVertical_slide) J.slide_atTime_one).comp
    (isFibreHomotopyEquivalence_postcomp
      ((Cell.standard len).slide_atTime_zero (Cell.standard len).isVertical_slide_fat)
      (Cell.standard len).slide_atTime_one_fat
      ((Cell.standard len).slide_atTime_zero (Cell.standard len).isVertical_slide)
      (Cell.standard len).slide_atTime_one)

end HigherFusion

end
