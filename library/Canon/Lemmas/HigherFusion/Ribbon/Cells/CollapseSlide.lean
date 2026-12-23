import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Slides

/-!
# The slide from the identity of a cell to the collapse of its slabs

A simplex of the interval gives a time at every parameter of a cell, and at this time the linear way
from the identity to the collapse of the slabs gives a framed map of the strand region, and one of
the stratified space, to itself.  These maps are natural in the operators on the parameters, and the
inclusion of the stratified space intertwines them.

## Main definitions

* `HigherFusion.Cell.fatSlide J β`, `HigherFusion.Cell.thinSlide J β`: the two maps.

## Main results

* `HigherFusion.Cell.fatSlide_zero`, `HigherFusion.Cell.fatSlide_one`,
  `HigherFusion.Cell.thinSlide_zero`, `HigherFusion.Cell.thinSlide_one`: the values at the ends.
* `HigherFusion.Cell.fatSlide_restrictParam`, `HigherFusion.Cell.thinSlide_restrictParam`: they are
  natural.
* `HigherFusion.Cell.inclusionMap_comp_fatSlide`: the inclusion intertwines them.
-/

open CategoryTheory Simplicial Opposite HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Cell

open Region

open ParameterSpace (simplex line IsSmooth)

variable (J : Cell) (β : (Δ[1] : SSet.{0}) _⦋J.dim⦌)

/-- The parameters with their time depend smoothly on the parameters. -/
theorem isSmooth_clock : IsSmooth (P := simplex J.dim) (Q := (simplex J.dim).prod line)
    fun s => (s, clock β s) :=
  (contDiff_retractToSimplex J.dim).prodMk (contDiff_clock β)

/-- The slide of the strand region towards the collapse of the slabs. -/
def fatSlide : Map J.fatRegion J.fatRegion :=
  (Map.vertical J.isVertical_slide_fat).pull (fun s => (s, clock β s)) (J.isSmooth_clock β)

/-- The slide of the stratified space towards the collapse of the slabs. -/
def thinSlide : Map J.region J.region :=
  (Map.vertical J.isVertical_slide).pull (fun s => (s, clock β s)) (J.isSmooth_clock β)

variable {J β} in
/-- Where the clock stands still the slide is one of the maps on the way to the collapse. -/
theorem pull_clock_eq_atTime {R K : Region (simplex J.dim)} {u : ℝ}
    (H : Map (P := (simplex J.dim).prod line) (R.pull Prod.fst) (K.pull Prod.fst))
    (h : ∀ s, clock β s = u) :
    H.pull (fun s => (s, clock β s)) (J.isSmooth_clock β) = H.atTime u := by
  refine Map.ext (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (fun t => (x.1, x.2, t) ∈ H.U) (h x.2))
  · exact congrArg (fun t => H.ψ (x.1, x.2, t)) (h x.2)
  · exact congrArg (fun t => H.frame (x.1, x.2, t)) (h x.2)

/-- At the first end of the interval the strand region rests. -/
theorem fatSlide_zero : J.fatSlide (SSet.stdSimplex.const 1 0 (op ⦋J.dim⦌)) = Map.id _ :=
  (pull_clock_eq_atTime _ clock_const_zero).trans (J.slide_atTime_zero J.isVertical_slide_fat)

/-- At the second end of the interval the slabs of the strand region are collapsed. -/
theorem fatSlide_one : J.fatSlide (SSet.stdSimplex.const 1 1 (op ⦋J.dim⦌)) =
    J.collapseMap.comp J.inclusionMap :=
  (pull_clock_eq_atTime _ clock_const_one).trans J.slide_atTime_one_fat

/-- At the first end of the interval the stratified space rests. -/
theorem thinSlide_zero : J.thinSlide (SSet.stdSimplex.const 1 0 (op ⦋J.dim⦌)) = Map.id _ :=
  (pull_clock_eq_atTime _ clock_const_zero).trans (J.slide_atTime_zero J.isVertical_slide)

/-- At the second end of the interval the slabs of the stratified space are collapsed. -/
theorem thinSlide_one : J.thinSlide (SSet.stdSimplex.const 1 1 (op ⦋J.dim⦌)) =
    J.inclusionMap.comp J.collapseMap :=
  (pull_clock_eq_atTime _ clock_const_one).trans J.slide_atTime_one

/-- The map of the simplices of parameters of an operator is smooth. -/
theorem isSmooth_map {p : ℕ} (α : Fin (p + 1) →o Fin (J.dim + 1)) :
    IsSmooth (P := simplex p) (Q := simplex J.dim) (ExtSimplex.map α) :=
  (ExtSimplex.pushforward α).contDiff.comp (contDiff_retractToSimplex p)

/-- The inclusion of the stratified space is natural in the operators on the parameters. -/
theorem inclusionMap_restrictParam {p : ℕ} (α : Fin (p + 1) →o Fin (J.dim + 1)) :
    (J.restrictParam α).inclusionMap =
      J.inclusionMap.pull (P := simplex p) (ExtSimplex.map α) (J.isSmooth_map α) :=
  Map.ext rfl rfl rfl

/-- The collapse of the slabs is natural in the operators on the parameters. -/
theorem collapseMap_restrictParam {p : ℕ} (α : Fin (p + 1) →o Fin (J.dim + 1)) :
    (J.restrictParam α).collapseMap =
      J.collapseMap.pull (P := simplex p) (ExtSimplex.map α) (J.isSmooth_map α) :=
  Map.ext rfl rfl rfl

/-- The slide of the strand region is natural in the operators on the parameters. -/
theorem fatSlide_restrictParam {p : ℕ} (α : Fin (p + 1) →o Fin (J.dim + 1)) :
    (J.restrictParam α).fatSlide ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (J.fatSlide β).pull (P := simplex p) (ExtSimplex.map α) (J.isSmooth_map α) := by
  have h : ∀ s, (ExtSimplex.map α s,
      clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) s) =
        (ExtSimplex.map α s, clock β (ExtSimplex.map α s)) := fun s =>
    Prod.ext rfl (clock_map α β s)
  refine Map.ext (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (fun t => (x.1, t) ∈ (Map.vertical J.isVertical_slide_fat).U) (h x.2))
  · exact congrArg (fun t => (Map.vertical J.isVertical_slide_fat).ψ (x.1, t)) (h x.2)
  · exact congrArg (fun t => (Map.vertical J.isVertical_slide_fat).frame (x.1, t)) (h x.2)

/-- The slide of the stratified space is natural in the operators on the parameters. -/
theorem thinSlide_restrictParam {p : ℕ} (α : Fin (p + 1) →o Fin (J.dim + 1)) :
    (J.restrictParam α).thinSlide ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (J.thinSlide β).pull (P := simplex p) (ExtSimplex.map α) (J.isSmooth_map α) := by
  have h : ∀ s, (ExtSimplex.map α s,
      clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) s) =
        (ExtSimplex.map α s, clock β (ExtSimplex.map α s)) := fun s =>
    Prod.ext rfl (clock_map α β s)
  refine Map.ext (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (fun t => (x.1, t) ∈ (Map.vertical J.isVertical_slide).U) (h x.2))
  · exact congrArg (fun t => (Map.vertical J.isVertical_slide).ψ (x.1, t)) (h x.2)
  · exact congrArg (fun t => (Map.vertical J.isVertical_slide).frame (x.1, t)) (h x.2)

/-- The inclusion of the stratified space in the strand region intertwines the slides. -/
theorem inclusionMap_comp_fatSlide :
    J.inclusionMap.comp (J.fatSlide β) = (J.thinSlide β).comp J.inclusionMap := by
  have hi : ∀ x ∈ J.region.space, J.inclusionMap.toTarget x = x := fun x hx =>
    Prod.ext ((Map.vertical_ψ J.isVertical_inclusion hx).trans
      (funext fun i => by fin_cases i <;> rfl)) rfl
  have hiF : ∀ x ∈ J.region.space, ∀ t, J.inclusionMap.frame x t = 1 := fun x hx t => by
    refine (Map.vertical_frame J.isVertical_inclusion hx t).trans ?_
    rw [slopeFrame, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hs : ∀ x ∈ J.region.space, (J.thinSlide β).toTarget x ∈ J.region.space :=
    (J.thinSlide β).isFramedMap.mapsTo
  refine Map.ext_of_mem (Set.ext fun x => ⟨fun hx => ⟨hx.1, hs x hx.1⟩,
    fun hx => ⟨hx.1, (hi x hx.1).symm ▸ (hx.1.1 : x ∈ J.tubeSpace)⟩⟩) (fun x hx => ?_)
      fun x hx t => ?_
  · refine (Map.comp_ψ _ (J.fatSlide β) hx).trans (Eq.trans ?_
      (Map.comp_ψ (J.thinSlide β) J.inclusionMap ⟨hx.1, hs x hx.1⟩).symm)
    refine Eq.trans ?_ (congrArg Prod.fst (hi _ (hs x hx.1))).symm
    rw [hi x hx.1]
    exact (Map.vertical_ψ J.isVertical_slide_fat (x := (x.1, (x.2, clock β x.2))) hx.1.1).trans
      (Map.vertical_ψ J.isVertical_slide (x := (x.1, (x.2, clock β x.2))) hx.1).symm
  · refine (Map.comp_frame _ (J.fatSlide β) hx t).trans (Eq.trans ?_
      (Map.comp_frame (J.thinSlide β) J.inclusionMap ⟨hx.1, hs x hx.1⟩ t).symm)
    rw [hi x hx.1, hiF x hx.1, hiF _ (hs x hx.1), mul_one, one_mul]
    exact (Map.vertical_frame J.isVertical_slide_fat (x := (x.1, (x.2, clock β x.2))) hx.1.1
      t).trans (Map.vertical_frame J.isVertical_slide (x := (x.1, (x.2, clock β x.2))) hx.1 t).symm

end HigherFusion.Cell

end
