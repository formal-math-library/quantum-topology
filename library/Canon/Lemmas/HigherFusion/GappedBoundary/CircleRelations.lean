import Canon.Lemmas.HigherFusion.GappedBoundary.CircleChart

/-!
# The snake and the collar of the circle among the bordisms with free boundary

The folded sheet gives a cell with two steps in the direction `2` whose long edge is joined to
the degenerate half-interval and whose middle 2-morphism is a composite along the direction `0`.
The first factor of the composite is joined to the long edge of the bend, whose first factor is
the circle times a half-interval.

## Main definitions

* `HigherFusion.Circle.sheetCell`, `HigherFusion.Circle.foldCell`, `HigherFusion.Circle.bendCell`

## Main results

* `HigherFusion.Circle.π₀_mk_sheetCell_long`, `HigherFusion.Circle.π₀_mk_sheetCell_middle`,
  `HigherFusion.Circle.π₀_mk_foldCell_first`, `HigherFusion.Circle.bendCell_first`
* `HigherFusion.Circle.foldCell_empty`, `HigherFusion.Circle.π₀_mk_foldCell_target`: the
  vertices of the composite.
-/

open CategoryTheory Simplicial Opposite Bundle
open scoped ContDiff

noncomputable section

namespace HigherFusion.Circle

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram CobordismProgram.Fold
open BdryChart Snake Cap Bend

/-- Intervals over the point are given by their ends. -/
theorem int_ext {a : ℕ} {I J : IntSimplex a 0}
    (h : ∀ j, I.a j (ExtSimplex.vertex 0) = J.a j (ExtSimplex.vertex 0) ∧
      I.b j (ExtSimplex.vertex 0) = J.b j (ExtSimplex.vertex 0)) : I = J :=
  IntSimplex.ext
    (funext fun j => funext fun s => by rw [Subsingleton.elim s (ExtSimplex.vertex 0), (h j).1])
    (funext fun j => funext fun s => by rw [Subsingleton.elim s (ExtSimplex.vertex 0), (h j).2])

/-- Cells of a chart stopped at a time are those of the chart at that time. -/
theorem frame_at {r : ℕ} (χ : BdryChart 2 r) (τ₀ τ : ℝ) (p : Fin 3 → ℝ) :
    (χ.at_ τ₀).frame (τ, p) = χ.frame (τ₀, p) := by
  funext i
  show (χ.at_ τ₀).deriv (τ, p) _ = _
  rw [deriv_at]
  rfl

/-- The folded sheet over three intervals of the direction `2`. -/
def sheetCell : (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj :=
  BdryChart.cell isCell_square fun _ : Fin 1 => 0

/-- The folded sheet over three intervals of the direction `0`. -/
def foldCell : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋2⦌).curry _⦋1⦌).Obj :=
  BdryChart.cell isCell_triple fun _ : Fin 1 => 0

/-- The end of the bend over three intervals of the direction `1`. -/
def bendCell : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj :=
  BdryChart.cell isCell_collar fun _ : Fin 1 => 0

/-- The first factor of the bend is the collar of the circle. -/
theorem bendCell_first :
    objMap ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry.δ 2) bendCell = collarCell := by
  refine Eq.trans ?_ (cell_reindex isCell_collar (fun _ : Fin 1 => (0 : ℝ))
    fun i => (collarSelect i).toOrderHom)
  rfl

/-- The degeneracy of the level of the half-interval. -/
abbrev thickenHom : longLevel ⟶ arrowIndex 2 :=
  (consFunctor 2).map ((𝟙 _, toZero _) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :
      SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 2))

/-- The turned sheet ends at the degenerate half-interval. -/
theorem cell_turn_one :
    (BdryChart.cell isCell_turn fun _ : Fin 1 => (1 : ℝ)) =
      (((freeBoundaryBord 2).obj (1 : ℕ)).map thickenHom.op).app (op ⦋0⦌) (halfInterval 2) := by
  have hI : moving longInts flatInts (fun _ : Fin 1 => (1 : ℝ)) =
      fun i => ((halfInterval 2).1.1.1 i).reindex (thickenHom i).toOrderHom := by
    rw [moving_one]
    funext i
    fin_cases i <;> refine int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  have hbox : ∀ z : (Fin 3 → ℝ) × ExtSimplex 0,
      z.1 ∈ box longInts flatInts (ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) z.2) ↔
        z ∈ boxFamily fun i => ((halfInterval 2).1.1.1 i).reindex (thickenHom i).toOrderHom :=
    fun z => mem_boxFamily_moving.symm.trans (by rw [hI])
  have hg : ∀ u : Fin 3 → ℝ, ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.trans
      (halfIntervalFrame 2).repr.symm.toLinearEquiv) u = WithLp.toLp 2 ![u 1, u 2, u 0] :=
    fun u => by
      show (halfIntervalFrame 2).repr.symm (WithLp.toLp 2 u) = _
      have e : ∀ j : Fin 3, (finRotate 3).symm j = ![2, 0, 1] j := by decide
      rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_three]
      ext i
      fin_cases i <;>
        simp [halfIntervalFrame, e, EuclideanSpace.basisFun_apply]
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_)))
  have hstep : ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) z.1.1.2.2 = 1 :=
    ExtSimplex.stepTime_one _
  have hframe : ∀ p : Fin 3 → ℝ, ∑ i, frameCoord z i • turnChart.frame (1, p) i =
      (fun _ : Fin 1 => frameCoord z 2, ![frameCoord z 2, frameCoord z 0, frameCoord z 1]) := by
    intro p
    have hd : ∀ v : Fin 3 → ℝ, turnChart.deriv (1, p) v = (fun _ : Fin 1 => v 0, v) := fun v => by
      refine deriv_apply_eq _ ?_
      exact (hasDerivAt_pi.2 fun _ =>
        ((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2)).prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    refine (Fin.sum_univ_three _).trans ?_
    simp only [BdryChart.frame, hd]
    refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
    · simp [turnChart, graphOf, turnBasis]
    · fin_cases m <;> simp [turnChart, graphOf, turnBasis]
  constructor
  · rintro ⟨⟨hb, p, hp, hv⟩, hhalf⟩
    rw [hstep] at hp hv
    rw [hframe] at hv
    have hb' := (hbox z.1.1.2).1 hb
    have ht : z.1.1.2.1 = p := congrArg Prod.snd hp
    have hbb : z.1.1.2 ∈ boxFamily (halfInterval 2).1.1.1 :=
      HigherBord.boxFamily_reindex_subset _ _ hb'
    refine ⟨⟨⟨⟨((fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2), (fun _ => frameCoord z 2,
      ![frameCoord z 2, frameCoord z 0, frameCoord z 1])), ⟨hbb, rfl⟩,
      (mem_verticalSpace_graphBox _ _ _ ⟨hbb, rfl⟩ _).2 rfl⟩, ?_⟩, hhalf⟩, hb'⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_
    · exact (congrArg (fun t : Fin 3 → ℝ => extendZero 1 fun _ : Fin 1 => t 0 - 1 / 2) ht).trans
        (congrArg Prod.fst hp :).symm
    · exact hv.symm
    · refine congrArg (TotalSpace.mk PUnit.unit) ((hg _).trans ?_)
      ext i
      fin_cases i <;> rfl
  · rintro ⟨⟨⟨q, hq⟩, hhalf⟩, hb⟩
    have hc : ∀ m : Fin 3, frameCoord z m = ![q.1.2.2 1, q.1.2.2 2, q.1.2.2 0] m := fun m => by
      subst hq
      exact congrArg (fun e : EuclideanSpace ℝ (Fin 3) => e m) (hg q.1.2.2)
    subst hq
    have hy : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have hv : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    refine ⟨⟨(hbox _).2 hb, q.1.1.2.1, ?_, ?_⟩, hhalf⟩
    · rw [hstep]
      refine Prod.ext (congrArg (extendZero 1) (funext fun m => ?_)) rfl
      fin_cases m
      exact hy
    · rw [hstep, hframe]
      refine Prod.ext (congrArg (extendZero 1) (funext fun m => ?_)) (funext fun m => ?_)
      · fin_cases m
        exact hv.trans (hc 2).symm
      · fin_cases m
        · exact (hc 2).symm
        · exact (hc 0).symm
        · exact (hc 1).symm

/-- **The long edge of the sheet is joined to the degenerate half-interval.** -/
theorem π₀_mk_sheetCell_long :
    SSet.π₀.mk (objMap (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.δ 1)
        sheetCell) =
      SSet.π₀.mk ((((freeBoundaryBord 2).obj (1 : ℕ)).map thickenHom.op).app (op ⦋0⦌)
        (halfInterval 2)) := by
  let g : longLevel ⟶ squareLevel :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, (consFunctor 0).map
        ((SimplexCategory.δ 1, 𝟙 _) :
          ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
        ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
          (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :
        SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))
  have hg : (fun i => (squareInts i).reindex (g i).toOrderHom) = longInts := by
    funext i
    fin_cases i <;> refine int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  have e₀ : objMap (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.δ 1)
      sheetCell = BdryChart.cell Snake.isCell_long fun _ : Fin 1 => 0 := by
    refine Eq.trans (Eq.trans ?_ (cell_reindex isCell_square (fun _ : Fin 1 => (0 : ℝ))
      fun i => (g i).toOrderHom)) (cell_eq_cell _ _ _ _ (by rw [moving_zero, moving_zero, hg])
        fun s p _ => ?_)
    · rfl
    · rw [ExtSimplex.stepTime_zero, frame_at]
      exact ⟨rfl, fun _ => rfl⟩
  have e₁ : (BdryChart.cell Snake.isCell_long fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell isCell_turn fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one]
    have hh : Snake.height (1, p) = p 0 - 1 / 2 := by simp [Snake.height]
    have hb : Snake.basis (1, p) = turnBasis (0, p) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Snake.basis, fieldBasis, fieldNorm, Snake.grad, turnBasis]
    refine ⟨congrArg (extendZeroProd 1 3) (Prod.ext (funext fun _ => hh) rfl), fun i => ?_⟩
    refine congrArg (extendZeroProd 1 3) ?_
    show Snake.chart.deriv (1, p) (Snake.basis (1, p) i) =
      turnChart.deriv (0, p) (turnBasis (0, p) i)
    rw [hb, show Snake.chart.deriv (1, p) _ = _ from deriv_graphOf Snake.hasDerivAt_height 1 p _,
      show turnChart.deriv (0, p) _ = _ from deriv_graphOf (g := fun _ _ => ![1, 0, 0])
        (fun τ p v => by
          simpa [Fin.sum_univ_three] using
            (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
              HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)) 0 p _]
    simp [Snake.grad]
  exact ((congrArg SSet.π₀.mk e₀).trans (π₀_mk_cell_eq Snake.isCell_long)).trans
    (((congrArg SSet.π₀.mk e₁).trans (π₀_mk_cell_eq isCell_turn)).trans
      (congrArg SSet.π₀.mk cell_turn_one))

/-- The middle 2-morphism of the sheet. -/
abbrev middleHom : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌,
    (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) ⟶ squareLevel :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, (consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋2⦌ 1, 𝟙 _) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
      ((⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
      SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))

/-- **The middle of the sheet is the composite of the fold.** -/
theorem π₀_mk_sheetCell_middle :
    SSet.π₀.mk (objMap (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op) sheetCell) =
      SSet.π₀.mk (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).objZero
        (objMap ((curryMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 1)).app (op ⦋1⦌))
          foldCell)) := by
  let gc : capLevel ⟶ tripleLevel :=
    (consFunctor 2).map ((SimplexCategory.δ 1, 𝟙 _) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  let gz : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌,
      (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) ⟶ capLevel :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, toZero _) :
        ((⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
          (⦋1⦌, zeroIndex 1))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
        SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  refine congrArg SSet.π₀.mk ?_
  refine Eq.trans (Eq.trans ?_ (cell_reindex isCell_square (fun _ : Fin 1 => (0 : ℝ))
    fun i => (middleHom i).toOrderHom)) (Eq.trans (cell_eq_cell _
      ((isCell_triple.reindex fun i => (gc i).toOrderHom).reindex fun i => (gz i).toOrderHom)
      _ _ ?_ fun _ _ _ => ⟨rfl, fun _ => rfl⟩) ?_)
  · rfl
  · rw [moving_zero, moving_zero]
    funext i
    fin_cases i <;> refine int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  · exact (cell_reindex (isCell_triple.reindex fun i => (gc i).toOrderHom) _
      fun i => (gz i).toOrderHom).symm.trans (congrArg
        (StableFrBdryTuple.reindex fun i => (gz i).toOrderHom)
        (cell_reindex isCell_triple _ fun i => (gc i).toOrderHom).symm)

/-- **The first factor of the fold is joined to the long edge of the bend.** -/
theorem π₀_mk_foldCell_first :
    SSet.π₀.mk (objMap ((curryMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 2)).app (op ⦋1⦌))
        foldCell) =
      SSet.π₀.mk (objMap ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1)
        bendCell) := by
  let gc : capLevel ⟶ tripleLevel :=
    (consFunctor 2).map ((SimplexCategory.δ 2, 𝟙 _) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  let gd : capLevel ⟶ collarLevel :=
    (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))
  have e₀ : objMap ((curryMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 2)).app (op ⦋1⦌))
      foldCell = BdryChart.cell Cap.isCell_fold fun _ : Fin 1 => 0 := by
    refine Eq.trans (Eq.trans ?_ (cell_reindex isCell_triple (fun _ : Fin 1 => (0 : ℝ))
      fun i => (gc i).toOrderHom)) (cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_)
    · rfl
    · rw [moving_zero, moving_zero]
      funext i
      fin_cases i <;> refine int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
    · simp only [ExtSimplex.stepTime_zero, frame_at]
      have hb : Cap.basis (0, p) = Snake.basis (0, p) := by
        simp [Cap.basis, Snake.basis, Cap.field]
      refine ⟨congrArg (extendZeroProd 1 3) (Prod.ext (funext fun _ => ?_) rfl), fun i => ?_⟩
      · show Snake.height (0, p) = Cap.height (0, p)
        simp [Cap.height]
      · refine congrArg (extendZeroProd 1 3) ?_
        show Snake.chart.deriv (0, p) (Snake.basis (0, p) i) =
          Cap.chart.deriv (0, p) (Cap.basis (0, p) i)
        rw [hb, show Snake.chart.deriv (0, p) _ = _ from
            deriv_graphOf Snake.hasDerivAt_height 0 p _,
          show Cap.chart.deriv (0, p) _ = _ from deriv_graphOf Cap.hasDerivAt_height 0 p _]
        simp [Cap.grad]
  have e₁ : (BdryChart.cell Cap.isCell_fold fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell isCell_widen fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, frame_at]
    exact ⟨rfl, fun _ => rfl⟩
  have e₂ : (BdryChart.cell isCell_widen fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell isCell_bend fun _ : Fin 1 => 0 := by
    refine (cell_eq_cell _ _ _ _ (by rw [moving_zero, moving_one]) fun s p h => ?_).symm
    simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, frame_at] at h ⊢
    have hc : 0 ≤ cap p := by
      rcases h with h | h
      · simpa [Bend.chart, Bend.pos] using h.2
      · simpa [BdryChart.at_, Cap.chart, graphOf, Cap.height] using h.2
    exact eq_cap_of_nonneg hc
  have e₃ : objMap ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1) bendCell =
      BdryChart.cell isCell_bend fun _ : Fin 1 => (1 : ℝ) := by
    refine Eq.trans (Eq.trans ?_ (cell_reindex isCell_collar (fun _ : Fin 1 => (0 : ℝ))
      fun i => (gd i).toOrderHom)) (cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_)
    · rfl
    · rw [moving_zero, moving_one]
      funext i
      fin_cases i <;> refine int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
    · rw [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, frame_at]
      exact ⟨rfl, fun _ => rfl⟩
  exact ((congrArg SSet.π₀.mk e₀).trans (π₀_mk_cell_eq Cap.isCell_fold)).trans
    (((congrArg SSet.π₀.mk e₁).trans (π₀_mk_cell_eq isCell_widen)).trans
      (((congrArg SSet.π₀.mk e₂).trans (π₀_mk_cell_eq isCell_bend)).trans
        (congrArg SSet.π₀.mk e₃.symm)))

/-- The level of the vertices of the fold. -/
abbrev vertexLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The selection of a vertex of the fold. -/
abbrev vertexHom (i : Fin 3) : vertexLevel ⟶ tripleLevel :=
  (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ i, 𝟙 _) :
    ((⦋0⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
      (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))

/-- **The first two vertices of the fold are empty.** -/
theorem foldCell_empty (i : Fin 2) :
    ∃ e : (((freeBoundaryBord 2).obj (0 : ℕ)).obj (op vertexLevel)) _⦋0⦌,
      ((((freeBoundaryBord 2).obj (1 : ℕ)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ i.castSucc).op).app
            (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) foldCell =
        (((freeBoundaryBord 2).map (SegalGamma.unitHom (1 : ℕ))).app (op vertexLevel)).app
          (op ⦋0⦌) e := by
  let v := BdryChart.cell (isCell_triple.reindex fun l => (vertexHom i.castSucc l).toOrderHom)
    fun _ : Fin 1 => (0 : ℝ)
  refine ⟨(((freeBoundaryBord 2).map (SegalGamma.ofFun (m' := 0) ![0])).app (op vertexLevel)).app
    (op ⦋0⦌) v, ?_⟩
  refine Eq.trans (Eq.trans ?_ (cell_reindex isCell_triple (fun _ : Fin 1 => (0 : ℝ))
    fun l => (vertexHom i.castSucc l).toOrderHom))
    (Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_))))
  · rfl
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem ?_)
    (Set.eq_empty_of_forall_notMem ?_).symm
  · rintro z ⟨⟨hb, p, hp, -⟩, hhalf⟩
    rw [ExtSimplex.stepTime_zero] at hb hp
    have h0 : 0 ≤ Snake.height (0, p) := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [(congrArg Prod.fst hp :)] at hh
      simpa [extendZeroProd, extendZero, BdryChart.at_, Snake.chart, graphOf] using hh
    have ht : z.1.1.2.1 = p := congrArg Prod.snd hp
    rw [ht] at hb
    have hb₀ := hb 0
    have hb₁ := hb 1
    have hb₂ := hb 2
    rw [intA_self, intB_self] at hb₀ hb₁ hb₂
    have h2 : p 2 < 1 / 2 := hb₂.2
    simp [Snake.height] at h0
    fin_cases i
    · have h0a : -7 < p 0 := hb₀.1
      have h0b : p 0 < -4 := hb₀.2
      nlinarith [sq_nonneg (p 1), mul_nonneg (sub_nonneg.2 h0b.le) (sq_nonneg (p 0 - 4))]
    · have h0a : 3 / 4 < p 0 := hb₀.1
      have h0b : p 0 < 5 / 4 := hb₀.2
      nlinarith [sq_nonneg (p 1), mul_nonneg (sub_nonneg.2 h0a.le) (sub_nonneg.2 h0b.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h0a.le) (sub_nonneg.2 h0b.le))
          (show 0 ≤ p 0 by linarith)]
  · intro z hz
    obtain ⟨γ, -⟩ := Set.mem_iUnion.1 hz
    exact Fin.elim0 γ

/-- The selection of the target of the vertices. -/
abbrev cornerHom : zeroIndex 3 ⟶ vertexLevel := fun _ => SimplexCategory.const _ _ 0

/-- The intervals of the object over the last vertex. -/
def cornerInts : ∀ i, IntSimplex (zeroIndex 3 i).len 0 :=
  fun i => ((tripleInts i).reindex (vertexHom 2 i).toOrderHom).reindex (cornerHom i).toOrderHom

/-- The intervals of the target of the half-interval. -/
def targetInts : ∀ i, IntSimplex (zeroIndex 3 i).len 0 :=
  fun i => (flatInts i).reindex (SimplexCategory.const ⦋0⦌ (longLevel i) (Fin.last _)).toOrderHom

/-- The selection of the target of the long edge. -/
abbrev targetSelect : zeroIndex 3 ⟶ longLevel :=
  fun i => SimplexCategory.const _ _ (Fin.last (longLevel i).len)

/-- Over the box of that object the straightening is positive. -/
theorem isCell_corner : Snake.chart.IsCell cornerInts cornerInts := by
  have hpos : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 → p ∈ box cornerInts cornerInts τ →
      0 < Snake.height (τ, p) := fun {τ p} ht hp => by
    have h₀ := hp 0
    have h₁ := hp 1
    have h₂ := hp 2
    rw [intA_self, intB_self] at h₀ h₁ h₂
    have h0a : 6 < p 0 := h₀.1
    have h1a : -8 < p 1 := h₁.1
    have h1b : p 1 < -7 := h₁.2
    have h2a : -(1 / 2) < p 2 := h₂.1
    have hsq : p 1 ^ 2 ≤ 64 := by nlinarith
    have e : 1 ≤ p 0 ^ 3 - 3 * p 0 + p 2 - p 1 ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h0a.le) (sq_nonneg (p 0 + 6))]
    have := mul_le_mul_of_nonneg_left e (sub_nonneg.2 ht.2)
    simp only [Snake.height]
    nlinarith [ht.1]
  exact isCell_graphOf Snake.hasDerivAt_height (fun j τ ht p hp _ _ => (hpos ht hp).ne')
    (fun j τ ht p hp hz _ _ => absurd hz (hpos ht hp).ne')
    (fun j τ ht p hp hz _ _ => absurd hz (hpos ht hp).ne')
    fun τ ht p hp hz => absurd hz (hpos ht hp).ne'

/-- The turn over that object. -/
theorem isCell_turn_corner : turnChart.IsCell cornerInts targetInts := by
  have hpos : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 → p ∈ box cornerInts targetInts τ →
      1 / 2 < p 0 := fun {τ p} ht hp => by
    have h : (1 - τ) * 6 + τ * (3 / 4) < p 0 := (hp 0).1
    nlinarith [ht.2]
  refine isCell_graphOf (g := fun _ _ => ![1, 0, 0]) (fun τ p v => ?_)
    (fun j τ ht p hp _ _ => (sub_pos.2 (hpos ht hp)).ne')
    (fun j τ ht p hp hz _ _ => absurd hz (sub_pos.2 (hpos ht hp)).ne')
    (fun j τ ht p hp hz _ _ => absurd hz (sub_pos.2 (hpos ht hp)).ne')
    fun τ ht p hp hz => absurd hz (sub_pos.2 (hpos ht hp)).ne'
  simpa [Fin.sum_univ_three] using
    (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
      HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)

/-- **The object over the last vertex of the fold is joined to the target of the
half-interval.** -/
theorem π₀_mk_foldCell_target :
    SSet.π₀.mk ((((freeBoundaryBord 2).obj (1 : ℕ)).map cornerHom.op).app (op ⦋0⦌)
        (((((freeBoundaryBord 2).obj (1 : ℕ)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app
            (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) foldCell)) =
      SSet.π₀.mk ((((freeBoundaryBord 2).obj (1 : ℕ)).map (targetSelect ≫ thickenHom).op).app
        (op ⦋0⦌) (halfInterval 2)) := by
  have e₀ : (((freeBoundaryBord 2).obj (1 : ℕ)).map cornerHom.op).app (op ⦋0⦌)
        (((((freeBoundaryBord 2).obj (1 : ℕ)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app
            (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) foldCell) =
      BdryChart.cell isCell_corner fun _ : Fin 1 => 0 := by
    refine Eq.trans (Eq.trans ?_ (cell_reindex (isCell_triple.reindex
      fun l => (vertexHom 2 l).toOrderHom) (fun _ : Fin 1 => (0 : ℝ))
        fun l => (cornerHom l).toOrderHom)) (cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_)
    · exact congrArg (StableFrBdryTuple.reindex fun l => (cornerHom l).toOrderHom)
        (cell_reindex isCell_triple (fun _ : Fin 1 => (0 : ℝ))
          fun l => (vertexHom 2 l).toOrderHom)
    · rw [moving_zero, moving_zero]
      rfl
    · rw [ExtSimplex.stepTime_zero, frame_at]
      exact ⟨rfl, fun _ => rfl⟩
  have e₁ : (BdryChart.cell isCell_corner fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell isCell_turn_corner fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one]
    have hb : Snake.basis (1, p) = turnBasis (0, p) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Snake.basis, fieldBasis, fieldNorm, Snake.grad, turnBasis]
    refine ⟨congrArg (extendZeroProd 1 3) (Prod.ext (funext fun _ => ?_) rfl), fun i => ?_⟩
    · show Snake.height (1, p) = p 0 - 1 / 2
      simp [Snake.height]
    refine congrArg (extendZeroProd 1 3) ?_
    show Snake.chart.deriv (1, p) (Snake.basis (1, p) i) =
      turnChart.deriv (0, p) (turnBasis (0, p) i)
    rw [hb, show Snake.chart.deriv (1, p) _ = _ from deriv_graphOf Snake.hasDerivAt_height 1 p _,
      show turnChart.deriv (0, p) _ = _ from deriv_graphOf (g := fun _ _ => ![1, 0, 0])
        (fun τ p v => by
          simpa [Fin.sum_univ_three] using
            (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
              HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)) 0 p _]
    simp [Snake.grad]
  have e₂ : (BdryChart.cell isCell_turn_corner fun _ : Fin 1 => (1 : ℝ)) =
      (((freeBoundaryBord 2).obj (1 : ℕ)).map targetSelect.op).app (op ⦋0⦌)
        (BdryChart.cell isCell_turn fun _ : Fin 1 => (1 : ℝ)) := by
    refine Eq.trans (cell_eq_cell _
      (isCell_turn.reindex fun l => (targetSelect l).toOrderHom) _ _ ?_ fun _ _ _ =>
        ⟨rfl, fun _ => rfl⟩) (cell_reindex isCell_turn _ fun l => (targetSelect l).toOrderHom).symm
    rw [moving_one, moving_one]
    rfl
  refine ((congrArg SSet.π₀.mk e₀).trans (π₀_mk_cell_eq isCell_corner)).trans
    (((congrArg SSet.π₀.mk e₁).trans (π₀_mk_cell_eq isCell_turn_corner)).trans
      ((congrArg SSet.π₀.mk e₂).trans (congrArg SSet.π₀.mk ?_)))
  exact (congrArg ((((freeBoundaryBord 2).obj (1 : ℕ)).map targetSelect.op).app (op ⦋0⦌))
    cell_turn_one).trans (congrArg (fun t => t.app (op ⦋0⦌) (halfInterval 2))
      (((freeBoundaryBord 2).obj (1 : ℕ)).map_comp thickenHom.op targetSelect.op)).symm

end HigherFusion.Circle
