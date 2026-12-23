/-
A meridian of the figure-eight triangulation with a full turn too many.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.FigureEightCuspTorus
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.Topology.CyclicConcat

/-!
# A short loop with a curl

On the cusp torus of the figure-eight triangulation the short loop may first run once around a
vertex of the cusp triangulation.  Its curve is then still freely homotopic to the meridian, but it
has to cross itself, and the signed sum of a flattening along it is `-2` instead of `0`.

## Main results

* `TuraevViro.GluedTetrahedra.FigureEightCusp.not_isSimpleRealization_curledLoop`: no simple curve
  runs as the loop.
* `TuraevViro.GluedTetrahedra.FigureEightCusp.not_isCombinatorialFlattening_curledLoop`: the
  flattenings along the short loop are none along this one.
* `TuraevViro.GluedTetrahedra.FigureEightCusp.exists_homotopy_curledLoop`: the free homotopy, in
  the coordinates of the torus.
-/

noncomputable section

open Finset
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.FigureEightCusp

open IdealExamples FigureEightTorus

/-- The short loop after a full turn around the corner of its first step. -/
@[reducible] def curledLoop : figureEight.CuspLoop where
  n := 7
  step := ![(false, 1), (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (true, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    (false, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)),
    (true, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)), (false, 1),
    (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

open CuspLoop in
/-- No simple curve runs as the loop: the turn forces a crossing. -/
theorem not_isSimpleRealization_curledLoop
    {x : GluedSpace figureEightSide figureEightPerm fun _ _ => True} (γ : Path x x) :
    ¬curledLoop.IsSimpleRealization γ := fun h => by
  obtain ⟨C⟩ := h.nonempty_simpleCurve
  have e0 := C.entry_succ 7
  have e1 := C.entry_succ 0
  have e6 := C.entry_succ 5
  have e7 := C.entry_succ 6
  rw [show (7 + 1 : Fin (curledLoop.n + 1)) = 0 from rfl, if_neg (by decide)] at e0
  rw [show (0 + 1 : Fin (curledLoop.n + 1)) = 1 from rfl, if_pos (by decide)] at e1
  rw [show (5 + 1 : Fin (curledLoop.n + 1)) = 6 from rfl, if_pos (by decide)] at e6
  rw [show (6 + 1 : Fin (curledLoop.n + 1)) = 7 from rfl, if_neg (by decide)] at e7
  have h57 := C.exit_add_exit_lt (i := 5) (j := 7) rfl (by decide)
  have h17 := C.entry_add_entry_lt (i := 1) (j := 7) rfl (by decide)
  obtain ⟨hlt, -⟩ := C.entry_lt_iff (i := 6) (j := 0) (by decide) rfl
  have := hlt.1 (by linarith)
  linarith

/-- The flattenings along the short loop have the sum `-2` along the curled one. -/
theorem not_isCombinatorialFlattening_curledLoop {f : Bool → Fin 3 → ℤ}
    (h : figureEight.IsCombinatorialFlattening shortLoop f) :
    ¬figureEight.IsCombinatorialFlattening curledLoop f := by
  have h0 := h.2.2.2
  have h1 := h.2.2.1 (figureEight.edge false ⟨{0, 1}, rfl⟩)
  rintro ⟨-, -, -, h2⟩
  have e : ∀ t j, curledLoop.cornerCount t j = shortLoop.cornerCount t j -
      figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j := fun t j => by
    rw [(edgeCount_figureEight t j).1, cornerCount_shortLoop]
    revert t j
    simp only [CuspLoop.cornerCount]
    decide +kernel
  simp only [e, sub_mul, sum_sub_distrib] at h2
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

/-- The two coordinates of the corners, as integers. -/
@[reducible] def cornerInt (t : Bool) (a c : Fin 4) : ℤ × ℤ :=
  if t then (![![0, -1, -1, 0], ![1, 0, 2, 1], ![1, 0, 0, 0], ![2, 3, 2, 0]] a c,
    ![![0, -1, 0, 0], ![0, 0, 1, 1], ![0, -1, 0, 0], ![1, 2, 2, 0]] a c)
  else (![![0, 0, 1, 1], ![2, 0, 1, 2], ![3, 3, 0, 2], ![-1, 0, 0, 0]] a c,
    ![![0, 0, 1, 0], ![2, 0, 1, 1], ![3, 2, 0, 2], ![-1, -1, 0, 0]] a c)

/-- The coordinates of the corners are integers. -/
theorem corner_eq (t : Bool) (a c : Fin 4) :
    cornerU t a c = (cornerInt t a c).1 ∧ cornerV t a c = (cornerInt t a c).2 := by
  cases t <;> fin_cases a <;> fin_cases c <;> simp [cornerU, cornerV, cornerInt]

/-- The coordinates of the segment of a step. -/
theorem flat_segment (p : Bool × Equiv.Perm (Fin 4)) (s : I) {a b c d m : ℤ}
    (ha : (cornerInt p.1 (p.2 0) (p.2 1)).1 + (cornerInt p.1 (p.2 0) (p.2 3)).1 = a)
    (hb : (cornerInt p.1 (p.2 0) (p.2 2)).1 - (cornerInt p.1 (p.2 0) (p.2 3)).1 = b)
    (hc : (cornerInt p.1 (p.2 0) (p.2 1)).2 + (cornerInt p.1 (p.2 0) (p.2 3)).2 + 2 * m = c)
    (hd : (cornerInt p.1 (p.2 0) (p.2 2)).2 - (cornerInt p.1 (p.2 0) (p.2 3)).2 = d) :
    flat ⟨p.1, ⟨CuspLoop.segmentPoint p.2 s, CuspLoop.segmentPoint_mem _ _ _⟩⟩ =
      ((((a + s * b) / 2 : ℝ) : AddCircle (4 : ℝ)),
        (((c + s * d) / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  have h0 : ∀ t a, cornerInt t a a = 0 := by decide
  rw [flat_eq _ (a := p.2 0) (by simp [CuspLoop.segmentPoint])]
  refine Prod.ext ?_ ((coe_add_int_mul 1 _ m).symm.trans ?_)
  · refine congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) ?_
    rw [flatU, ← Equiv.sum_comp p.2, Fin.sum_univ_four]
    simp only [CuspLoop.segmentPoint, Function.comp_apply, Equiv.symm_apply_apply, corner_eq, h0,
      ← ha, ← hb]
    simp
    ring
  · refine congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_
    rw [flatV, ← Equiv.sum_comp p.2, Fin.sum_univ_four]
    simp only [CuspLoop.segmentPoint, Function.comp_apply, Equiv.symm_apply_apply, corner_eq, h0,
      ← hc, ← hd]
    simp
    ring

/-- Twice the coordinates of the starts and of the directions of the segments of the loop. -/
@[reducible] def curlTable : Fin 8 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 1), (1, -1, 1, 0), (0, -1, 1, -1), (-1, 0, 0, -1), (-1, 1, -1, 0), (0, 1, -1, 1),
    (1, 0, 0, 1), (1, 0, 1, 1)]

/-- The segments of the loop in the coordinates of the torus. -/
theorem flat_curledLoop (i : Fin 8) (s : I) :
    flat ⟨(curledLoop.step i).1, ⟨CuspLoop.segmentPoint (curledLoop.step i).2 s,
        CuspLoop.segmentPoint_mem _ _ _⟩⟩ =
      (((((curlTable i).1 + s * (curlTable i).2.1) / 2 : ℝ) : AddCircle (4 : ℝ)),
        ((((curlTable i).2.2.1 + s * (curlTable i).2.2.2) / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  have h : ∀ i : Fin 8, ∀ p, p = curledLoop.step i →
      (cornerInt p.1 (p.2 0) (p.2 1)).1 + (cornerInt p.1 (p.2 0) (p.2 3)).1 = (curlTable i).1 ∧
      (cornerInt p.1 (p.2 0) (p.2 2)).1 - (cornerInt p.1 (p.2 0) (p.2 3)).1 = (curlTable i).2.1 ∧
      (cornerInt p.1 (p.2 0) (p.2 1)).2 + (cornerInt p.1 (p.2 0) (p.2 3)).2 +
        2 * ![0, 1, 1, 0, 0, 0, 0, 1] i = (curlTable i).2.2.1 ∧
      (cornerInt p.1 (p.2 0) (p.2 2)).2 - (cornerInt p.1 (p.2 0) (p.2 3)).2 =
        (curlTable i).2.2.2 := by
    rintro i _ rfl
    revert i
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h i _ rfl
  exact flat_segment _ s h1 h2 h3 h4

/-- **The free homotopy.** Closed curves on the torus lead from the curve that realises the loop to
the curve with the first coordinate `1 / 2`. -/
theorem exists_homotopy_curledLoop :
    ∃ (x : GluedSpace figureEightSide figureEightPerm fun _ _ => True) (γ : Path x x)
      (H : C(I × Circle, Torus)), curledLoop.IsRealization γ ∧
      (∀ s : I, (torusHomeo.symm (H (0, Circle.exp (2 * Real.pi * s)))).1 = γ s) ∧
        ∀ s : I, H (1, Circle.exp (2 * Real.pi * s)) =
          (((1 / 2 : ℝ) : AddCircle (4 : ℝ)), ((s : ℝ) : AddCircle (1 : ℝ))) := by
  let f : Fin (7 + 1) → C(I × I, Torus) := fun i =>
    ⟨fun p => ((((1 - p.1) * (((curlTable i).1 + p.2 * (curlTable i).2.1) / 2) + p.1 * (1 / 2) :
        ℝ) : AddCircle (4 : ℝ)),
      (((1 - p.1) * (((curlTable i).2.2.1 + p.2 * (curlTable i).2.2.2) / 2) +
        p.1 * (((i : ℕ) + (p.2 : ℝ)) / (7 + 1)) : ℝ) : AddCircle (1 : ℝ))), by fun_prop⟩
  obtain ⟨H, hH⟩ := ComparisonTheorems.exists_cyclicConcat f fun i x => by
    have h : ∀ i : Fin 8, (curlTable i).1 + (curlTable i).2.1 = (curlTable (i + 1)).1 ∧
        (curlTable i).2.2.1 + (curlTable i).2.2.2 =
          (curlTable (i + 1)).2.2.1 + 2 * ![0, 0, 0, 0, 0, 0, 0, 1] i ∧
        ((i : ℕ) : ℤ) + 1 = ((i + 1 : Fin 8) : ℕ) + 8 * ![0, 0, 0, 0, 0, 0, 0, 1] i := by
      decide
    obtain ⟨h1, h2, h3⟩ := h i
    have h1 := congrArg (Int.cast (R := ℝ)) h1
    have h2 := congrArg (Int.cast (R := ℝ)) h2
    have h3 := congrArg (Int.cast (R := ℝ)) h3
    push_cast at h1 h2 h3
    refine Prod.ext (congrArg (fun w : ℝ => (w : AddCircle (4 : ℝ))) ?_)
      ((congrArg (fun w : ℝ => (w : AddCircle (1 : ℝ))) ?_).trans
        (coe_add_int_mul 1 _ (![0, 0, 0, 0, 0, 0, 0, 1] i)))
    · simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
      linear_combination (1 - (x : ℝ)) / 2 * h1
    · simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
      linear_combination (1 - (x : ℝ)) / 2 * h2 + (x : ℝ) / 8 * h3
  let γ : Path (torusHomeo.symm (H (0, 1))).1 (torusHomeo.symm (H (0, 1))).1 :=
    { toFun := fun s => (torusHomeo.symm (H (0, Circle.exp (2 * Real.pi * s)))).1
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨_, γ, H, fun i s => ?_, fun _ => rfl, fun t => ?_⟩
  · have hm : toSpace ⟨(curledLoop.step i).1, ⟨CuspLoop.segmentPoint (curledLoop.step i).2 s,
        CuspLoop.segmentPoint_mem _ _ _⟩⟩ ∈ figureEight.truncationSurface :=
      (toSpace_mem_iff _).2 ⟨(curledLoop.step i).2 0, by simp [CuspLoop.segmentPoint]⟩
    refine (γ.extend_apply (CuspLoop.time (L := curledLoop) i s).2).trans ?_
    refine congrArg Subtype.val ((Homeomorph.symm_apply_eq torusHomeo).2 ?_ : _ = (⟨_, hm⟩ : _))
    rw [torusHomeo_apply, flat_curledLoop]
    refine (hH i 0 s).trans ?_
    simp [f]
  · obtain ⟨i, s, rfl⟩ := CuspLoop.exists_time_eq curledLoop t
    refine (hH i 1 s).trans ?_
    simp [f, CuspLoop.time]

end TuraevViro.GluedTetrahedra.FigureEightCusp

end
