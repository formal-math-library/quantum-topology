/-
The labels of the lifted wedges around an edge of the universal covering.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Charts
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.WedgeCycles

/-!
# Labels around an edge

The middle of an edge lies in all the tetrahedra around it, so the charts of one class of paths to
it give every wedge at the edge the element by which its lifted tetrahedron differs from that of
the chosen wedge.  These labels change by the loop through a side from a wedge to the next and do
not see the reversal of a wedge; in particular the loops through the sides around an edge compose
to the unit.

* `TuraevViro.GluedTetrahedra.sideLoop`: the loop through a side, out of its tetrahedron.
* `TuraevViro.GluedTetrahedra.wedgeLabel`: the label of a wedge.
* `TuraevViro.GluedTetrahedra.wedgeLabel_nextWedge`: its change along the cycle.
-/

noncomputable section

open Function Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- The loop through a side out of its tetrahedron. -/
def sideLoop (t : T.Tet) (b : Fin 4) : FundamentalGroup M x₀ :=
  if (T.side.symm (t, b)).2 then (T.crossingLoop γ (T.side.symm (t, b)).1)⁻¹
  else T.crossingLoop γ (T.side.symm (t, b)).1

theorem sideLoop_side_false (f : T.Face) :
    T.sideLoop γ (T.side (f, false)).1 (T.side (f, false)).2 = T.crossingLoop γ f := by
  simp [sideLoop]

theorem sideLoop_side_true (f : T.Face) :
    T.sideLoop γ (T.side (f, true)).1 (T.side (f, true)).2 = (T.crossingLoop γ f)⁻¹ := by
  simp [sideLoop]

/-- A point of a side and the point glued to it have one image. -/
theorem tetMap_neighbourSide (t : T.Tet) (b : Fin 4) (p : truncatedTetrahedron (T.ideal t))
    (q : truncatedTetrahedron (T.ideal (T.neighbourSide t b).1)) (hp : (p : Fin 4 → ℝ) b = 0)
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm) :
    T.tetMap _ q = T.tetMap t p := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · revert q hq
    rw [T.gluingPerm_side_false, T.neighbourSide_side_false]
    intro q hq
    exact (T.tetMap_eq_of_glueStep (p := ⟨_, p⟩) (q := ⟨_, q⟩) ⟨f, rfl, hp, rfl, hq⟩).symm
  · revert q hq
    rw [T.gluingPerm_side_true, T.neighbourSide_side_true]
    intro q hq
    refine T.tetMap_eq_of_glueStep (p := ⟨_, q⟩) (q := ⟨_, p⟩) ⟨f, rfl, ?_, rfl, ?_⟩
    · rw [hq]
      simpa [T.perm_apex] using hp
    · funext a
      simp [hq]

/-- **Across any side the element of a chart is multiplied by the loop through it.** -/
theorem chartLabel_neighbourSide {y : M} (c : Path.Homotopic.Quotient x₀ y) (t : T.Tet)
    (b : Fin 4) (p : truncatedTetrahedron (T.ideal t))
    (q : truncatedTetrahedron (T.ideal (T.neighbourSide t b).1)) (hp : (p : Fin 4 → ℝ) b = 0)
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm)
    (h : T.tetMap t p = y) (h' : T.tetMap _ q = y) :
    T.chartLabel γ c _ q h' = T.sideLoop γ t b * T.chartLabel γ c t p h := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · revert q hq
    rw [T.gluingPerm_side_false, T.neighbourSide_side_false, T.sideLoop_side_false]
    intro q hq h'
    exact T.chartLabel_glue γ c f p q hp hq h h'
  · revert q hq
    rw [T.gluingPerm_side_true, T.neighbourSide_side_true, T.sideLoop_side_true]
    intro q hq h'
    have hqp : (p : Fin 4 → ℝ) = (q : Fin 4 → ℝ) ∘ (T.perm f).symm := by
      funext a
      simp [hq]
    have hq0 : (q : Fin 4 → ℝ) (T.side (f, false)).2 = 0 := by
      rw [hq]
      simpa [T.perm_apex] using hp
    rw [T.chartLabel_glue γ c f q p hq0 hqp h' h, inv_mul_cancel_left]

/-- The coordinates of the middle of the edge of a wedge. -/
theorem edgeMiddle_mem (π : Perm (Fin 4)) (J : Fin 4 → Prop) :
    (fun b => if π.symm b = 0 ∨ π.symm b = 1 then (1 / 2 : ℝ) else 0) ∈ truncatedTetrahedron J := by
  refine ⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Equiv.sum_comp π.symm fun a => if a = 0 ∨ a = 1 then (1 / 2 : ℝ) else 0,
      Fin.sum_univ_four]
    norm_num [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]
  · dsimp only
    split_ifs <;> norm_num

/-- The middle of the edge of a wedge, in its tetrahedron. -/
def edgeMiddle (s : T.Wedge) : truncatedTetrahedron (T.ideal s.1) :=
  ⟨_, edgeMiddle_mem s.2.1 _⟩

/-- A wedge and its reverse have one middle. -/
theorem edgeMiddle_reverse (s : T.Wedge) :
    T.edgeMiddle (Wedge.reverse T s) = T.edgeMiddle s := by
  refine Subtype.ext (funext fun b => ?_)
  have hb : (Wedge.reverse T s).2.1.symm b = swap 2 3 (swap 0 1 (s.2.1.symm b)) := by
    rw [Equiv.symm_apply_eq]
    simp [Wedge.reverse, Perm.mul_apply]
  simp only [edgeMiddle, hb]
  generalize s.2.1.symm b = a
  fin_cases a <;> simp [swap_apply_def]

variable {T} (h : T.IsOrientedIdeal)

/-- The middles of consecutive wedges are glued. -/
theorem edgeMiddle_nextWedge (s : T.Wedge) :
    (T.edgeMiddle s : Fin 4 → ℝ) (s.2.1 2) = 0 ∧
      (T.edgeMiddle (nextWedge h s) : Fin 4 → ℝ) =
        (T.edgeMiddle s : Fin 4 → ℝ) ∘ (T.gluingPerm s.1 (s.2.1 2)).symm := by
  refine ⟨by simp [edgeMiddle], funext fun b => ?_⟩
  have hb : (nextWedge h s).2.1.symm b =
      swap 2 3 (s.2.1.symm ((T.gluingPerm s.1 (s.2.1 2)).symm b)) := by
    rw [Equiv.symm_apply_eq]
    simp [nextWedge, Perm.mul_apply]
  simp only [edgeMiddle, comp_apply, hb]
  generalize s.2.1.symm ((T.gluingPerm s.1 (s.2.1 2)).symm b) = a
  fin_cases a <;> simp [swap_apply_def]

/-- The middles of the wedges in a cycle are one point. -/
theorem tetMap_edgeMiddle_iterate (s : T.Wedge) (i : ℕ) :
    T.tetMap _ (T.edgeMiddle ((nextWedge h)^[i] s)) = T.tetMap _ (T.edgeMiddle s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    set u := (nextWedge h)^[i] s
    obtain ⟨h0, h1⟩ := edgeMiddle_nextWedge h u
    exact (T.tetMap_neighbourSide u.1 (u.2.1 2) (T.edgeMiddle u)
      (T.edgeMiddle (nextWedge h u)) h0 h1).trans ih

include h in
/-- The middle of a wedge is that of the chosen wedge of its edge. -/
theorem tetMap_edgeMiddle (s : T.Wedge) :
    T.tetMap _ (T.edgeMiddle s) = T.tetMap _ (T.edgeMiddle (repWedge (Wedge.edgeClass T s))) := by
  rw [← tetMap_edgeMiddle_iterate h (repWedge (Wedge.edgeClass T s)) (place h s)]
  show _ = T.tetMap _ (T.edgeMiddle (forwardWedge h s))
  rcases forwardWedge_eq_or h s with e | e
  · rw [e]
  · rw [e, T.edgeMiddle_reverse]
    rfl

/-- The label of a wedge: the element of its chart at the middle of its edge for the class that
has unit label at the chosen wedge. -/
def wedgeLabel (s : T.Wedge) : FundamentalGroup M x₀ :=
  let r := repWedge (Wedge.edgeClass T s)
  T.chartLabel γ ((γ r.1).trans (T.centreClass r.1 (T.edgeMiddle r)).symm) s.1 (T.edgeMiddle s)
    (tetMap_edgeMiddle h s)

/-- The label at a point with one edge. -/
theorem wedgeLabel_eq (s : T.Wedge) {e : T.Edge} (he : Wedge.edgeClass T s = e)
    (hm : T.tetMap _ (T.edgeMiddle s) = T.tetMap _ (T.edgeMiddle (repWedge e))) :
    wedgeLabel γ h s = T.chartLabel γ ((γ (repWedge e).1).trans
      (T.centreClass (repWedge e).1 (T.edgeMiddle (repWedge e))).symm) s.1 (T.edgeMiddle s) hm := by
  subst he
  rfl

/-- The chosen wedge has unit label. -/
theorem wedgeLabel_repWedge (e : T.Edge) : wedgeLabel γ h (repWedge e) = 1 := by
  rw [wedgeLabel_eq γ h _ (edgeClass_repWedge e) rfl]
  simp only [chartLabel, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (T.centreClass _ _).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Reversal keeps the label. -/
theorem wedgeLabel_reverse (s : T.Wedge) :
    wedgeLabel γ h (Wedge.reverse T s) = wedgeLabel γ h s := by
  rw [wedgeLabel_eq γ h (Wedge.reverse T s) (Wedge.edgeClass_reverse s)
    (by rw [T.edgeMiddle_reverse]; exact tetMap_edgeMiddle h s),
    wedgeLabel_eq γ h s rfl (tetMap_edgeMiddle h s)]
  congr 1
  exact T.edgeMiddle_reverse s

/-- **The label changes by the loop through the side to the next wedge.** -/
theorem wedgeLabel_nextWedge (s : T.Wedge) :
    wedgeLabel γ h (nextWedge h s) = T.sideLoop γ s.1 (s.2.1 2) * wedgeLabel γ h s := by
  obtain ⟨h0, h1⟩ := edgeMiddle_nextWedge h s
  rw [wedgeLabel_eq γ h (nextWedge h s) (Wedge.edgeClass_nextWedge h s)
    ((T.tetMap_neighbourSide _ _ _ _ h0 h1).trans (tetMap_edgeMiddle h s)),
    wedgeLabel_eq γ h s rfl (tetMap_edgeMiddle h s)]
  exact T.chartLabel_neighbourSide γ _ s.1 _ _ (T.edgeMiddle (nextWedge h s)) h0 h1 _ _

end TuraevViro.GluedTetrahedra

end
