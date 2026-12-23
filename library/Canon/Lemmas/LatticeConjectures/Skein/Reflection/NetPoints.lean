import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Curves
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# The words of the hexagons of reflected curves

Where `σ` holds a point of the curves is sent to the reflection of the point across its side.
This map keeps the curve, the label and the direction of every point, commutes with going to the
other side and carries the words of the edges and corners to those of the reflected curves, fusion
vertices becoming splitting vertices and vice versa.

## Main definitions

* `LatticeConjectures.Reflection.turnPoint`: the map of the points.

## Main results

* `LatticeConjectures.Reflection.pointLabel_turnPoint`: labels and directions are kept.
* `LatticeConjectures.Reflection.cornerWord_turnPoint`: words of corners go to words of corners.
-/

open CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)

/-- A point, or the point across its side where `σ` holds, reflected. -/
def turnPoint (x : Γ.SidePoint L.mid L.corner) :
    (map Γ σ).SidePoint L.mid (corner Γ σ L.corner) :=
  point Γ σ L.mid L.corner (if σ (Γ.vert x.1) then joinPoint x else x)

variable (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))
include hσ

/-- The two sides of a point are reflected alike. -/
theorem vert_joinPoint : ∀ x : Γ.SidePoint L.mid L.corner,
    σ (Γ.vert (joinPoint x).1) = σ (Γ.vert x.1)
  | ⟨_, true, _, _⟩ => rfl
  | ⟨d, false, _, _⟩ => hσ d

/-- The map of the points commutes with going to the other side. -/
theorem turnPoint_joinPoint (x : Γ.SidePoint L.mid L.corner) :
    turnPoint σ L (joinPoint x) = joinPoint (turnPoint σ L x) := by
  unfold turnPoint
  rw [vert_joinPoint σ L hσ, ← point_joinPoint hσ]
  cases σ (Γ.vert x.1) <;> simp [joinPoint_joinPoint]

/-- The map of the points is injective. -/
theorem turnPoint_injective : Function.Injective (turnPoint σ L) := fun x y h => by
  have h' := (point Γ σ L.mid L.corner).injective h
  have hx : σ (Γ.vert x.1) = σ (Γ.vert y.1) := by
    have := congrArg (fun z : Γ.SidePoint L.mid L.corner => σ (Γ.vert z.1)) h'
    cases hx : σ (Γ.vert x.1) <;> cases hy : σ (Γ.vert y.1) <;>
      simp [hx, hy, vert_joinPoint σ L hσ] at this ⊢
  rw [hx] at h'
  cases hy : σ (Γ.vert y.1) <;> simp only [hy, if_true, Bool.false_eq_true, if_false] at h'
  · exact h'
  · exact L.isCurveFamily.involutive_join.injective h'

/-- A curve stays in reflected or in unreflected components. -/
theorem vert_of_entersAt {p : P} {x : Γ.SidePoint L.mid L.corner}
    (h : EntersAt L.chord joinPoint L.start p x) :
    σ (Γ.vert x.1) = σ (Γ.vert (L.start p).1) := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change σ (Γ.vert (joinPoint (L.chord _)).1) = _
    rw [vert_joinPoint σ L hσ, L.chord_vert, ih]

/-- Where the reflected curves enter. -/
theorem entersAt_point_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    EntersAt (curves σ L hσ).chord joinPoint (curves σ L hσ).start p
        (point Γ σ L.mid L.corner x) ↔
      EntersAt L.chord joinPoint L.start p
        (if σ (Γ.vert (L.start p).1) then L.chord x else x) := by
  rw [PlaquetteCurves.entersAt_iff_mem_loop, point_mem_loop_curves_iff,
    L.entersAt_iff_mem_loop]

/-- The curve through a reflected point is that through the point. -/
theorem pointCurve_point (x : Γ.SidePoint L.mid L.corner) :
    pointCurve (curves σ L hσ) (point Γ σ L.mid L.corner x) = pointCurve L x := by
  refine eq_pointCurve ?_
  rw [curves_chord, entersAt_point_iff σ L hσ, entersAt_point_iff σ L hσ, L.chord_chord]
  cases σ (Γ.vert (L.start (pointCurve L x)).1)
  · simpa using entersAt_pointCurve x
  · simpa using (entersAt_pointCurve x).symm

/-- Reflection reverses the direction of the points of reflected components. -/
theorem pointLabel_point {S : Type*} (lab : P → S) (x : Γ.SidePoint L.mid L.corner) :
    pointLabel (curves σ L hσ) lab (point Γ σ L.mid L.corner x) =
      ((pointLabel L lab x).1, xor (pointLabel L lab x).2 (σ (Γ.vert x.1))) := by
  classical
  have hp := pointCurve_point σ L hσ x
  refine Prod.ext (congrArg lab hp) ?_
  have hs : σ (Γ.vert x.1) = σ (Γ.vert (L.start (pointCurve L x)).1) := by
    rcases entersAt_pointCurve x with h | h
    · exact vert_of_entersAt σ L hσ h
    · rw [← vert_of_entersAt σ L hσ h, L.chord_vert]
  have hE : EntersAt (curves σ L hσ).chord joinPoint (curves σ L hσ).start (pointCurve L x)
        ((curves σ L hσ).chord (point Γ σ L.mid L.corner x)) ↔
      EntersAt L.chord joinPoint L.start (pointCurve L x)
        (if σ (Γ.vert x.1) then x else L.chord x) := by
    rw [curves_chord, entersAt_point_iff σ L hσ, L.chord_chord, hs]
  change decide _ = xor (decide _) _
  rw [hp]
  rcases Bool.eq_false_or_eq_true (σ (Γ.vert x.1)) with h | h
  swap
  · simp only [h, Bool.false_eq_true, if_false, Bool.xor_false, decide_eq_decide] at hE ⊢
    exact hE
  · simp only [h, if_true, Bool.xor_true, ← decide_not, decide_eq_decide] at hE ⊢
    exact hE.trans ⟨fun h => L.isCurveFamily.not_entersAt_chord h,
      fun h => (entersAt_pointCurve x).resolve_right h⟩

/-- The map of the points keeps the curve. -/
theorem pointCurve_turnPoint (x : Γ.SidePoint L.mid L.corner) :
    pointCurve (curves σ L hσ) (turnPoint σ L x) = pointCurve L x := by
  rw [turnPoint, pointCurve_point σ L hσ]
  split_ifs
  · exact pointCurve_joinPoint x
  · rfl

/-- The map of the points keeps labels and directions. -/
theorem pointLabel_turnPoint {S : Type*} (lab : P → S) :
    (fun x => pointLabel (curves σ L hσ) lab (turnPoint σ L x)) = pointLabel L lab := by
  funext x
  rw [turnPoint, pointLabel_point σ L hσ]
  cases h : σ (Γ.vert x.1) <;> simp [h, vert_joinPoint σ L hσ, pointLabel_joinPoint]

/-- The chords of a vertex are carried to those of the reflected vertex. -/
theorem vertexChord_turnPoint (out : Bool) (x : Γ.SidePoint L.mid L.corner) :
    vertexChord (curves σ L hσ) (xor out (σ (Γ.vert x.1))) (turnPoint σ L x) =
      turnPoint σ L (vertexChord L out x) := by
  have hv : ∀ y, σ (Γ.vert (L.chord y).1) = σ (Γ.vert y.1) := fun y => by rw [L.chord_vert]
  cases out <;> cases hs : σ (Γ.vert x.1) <;>
    simp [turnPoint, vertexChord, hs, hv, vert_joinPoint σ L hσ,
      ← point_joinPoint hσ, joinPoint_joinPoint]

/-- A side, reflected. -/
theorem map_point_sideWord (d : D) (c t up : Bool) :
    (sideWord L d c t up).map (point Γ σ L.mid L.corner) =
      sideWord (curves σ L hσ) (bif c then cornerTarget Γ σ d else d) c t
        (xor up (σ (Γ.vert d))) := by
  have key : (sideWord L d c t true).map (point Γ σ L.mid L.corner) =
      sideWord (curves σ L hσ) (bif c then cornerTarget Γ σ d else d) c t
        (!σ (Γ.vert d)) := by
    have hn : Γ.sidePoints L.mid L.corner d c t = (map Γ σ).sidePoints L.mid
        (corner Γ σ L.corner) (bif c then cornerTarget Γ σ d else d) c t := by
      cases c
      · rfl
      · exact (congrArg L.corner (cornerSource_cornerTarget Γ σ d)).symm
    cases h : σ (Γ.vert d)
    · refine List.ext_getElem (by simp [sideWord, hn]) fun i h₁ h₂ => ?_
      simp only [sideWord, Bool.not_false, cond_true, List.map_map, List.getElem_map,
        List.getElem_finRange, Function.comp_apply]
      refine sidePoint_ext rfl rfl rfl ?_
      change flipNum (σ (Γ.vert d)) _ i = i
      simp [h, flipNum]
    · refine List.ext_getElem (by simp [sideWord, hn]) fun i h₁ h₂ => ?_
      simp only [sideWord, Bool.not_true, cond_true, cond_false, List.map_map, List.getElem_map,
        List.getElem_finRange, List.getElem_reverse, Function.comp_apply, List.length_map,
        List.length_finRange]
      refine sidePoint_ext rfl rfl rfl ?_
      change flipNum (σ (Γ.vert d)) _ i = _
      simp only [h, flipNum, if_true, Fin.val_cast, hn]
      omega
  cases up
  · rw [← Bool.not_true, ← reverse_sideWord, List.map_reverse, key, reverse_sideWord]
    simp
  · simpa using key

/-- The selected points of a reflected word. -/
theorem selectPoints_map_turnPoint (act : P → Bool) (l : List (Γ.SidePoint L.mid L.corner)) :
    selectPoints (curves σ L hσ) act (l.map (turnPoint σ L)) =
      (selectPoints L act l).map (turnPoint σ L) := by
  simp only [selectPoints, List.filter_map, Function.comp_def, pointCurve_turnPoint σ L hσ]

/-- The word of the bundle of an edge, reflected. -/
theorem edgeWord_turnPoint (dir : E → D) (e : E) (t : Bool) :
    edgeWord (curves σ L hσ) (branch Γ σ dir) e t =
      (edgeWord L dir e t).map (turnPoint σ L) := by
  cases h : σ (Γ.vert (dir e))
  · rw [List.map_congr_left (g := point Γ σ L.mid L.corner) fun x hx => by
      rw [turnPoint, (mem_sideWord.1 hx).1, h]; simp, edgeWord, edgeWord,
      map_point_sideWord σ L hσ]
    simp [branch, h]
  · rw [List.map_congr_left (g := point Γ σ L.mid L.corner ∘ joinPoint) fun x hx => by
      rw [turnPoint, (mem_sideWord.1 hx).1, h]; simp, ← List.map_map, map_joinPoint_edgeWord,
      map_point_sideWord σ L hσ, edgeWord]
    simp [branch, h, hσ]

variable {σ L}

/-- The word of a corner of a vertex, reflected. -/
theorem cornerWord_turnPoint (act : P → Bool) (r : D) (out : Bool) (i : Fin 3) :
    cornerWord (curves σ L hσ) act r (xor out (σ (Γ.vert r))) i =
      (cornerWord L act r out i).map (turnPoint σ L) := by
  rw [cornerWord, cornerWord, ← selectPoints_map_turnPoint σ L hσ]
  congr 1
  have hΓ := L.trivalent
  have e : ∀ x, Γ.rot.symm x = Γ.rot (Γ.rot x) := fun x =>
    Γ.rot.symm_apply_eq.2 (hΓ.rot_rot_rot x).symm
  have hv : Γ.vert (wordCorner Γ r out i) = Γ.vert r := by
    fin_cases i <;> cases out <;> simp [wordCorner, Γ.vert_rot_apply]
  cases hs : σ (Γ.vert r)
  · rw [List.map_congr_left (g := point Γ σ L.mid L.corner) fun x hx => by
      rw [turnPoint, (mem_sideWord.1 hx).1, hv, hs]; simp, map_point_sideWord σ L hσ, hv, hs]
    fin_cases i <;> cases out <;>
      simp [wordCorner, cornerTarget, map, rot, hs, Γ.vert_rot_apply]
  · rw [List.map_congr_left (g := point Γ σ L.mid L.corner ∘ joinPoint) fun x hx => by
      rw [turnPoint, (mem_sideWord.1 hx).1, hv, hs]; simp, ← List.map_map, map_joinPoint_sideWord,
      map_point_sideWord σ L hσ, hv, hs]
    fin_cases i <;> cases out <;>
      simp [wordCorner, cornerTarget, map, rot, hs, Γ.vert_rot_apply, hΓ.rot_rot_rot, e]

omit hσ in
/-- The roots of the reflected map are those of the map. -/
theorem isRoot_branch_iff {dir : E → D} (hdir : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (r : D) :
    (map Γ σ).IsRoot (branch Γ σ dir) r ↔ Γ.IsRoot dir r := by
  have hb := branch_edge_eq_iff Γ σ hdir.1 hσ
  have e : ∀ x, Γ.rot.symm x = Γ.rot (Γ.rot x) := fun x =>
    Γ.rot.symm_apply_eq.2 (hΓ.rot_rot_rot x).symm
  unfold IsRoot
  change (branch Γ σ dir (Γ.edge r) = r ↔
      branch Γ σ dir (Γ.edge (rot Γ σ r)) ≠ rot Γ σ r) ∧
    (branch Γ σ dir (Γ.edge r) = r ↔
      branch Γ σ dir (Γ.edge (rot Γ σ (rot Γ σ r))) ≠ rot Γ σ (rot Γ σ r)) ↔ _
  cases hs : σ (Γ.vert r)
  · simp [hb, rot_of_false, hs, Γ.vert_rot_apply]
  · simp [hb, rot_of_true, hs, Γ.vert_rot_apply, e, hΓ.rot_rot_rot]
    tauto

omit hσ in
/-- The legs of a root are kept. -/
theorem legs_branch {dir : E → D} (hdir : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (r : D) :
    (map Γ σ).firstLeg (branch Γ σ dir) r = Γ.firstLeg dir r ∧
      (map Γ σ).secondLeg (branch Γ σ dir) r = Γ.secondLeg dir r := by
  have hb := branch_edge_eq_iff Γ σ hdir.1 hσ r
  have e : ∀ x, Γ.rot.symm x = Γ.rot (Γ.rot x) := fun x =>
    Γ.rot.symm_apply_eq.2 (hΓ.rot_rot_rot x).symm
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  by_cases ho : dir (Γ.edge r) = r <;> cases hs : σ (Γ.vert r) <;>
    simp [map, rot, hb, ho, hs, Γ.vert_rot_apply, e, hΓ.rot_rot_rot]

end LatticeConjectures.Reflection
