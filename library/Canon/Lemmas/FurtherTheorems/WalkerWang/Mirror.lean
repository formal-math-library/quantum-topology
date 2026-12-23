/-
Mirror images of plaquette curves and of the paths of strings.
-/
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# Mirror images of strings

The reflection of the thickened ribbon graph in the surface on which it is drawn exchanges the two
sheets of its boundary. Seen from outside, it exchanges left and right.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.mirror`: the mirror image of a family of curves.
* `FurtherNotions.BoundaryStrings.StringPath.mirror`: the mirror image of a path.
-/

open CombinatorialMapB

universe u

variable {D : Type u} {V E F Q : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

namespace CombinatorialMapB

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The points on the sides of the hexagons with the two sheets exchanged. -/
def mirrorPoint : Γ.SidePoint mid corner ≃ Γ.SidePoint (fun e top => mid e !top) corner where
  toFun
    | ⟨d, c, true, i⟩ => ⟨d, c, false, i⟩
    | ⟨d, c, false, i⟩ => ⟨d, c, true, i⟩
  invFun
    | ⟨d, c, true, i⟩ => ⟨d, c, false, i⟩
    | ⟨d, c, false, i⟩ => ⟨d, c, true, i⟩
  left_inv := by rintro ⟨d, c, _ | _, i⟩ <;> rfl
  right_inv := by rintro ⟨d, c, _ | _, i⟩ <;> rfl

theorem joinPoint_mirrorPoint (x : Γ.SidePoint mid corner) :
    joinPoint (mirrorPoint x) = mirrorPoint (joinPoint x) := by
  obtain ⟨d, _ | _, _ | _, i⟩ := x <;> rfl

theorem mirrorPoint_fst (x : Γ.SidePoint mid corner) : (mirrorPoint x).1 = x.1 := by
  obtain ⟨d, c, _ | _, i⟩ := x <;> rfl

theorem mirrorPoint_corner (x : Γ.SidePoint mid corner) : (mirrorPoint x).2.1 = x.2.1 := by
  obtain ⟨d, c, _ | _, i⟩ := x <;> rfl

theorem mirrorPoint_sheet (x : Γ.SidePoint mid corner) : (mirrorPoint x).2.2.1 = !x.2.2.1 := by
  obtain ⟨d, c, _ | _, i⟩ := x <;> rfl

theorem arcPosition_mirrorPoint [DecidableEq D] (x y : Γ.SidePoint mid corner) :
    arcPosition (mirrorPoint x) (mirrorPoint y) = arcPosition x y := by
  obtain ⟨d, c, _ | _, i⟩ := x <;> obtain ⟨d', c', _ | _, i'⟩ := y <;> rfl

end CombinatorialMapB

namespace LatticeConjectures.PlaquetteCurves

variable [DecidableEq D] (K : PlaquetteCurves Γ Q)

/-- The mirror image of a family of curves: the same curves in the other sheets. -/
abbrev mirror : PlaquetteCurves Γ Q where
  trivalent := K.trivalent
  mid e top := K.mid e !top
  corner := K.corner
  chord := mirrorPoint.permCongr K.chord
  start q := mirrorPoint (K.start q)
  chord_chord x := by simp [K.chord_chord]
  chord_ne x h := K.chord_ne (mirrorPoint.symm x) (by
    simpa [Equiv.permCongr_apply, ← Equiv.eq_symm_apply] using h)
  chord_vert := by
    rw [mirrorPoint.surjective.forall]
    intro x
    simp [mirrorPoint_fst, K.chord_vert]
  chord_sheet := by
    rw [mirrorPoint.surjective.forall]
    intro x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, mirrorPoint_sheet, mirrorPoint_sheet,
      K.chord_sheet]
  noncrossing := by
    simp only [mirrorPoint.surjective.forall, mirrorPoint_fst, mirrorPoint_sheet,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, arcPosition_mirrorPoint]
    intro x z h h' hne
    exact K.noncrossing x z h (by simpa using h') fun e => hne (e ▸ rfl)
  start_mid q := (mirrorPoint_corner _).trans (K.start_mid q)
  cover := by
    have h (q : Q) (n : ℕ) :
        (fun y => joinPoint (mirrorPoint.permCongr K.chord y))^[n] (mirrorPoint (K.start q)) =
          mirrorPoint ((fun y => joinPoint (K.chord y))^[n] (K.start q)) := by
      refine (Function.Semiconj.iterate_right (f := mirrorPoint) (fun x => ?_) n _).symm
      simp [joinPoint_mirrorPoint]
    rw [mirrorPoint.surjective.forall]
    intro x
    refine (existsUnique_congr fun q => exists_congr fun n => ?_).1 (K.cover x)
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply, mirrorPoint.injective.eq_iff,
      mirrorPoint.injective.eq_iff]

theorem next_mirror (x : Γ.SidePoint K.mid K.corner) :
    K.mirror.next (mirrorPoint x) = mirrorPoint (K.next x) := by
  refine (congrArg joinPoint ?_).trans (joinPoint_mirrorPoint _)
  exact congrArg (fun x => mirrorPoint (K.chord x)) (mirrorPoint.symm_apply_apply x)

end LatticeConjectures.PlaquetteCurves

namespace FurtherNotions.BoundaryStrings.StringPath

open LatticeConjectures

variable [DecidableEq D] {K : PlaquetteCurves Γ Q} (C : StringPath K)

/-- The mirror image of a path: the same path in the other sheets. -/
def mirror : StringPath K.mirror where
  start := mirrorPoint C.start
  inner := C.inner.map mirrorPoint
  stop := mirrorPoint C.stop
  source := C.source
  target := C.target
  ends_mid := C.ends_mid.imp (mirrorPoint_corner _).trans (mirrorPoint_corner _).trans
  source_eq := by rw [mirrorPoint_fst, C.source_eq]
  target_eq := by rw [mirrorPoint_fst, C.target_eq]
  isChain := by
    rw [← List.map_singleton, ← List.map_append, ← List.map_cons, List.isChain_map]
    refine C.isChain.imp fun x y h => h.imp (fun h => ?_) fun ⟨d, top, i, j, hx, hy⟩ => ?_
    · rw [h, K.next_mirror]
    · rw [K.next_mirror, hx, hy]
      cases top
      · exact ⟨d, true, i, j, rfl, rfl⟩
      · exact ⟨d, false, i, j, rfl, rfl⟩
  once := by
    rw [← List.map_cons, List.pairwise_map]
    simpa only [mirrorPoint_fst, mirrorPoint_corner] using C.once
  closed_or_open := by
    rw [← List.map_cons, List.forall_mem_map, mirrorPoint.injective.eq_iff]
    simpa only [mirrorPoint_fst, mirrorPoint_corner] using C.closed_or_open

end FurtherNotions.BoundaryStrings.StringPath
