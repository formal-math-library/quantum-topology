import Canon.Lemmas.LatticeConjectures.Modular.LinkWeight
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeWord

/-!
# The junctions of a curve at a dart in the order of time

With junctions at which the visits of a curve enter and leave, the points of the curve at a dart
carry those of their visits, the latest first.

## Main definitions

* `LatticeConjectures.Modular.timeJunctions`: the junctions at a dart, the latest first.

## Main results

* `LatticeConjectures.Modular.timeJunctions_eq`: the junctions in crossings.
-/

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {D : Type u} {V E F : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {P : Type*}
  (L : PlaquetteCurves Γ P) {p : P}
  (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c)

/-- The junction of a visit at the dart `d` where it leaves, if it does. -/
noncomputable def visitExitJunctions (d : D) (i : Fin (L.visitCount p)) :
    List (Σ a b c, T.V a b c) :=
  if (L.exitPoint (L.entryPoint p i)).1 = d then [arr i] else []

/-- The junction of a visit at the dart `d` where it enters, if it does. -/
noncomputable def visitEntryJunctions (d : D) (i : Fin (L.visitCount p)) :
    List (Σ a b c, T.V a b c) :=
  if (L.entryPoint p i).1 = d then [dep i] else []

/-- The junctions of a curve at a dart in the order of time, the latest first. -/
noncomputable def timeJunctions (d : D) : List (Σ a b c, T.V a b c) :=
  stackWord fun i => visitExitJunctions L arr d i ++ visitEntryJunctions L dep d i

omit [Fintype M] [DecidableEq M] in
/-- A stack of values at exits and entries begins with the last exit and ends with the first
entry; between them each crossing gives the value of the visit that is at the dart. -/
theorem stackWord_crossings [DecidableEq E] {β : Type*} (f g : ℕ → β) (d : D) : ∀ m : ℕ,
    stackWord (fun i : Fin (m + 1) => (if (L.exitPoint (L.entryPoint p i)).1 = d then [f i] else [])
        ++ if (L.entryPoint p i).1 = d then [g i] else []) =
      (if (L.exitPoint (L.entryPoint p m)).1 = d then [f m] else []) ++
        ((((List.range (m + 1)).filter fun k =>
            decide (k ≠ 0 ∧ Γ.edge (L.entryPoint p k).1 = Γ.edge d)).reverse.map fun k =>
          if (L.entryPoint p k).1 = d then g k else f (k - 1)) ++
          if (L.entryPoint p 0).1 = d then [g 0] else [])
  | 0 => by simp [stackWord]
  | m + 1 => by
    rw [stackWord]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [stackWord_crossings f g d m, List.append_assoc]
    congr 1
    rw [← List.append_assoc, ← List.append_assoc]
    refine congrArg (· ++ _) ?_
    conv_rhs => rw [List.range_succ, List.filter_append, List.reverse_append, List.map_append]
    -- the entry `m + 1` and the exit `m` are the two ends of one crossing
    have hz : (L.exitPoint (L.entryPoint p m)).1 = Γ.flip (L.entryPoint p (m + 1)).1 := by
      rw [L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p m), Γ.flip_flip]
    rw [hz]
    by_cases he : Γ.edge (L.entryPoint p (m + 1)).1 = Γ.edge d
    · rcases (Γ.edge_eq_iff d _).1 he.symm with h | h
      · simp [h, Γ.flip_ne]
      · simp [h, Γ.flip_flip, Γ.flip_ne d, Γ.edge_flip_apply]
    · have h₁ : ¬(L.entryPoint p (m + 1)).1 = d := fun h => he (congrArg Γ.edge h)
      have h₂ : ¬Γ.flip (L.entryPoint p (m + 1)).1 = d := fun h =>
        he (by rw [← h, Γ.edge_flip_apply])
      simp [he, h₁, h₂]

/-- **The junctions at a dart as crossings**, that of the cut at the front at the last exit and at
the back at the start. -/
theorem timeJunctions_eq [DecidableEq E] (d : D) :
    timeJunctions L dep arr d =
      (if Γ.flip (L.start p).1 = d then [arr (L.lastVisit p)] else []) ++
        ((((List.finRange (L.visitCount p)).filter fun i : Fin (L.visitCount p) =>
            decide ((i : ℕ) ≠ 0 ∧ Γ.edge (L.entryPoint p i).1 = Γ.edge d)).reverse.map
          fun i : Fin (L.visitCount p) =>
            if (L.entryPoint p i).1 = d then dep i else arr (L.prevVisit p i)) ++
          if (L.start p).1 = d then [dep (L.firstVisit p)] else []) := by
  obtain ⟨m, hm⟩ : ∃ m, L.visitCount p = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  let c : ℕ → Fin (L.visitCount p) := fun k => ⟨k % _, Nat.mod_lt k (L.visitCount_pos p)⟩
  have hc : ∀ i : Fin (L.visitCount p), c i = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hlast : L.entryPoint p (m + 1) = L.start p := by rw [← hm, L.entryPoint_visitCount]
  have hz : (L.exitPoint (L.entryPoint p m)).1 = Γ.flip (L.start p).1 := by
    rw [← hlast, L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p m), Γ.flip_flip]
  have hcast : ∀ (n : ℕ) (w : ℕ → List (Σ a b c, T.V a b c)) (_ : L.visitCount p = n),
      stackWord (fun i : Fin (L.visitCount p) => w i) = stackWord fun i : Fin n => w i := by
    rintro _ w rfl
    rfl
  have h := (hcast (m + 1) (fun k =>
    (if (L.exitPoint (L.entryPoint p k)).1 = d then [arr (c k)] else []) ++
      if (L.entryPoint p k).1 = d then [dep (c k)] else []) hm).trans
    (stackWord_crossings L (fun k => arr (c k)) (fun k => dep (c k)) d m)
  rw [hz, L.entryPoint_zero, ← hm, ← List.map_coe_finRange_eq_range, List.filter_map,
    ← List.map_reverse, List.map_map] at h
  simp only [hc] at h
  refine h.trans ?_
  have hm' : c m = L.lastVisit p := Fin.ext (by
    simp only [c, PlaquetteCurves.lastVisit]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)
  have h0 : c 0 = L.firstVisit p := hc (L.firstVisit p)
  rw [hm', h0]
  refine congrArg (_ ++ ·) (congrArg (· ++ _) (List.map_congr_left fun i _ => ?_))
  simp only [Function.comp_apply, hc]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt))

end LatticeConjectures.Modular
