import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Tower

/-!
# The points of a curve on an edge in the order of time

At a dart the visits of a curve meet the edge in the points of their exits and entries, the
points of a later visit outside. Each is named by the point of the bundle of the edge, which is
the point seen from the tail. Off the first edge the two darts of an edge list the same points in
the same order; on it the cut is the last point at the dart of the last exit and the first one at
the start.

## Main definitions

* `LatticeConjectures.stackWord`, `LatticeConjectures.stackIso`: words in layers as one word.
* `LatticeConjectures.Modular.timeWord`: the points at a dart, the latest first.

## Main results

* `LatticeConjectures.Modular.timeWord_eq_crossWord`: the word in crossings.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular

universe u

namespace LatticeConjectures

variable {α : Type*}

/-- The words of finitely many layers as one, the last layer first. -/
def stackWord : ∀ {m : ℕ}, (Fin m → List α) → List α
  | 0, _ => []
  | m + 1, w => w (Fin.last m) ++ stackWord fun i => w i.castSucc

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A tower of layers of two words each is the word of the stack. -/
noncomputable def stackIso (obj : α → T.Obj) : ∀ {m : ℕ} (v w : Fin m → List α),
    towerObj (fun i => wordObj obj (v i) ⊗ wordObj obj (w i)) ≅
      wordObj obj (stackWord fun i => v i ++ w i)
  | 0, _, _ => Iso.refl _
  | m + 1, v, w => ((appendIso obj (v (Fin.last m)) (w (Fin.last m))).symm ⊗ᵢ
      stackIso obj (fun i => v i.castSucc) (fun i => w i.castSucc)) ≪≫
        (appendIso obj _ _).symm

namespace Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (dir : E → D)

/-- The point of the bundle of the edge of a point on the middle of an edge: the point seen from
the tail of the edge. -/
def edgePoint (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  if dir (Γ.edge x.1) = x.1 then x else joinPoint x

/-- The point of a visit of a curve at the dart `d` where it leaves, if it does. -/
noncomputable def exitWord (p : P) (d : D) (i : ℕ) : List (Γ.SidePoint L.mid L.corner) :=
  if (L.exitPoint (L.entryPoint p i)).1 = d then [edgePoint L dir (L.exitPoint (L.entryPoint p i))]
  else []

/-- The point of a visit of a curve at the dart `d` where it enters, if it does. -/
noncomputable def entryWord (p : P) (d : D) (i : ℕ) : List (Γ.SidePoint L.mid L.corner) :=
  if (L.entryPoint p i).1 = d then [edgePoint L dir (L.entryPoint p i)] else []

/-- The points of a curve at a dart in the order of time, the latest first. -/
noncomputable def timeWord (p : P) (d : D) : List (Γ.SidePoint L.mid L.corner) :=
  stackWord fun i : Fin (L.visitCount p) => exitWord L dir p d i ++ entryWord L dir p d i

/-- The crossings of a curve with the edge `e` before visit number `m`, the latest first, without
the cut. -/
noncomputable def crossWord [DecidableEq E] (p : P) (e : E) :
    ℕ → List (Γ.SidePoint L.mid L.corner)
  | 0 => []
  | m + 1 => if m ≠ 0 ∧ Γ.edge (L.entryPoint p m).1 = e then
      edgePoint L dir (L.entryPoint p m) :: crossWord p e m
    else crossWord p e m

variable {dir} (hdir : Γ.IsBranching dir)
include hdir

/-- The two sides of a crossing are one point of the bundle. -/
theorem edgePoint_joinPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    edgePoint L dir (joinPoint x) = edgePoint L dir x := by
  have hd : (joinPoint x).1 = Γ.flip x.1 := joinPoint_dart_of_mid hx
  rw [edgePoint, edgePoint, hd, Γ.edge_flip_apply, joinPoint_joinPoint]
  by_cases h : dir (Γ.edge x.1) = x.1
  · rw [if_pos h, if_neg (by rw [h]; exact (Γ.flip_ne _).symm)]
  · rw [if_neg h, if_pos (hdir.dir_edge_eq_flip h)]

/-- The point of an exit is that of the next entry. -/
theorem edgePoint_exitPoint (p : P) (i : ℕ) :
    edgePoint L dir (L.exitPoint (L.entryPoint p i)) =
      edgePoint L dir (L.entryPoint p (i + 1)) := by
  rw [L.entryPoint_succ, ← L.joinPoint_exitPoint (L.entryPoint_side p i),
    edgePoint_joinPoint L hdir (L.exitPoint_side (L.entryPoint_side p i))]

/-- A stack of visits begins with the last exit and ends with the first entry. -/
theorem stackWord_visits [DecidableEq E] (p : P) (d : D) : ∀ m : ℕ,
    stackWord (fun i : Fin (m + 1) => exitWord L dir p d i ++ entryWord L dir p d i) =
      exitWord L dir p d m ++ (crossWord L dir p (Γ.edge d) (m + 1) ++ entryWord L dir p d 0)
  | 0 => by simp [stackWord, crossWord]
  | m + 1 => by
    rw [stackWord]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [stackWord_visits p d m, List.append_assoc]
    congr 1
    rw [← List.append_assoc, ← List.append_assoc]
    refine congrArg (· ++ _) ?_
    conv_rhs => rw [crossWord]
    -- the entry `m + 1` and the exit `m` are the two ends of one crossing
    have hz : (L.exitPoint (L.entryPoint p m)).1 = Γ.flip (L.entryPoint p (m + 1)).1 := by
      rw [L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p m), Γ.flip_flip]
    rw [entryWord, exitWord, hz, edgePoint_exitPoint L hdir p m]
    by_cases he : Γ.edge (L.entryPoint p (m + 1)).1 = Γ.edge d
    · rw [if_pos (⟨Nat.succ_ne_zero m, he⟩ : (m + 1 ≠ 0 ∧ _))]
      rcases (Γ.edge_eq_iff d _).1 he.symm with h | h
      · rw [if_pos h, if_neg (by rw [h]; exact Γ.flip_ne _)]
        rfl
      · rw [h, Γ.flip_flip, if_neg (Γ.flip_ne d), if_pos rfl]
        rfl
    · rw [if_neg (fun h : m + 1 ≠ 0 ∧ _ => he h.2), if_neg fun h => he (congrArg Γ.edge h),
        if_neg fun h => he (by rw [← h, Γ.edge_flip_apply])]
      rfl

/-- **The points at a dart as crossings**, the cut at the front at the last exit and at the back
at the start. -/
theorem timeWord_eq_crossWord [DecidableEq E] (p : P) (d : D) :
    timeWord L dir p d =
      (if Γ.flip (L.start p).1 = d then [edgePoint L dir (L.start p)] else []) ++
        (crossWord L dir p (Γ.edge d) (L.visitCount p) ++
          if (L.start p).1 = d then [edgePoint L dir (L.start p)] else []) := by
  obtain ⟨m, hm⟩ : ∃ m, L.visitCount p = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  have hlast : L.entryPoint p (m + 1) = L.start p := by rw [← hm, L.entryPoint_visitCount]
  have hz : (L.exitPoint (L.entryPoint p m)).1 = Γ.flip (L.start p).1 := by
    rw [← hlast, L.entryPoint_succ, L.nextEntry_dart (L.entryPoint_side p m), Γ.flip_flip]
  have h := stackWord_visits L hdir p d m
  rw [exitWord, hz, edgePoint_exitPoint L hdir p m, hlast, entryWord, L.entryPoint_zero] at h
  rw [timeWord, hm]
  exact h

end Modular

end LatticeConjectures
