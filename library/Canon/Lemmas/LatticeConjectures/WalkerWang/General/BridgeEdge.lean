import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeWeights
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgePassage

/-!
# The weight of the junctions on an edge in the gauge of time

The bends of the junctions at the crossings of a curve are a ratio at each crossing, and their
product over all edges is that of the bends of the visits, each inverted.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.crossRatio`: the bends at a crossing, the cut for the first.
* `LatticeConjectures.PlaquetteCurves.edgeBend`: the bends at the crossings of one edge.

## Main results

* `LatticeConjectures.PlaquetteCurves.prod_edgeBend`: all edges together.
* `LatticeConjectures.PlaquetteCurves.edgeBend_start`: the first edge.
-/

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (bendRatio visitWeight)

universe u

namespace LatticeConjectures.PlaquetteCurves

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (b : {dir : E → D // Γ.IsBranching dir})

/-- The visit whose exit the crossing before visit number `i` joins to its entry: the visit
before, the last one for the first. -/
noncomputable def joinedVisit (p : P) (i : Fin (L.visitCount p)) : Fin (L.visitCount p) :=
  if (i : ℕ) = 0 then L.lastVisit p else L.prevVisit p i

/-- The bends of the two junctions of the crossing before visit number `i`. -/
noncomputable def crossRatio (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) : ℂ :=
  bendRatio (L.visitPoint b p s i) (arr (L.joinedVisit p i)) /
    bendRatio (L.visitPoint b p s i) (dep i)

/-- The bends at the crossings of the edge `e`. -/
noncomputable def edgeBend [DecidableEq E] (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (e : E) : ℂ :=
  ∏ i ∈ Finset.univ.filter fun i : Fin (L.visitCount p) => Γ.edge (L.entryPoint p i).1 = e,
    L.crossRatio T b p s dep arr i

/-- The visit after visit number `i`, the first for the last. -/
noncomputable def joiningVisit (p : P) (i : Fin (L.visitCount p)) : Fin (L.visitCount p) :=
  if h : (i : ℕ) + 1 < L.visitCount p then ⟨i + 1, h⟩ else L.firstVisit p

omit [Fintype M] [DecidableEq M] in
/-- The visit after the visit that joins a visit is that visit. -/
theorem joinedVisit_joiningVisit (p : P) (i : Fin (L.visitCount p)) :
    L.joinedVisit p (L.joiningVisit p i) = i := by
  refine Fin.ext ?_
  have := i.isLt
  unfold joiningVisit
  split_ifs with h
  · simp [joinedVisit, prevVisit]
  · simp [joinedVisit, lastVisit, firstVisit]
    omega

omit [Fintype M] [DecidableEq M] in
/-- The points of a visit that begins after another. -/
theorem visitPoint_joiningVisit (p : P) (s : M) (i : Fin (L.visitCount p)) :
    L.visitPoint b p s (L.joiningVisit p i) = L.visitPoint b p s (i + 1) := by
  have := i.isLt
  unfold joiningVisit
  split_ifs with h
  · rfl
  · rw [show (i : ℕ) + 1 = L.visitCount p by omega]
    unfold visitPoint
    rw [L.entryPoint_visitCount]
    rfl

/-- **The bends of all crossings are those of all visits.** -/
theorem prod_edgeBend [Fintype E] [DecidableEq E] (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    ∏ e, L.edgeBend T b p s dep arr e = (∏ i, visitWeight T b L p s dep arr i)⁻¹ := by
  simp only [edgeBend, visitWeight]
  rw [Finset.prod_fiberwise, Finset.prod_div_distrib, inv_div]
  simp only [crossRatio, Finset.prod_div_distrib]
  congr 1
  have hbij : Function.Bijective (L.joiningVisit p) :=
    Finite.injective_iff_bijective.1
      (Function.LeftInverse.injective (L.joinedVisit_joiningVisit p))
  rw [← (Equiv.ofBijective _ hbij).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.ofBijective_apply, joinedVisit_joiningVisit, visitPoint_joiningVisit]

variable [DecidableEq E]

/-- On the first edge the bends are those of the cut and of the passages. -/
theorem edgeBend_start (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    L.edgeBend T b p s dep arr (Γ.edge (L.start p).1) =
      bendRatio (L.visitPoint b p s 0) (arr (L.lastVisit p)) /
          bendRatio (L.visitPoint b p s 0) (dep (L.firstVisit p)) *
        ((L.crossVisits p).map fun i : Fin (L.visitCount p) =>
          bendRatio (L.visitPoint b p s i) (arr (L.prevVisit p i)) /
            bendRatio (L.visitPoint b p s i) (dep i)).prod := by
  classical
  rw [edgeBend]
  have hmem : L.firstVisit p ∈ Finset.univ.filter fun i : Fin (L.visitCount p) =>
      Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  refine congrArg₂ (· * ·) rfl ?_
  · rw [crossVisits, ← List.prod_toFinset _
      (List.nodup_reverse.2 ((List.nodup_finRange _).filter _))]
    refine Finset.prod_congr ?_ fun i hi => ?_
    · ext i
      simp [firstVisit, Fin.ext_iff]
    · have hi : (i : ℕ) ≠ 0 := by simp_all
      simp [crossRatio, joinedVisit, hi]

end LatticeConjectures.PlaquetteCurves
