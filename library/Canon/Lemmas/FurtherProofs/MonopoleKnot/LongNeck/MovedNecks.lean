/-
Necks and ends of four-manifolds, moved by isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic

/-!
# Moved necks

An isometry of a four-manifold moves its necks and its ends.  If it preserves the spin-c structure,
then the moved necks join the same data, and the moved ends are those which are left.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.moved`: the moved neck.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.moved`: the moved ends.

## Main results

* `FurtherProofs.MonopoleKnot.IsNeckOf.moved`, `FurtherProofs.MonopoleKnot.HasOuterEnds.moved`:
  moved necks.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {j : M ≃ₜ M}

namespace InstantonKnot

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  (hj : T.IsIdentification T j.toOpenPartialHomeomorph)
include hj

theorem MetricFrame.IsNeckTime.moved {σ : M → ℝ} (h : T.IsNeckTime σ) :
    T.IsNeckTime fun y => σ (j.symm y) where
  contMDiff := h.contMDiff.comp (contMDiffOn_univ.1 hj.contMDiffOn_symm)
  sum_sq_frameDeriv_le x := by
    refine (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_).trans_le
      (h.sum_sq_frameDeriv_le (j.symm x))
    exact hj.symm.frameDeriv_comp (mem_univ x) i (h.contMDiff.mdifferentiableAt (by simp))

theorem MetricFrame.IsNeckHalf.moved {i : OpenPartialHomeomorph L M} {σ : M → ℝ}
    (h : T'.IsNeckHalf T i s σ r) :
    T'.IsNeckHalf T (i.trans j.toOpenPartialHomeomorph) s (fun y => σ (j.symm y)) r where
  toIsIdentification := h.toIsIdentification.trans hj
  source_eq := (inter_univ _).trans h.source_eq
  target_eq := (univ_inter _).trans (congrArg (j.symm ⁻¹' ·) h.target_eq)
  apply_eq x hx := (congrArg σ (j.symm_apply_apply (i x))).trans (h.apply_eq x hx)

/-- The neck, moved by an isometry. -/
def LongNeck.moved (X : LongNeck T' s T'' s' T r) : LongNeck T' s T'' s' T r where
  left := X.left.trans j.toOpenPartialHomeomorph
  right := X.right.trans j.toOpenPartialHomeomorph
  time y := X.time (j.symm y)
  pos := X.pos
  isNeckTime := X.isNeckTime.moved hj
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right
  isNeckHalf_left := X.isNeckHalf_left.moved hj
  isNeckHalf_right := X.isNeckHalf_right.moved hj

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable [CompleteSpace E] [CompleteSpace E'] [CompleteSpace E''] {T : MetricFrame I M 4}
  {S : SpincBundle T} {T' : MetricFrame I' L 4} {S' : SpincBundle T'} {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  (hp : S.plus.IsIdentification S.plus j.toOpenPartialHomeomorph)
  (hm : S.minus.IsIdentification S.minus j.toOpenPartialHomeomorph)

/-- The ends, moved by an isometry. -/
def SpincBundle.Ends.moved (W : S.Ends N ε) : S.Ends N ε where
  sign_mul_self := W.sign_mul_self
  map k := (W.map k).trans j.toOpenPartialHomeomorph
  mem_source_map k p := (and_iff_left (mem_univ _)).trans (W.mem_source_map k p)
  isIdentification k := (W.isIdentification k).trans hp.toIsIdentification
  time x := W.time (j.symm x)
  isEndSystem :=
    { contMDiff := W.isEndSystem.contMDiff.comp
        (contMDiffOn_univ.1 hp.toIsIdentification.contMDiffOn_symm)
      isCompact_le := fun b => (j.symm.isCompact_preimage).2 (W.isEndSystem.isCompact_le b)
      apply_map := fun k p h => (congrArg W.time (j.symm_apply_apply (W.map k p))).trans
        (W.isEndSystem.apply_map k p h.1)
      iUnion_target := by
        refine Eq.trans ?_ (congrArg (j.symm ⁻¹' ·) W.isEndSystem.iUnion_target)
        exact (iUnion_congr fun k => univ_inter _).trans preimage_iUnion.symm
      disjoint := fun k l h => ((W.isEndSystem.disjoint h).preimage j.symm).mono
        inter_subset_right inter_subset_right }
  isIdentification_plus k := (W.isIdentification_plus k).trans hp
  isIdentification_minus k := (W.isIdentification_minus k).trans hm

variable {X : LongNeck T' s T'' s' T r} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

include hm in
/-- **Moved necks** join the same ends. -/
theorem IsNeckOf.moved (h : IsNeckOf X S W' W'') :
    IsNeckOf (X.moved hp.toIsIdentification) S W' W'' where
  isIdentification_plus_left := h.isIdentification_plus_left.trans hp
  isIdentification_minus_left := h.isIdentification_minus_left.trans hm
  isIdentification_plus_right := h.isIdentification_plus_right.trans hp
  isIdentification_minus_right := h.isIdentification_minus_right.trans hm
  isEndTime_left := h.isEndTime_left
  isEndTime_right := h.isEndTime_right
  sign_eq := h.sign_eq
  apply_neck k t y ht := congrArg j (h.apply_neck k t y ht)

/-- **The other ends** are moved, too. -/
theorem HasOuterEnds.moved {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
    (h : HasOuterEnds X W' W'' W) :
    HasOuterEnds (X.moved hp.toIsIdentification) W' W'' (W.moved hp hm) where
  apply_left k p hk := congrArg j (h.apply_left k p hk.1)
  apply_right k p hk := congrArg j (h.apply_right k p hk.1)

end MonopoleKnot

end FurtherProofs
