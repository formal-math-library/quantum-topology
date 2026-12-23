/-
Necks of four-manifolds with another perturbation of the slices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Several perturbations on one neck

Several perturbations of the slices may act on one neck of a four-manifold.  Each of them is the
perturbation of a neck with the same slices.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.perturb`: a neck with another perturbation.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.IsPerturbation`: two necks differ in the
  perturbation only.
-/

open scoped Manifold ContDiff
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The neck with another perturbation of the slices. -/
def perturb (N : S.Neck) {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) : S.Neck where
  datum := { N.datum with perturbation := q, isTame := hq }
  times := N.times
  map := N.map
  source_map := N.source_map
  isIdentification_plus := N.isIdentification_plus
  isIdentification_minus := N.isIdentification_minus

/-- The necks differ in the perturbation of the slices only. -/
def IsPerturbation (N N' : S.Neck) : Prop :=
  ∃ (q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice)
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q), N' = N.perturb hq

theorem isPerturbation_refl (N : S.Neck) : N.IsPerturbation N :=
  ⟨_, N.datum.isTame, rfl⟩

/-- The perturbations as paths on the slice. -/
theorem term_perturb_map (N : S.Neck)
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) (β : ℝ → ℝ) (v : M → PairSpace)
    {p : ℝ × N.datum.Slice} (hp : p ∈ N.map.source) : (N.perturb hq).term β v (N.map p) =
      β p.1 • N.datum.pathEquiv (0, fun t => q (N.slice v t)) p := by
  refine (if_pos (N.map.map_source hp)).trans ?_
  change β (N.map.symm (N.map p)).1 • N.datum.pathEquiv _ (N.map.symm (N.map p)) = _
  rw [N.map.left_inv hp]
  rfl

/-- The term of a perturbation is homogeneous in the weight. -/
theorem smul_term (N : S.Neck) (c : ℝ) (β : ℝ → ℝ) (v : M → PairSpace) (x : M) :
    c • N.term β v x = N.term (fun t => c * β t) v x := by
  simp only [term, smul_ite, smul_zero, mul_smul]

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
