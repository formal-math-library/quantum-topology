/-
Smooth families of Riemannian metrics, carried from one manifold to another.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line

/-!
# Carried metrics

Open sets of two manifolds with frames are identified.  Then metrics on one of them, which are given
by positive symmetric matrices, are metrics on the other one near a compact set, and off a larger
compact set these are the metric of the frames.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.exists_isSmoothFamily`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {G : P → T'.Stretch}

/-- **Metrics which are carried over** by an identification and joined to the metric of the frames
by a cut-off function. -/
theorem MetricFrame.IsIdentification.exists_isSmoothFamily (h : T'.IsIdentification T j)
    (hG : IsSmoothFamily G) (hpos : ∀ s x, ((G s).toFun x).PosDef) {φ : N → ℝ}
    (hφ : ContMDiff I' 𝓘(ℝ) ∞ φ) (hφ' : ∀ x, φ x ∈ Icc 0 1) (hc : HasCompactSupport φ)
    (hφj : tsupport φ ⊆ j.source) : ∃ G' : P → T.Stretch, IsSmoothFamily G' ∧
      (∀ s y, ((G' s).toFun y).PosDef) ∧
        (∀ s, ∀ x ∈ j.source, (G' s).toFun (j x) = φ x • (G s).toFun x + (1 - φ x) • 1) ∧
          ∀ s, ∀ y ∉ j '' tsupport φ, (G' s).toFun y = 1 := by
  classical
  have hL : IsCompact (j '' tsupport φ) :=
    hc.isCompact.image_of_continuousOn (j.continuousOn.mono hφj)
  let g (s : P) (y : M) : Matrix (Fin n) (Fin n) ℝ := if y ∈ j '' tsupport φ then
    φ (j.symm y) • (G s).toFun (j.symm y) + (1 - φ (j.symm y)) • 1 else 1
  have hg (s) (x) (hx : x ∈ j.source) : g s (j x) = φ x • (G s).toFun x + (1 - φ x) • 1 := by
    by_cases h1 : j x ∈ j '' tsupport φ
    · simp only [g, if_pos h1, j.left_inv hx]
    · have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (mem_image_of_mem _ h)
      simp only [g, if_neg h1, h2, zero_smul, zero_add, sub_zero, one_smul]
  have hpos' (s y) : (g s y).PosDef := by
    dsimp only [g]
    split_ifs
    · exact convex_posDef n (hpos s _) Matrix.PosDef.one (hφ' _).1 (sub_nonneg.2 (hφ' _).2)
        (add_sub_cancel _ _)
    · exact .one
  have key (k : T.Index) (i m : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => (T.turn k z.2 * g z.1 z.2 * (T.turn k z.2)ᵀ) i m)
        (univ ×ˢ T.source k) := fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    by_cases hy : z.2 ∈ j.target
    · have h6 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : P × M => φ (j.symm z.2)) z :=
        hφ.contMDiffAt.comp z ((h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hy)).comp z
          contMDiffAt_snd)
      refine ((h6.mul (h.contMDiffAt_turned hG hy hz.2 i m)).add
        (((contMDiffAt_const (c := (1 : ℝ))).sub h6).mul
          (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i m)))).congr_of_eventuallyEq ?_
      filter_upwards [(j.open_target.preimage continuous_snd).mem_nhds hy] with w hw
      have h7 := hg w.1 _ (j.map_target hw)
      rw [j.right_inv hw] at h7
      simp only [h7, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        T.turn_mul_transpose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.mul_apply]
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i m)).congr_of_eventuallyEq ?_
      filter_upwards [(hL.isClosed.isOpen_compl.eventually_mem fun ⟨x, hx, h⟩ =>
        hy (h ▸ j.map_source (hφj hx))).prod_inr_nhds z.1] with w hw
      simp only [g, if_neg hw, mul_one, T.turn_mul_transpose]
  exact ⟨fun s => ⟨g s, fun y => (hpos' s y).det_pos, fun k i j => (key k i j).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨mem_univ s, hy⟩⟩, key, hpos',
      hg, fun s y hy => if_neg hy⟩

end FurtherProofs.InstantonKnot
