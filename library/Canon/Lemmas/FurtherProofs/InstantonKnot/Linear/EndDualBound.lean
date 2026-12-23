/-
Lower bounds for the adjoint of the linearised equation on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.IdentifiedDualBound

/-!
# Dual bounds on the ends

Where a perturbation is the term of the slices of an end, the linearised equation on the end is that
on the cylinder.  So a lower bound of its adjoint on a piece of the cylinder is one on the piece of
the end.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.hasDualBound_piece`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable [T2Space M] [BoundarylessManifold I M] {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {k : κ} {P : Perturbation F} {R : ℝ}
  {A : M → FormSpace} {A' : ℝ × (N k).Slice → FormSpace}

/-- **Bounds on pieces of the cylinder are bounds on pieces of the ends.** -/
theorem hasDualBound_piece (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R)
    (hA : F.IsConnection A) {Θ : Set ℝ} (hΘ : IsOpen Θ) (hΘR : Θ ⊆ Ioi R)
    (h : ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Θ → A' p = A ((W.endAt k).map p)) {c : ℝ≥0}
    (hc : (N k).perturbation.HasDualBound A' {p | ε k * p.1 ∈ Θ} c) :
    P.HasDualBound A (W.piece k Θ) c := by
  have hid := (W.endAt k).isIdentification
  set j := (W.endAt k).map with hj
  have hΘj {p : ℝ × (N k).Slice} (hp : ε k * p.1 ∈ Θ) : p ∈ j.source :=
    ((W.endAt k).mem_source_map p).2 (hR.trans_lt (hΘR hp))
  have hjΘ (p : ℝ × (N k).Slice) (hp : p ∈ j.source) (hpΘ : j p ∈ W.piece k Θ) : ε k * p.1 ∈ Θ := by
    obtain ⟨q, hq, hqp⟩ := (mem_piece_iff fun r hr => hR.trans_lt (hΘR hr)).1 hpΘ
    rwa [← j.injOn (hΘj hq) hp hqp]
  refine hc.of_isIdentification hid hA (fun x hx => hx.1) hjΘ fun K hK hKj hKΘ => ?_
  obtain ⟨L, hL, hKL, hLΘ⟩ := exists_compact_between (hK.image continuous_fst)
    (hΘ.preimage (by fun_prop : Continuous fun t : ℝ => ε k * t))
    (image_subset_iff.2 fun p hp => hjΘ p (hKj hp) (hKΘ hp))
  obtain ⟨ψ, hψ1, hψ0, hψ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ)
    (hK.image continuous_fst).isClosed hKL
  refine ⟨fun p => ψ p.1, ψ.contMDiff.comp contMDiff_fst, fun p => hψ p.1, ?_,
    fun a a' ha hac _ _ haa' => ?_⟩
  · refine (closure_minimal (Function.support_subset_iff'.2 fun p hp => hψ0 p.1 hp)
      (hL.isClosed.preimage continuous_fst)).trans fun p hp => hΘj (hLΘ hp)
  · filter_upwards [hid.toIsIdentification.ae_comp
      (Perturbation.ae_majorant_ne_top (P := P) ha.1 (ha.1.memLp 2 hac).2.ne)] with p hp hpK
    have hpj := hKj hpK
    have hpΘ := hjΘ p hpj (hKΘ hpK)
    have h2 := eventually_nhdsSet_iff_forall.1 hψ1 p.1 (mem_image_of_mem _ hpK)
    refine deformation_add_deriv_map hP hR hA ha (hΘR hpΘ) (hp hpj) (fun y => h (p.1, y) hpΘ)
      (fun y => ?_) ?_
    · rw [← hj, haa' (p.1, y) (hΘj hpΘ)]
      exact ((congrArg (· • a' (p.1, y)) h2.self_of_nhds).trans (one_smul ℝ _)).symm
    · filter_upwards [continuous_fst.continuousAt.eventually h2, j.open_source.mem_nhds hpj]
        with z hz hzj
      rw [Function.comp_apply, haa' z hzj]
      exact ((congrArg (· • a' z) hz).trans (one_smul ℝ _)).symm

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
