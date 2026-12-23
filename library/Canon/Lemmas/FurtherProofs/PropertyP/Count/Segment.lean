/-
The segment between two families of insertions with the same base points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SamePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FurtherPaths

/-!
# Segments of insertions

Two families of insertions with the same base points are joined by the sums of the multiples of
their weights.

## Main definition

* `FurtherProofs.PropertyP.Insertions.segmentWeights w w' t`: the weights at the time `t`.

## Main results

* `FurtherProofs.PropertyP.Insertions.isFamily_segment`: they are a family of insertions.
* `FurtherProofs.PropertyP.Insertions.isSimilar_segment_zero`,
  `FurtherProofs.PropertyP.Insertions.isSimilar_segment_one`: the two ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Insertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {ι κ κ' : Type*}

/-- The sums of the multiples `1 - t` and `t` of two families of weights. -/
def segmentWeights (w : ι → κ → M → ℝ) (w' : ι → κ' → M → ℝ) (t : ℝ) (i : ι) : κ ⊕ κ' → M → ℝ :=
  Sum.elim (fun k x => (1 - t) * w i k x) fun k x => t * w' i k x

variable {C : Insertions e G ι κ ℂ} {γ : ∀ i, κ' → PathSystem e G (C.base i)} {w : ι → κ' → M → ℝ}
  {φ : ℝ → ι → M → ℂ} {R V : ι → Set M} {p : ι → M → ℂ}

section Sums

variable [Fintype κ] [Fintype κ'] (A a : Fin 4 → M → ℍ[ℝ]) (i : ι)

theorem transportSum_segment_zero : transportSum q ((C.addPaths γ).path i)
    (segmentWeights C.weight w 0 i) A = transportSum q (C.path i) (C.weight i) A :=
  funext fun x => (Fintype.sum_sum_type _).trans (by simp [addPaths, segmentWeights, transportSum])

theorem transportSumDeriv_segment_zero : transportSumDeriv q ((C.addPaths γ).path i)
    (segmentWeights C.weight w 0 i) A a = transportSumDeriv q (C.path i) (C.weight i) A a :=
  funext fun x =>
    (Fintype.sum_sum_type _).trans (by simp [addPaths, segmentWeights, transportSumDeriv])

theorem transportSum_segment_one : transportSum q ((C.addPaths γ).path i)
    (segmentWeights C.weight w 1 i) A = transportSum q (γ i) (w i) A :=
  funext fun x => (Fintype.sum_sum_type _).trans (by simp [addPaths, segmentWeights, transportSum])

theorem transportSumDeriv_segment_one : transportSumDeriv q ((C.addPaths γ).path i)
    (segmentWeights C.weight w 1 i) A a = transportSumDeriv q (γ i) (w i) A a :=
  funext fun x =>
    (Fintype.sum_sum_type _).trans (by simp [addPaths, segmentWeights, transportSumDeriv])

end Sums

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {P P' Q : Perturbation (I := I) e q}

section Family

variable (hC : C.IsAdmissible P)
  (hC' : (⟨C.base, γ, R, V, w, p⟩ : Insertions e G ι κ' ℂ).IsAdmissible P')
  (hR : ∀ i, R i ⊆ C.region i) (hw : ∀ i k, tsupport (w i k) ⊆ R i)
include hC hC' hR hw

/-- **The segment** between two families of insertions is a family of insertions. -/
theorem isFamily_segment {n : ℕ}
    (hφ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) n fun y : ℝ × M => φ y.1 i y.2) :
    (C.addPaths γ).IsFamily n (fun i => Sum.elim (fun k => tsupport (C.weight i k))
      fun k => tsupport (w i k)) (segmentWeights C.weight w) φ where
  isOpen_region := hC.isOpen_region
  isWeightFamily i :=
    { contMDiff := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n fun y : ℝ × M => y.1 := contMDiff_fst
        rintro (k | k)
        · exact (contMDiff_const.sub h1).mul
            ((((hC.isTransportWeight i).contMDiff k).of_le (mod_cast le_top)).comp contMDiff_snd)
        · exact h1.mul
            ((((hC'.isTransportWeight i).contMDiff k).of_le (mod_cast le_top)).comp contMDiff_snd)
      isClosed := by
        rintro (k | k)
        exacts [isClosed_tsupport _, isClosed_tsupport _]
      subset_source := by
        rintro (k | k)
        exacts [(hC.isTransportWeight i).tsupport_subset k,
          (hC'.isTransportWeight i).tsupport_subset k]
      eq_zero := by
        rintro t (k | k) x hx
        · exact (congrArg (_ * ·) (image_eq_zero_of_notMem_tsupport hx)).trans (mul_zero _)
        · exact (congrArg (_ * ·) (image_eq_zero_of_notMem_tsupport hx)).trans (mul_zero _) }
  contMDiff_place := hφ
  point_mem := by
    rintro i (k | k) x hx hk s hs
    · exact hC.point_mem i k hx hk s hs
    · exact hR i (hC'.point_mem i k (hw i k hk) hk s hs)

/-- The insertions at a time are admissible. -/
theorem isAdmissible_segment (hQ : ∀ i, Disjoint (C.region i) Q.support) (t : ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (φ t i)) :
    ((C.addPaths γ).vary (segmentWeights C.weight w t) (φ t)).IsAdmissible Q where
  isOpen_region := hC.isOpen_region
  isOpen_domain := hC.isOpen_domain
  domain_subset := hC.domain_subset
  disjoint_support := hQ
  isTransportWeight i :=
    { contMDiff := by
        rintro (k | k)
        exacts [contMDiff_const.mul ((hC.isTransportWeight i).contMDiff k),
          contMDiff_const.mul ((hC'.isTransportWeight i).contMDiff k)]
      tsupport_subset := by
        rintro (k | k)
        exacts [tsupport_mul_subset_right.trans ((hC.isTransportWeight i).tsupport_subset k),
          tsupport_mul_subset_right.trans ((hC'.isTransportWeight i).tsupport_subset k)] }
  point_mem := by
    rintro i (k | k) x hx hk s hs
    · exact hC.point_mem i k hx (tsupport_mul_subset_right hk) s hs
    · have h1 := tsupport_mul_subset_right hk
      exact hR i (hC'.point_mem i k (hw i k h1) h1 s hs)
  contMDiff_place := hφ

end Family

section Ends

variable [BoundarylessManifold I M] [Fintype ι] [Fintype κ] [Fintype κ']
  (he : IsLocalFrameOn I E ∞ e univ)

/-- The conditions at the time zero. -/
theorem isSimilar_segment_zero (hC : C.IsAdmissible P)
    (hφ : ∀ i, EqOn (φ 0 i) (C.place i) (C.domain i)) :
    C.IsSimilar he ((C.addPaths γ).vary (segmentWeights C.weight w 0) (φ 0)) q := by
  refine isSimilar_of_eq (u := fun _ _ => 1) (fun i x => and_congr_right fun hx => ?_)
    (fun i x _ _ A => ⟨.of_eq (transportSum_segment_zero A i), fun a =>
      congrFun (transportSumDeriv_segment_zero A a i) x⟩)
    (fun i x hx _ => ⟨mdifferentiableAt_const, one_ne_zero, ?_⟩)
    fun i => (hC.contMDiff_place i).mdifferentiable (by simp)
  · exact (hφ i hx).congr_left
  · filter_upwards [(hC.isOpen_domain i).mem_nhds hx] with y hy
    exact (hφ i hy).trans (one_mul _).symm

/-- The conditions at the time one. -/
theorem isSimilar_segment_one {u : ι → M → ℂ}
    (hC : (⟨C.base, γ, R, V, w, p⟩ : Insertions e G ι κ' ℂ).IsAdmissible P)
    (hzero : ∀ i x, x ∈ C.domain i ∧ φ 1 i x = 0 ↔ x ∈ V i ∧ p i x = 0)
    (hu : ∀ i, ∀ x ∈ V i, p i x = 0 → MDifferentiableAt I 𝓘(ℝ, ℂ) (u i) x ∧ u i x ≠ 0 ∧
      φ 1 i =ᶠ[𝓝 x] fun y => u i y * p i y) :
    (⟨C.base, γ, R, V, w, p⟩ : Insertions e G ι κ' ℂ).IsSimilar he
      ((C.addPaths γ).vary (segmentWeights C.weight w 1) (φ 1)) q :=
  isSimilar_of_eq hzero (fun i x _ _ A => ⟨.of_eq (transportSum_segment_one A i), fun a =>
    congrFun (transportSumDeriv_segment_one A a i) x⟩) hu fun i =>
      (hC.contMDiff_place i).mdifferentiable (by simp)

end Ends

end FurtherProofs.PropertyP.Insertions
