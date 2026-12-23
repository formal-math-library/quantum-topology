/-
Sections of class `L²_1` under identifications of whole manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets

/-!
# Identifications of whole manifolds

An identification of two manifolds with bundles, defined everywhere and onto, carries the square
integrable functions and the sections of class `L²_1` over one of them to those over the other.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.lpEquiv`: square integrable functions.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.jetEquiv`: sections of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isJet_jetEquiv`: smooth sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

namespace MetricFrame.IsIdentification

variable (W) in
/-- **Square integrable functions** on two manifolds which are identified. -/
def lpEquiv (h : T'.IsIdentification T j) (hs : j.source = univ) (ht : j.target = univ) :
    Lp W 2 T.volume ≃ₗᵢ[ℝ] Lp W 2 T'.volume :=
  have h1 (f : Lp W 2 T.volume) : h.symm.carryLp W (h.carryLp W f) = f := Lp.ext <| by
    filter_upwards [h.symm.coeFn_carryLp (h.carryLp W f), h.symm.ae_comp (h.coeFn_carryLp f)]
      with y h1 h2
    have hy : y ∈ j.target := ht ▸ mem_univ y
    rw [h1, indicator_of_mem (s := j.symm.source) hy, Function.comp_apply, h2 hy,
      indicator_of_mem (j.map_target hy), Function.comp_apply, j.right_inv hy]
  have h2 (f : Lp W 2 T'.volume) : h.carryLp W (h.symm.carryLp W f) = f := Lp.ext <| by
    filter_upwards [h.coeFn_carryLp (h.symm.carryLp W f), h.ae_comp (h.symm.coeFn_carryLp f)]
      with x h1 h2
    have hx : x ∈ j.source := hs ▸ mem_univ x
    rw [h1, indicator_of_mem hx, Function.comp_apply, h2 hx,
      indicator_of_mem (s := j.symm.source) (j.map_source hx), Function.comp_apply, j.left_inv hx]
  { (h.carryLp W).toLinearMap with
    invFun := h.symm.carryLp W
    left_inv := h1
    right_inv := h2
    norm_map' := fun f => (h.norm_carryLp_le f).antisymm <|
      (congrArg norm (h1 f)).symm.trans_le (h.symm.norm_carryLp_le _) }

omit [T2Space M] [T2Space N] in
theorem coeFn_lpEquiv (h : T'.IsIdentification T j) (hs : j.source = univ) (ht : j.target = univ)
    (f : Lp W 2 T.volume) : h.lpEquiv W hs ht f =ᵐ[T'.volume] f ∘ j :=
  (h.coeFn_carryLp f).trans (.of_eq (by rw [hs, indicator_univ]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] in
/-- The constant function one is a cut-off on both manifolds. -/
theorem isSharedCutoff (h : T'.IsIdentification T j) (hs : j.source = univ) (ht : j.target = univ) :
    T'.IsSharedCutoff T j 0 (fun _ => 1) fun _ => 1 where
  toIsIdentification := h
  contMDiff := contMDiff_const
  contMDiff' := contMDiff_const
  tsupport_subset := hs ▸ subset_univ _
  tsupport_subset' := ht ▸ subset_univ _
  apply_eq _ _ := rfl
  abs_le _ := abs_one.le
  nonneg := le_rfl
  sum_sq_frameDeriv_le y := by simp [frameDeriv_fun_const]

omit [T2Space M] [T2Space N] in
/-- To cut off with the constant function one is to carry the functions over. -/
theorem cutLp_isSharedCutoff (h : T'.IsIdentification T j) (hs : j.source = univ)
    (ht : j.target = univ) (f : Lp W 2 T.volume) :
    (h.isSharedCutoff hs ht).cutLp W f = h.lpEquiv W hs ht f := Lp.ext <| by
  filter_upwards [(h.isSharedCutoff hs ht).coeFn_cutLp f, h.coeFn_lpEquiv hs ht f] with x h1 h2
  rw [h1, h2, one_smul, Function.comp_apply]

end MetricFrame.IsIdentification

namespace MetricBundle.IsIdentification

variable (h : F'.IsIdentification F j) (hs : j.source = univ) (ht : j.target = univ)

/-- **Sections of class `L²_1`** over two manifolds which are identified. -/
def jetEquiv : F.jets ≃ₗᵢ[ℝ] F'.jets :=
  have c := h.isSharedCutoff hs ht
  have h1 (J : F.jets) : c.symm.cutJets h.symm (c.cutJets h J) = J := by
    refine jets_induction (P := fun J => c.symm.cutJets h.symm (c.cutJets h J) = J)
      (isClosed_eq (by fun_prop) continuous_id) (fun J w _ hJ => Subtype.ext (IsJet.eq ?_ hJ)) J
    simpa using c.isJet_cutJets_symm_cutJets h hJ
  have h2 (J : F'.jets) : c.cutJets h (c.symm.cutJets h.symm J) = J := by
    refine jets_induction (P := fun J => c.cutJets h (c.symm.cutJets h.symm J) = J)
      (isClosed_eq (by fun_prop) continuous_id) (fun J w _ hJ => Subtype.ext (IsJet.eq ?_ hJ)) J
    simpa using c.symm.isJet_cutJets_symm_cutJets h.symm hJ
  have h3 (J : F.jets) : ‖c.cutJets h J‖ ≤ ‖J‖ := by simpa using c.norm_cutJets_le h J
  have h4 (J : F'.jets) : ‖c.symm.cutJets h.symm J‖ ≤ ‖J‖ := by
    simpa using c.symm.norm_cutJets_le h.symm J
  { (c.cutJets h).toLinearMap with
    invFun := c.symm.cutJets h.symm
    left_inv := h1
    right_inv := h2
    norm_map' := fun J => (h3 J).antisymm ((congrArg norm (h1 J)).symm.trans_le (h4 _)) }

/-- To cut off with the constant function one is to carry the sections over. -/
theorem cutJets_isSharedCutoff (J : F.jets) :
    (h.isSharedCutoff hs ht).cutJets h J = h.jetEquiv hs ht J := rfl

theorem jetValue_jetEquiv (J : F.jets) :
    F'.jetValue (h.jetEquiv hs ht J) = h.lpEquiv V hs ht (F.jetValue J) :=
  ((h.isSharedCutoff hs ht).jetValue_cutJets h J).trans (h.cutLp_isSharedCutoff hs ht _)

/-- Smooth sections of class `L²_1`. -/
theorem isJet_jetEquiv {J : F.jets} {w : M → V} (hJ : F.IsJet J.1 w) :
    F'.IsJet (h.jetEquiv hs ht J).1 (w ∘ j) :=
  (congrArg (F'.IsJet _) (funext fun _ => one_smul ℝ _)).mp
    ((h.isSharedCutoff hs ht).isJet_cutJets h hJ)

end MetricBundle.IsIdentification

end FurtherProofs.InstantonKnot
