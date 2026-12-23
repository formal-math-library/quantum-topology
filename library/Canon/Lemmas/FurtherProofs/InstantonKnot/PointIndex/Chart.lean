/-
Square integrable sections of a bundle near a point as functions over a model.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak

/-!
# Sections near a point as functions over a model

Let a chart identify an open set in the domain of a gauge with an open set in a framed manifold, the
model.  Then square integrable sections of a bundle over the manifold are carried to square
integrable functions over the model and back.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.toModel`: sections as functions over the model.
* `FurtherProofs.InstantonKnot.MetricBundle.ofModel`: functions over the model as sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {e : Fin n → (x : X) → TangentSpace I x}
  {c : OpenPartialHomeomorph X (T.piece k)}

/-- Properties almost everywhere are carried to the model. -/
theorem ae_comp_chart (hc : IsFrameIdentification e (T.gaugeFrame k) c) {p : M → Prop}
    (h : ∀ᵐ x ∂T.volume, p x) : ∀ᵐ y ∂frameVolume e, y ∈ c.source → p (c y) := by
  have h1 : (fun x : T.piece k => p x) =ᵐ[frameVolume (T.gaugeFrame k)] fun _ => True :=
    ((T.ae_gaugeFrame_iff k).2 (h.mono fun x hx _ => hx)).mono fun x hx => eq_true hx
  exact (hc.ae_eq_comp h1).mono fun y hy hyc => of_eq_true (hy hyc)

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
/-- Properties almost everywhere are carried to the manifold. -/
theorem ae_comp_chart_symm (hc : IsFrameIdentification e (T.gaugeFrame k) c) {p : X → Prop}
    (h : ∀ᵐ y ∂frameVolume e, p y) :
    ∀ᵐ x ∂T.volume, ∀ hx : x ∈ T.source k, (⟨x, hx⟩ : T.piece k) ∈ c.target →
      p (c.symm ⟨x, hx⟩) := by
  have := T.sigmaCompactSpace_piece k
  have h1 : p =ᵐ[frameVolume e] fun _ => True := h.mono fun x hx => eq_true hx
  refine ((T.ae_gaugeFrame_iff k (p := fun x => ∀ hx : x ∈ T.source k,
    (⟨x, hx⟩ : T.piece k) ∈ c.target → p (c.symm ⟨x, hx⟩))).1
      ((hc.symm.ae_eq_comp h1).mono fun x hx _ hxc => of_eq_true (hx hxc))).mono fun x hx hk => ?_
  exact hx hk hk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V) (hc : IsFrameIdentification e (T.gaugeFrame k) c)

include hc in
private theorem memLp_toModel (f : Lp V 2 T.volume) :
    MemLp (c.source.indicator fun y => F.read k f (c y)) 2 (frameVolume e) ∧
      eLpNorm (c.source.indicator fun y => F.read k f (c y)) 2 (frameVolume e) ≤
        eLpNorm f 2 T.volume := by
  obtain ⟨h1, h2⟩ := hc.memLp_indicator_comp (F.memLp_read k (Lp.memLp f))
  exact ⟨h1, h2.trans (F.eLpNorm_read_le k f 2)⟩

/-- **Square integrable sections as functions over the model.** -/
def toModel : Lp V 2 T.volume →L[ℝ] Lp V 2 (frameVolume e) :=
  LinearMap.mkContinuous
    { toFun f := (F.memLp_toModel hc f).1.toLp
      map_add' f g := by
        refine (MemLp.toLp_congr _ ((F.memLp_toModel hc f).1.add (F.memLp_toModel hc g).1)
          ?_).trans (MemLp.toLp_add _ _)
        filter_upwards [ae_comp_chart hc (Lp.coeFn_add f g)] with y hy
        by_cases hyc : y ∈ c.source
        · simp only [indicator_of_mem hyc, Pi.add_apply, read]
          rw [hy hyc, Pi.add_apply, map_add]
        · simp [hyc]
      map_smul' r f := by
        refine (MemLp.toLp_congr _ ((F.memLp_toModel hc f).1.const_smul r) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [ae_comp_chart hc (Lp.coeFn_smul r f)] with y hy
        by_cases hyc : y ∈ c.source
        · simp only [indicator_of_mem hyc, Pi.smul_apply, read]
          rw [hy hyc, Pi.smul_apply, map_smul]
        · simp [hyc] }
    1 fun f => ((Lp.norm_toLp _ (F.memLp_toModel hc f).1).trans_le (ENNReal.toReal_mono
      (Lp.eLpNorm_ne_top f) (F.memLp_toModel hc f).2)).trans_eq (one_mul _).symm

theorem coeFn_toModel (f : Lp V 2 T.volume) : F.toModel hc f =ᵐ[frameVolume e]
    c.source.indicator fun y => F.read k f (c y) :=
  (F.memLp_toModel hc f).1.coeFn_toLp

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
include hc in
private theorem memLp_ofModel (g : Lp V 2 (frameVolume e)) :
    MemLp (F.ofPiece k (c.target.indicator (g ∘ c.symm))) 2 T.volume ∧
      eLpNorm (F.ofPiece k (c.target.indicator (g ∘ c.symm))) 2 T.volume ≤
        eLpNorm g 2 (frameVolume e) := by
  have := T.sigmaCompactSpace_piece k
  obtain ⟨h1, h2⟩ := hc.symm.memLp_indicator_comp (Lp.memLp g)
  exact ⟨F.memLp_ofPiece h1, (F.eLpNorm_ofPiece _ 2).trans_le h2⟩

/-- **Square integrable functions over the model as sections.** -/
def ofModel : Lp V 2 (frameVolume e) →L[ℝ] Lp V 2 T.volume :=
  LinearMap.mkContinuous
    { toFun g := (F.memLp_ofModel hc g).1.toLp
      map_add' f g := by
        refine (MemLp.toLp_congr _ ((F.memLp_ofModel hc f).1.add (F.memLp_ofModel hc g).1)
          ?_).trans (MemLp.toLp_add _ _)
        filter_upwards [ae_comp_chart_symm hc (Lp.coeFn_add f g)] with x hx
        by_cases hxk : x ∈ T.source k
        · lift x to T.piece k using hxk
          rw [Pi.add_apply, ofPiece_apply, ofPiece_apply, ofPiece_apply, ← map_add]
          refine congrArg (F.turn k x).symm ?_
          by_cases hxc : x ∈ c.target
          · simp only [indicator_of_mem hxc, comp_apply]
            exact hx x.2 hxc
          · simp [hxc]
        · simp [F.ofPiece_eq_zero _ hxk]
      map_smul' r f := by
        refine (MemLp.toLp_congr _ ((F.memLp_ofModel hc f).1.const_smul r) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [ae_comp_chart_symm hc (Lp.coeFn_smul r f)] with x hx
        by_cases hxk : x ∈ T.source k
        · lift x to T.piece k using hxk
          rw [Pi.smul_apply, ofPiece_apply, ofPiece_apply, ← map_smul]
          refine congrArg (F.turn k x).symm ?_
          by_cases hxc : x ∈ c.target
          · simp only [indicator_of_mem hxc, comp_apply]
            exact hx x.2 hxc
          · simp [hxc]
        · simp [F.ofPiece_eq_zero _ hxk] }
    1 fun g => ((Lp.norm_toLp _ (F.memLp_ofModel hc g).1).trans_le (ENNReal.toReal_mono
      (Lp.eLpNorm_ne_top g) (F.memLp_ofModel hc g).2)).trans_eq (one_mul _).symm

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
theorem coeFn_ofModel (g : Lp V 2 (frameVolume e)) : F.ofModel hc g =ᵐ[T.volume]
    F.ofPiece k (c.target.indicator (g ∘ c.symm)) :=
  (F.memLp_ofModel hc g).1.coeFn_toLp

end FurtherProofs.InstantonKnot.MetricBundle
