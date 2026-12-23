/-
Countably many official perturbations which detect the one-forms on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Reference

/-!
# Countably many slice terms that detect one-forms

Cylinder functions detect the coclosed one-forms at the connections without parallel sections.  So
there are countably many slice terms of the quaternion bundle which do this.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_countable_sliceTerm`: the slice terms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
  FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B B' : FrameOneForm A}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A section is zero if its function is. -/
private theorem eq_zero_of_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (h : toSection (I := 𝓡 3) g ho hA γ = 0) : γ = 0 := by
  rw [← ofSection_toSection (I := 𝓡 3) g ho hA hγ, h]
  funext i x
  unfold ofSection
  split_ifs
  · simp
  · rfl

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Connections without parallel sections, in terms of the quaternion bundle. -/
theorem hasNoParallel_of_isTest (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (h : ∀ ψ, (quaternionBundle (I := 𝓡 3) g ho hA hB).IsTest ψ →
      (quaternionBundle (I := 𝓡 3) g ho hA hB).covForm (toForm (I := 𝓡 3) g ho hA (B' - B)) ψ = 0 →
        ψ = 0) : HasNoParallel P B' := fun γ hγ h0 =>
  eq_zero_of_toSection g ho hA hγ <| h _ ⟨isSmooth_toSection g ho hA hB hγ, .of_compactSpace _,
    re_toSection g ho hA γ⟩ <| by
      rw [covForm_toSection g ho hA hB hB' hγ]
      refine funext fun p => PiLp.ext fun j => ?_
      have hp := inv_spec (mem_baseChart (I := 𝓡 3) g ho hA p)
      show spinCLM (formValue (covDeriv B' γ) (baseChart (I := 𝓡 3) g ho hA p) p _) = 0
      rw [formValue_apply]
      simp [h0 _ _ hp.1]

variable {o : Manifold.Orientation (𝓡 3) M} {θ : M → ℂ} {w : Set M}

/-- **Countably many smooth slice terms** detect the coclosed one-forms at all connections without
parallel sections. -/
theorem exists_countable_sliceTerm [ConnectedSpace M] (e : OrientedFrame o)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (L : SpinLift P (univ \ (∅ ∪ w))) (hB : P.IsConnection B) :
    let F := quaternionBundle (I := 𝓡 3) g ho hA hB
    ∃ 𝓣 : Set (SliceTerm F), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      ∀ a b, F.IsConnection a → F.IsConnection b → (∀ ψ, F.IsTest ψ → F.covForm a ψ = 0 → ψ = 0) →
      (∀ p, F.divergence b p + ∑ i, ⁅a p i, b p i⁆ = 0) →
      (∀ S ∈ 𝓣, ∫ p, ⟪S.toFun a p, b p⟫
        ∂(frameCover (I := 𝓡 3) g ho hA).toMetricFrame.volume = 0) → b = 0 := by
  intro F
  set 𝓢 : Set (SliceTerm F) :=
    {S | S.IsSmoothTerm ∧ ∃ D : CylinderDatum A univ w, IsTermOf g ho hA [(1, D)] L hB S}
  have key (a b) (ha : F.IsConnection a) (hb : F.IsConnection b)
      (hirr : ∀ ψ, F.IsTest ψ → F.covForm a ψ = 0 → ψ = 0)
      (hco : ∀ p, F.divergence b p + ∑ i, ⁅a p i, b p i⁆ = 0)
      (hS : ∀ S ∈ 𝓢, ∫ p, ⟪S.toFun a p, b p⟫
        ∂(frameCover (I := 𝓡 3) g ho hA).toMetricFrame.volume = 0) : b = 0 := by
    -- the one-forms in the charts
    have ha' := isOneForm_ofForm (I := 𝓡 3) g ho hA hB ha.1
    have hb' := isOneForm_ofForm (I := 𝓡 3) g ho hA hB hb.1
    have hta := toForm_ofForm (I := 𝓡 3) g ho hA P ha.2
    have htb := toForm_ofForm (I := 𝓡 3) g ho hA P hb.2
    set a' := ofForm (I := 𝓡 3) g ho hA P a
    set b' := ofForm (I := 𝓡 3) g ho hA P b
    have hB' : P.IsConnection (B + a') := isConnection_add hB ha'
    have hd : toForm (I := 𝓡 3) g ho hA (B + a' - B) = a := by rw [add_sub_cancel_left, hta]
    have h0 : toForm (I := 𝓡 3) g ho hA (0 : FrameOneForm A) = 0 := by
      simpa using toForm_sub (I := 𝓡 3) g ho hA B B
    rw [← htb, eq_zero_of_deriv_eval e g ho hwθ (L := L) hB' (hasNoParallel_of_isTest g ho hA hB hB'
      (by rwa [hd])) hb' (fun i x hx => ?_) fun D => ?_, h0]
    · have h1 := isZeroForm_covAdjoint g ho hB' hb'
      have h2 : toSection (I := 𝓡 3) g ho hA
          (fun i => (A.domain i).indicator (covAdjoint g (B + a') b' i)) = 0 := funext fun p => by
        refine (congrArg spinCLM (indicator_of_mem
          (inv_spec (mem_baseChart (I := 𝓡 3) g ho hA p)).1 _)).trans ?_
        have h3 := divergence_toForm_add (I := 𝓡 3) g ho hA hB hB' hb' p
        rw [hd, htb, hco] at h3
        exact neg_eq_zero.1 h3.symm
      exact (indicator_of_mem hx _).symm.trans
        (congrFun (congrFun (eq_zero_of_toSection g ho hA h1 h2) i) x)
    · obtain ⟨S, hSs, hS'⟩ := exists_isSmoothTerm (I := 𝓡 3) g ho hA [(1, D)] L hB
      have h1 := hasDerivAt_eval_line (I := 𝓡 3) g ho hA [(1, D)] L hB hB' hb'
      rw [← hS' _ hB', hd, htb, hS S ⟨hSs.1, D, hS'⟩, mul_zero] at h1
      simpa [InstantonWeb.Perturbation.eval] using h1.deriv
  obtain ⟨𝓣, h𝓣s, h𝓣, h⟩ := SliceTerm.exists_countable (F := F) (𝓢 := 𝓢)
    (C := {z | F.IsConnection z.1 ∧ F.IsConnection z.2 ∧
      (∀ ψ, F.IsTest ψ → F.covForm z.1 ψ = 0 → ψ = 0) ∧
      (∀ p, F.divergence z.2 p + ∑ i, ⁅z.1 p i, z.2 p i⁆ = 0) ∧ z.2 ≠ 0})
    fun z ⟨ha, hb, hirr, hco, h0⟩ => ⟨ha, hb, by
      by_contra! hS
      exact h0 (key _ _ ha hb hirr hco hS)⟩
  refine ⟨𝓣, h𝓣, fun S hS => (h𝓣s hS).1, fun a b ha hb hirr hco hT => by_contra fun h0 => ?_⟩
  obtain ⟨S, hS, hS0⟩ := h (a, b) ⟨ha, hb, hirr, hco, h0⟩
  exact hS0 (hT S hS)

end FurtherProofs.InstantonKnot.Official
