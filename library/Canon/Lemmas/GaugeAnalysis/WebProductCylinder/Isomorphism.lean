/-
Isomorphisms of marked connections, constant in time.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Marked

/-!
# Isomorphisms constant in time

An isomorphism of marked connections of a three-dimensional bifold is, constant in time, one of the
marked connections constant in time on the product with the line.

## Main results

* `GaugeAnalysis.WebProductCylinder.isIso_marked`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- An isomorphism of lifts, constant in time. -/
theorem isCompatible_spin {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}
    (h : L.IsCompatible L' (U \ (S ∪ w)) τ) :
    (spin L).IsCompatible (spin L') ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M))
      fun q z => τ q.2 (spaceProj z) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have hm : ∀ {p : ℝ × M}, p ∈ ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M)) →
      p.2 ∈ U \ (S ∪ w) := fun hp =>
    ⟨hp.1.2, fun h => hp.2 (h.imp (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, h⟩)⟩
  refine ⟨fun P Q z z' => u (under P) (under Q) (spaceProj z) (spaceProj z'), ?_, ?_, ?_⟩
  · rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', q, hq, rfl⟩ z hz z' hz' e hR
    beta_reduce
    rw [under_piece, under_piece]
    exact h1 p hp q hq _ hz.2 _ hz'.2 (congrArg Prod.snd e) (hm hR)
  · rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o₁, p', hp', rfl⟩ _ ⟨o₂, q, hq, rfl⟩ _ ⟨o₃, q', hq', rfl⟩ x hx x' hx'
      y hy y' hy' e e' e'' hR
    have := h2 p hp p' hp' q hq q' hq' _ hx.2 _ hx'.2 _ hy.2 _ hy'.2 (congrArg Prod.snd e)
      (congrArg Prod.snd e') (congrArg Prod.snd e'') (hm hR)
    simpa [spin] using this
  · rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', q, hq, rfl⟩ V ψ hl r hr
    obtain ⟨⟨hrV, hrp⟩, hrq, -⟩ := hr
    obtain ⟨J, W, hJ, hW, hrJ, hrW, hbox⟩ := exists_box hl hrV
    have hls := isLift_slice hl (r 0)
    set φ := fun y => spaceProj (ψ (joinTime (r 0) y)) with hφ
    have e : (fun z => u p q (spaceProj z) (spaceProj (ψ z))) =ᶠ[𝓝 r]
        fun z => u p q (spaceProj z) (φ (spaceProj z)) := by
      filter_upwards [(hJ.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hrJ,
        (hW.preimage spaceProj.continuous).mem_nhds hrW] with z hz hz'
      have h := (hbox _ hz _ hz').2
      rw [joinTime_spaceProj] at h
      have h' := congrArg spaceProj h
      rw [spaceProj_joinTime] at h'
      exact congrArg _ h'
    have ho : IsOpen {y | y ∈ {y | joinTime (r 0) y ∈ V} ∩ p.2 ∧ φ y ∈ q.2} :=
      (hls.2.2.2.1.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hls.1.inter (L.isOpen_piece p hp).1) (L'.isOpen_piece q hq).1
    have hmem : spaceProj r ∈ {y | y ∈ {y | joinTime (r 0) y ∈ V} ∩ p.2 ∧ φ y ∈ q.2} := by
      simp only [mem_ofPred_eq, mem_inter_iff, hφ, joinTime_spaceProj]
      exact ⟨⟨hrV, hrp.2⟩, hrq.2⟩
    have hc : ContinuousAt (fun y => u p q y (φ y)) (spaceProj r) :=
      ((h3 p hp q hq _ φ hls).mono fun y hy => ⟨hy.1, hy.2,
        ((L.isOpen_piece p hp).2 y hy.1.2).2⟩).continuousAt (ho.mem_nhds hmem)
    beta_reduce
    simp only [under_piece]
    exact ((hc.comp spaceProj.continuous.continuousAt).congr e.symm).continuousWithinAt

/-- **An isomorphism of marked connections, constant in time.** -/
theorem isIso_marked {c c' : MarkedConnection A U w} (h : c.IsIso c' τ) :
    (marked c).IsIso (marked c') fun q z => τ q.2 (spaceProj z) := by
  refine ⟨⟨fun q => (h.1.1 q.2).comp spaceProj.contDiff.contDiffOn fun z hz => hz.2,
    fun q z hz => h.1.2.1 q.2 _ hz.2, fun p q z z' hz hz' e => h.1.2.2 p.2 q.2 _ _
      (isRegularPoint_snd hz) (isRegularPoint_snd hz') (congrArg Prod.snd e)⟩,
    fun q z hz μ => ?_, isCompatible_spin h.2.2⟩
  have hd : DifferentiableAt ℝ (τ q.2) (spaceProj z) :=
    ((h.1.1 q.2).contDiffAt ((A.isOpen_domain q.2).mem_nhds hz.2)).differentiableAt (by simp)
  obtain ⟨a0, as⟩ := form_apply c.form hz.1
  obtain ⟨b0, bs⟩ := form_apply c'.form hz.1
  obtain ⟨d0, ds⟩ := pderiv_spaceProj hd
  change form c'.form q z μ * τ q.2 (spaceProj z) = τ q.2 (spaceProj z) * form c.form q z μ -
    pderiv μ (fun y => τ q.2 (spaceProj y)) z
  cases μ using Fin.cases with
  | zero => rw [a0, b0, d0, zero_mul, mul_zero, sub_zero]
  | succ k => rw [as, bs, ds]; exact h.2.1 q.2 _ hz.2 k

end GaugeAnalysis.WebProductCylinder

end
