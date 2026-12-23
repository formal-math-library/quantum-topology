/-
The linearised equation at a disc of a crossed section, in the manifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ChangedFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrthonormalPotential

/-!
# Linearised equations at discs of a crossed section

The linearised equation at a disc of a crossed section can be written in the manifold in the frame
made of a frame in the section and the normal frame.  It extends the linearised equation in the
section.

## Main results

* `SeidelSmith.IsCrossedSection.exists_isLift`
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] [T2Space X] {c : Fin n → ℝ}
  {j : C(Z, X)} {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}

/-- **The linearised equation at a disc of a crossed section** extends, in the frame made of a frame
in the section and the normal frame, that in the section. -/
theorem IsCrossedSection.exists_isLift (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    (hT : IsStraightPair (d := m) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {x y : ↥(Aα ∩ Aβ)}
    {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) {r : StripRep d Z} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl : r.IsLinearization J') :
    ∃ r' : StripRep m X, IsLift e c j N J' J r r' ∧
      r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧ r'.IsLinearization J ∧
      r'.coframe = (crossedRep e c j N r).coframe ∧
      ∀ p ∈ strip, ∀ v, r'.potential p (e.inl v) = e.inl (r.potential p v) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨-, hw, hφ, hol⟩ := h.comp_mem_moduliSpace hJ.1 hu
  have hd : IsDiscBetween Tα Tβ J (h.point x) (h.point y) (j.comp u) :=
    ⟨(h.point x).2, (h.point y).2, hw, hol⟩
  obtain ⟨Φ, Ψ, V', W, ρ, R, hΦ, ξ, hsec⟩ := hT.exists_sectionChart hJ 4 hd.left_mem hd.right_mem
    hd.isWhitneyDisk hd.isHolomorphicDisk
  obtain ⟨hr₀, -⟩ := hT.linearisation_eq hJ hp hp' hd hΦ hsec
  obtain ⟨hm₀, hl₀⟩ := hT.isLinearization_section hJ hp hp' hd hΦ hsec
  set r₀ := Transverse.chartRep Φ J (CR.rep ξ)
  rw [show (Quot.mk _ ⟨j.comp u, hd.isWhitneyDisk⟩ : WhitneyClass Tα Tβ (h.point x : X)
    (h.point y)) = crossedClass h.mapsTo_fst h.mapsTo_snd φ from hφ] at hr₀
  have hR := h.isOver_crossedRep hr
  have hmR : ∀ p ∈ strip, (crossedRep e c j N r).map p = r₀.map p := fun p hp => by
    rw [hm₀ p hp]
    exact (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j u _).symm
  set R' := changedRep r₀ (crossedRep e c j N r) J
  have hR' : R'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) :=
    isOver_changedRep (x := h.point x) (y := h.point y) hr₀ hR hmR hJ.1
  have hl' : R'.IsLinearization J :=
    isLinearization_changedRep (x := h.point x) (y := h.point y) hr₀ hR hmR hl₀
  have h1 : ∀ p ∈ strip, ∀ v, R'.potential p (e.inl v) = e.inl (r.potential p v) :=
    fun p hp v => h.potential_inl hJ.1 hu hr hR' rfl rfl hmap hl' hl hp v
  refine ⟨R', ⟨rfl, rfl, fun v hv => ?_⟩, hR', hl', rfl, h1⟩
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
  exact fieldOperator_comp e.inl (fun p hp z => by
    rw [show lead R' J p = _ from h.lead_crossedRep r hp, blockMap_inl])
    (fun p hp z => (h1 p hp z).symm) hv

end SeidelSmith
