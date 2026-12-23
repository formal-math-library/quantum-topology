/-
The signs from spin structures are transported along families of strips.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FieldInterpolate
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.NearFrames
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Transports

/-!
# Signs from spin structures along a family of strips

A spin frame of one member of a continuous family of strips is joined to spin frames of the nearby
members by operators in gauges that a framing still frames.  So its sign is locally constant, and
the signs change along the family by the transported sign.

## Main results

* `SpinFloer.eventually_spinSign_eq`: the sign is locally constant.
* `SpinFloer.spinSign_transport`: the transported sign.
-/

open Set HeegaardFloer FloerAnalysis.Orientation SingularInstanton
open SeidelSmith (IsStraightPair)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r : ℝ → StripRep d M}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hd : 2 ≤ d)
  (hT : IsStraightPair (d := d) T₀ T₁) (hI : IsTamedPath T₀ T₁ (complexPath d M))
  (hs : IsSignSystem fun _ _ => sgn) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
  (hc : StripRep.IsContinuousFamily r (x : M) y)
include hd hT hI hs hr hc

/-- **The sign of a framing is locally constant** along a continuous family of strips. -/
theorem eventually_spinSign_eq {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {f : StripBorder d}
    (hf : f.IsFraming ((r τ₀).operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀,
      f.IsFraming ((r τ).operator (complexPath d M)) (stripSections d) (stripTargets d)
        (stripForms d) → spinSign c sgn x y (r τ) f = spinSign c sgn x y (r τ₀) f := by
  obtain ⟨k, G₀, hG₀, -⟩ := exists_isSpinFrame hI c hd (hr τ₀ hτ₀)
  have hx := hT.exists_isEndBasis hI x.2
  have hy := hT.exists_isEndBasis hI y.2
  have hg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      (hG : IsSpinFrame c (r τ) x y k G) :
      IsGaugedField (c.angle x) (shiftEnd k (c.angle y)) G (r τ).potential :=
    isGaugedField_of_isStripGauge (hr τ hτ) (hG.isStripGauge (hr τ hτ)) hI.1
      (c.isEndBasis x hx 0).isUnit (c.isEndBasis y hy k).isUnit
  obtain ⟨η, hη, hframe⟩ := exists_isFraming_gaugedPath (hr τ₀ hτ₀) hI.1
    (hT.realises_operator hI.1 hI (hr τ₀ hτ₀)) hf
  obtain ⟨δ, hδ, hpath⟩ := (hg hτ₀ hG₀).exists_gaugedPath hη
  filter_upwards [self_mem_nhdsWithin,
    hG₀.eventually_exists hT.flattened_fst hT.flattened_snd hx hy hr hc hτ₀ hδ,
    isSupContinuous_potential continuousOn_id (mapsTo_id _) hc τ₀ hτ₀ δ hδ]
    with τ hτ ⟨G, hG, hGn⟩ hB hfτ
  obtain ⟨Q, B, h, hQ0, hB0, hQ1, hB1, hclose⟩ := hpath G (r τ).potential (hg hτ hG)
    fun p hp => ⟨hGn p hp, hB p hp⟩
  have ha := c.isGeneric x
  have hb := (c.isGeneric y).shiftEnd k
  have hs' := hs.isModelSign _ _ ha hb
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf' (σ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hframe _ _ Q B h σ hσ fun p hp => by
    rw [← eqOn_gaugedLead (hr τ₀ hτ₀) (hG₀.isStripGauge (hr τ₀ hτ₀)) hp]
    exact hclose σ hσ p hp
  rw [spinSign_eq hI (hr τ hτ) hs hG hfτ, spinSign_eq hI (hr τ₀ hτ₀) hs hG₀ hf]
  exact (h.sign_congr ha hb hs' h1 (hf' 1 h1) hQ1 hB1
    (eqOn_gaugedPotential (hr τ hτ) (hG.isStripGauge (hr τ hτ)))).trans
      ((h.sign_eq ha hb hs' hf').trans (h.sign_congr ha hb hs' h0 (hf' 0 h0) hQ0 hB0
        (eqOn_gaugedPotential (hr τ₀ hτ₀) (hG₀.isStripGauge (hr τ₀ hτ₀)))).symm)

/-- **The signs change along a continuous family** of strips by the transported sign. -/
theorem spinSign_transport {f g : StripBorder d} {σ : ℤ}
    (hf : f.IsFraming ((r 0).operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hg : g.IsFraming ((r 1).operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (complexPath d M)) (stripSections d)
      (stripTargets d) (stripForms d) f g σ) :
    spinSign c sgn x y (r 1) g = σ * spinSign c sgn x y (r 0) f := by
  have hsq {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by rcases ha with rfl | rfl <;> rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key := hσ.eq_mul (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (P := fun τ b ε => b.IsFraming ((r τ).operator (complexPath d M)) (stripSections d)
      (stripTargets d) (stripForms d) ∧ spinSign c sgn x y (r τ) b = ε)
    (fun τ hτ f g a b ⟨hf, ha⟩ ⟨hg, hb⟩ => by
      rw [← hb, spinSign_mul_relSign hI (hr τ hτ) hs hd hf hg, ha, ← mul_assoc,
        hsq (ha ▸ spinSign_eq_one_or hI (hr τ hτ) hs hd hf), one_mul]
      rfl)
    (fun a b hab g hg => ?_) ⟨hf, rfl⟩ ⟨hg, rfl⟩
  · rw [key, mul_right_comm, hsq (spinSign_eq_one_or hI (hr 0 h0) hs hd hf), one_mul]
  · obtain h | h := (Icc a b).eq_empty_or_nonempty
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨τ₀, hτ₀⟩ := h
      refine ⟨spinSign c sgn x y (r τ₀) g, fun τ hτ => ⟨hg τ hτ, ?_⟩⟩
      refine isPreconnected_Icc.constant (f := fun τ => spinSign c sgn x y (r τ) g)
        (fun τ hτ => ?_) hτ hτ₀
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (f := fun _ => spinSign c sgn x y (r τ) g) ?_ rfl
      filter_upwards [(eventually_spinSign_eq hd hT hI hs hr hc (hab hτ) (hg τ hτ)).filter_mono
        (nhdsWithin_mono τ hab), self_mem_nhdsWithin] with t ht ht' using ht (hg t ht')

end SpinFloer
