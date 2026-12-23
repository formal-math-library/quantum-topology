/-
Rules for the sign of linear conditions on the fields along a holomorphic disc.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LocalSign

/-!
# Rules for the sign of conditions

The sign of conditions on the fields along a holomorphic disc depends on their values on the kernel
of the linearised equation alone, which may be taken in a chart family around the disc.  Conditions
with a sign other than zero are coordinates of the kernel, and a matrix changes the sign by that of
its determinant.

## Main results

* `SeidelSmith.HasFieldSign.mulVec`: conditions after a matrix.
* `SeidelSmith.HasFieldSign.congr`: conditions that agree on the kernel.
* `SeidelSmith.HasFieldSign.bijective`: coordinates of the kernel.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {w : C(closedBall (0 : ℂ) 1, X)}

/-- The sign of conditions after a matrix. -/
theorem HasFieldSign.mulVec {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w Λ ε) (B : Matrix (Fin n) (Fin n) ℝ) :
    HasFieldSign o J φ w (fun v => B.mulVec (Λ v)) ((SignType.sign B.det : ℤ) * ε) := by
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hΛ, rfl⟩ := h
  refine ⟨hm, r, Q, B * A, hr, hmap, hlin, hb, fun v hv h0 =>
    (congrArg B.mulVec (hΛ v hv h0)).trans (Matrix.mulVec_mulVec _ _ _), ?_⟩
  rw [Matrix.det_mul, sign_mul, SignType.coe_mul]
  ring

/-- A section in the kernel of the linearised equation in one frame gives the same field as one in
the kernel in another frame. -/
theorem exists_frame_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r r' : StripRep d X}
    (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r.map q = r'.map q) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J) {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d)
    (h0 : r.operator J v = 0) :
    ∃ v' ∈ stripSections d, r'.operator J v' = 0 ∧
      (fun q => r'.frame q (v' q)) = fun q => r.frame q (v q) := by
  have hm' : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - -0) := fun q hq => by
    rw [neg_zero, sub_zero, hm q hq]
  refine ⟨_, Orientation.reframe_mem_stripSections hr hr' hm' hv, ?_, frame_reframe hr'.1 r hv⟩
  funext q
  by_cases hq : q ∈ HeegaardFloer.strip
  · rw [Orientation.operator_reframe hr hr' hm' hJ hl hl' hv q hq]
    simp [StripRep.reframe, h0]
  · simp [StripRep.operator, hq]

section Rules

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ} {ξ : StripSections d p}
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hS : IsOrbitSetting p F J T φ) (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
  (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hξ : IsSectionOf Φ ρ ξ w)
include hT hJ hS hc hw hξ

/-- The fields of the kernel in a frame along the disc are those of the kernel in a chart family. -/
theorem exists_section_eq_frame {r : StripRep d X} (hr : r.IsSmoothlyOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r.map q = stripForm w q) (hl : r.IsLinearization J)
    {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (h0 : r.operator J v = 0) :
    ∃ ζ : StripSections d p, linearisation Φ J ξ ζ = 0 ∧
      (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q)) = fun q => r.frame q (v q) := by
  have hr' := hS.isOver_chartRep hc hw hξ
  obtain ⟨v', hv', h0', h⟩ := exists_frame_eq hS.isPath hr
    (Orientation.isSmoothlyOver_of_isOver hr') (fun q hq => (hm q hq).trans (hξ.2 q hq)) hl
    (hS.isLinearization_chartRep hc hw hξ) hv h0
  have hR := hS.straight.toIsTamedJoining.realises (p := p) hS.two_lt hS.ne_top hS.extendsLocally
    hr'
  refine ⟨Orientation.sectionEmb (p := p) hS.ne_top ⟨v', hv'⟩, ?_, ?_⟩
  · rw [← hT.fderiv_equation hJ hS.two_lt hS.ne_top hc hξ, hS.straight.fderiv_eq hS.two_lt hS.ne_top
      hc hw.2.1 (hS.isDecayingSection hc hw hξ) hξ.2]
    exact (hR.comm ⟨v', hv'⟩).trans ((congrArg _ (Subtype.ext ((congrFun
      (Orientation.fieldOperator_familyLead_const _ J) v').trans h0'))).trans (map_zero _))
  · rw [Orientation.rep_sectionEmb, ← h]
    rfl

/-- The fields of the kernel in a chart family are those of the kernel in a frame along the disc. -/
theorem exists_frame_eq_section {r : StripRep d X} (hr : r.IsSmoothlyOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r.map q = stripForm w q) (hl : r.IsLinearization J)
    {ζ : StripSections d p} (h0 : linearisation Φ J ξ ζ = 0) :
    ∃ v ∈ stripSections d, r.operator J v = 0 ∧
      (fun q => r.frame q (v q)) = fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q) := by
  rw [← hT.fderiv_equation hJ hS.two_lt hS.ne_top hc hξ] at h0
  obtain ⟨hv, h0⟩ := FarFloer.Signs.kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight hc hw.2.1 (hS.isDecayingSection hc hw hξ) hξ.2 h0
  rw [Orientation.fieldOperator_familyLead_const] at h0
  exact exists_frame_eq hS.isPath
    (Orientation.isSmoothlyOver_of_isOver (hS.isOver_chartRep hc hw hξ)) hr
    (fun q hq => (hξ.2 q hq).symm.trans (hm q hq).symm) (hS.isLinearization_chartRep hc hw hξ) hl
    hv h0

/-- **Conditions that agree on the kernel** have one sign. -/
theorem HasFieldSign.congr {Λ Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w Λ ε) (hΛ : ∀ v : StripSections d p, linearisation Φ J ξ v = 0 →
      Λ' (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) =
        Λ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) :
    HasFieldSign o J φ w Λ' ε := by
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hA, rfl⟩ := h
  refine ⟨hm, r, Q, A, hr, hmap, hlin, hb, fun v hv h0 => ?_, rfl⟩
  obtain ⟨ζ, hζ, he⟩ := exists_section_eq_frame hT hJ hS hc hw hξ hr hmap hlin hv h0
  rw [← hA v hv h0, ← he, hΛ ζ hζ]

/-- **Conditions with a sign other than zero** are coordinates of the kernel. -/
theorem HasFieldSign.bijective {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w Λ ε) (hε : ε ≠ 0) :
    Function.Bijective fun v : (linearisation Φ J ξ).ker =>
      Λ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v.1 q) := by
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hA, rfl⟩ := h
  have hdet : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2
    (isUnit_iff_ne_zero.2 fun h0 => hε (by simp [h0]))
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 hb
  refine ⟨fun v v' hv => ?_, fun z => ?_⟩
  · obtain ⟨k, hk, h0, he⟩ := exists_frame_eq_section hT hJ hS hc hw hξ hr hmap hlin v.2
    obtain ⟨k', hk', h0', he'⟩ := exists_frame_eq_section hT hJ hS hc hw hξ hr hmap hlin v'.2
    have hQ : Q k = Q k' := Matrix.mulVec_injective_of_isUnit hdet (by
      rw [← hA k hk h0, ← hA k' hk' h0', he, he']
      exact hv)
    have hkk : k = k' := congrArg Prod.fst ((hsol 0 (Orientation.targetSubmodule d).zero_mem
      (Q k)).unique (y₁ := (k, 0)) (y₂ := (k', 0)) ⟨hk, by simp [Border.extend, h0]⟩
      ⟨hk', by simp [Border.extend, h0', hQ]⟩)
    rw [← hkk, he] at he'
    refine Subtype.ext (sub_eq_zero.1 (Orientation.eq_zero_of_rep (funext fun q => ?_)))
    rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    by_cases hq : q ∈ HeegaardFloer.strip
    · have h₁ := ((hS.isOver_chartRep hc hw hξ).2.1 q hq).2
      exact (DFunLike.congr_fun h₁ (CR.rep v.1 q)).symm.trans ((congrArg _ (congrFun he' q)).trans
        (DFunLike.congr_fun h₁ (CR.rep v'.1 q)))
    · rw [CR.rep_of_notMem _ hq, CR.rep_of_notMem _ hq]
  · obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hdet) z
    obtain ⟨⟨k, x⟩, hk, he⟩ := (hsol 0 (Orientation.targetSubmodule d).zero_mem y).exists
    have h0 : r.operator J k = 0 := by simpa [Border.extend] using congrArg Prod.fst he
    have hQ : Q k = y := by simpa [Border.extend] using congrArg Prod.snd he
    obtain ⟨ζ, hζ, he'⟩ := exists_section_eq_frame hT hJ hS hc hw hξ hr hmap hlin hk h0
    exact ⟨⟨ζ, hζ⟩, by rw [← hy, ← hQ, ← hA k hk h0, ← he']⟩

end Rules

end SeidelSmith
