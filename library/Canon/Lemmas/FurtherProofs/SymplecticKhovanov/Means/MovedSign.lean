/-
The sign of conditions on the fields along a disc that is moved in time.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Moved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules

/-!
# The sign at a translated disc

A coherent system of orientations does not see the origin of time.  So conditions on the fields
along a disc have the same sign as the moved conditions along the translated disc.

## Main results

* `SeidelSmith.HasFieldSign.translate`: the sign of moved conditions.
* `SeidelSmith.HasFieldSign.translate_slopes`: the same for the derivatives of two means.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

variable {d k l n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of a mean at a translated disc is that of the moved mean. -/
theorem MeanCondition.slope_moved_translate (h : MeanCondition d X k) (b c : ℝ)
    (w : C(closedBall (0 : ℂ) 1, X)) (v : ℝ × ℝ → Fin d → ℂ) :
    (h.moved b).slope (stripForm (translate c w)) v =
      (h.moved (b + c)).slope (stripForm w) fun q => v (q.1, q.2 - c) := by
  rw [slope_moved, slope_moved]
  refine h.slope_congr (fun q hq => ?_) fun q _ => ?_
  · rw [Continuation.stripForm_translate c w (p := q + (0, b))
      ⟨by simpa using Ioo_subset_Icc_self (h.support_subset hq).1, mem_univ _⟩]
    simp [Prod.add_def, add_assoc]
  · simp [Prod.add_def, ← add_assoc]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {w : C(closedBall (0 : ℂ) 1, X)} (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
  (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
include hp hp' hα hβ hT hJ hF hw

/-- **The sign of moved conditions** at the translated disc. -/
theorem HasFieldSign.translate {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w Λ ε) (c : ℝ) :
    HasFieldSign o J φ (translate c w) (fun v => Λ fun q => v (q.1, q.2 - c)) ε := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hw' := translate_mem_moduliSpace hw c
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw'.2.1 hw'.2.2.2
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hΛ, rfl⟩ := h
  set r' := Transverse.chartRep Φ J (CR.rep ξ)
  have hr' : r'.IsSmoothlyOver φ :=
    Orientation.isSmoothlyOver_of_isOver (hS.isOver_chartRep hc hw' hξ)
  have hlin' : r'.IsLinearization J := hS.isLinearization_chartRep hc hw' hξ
  have hmm : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - -c) := fun q hq => by
    refine (hξ.2 q hq).symm.trans ((Continuation.stripForm_translate c w hq).trans ?_)
    rw [hmap (q.1, q.2 - -c) ⟨hq.1, mem_univ _⟩, sub_neg_eq_add]
  have hmm' : ∀ q ∈ HeegaardFloer.strip, r.map q = r'.map (q.1, q.2 - - -c) := fun q hq => by
    refine Eq.trans ?_ (hmm (q.1, q.2 - - -c) ⟨hq.1, mem_univ _⟩).symm
    simp
  have hψ : (fun j => r.reframe r' (-c) (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → ℝ × ℝ → Fin d → ℂ) := funext fun j => j.elim0
  have key : o.sign φ J r' ⟨0, n, fun j => r.reframe r' (-c) (Fin.elim0 j),
      fun v => Q (r'.reframe r (- -c) v), 0⟩ = o.sign φ J r ⟨0, n, Fin.elim0, Q, 0⟩ :=
    o.sign_reframe φ J r (r', -c) _ hm hr.1 hr'.1 hmm
      (fun ξ hξ => Orientation.operator_reframe hr hr' hmm hJ.1 hlin hlin' hξ) hb
  rw [hψ] at key
  have hF := Orientation.isFraming_transport hr hr' hmm hJ.1 hlin hlin' hb
  refine ⟨hm, r', fun v => Q (r'.reframe r (- -c) v), A, hr', fun q hq => (hξ.2 q hq).symm, hlin',
    hψ ▸ hF, fun v hv h0 => ?_, congrArg (· * (SignType.sign A.det : ℤ)) key⟩
  refine Eq.trans (congrArg Λ (funext fun q => ?_))
    (hΛ _ (Orientation.reframe_mem_stripSections hr' hr hmm' hv) (funext fun q => ?_))
  · by_cases hq : q ∈ HeegaardFloer.strip
    · have := DFunLike.congr_fun (hr.1.2.1 q hq).1 (r'.frame (q.1, q.2 - c) (v (q.1, q.2 - c)))
      simpa [StripRep.reframe] using this.symm
    · have hq' : (q.1, q.2 - c) ∉ HeegaardFloer.strip := fun h => hq ⟨h.1, mem_univ _⟩
      simp [StripRep.reframe, hv.1.1 _ hq']
  · by_cases hq : q ∈ HeegaardFloer.strip
    · rw [Orientation.operator_reframe hr' hr hmm' hJ.1 hlin' hlin hv q hq]
      simp [StripRep.reframe, h0]
    · simp [StripRep.operator, hq]

/-- **The sign of two means** at the translated disc. -/
theorem HasFieldSign.translate_slopes {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l}
    {b₁ b₂ c : ℝ} {ε : ℤ} (h : HasFieldSign o J φ w (fun v =>
      Fin.append ((h₁.moved (b₁ + c)).slope (stripForm w) v)
        ((h₂.moved (b₂ + c)).slope (stripForm w) v)) ε) :
    HasFieldSign o J φ (FloerAnalysis.translate c w) (fun v =>
      Fin.append ((h₁.moved b₁).slope (stripForm (FloerAnalysis.translate c w)) v)
        ((h₂.moved b₂).slope (stripForm (FloerAnalysis.translate c w)) v)) ε := by
  simp only [MeanCondition.slope_moved_translate]
  exact h.translate hp hp' hα hβ hT hJ hF hw c

end SeidelSmith
