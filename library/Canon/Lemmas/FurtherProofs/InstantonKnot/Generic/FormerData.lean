/-
Cylindrical families and sliced data for a changed metric, in the frames of the given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedData

/-!
# Cylindrical families in the former frames

The metric of a four-manifold with ends is changed before the start of the ends.  A family of
equations in the frames of the new metric is one in the given frames.  It is cylindrical again, and
its terms along the slices of products stay so.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsProductSystem.of_stretch`: products.
* `FurtherProofs.InstantonKnot.Family.IsCylindrical.exists_former`: **the family in the given
  frames**.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A metric which is given in the frames of another one. -/
theorem MetricFrame.stretch_stretch {n : ℕ} {T : MetricFrame I M n} {G G₂ : T.Stretch}
    {G₁ : (T.stretch G).Stretch} (h : ∀ x, G₂.toFun x = G₁.toFun x * G.toFun x) :
    (T.stretch G).stretch G₁ = T.stretch G₂ := by
  have h1 : ((T.stretch G).stretch G₁).frame = (T.stretch G₂).frame := funext₂ fun i x => by
    show ∑ l, G₁.toFun x i l • ∑ j, G.toFun x l j • T.frame j x = ∑ j, G₂.toFun x i j • T.frame j x
    rw [h, sum_mul_smul]
  unfold MetricFrame.stretch at h1 ⊢
  congr 1

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {G G₂ : T.Stretch}
  {G₁ : (T.stretch G).Stretch} [FiniteDimensional ℝ E]

/-- **Terms along the slices** in the given frames. -/
theorem QuaternionBundle.IsSliced.of_stretch {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N : η → Set M}
    {Q : (M → FormSpace) → M → FormSpace} (h : (F.stretch G).IsSliced Ω t N Q) :
    F.IsSliced Ω t N fun A => Q (G.components A) := by
  have h1 {A : M → FormSpace} := (F.isConnection_components G (A := A)).2
  refine ⟨fun hA hx => h.eq_zero (h1 hA) hx, fun k A B x hA hB hx hAB =>
    h.eq_of_slice k (h1 hA) (h1 hB) hx fun y hy hyt => ?_⟩
  rw [← G.componentMap_apply, ← G.componentMap_apply, hAB y hy hyt]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {hG : ∀ x, 0 < W.time x → G.toFun x = 1}

/-- **Products** in the given frames. -/
theorem QuaternionBundle.Ends.IsProductSystem.of_stretch {R : ℝ} {η : Type*} {Ω : Set M}
    {t : η → M → ℝ} {N' : η → Set M} {J' : η → Set ℝ}
    (h : (W.stretch le_rfl hG).IsProductSystem G₁ 0 R Ω t N' J')
    (hG₂ : ∀ x, G₂.toFun x = G₁.toFun x * G.toFun x) : W.IsProductSystem G₂ 0 R Ω t N' J' := by
  have h0 (x : M) : (W.stretch le_rfl hG).time x = W.time x := sub_zero _
  refine ⟨MetricFrame.stretch_stretch hG₂ ▸ h.toIsProductSystem, fun {x} hx => ?_, fun {x} hx hx' =>
    h.mem ((h0 x).symm ▸ hx) ((h0 x).symm ▸ hx'), fun k => ?_⟩
  · rw [hG₂, h.eq_one ((h0 x).symm ▸ hx), hG x hx, mul_one]
  · obtain ⟨j, c, h1, h2⟩ := h.exists_eq k
    have h3 (x : M) : x ∈ N' j ↔ x ∈ (W.endAt k).map.target ∧ 0 < W.time x := by
      rw [h1, W.target_stretch le_rfl hG]
      exact ⟨fun h => h.1, fun h => ⟨h, (h0 x).symm ▸ h.2⟩⟩
    refine ⟨j, c, Set.ext h3, fun x hx => (h2 x hx).trans (congrArg (· + c) ?_)⟩
    have h4 := time_eq ((W.target_stretch le_rfl hG k).superset ((h3 x).1 hx))
    rw [h0, time_eq ((h3 x).1 hx).1] at h4
    have h5 := congrArg (ε k * ·) h4
    simpa only [← mul_assoc, W.sign_mul_self, one_mul] using h5.symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- **The family in the given frames** is cylindrical if its metrics are positive. -/
theorem Family.IsCylindrical.exists_former {P : Family (F.stretch G) Λ}
    (hP : P.IsCylindrical (W.stretch le_rfl hG))
    (hd : ∀ l x, ((P.metric l).toFun x * G.toFun x).PosDef) :
    ∃ P' : Family F Λ, P'.IsCylindrical W ∧
      (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
        ∀ l A, P'.term l A = P.term l (G.components A) := by
  obtain ⟨P', -, h1, h2, h3, -, h4⟩ := P.exists_former (W.isEndSystem.isCompact_le 0)
    fun x hx => hG x (not_le.1 hx)
  obtain ⟨R, hR⟩ := hP.isAdapted
  obtain ⟨R', h5, h6⟩ := hP.exists_isLocalOver
  have h0 : (W.stretch le_rfl hG).time = W.time := funext fun x => sub_zero _
  rw [h0] at h5 h6
  refine ⟨P', ⟨fun l x => h1 l x ▸ hd l x, ⟨max R 0, fun k A hA t y ht => ?_⟩, R', (h4 _).1 h5,
    (h4 _).2 h6⟩, h1, h2⟩
  obtain ⟨ht1, ht2⟩ := max_lt_iff.1 (show max R 0 < ε k * t from ht)
  have h7 := hR k _ ((F.isConnection_components G).2 hA) t y ht1
  rw [W.slice_stretch le_rfl hG A ht2, mul_zero, add_zero] at h7
  rw [h3]
  refine Eq.trans (congrArg (P.fixedTerm.toFun (G.components A)) ?_) h7
  show _ = (W.endAt k).map (t + ε k * 0, y)
  rw [mul_zero, add_zero]
  rfl

end FurtherProofs.InstantonKnot
