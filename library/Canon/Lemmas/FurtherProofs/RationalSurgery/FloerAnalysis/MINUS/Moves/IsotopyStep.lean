/-
A short step keeps the minus complex when band quadruples compare minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Step
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TriangleEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid

/-!
# A short step and the minus complex

The band quadruple of a short step compares the minus complexes of its first two pairs as soon
as the ranks of their hat complexes do not grow backwards, and they do not, since a short step
keeps the hat complexes.  So one quadruple suffices: its sheared reverse is already used for the
hat complexes.

## Main definitions

* `FloerAnalysis.MinusMoves.HasMinusBandModels`: what is taken of a band quadruple.

## Main results

* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_step`: a short step.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusMoves
open FurtherProofs.RationalSurgery
open Isotopy

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- Band models with a small third wave have the properties of a slide model for a top generator
through which, for generic paths and families, the triangles make the minus complexes of the
first two pairs equivalent when both are valid, the paths are good and the ranks of the hat
complexes do not grow backwards. -/
def HasMinusBandModels : Prop :=
  ∀ (P : DoublyPointed) (Q : Set P.D.Surface) (G : Fin P.D.d → ℝ × ℝ → P.D.Surface) (r φ η₀ : ℝ),
    0 < r → r < 1 → 0 < η₀ → Real.sin φ ≠ 0 → P.z ∉ circleSet P.D.lower →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel P.D (({P.z} : Finset P.D.Surface) : Set P.D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∃ (η : ℝ) (hη : η ∈ Ioo 0 η₀), ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ {P.z} O θ θ' θ'' ∧
          ((DoublyPointed.ofPair (bandQuadruple (h η hη)) P.m P.k_eq_one P.z 0 1
              (by decide)).IsValid →
            (DoublyPointed.ofPair (bandQuadruple (h η hη)) P.m P.k_eq_one P.z 0 2
              (by decide)).IsValid →
            HasTriangleEquivalence Good (M := bandQuadruple (h η hη)) P.k_eq_one P.m P.z Δ θ)

variable {Good}

/-- Doubly pointed diagrams on one surface with the same circles, as point sets, are valid
together. -/
theorem isValid_of_range_eq {P : DoublyPointed} {a c a' c' : Fin P.D.d → Circle → P.D.Surface}
    {ha : IsDiagramFamily P.D a} {hc : IsDiagramFamily P.D c}
    {hx : HeegaardFloer.CurveFamily.Crosses a c} {ha' : IsDiagramFamily P.D a'}
    {hc' : IsDiagramFamily P.D c'} {hx' : HeegaardFloer.CurveFamily.Crosses a' c'}
    (hA : range (range ∘ a') = range (range ∘ a)) (hC : range (range ∘ c') = range (range ∘ c))
    (hP : DoublyPointed.IsValid ⟨withCircles ha hc hx, P.m, P.k_eq_one, P.z⟩) :
    DoublyPointed.IsValid ⟨withCircles ha' hc' hx', P.m, P.k_eq_one, P.z⟩ := by
  have hrefl := BP.isPointedDiffeomorphism_refl (withCircles ha hc hx)
  exact hP.of_isMove (Or.inl ⟨_, ⟨hrefl.1, hrefl.2.1.trans hA.symm, hrefl.2.2.1.trans hC.symm,
    hrefl.2.2.2⟩, by simp⟩)

/-- **A short step keeps the minus complex.** -/
theorem areEquivalentForGoodPaths_of_step
    (hgeneric : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
      A.HoldsForGenericPath (Good P A))
    (hgradings : ∀ P : DoublyPointed, P.IsValid → ∃ M L, P.IsRelativeGrading M L)
    (hbiholomorphism : ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
      range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
      range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper) →
      e (P.D.w P.m) = Q.D.w Q.m → e P.z = Q.z → P.IsValid → Q.IsValid →
      P.AreEquivalentForGoodPaths Good Q)
    (I : StepInputs) (hmodels : HasMinusBandModels Good)
    (P : DoublyPointed) (Q : Set P.D.Surface) (c c' : Fin P.D.d → Circle → P.D.Surface)
    (hc : IsDiagramFamily P.D c) (hc' : IsDiagramFamily P.D c')
    (hx : CurveFamily.Crosses P.D.lower c) (hx' : CurveFamily.Crosses P.D.lower c')
    (G : Fin P.D.d → ℝ × ℝ → P.D.Surface) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range P.D.w) Q P.D.lower c)
    (hG : IsBandFamily (range P.D.w ∪ {P.z} ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet P.D.lower)
    (hz : P.z ∉ circleSet P.D.lower)
    (hv : DoublyPointed.IsValid
      ⟨withCircles (isDiagramFamily_lower P.D) hc hx, P.m, P.k_eq_one, P.z⟩)
    (hv' : DoublyPointed.IsValid
      ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', P.m, P.k_eq_one, P.z⟩) :
    DoublyPointed.AreEquivalentForGoodPaths Good
      ⟨withCircles (isDiagramFamily_lower P.D) hc hx, P.m, P.k_eq_one, P.z⟩
      ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', P.m, P.k_eq_one, P.z⟩ := by
  classical
  have hG' : IsBandFamily (range P.D.w ∪ ↑({P.z} : Finset P.D.Surface) ∪ Q) G := by
    simpa using hG
  have hzs : ∀ p ∈ ({P.z} : Finset P.D.Surface), p ∉ circleSet P.D.lower := fun p hp => by
    rwa [Finset.mem_singleton.1 hp]
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG' h0
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) h1 hoff
  obtain ⟨η, hη, hmodel⟩ :=
    hmodels P Q G (1 / 4) φ η₀ (by norm_num) (by norm_num) hη₀ hφ hz hb
  set h := hb η hη
  set M : MultiDiagram 4 := bandQuadruple h with hM
  obtain ⟨Δ⟩ := I.nonempty_data M
  obtain ⟨O, θ, θ', θ'', hq, hfacts⟩ := hmodel Δ
  have e0 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 0)) = range (range ∘ c) :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c i)
      rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0])
  have e1 : range (range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 1)) = range (range ∘ c') :=
    congrArg range (funext fun i => by
      show range (bandCurve G _ i) = range (c' i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
      simp [wave])
  -- the two pairs are the two ends
  have v0 : (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 1 (by decide)).IsValid :=
    isValid_of_range_eq (ha' := isDiagramFamily_lower P.D) (hc' := h.isDiagramFamily 0)
      (hx' := h.crosses 0) rfl e0 hv
  have v1 : (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 2 (by decide)).IsValid :=
    isValid_of_range_eq (ha' := isDiagramFamily_lower P.D) (hc' := h.isDiagramFamily 1)
      (hx' := h.crosses 1) rfl e1 hv'
  have E0 : DoublyPointed.AreEquivalentForGoodPaths Good
      ⟨withCircles (isDiagramFamily_lower P.D) hc hx, P.m, P.k_eq_one, P.z⟩
      (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 1 (by decide)) :=
    hbiholomorphism _ _ (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞) rfl e0.symm rfl rfl hv v0
  have E1 : DoublyPointed.AreEquivalentForGoodPaths Good
      ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', P.m, P.k_eq_one, P.z⟩
      (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 2 (by decide)) :=
    hbiholomorphism _ _ (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞) rfl e1.symm rfl rfl hv' v1
  -- the hat complexes of the two pairs are equivalent
  have hfar : ∀ (a : Fin P.D.d → Circle → P.D.Surface) (ha : IsDiagramFamily P.D a)
      (hxa : CurveFamily.Crosses P.D.lower a),
      DoublyPointed.IsValid
        ⟨withCircles (isDiagramFamily_lower P.D) ha hxa, P.m, P.k_eq_one, P.z⟩ →
      ∀ p ∈ ({P.z} : Finset P.D.Surface), ∀ i, p ∉ range (P.D.lower i) ∧ p ∉ range (a i) :=
    fun a ha hxa hva p hp i => by
      obtain rfl := Finset.mem_singleton.1 hp
      exact ⟨fun hm => hva.mem_offCurves (Or.inl (mem_iUnion.2 ⟨i, hm⟩)),
        fun hm => hva.mem_offCurves (Or.inr (mem_iUnion.2 ⟨i, hm⟩))⟩
  have s0 : SameHat ⟨withCircles (isDiagramFamily_lower P.D) hc hx, {P.z}⟩
      ⟨withCircles (isDiagramFamily_lower P.D) (h.isDiagramFamily 0) (h.crosses 0), {P.z}⟩ :=
    sameHat_of_range_eq I.iso rfl e0 hv.isAdmissible (hfar c hc hx hv)
  have s1 : SameHat ⟨withCircles (isDiagramFamily_lower P.D) hc' hx', {P.z}⟩
      ⟨withCircles (isDiagramFamily_lower P.D) (h.isDiagramFamily 1) (h.crosses 1), {P.z}⟩ :=
    sameHat_of_range_eq I.iso rfl e1 hv'.isAdmissible (hfar c' hc' hx' hv')
  obtain ⟨H₁, H₂, hH₁, hH₂, hhat⟩ := ((s0.symm.trans I.iso
    ((stepInvariance_of_inputs I P.D {P.z} Q hc hc' hx hx' G hQ hwit hG' h0 h1 hoff hzs))).trans
      I.iso s1).equiv (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 2 (by decide))
  have hadm : M.IsAdmissible := isAdmissible_bandQuadruple h
  obtain ⟨J, K, hJ₁, hJ₂, hf, hR⟩ := HS.exists_quadrupleFacts_and hq
    (fun i j hij => I.square _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
    (fun u hu hv => I.triangles M Δ u hadm hu hv)
    (fun hv => M.exists_isLevelSystem hq.notMem hv) (hfacts v0 v1)
    (fun J => ∀ b : Bool, cond b (H₁ J)
      (Good (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 1 (by decide))
        (Δ.pairData 0 1 (by decide)) J))
    (fun J => ∀ b : Bool, cond b (H₂ J)
      (Good (DoublyPointed.ofPair M P.m P.k_eq_one P.z 0 2 (by decide))
        (Δ.pairData 0 2 (by decide)) J))
    ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨hgeneric _ v0 _, hH₁⟩))
    ((Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨hgeneric _ v1 _, hH₂⟩))
  have key := hR hf (HS.rankLE_of_areEquivalent (hhat _ _ (hJ₁ true) (hJ₂ true))).2
    (hJ₁ false) (hJ₂ false)
  intro A A' L L' hL hL'
  exact ((E0 A (Δ.pairData 0 1 (by decide)) L _ hL (hJ₁ false)).trans key (hgradings _ v0)).trans
    (E1 A' (Δ.pairData 0 2 (by decide)) L' _ hL' (hJ₂ false)).symm (hgradings _ v1)

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
