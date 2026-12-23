/-
The orientation of a half turned disc in the reversed framed tori.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscTurn

/-!
# Half turned discs

A gauge of a disc read on the half turned strip is a gauge of the half turned disc in the reversed
framed tori with the shifts exchanged, and the turned potential is the potential there.  So a
system of orientations gives a half turned disc the orientation of the disc times one sign for
its two ends and the index (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isGauge_turn`: the turned gauge.
* `FloerTheory.RectangleSigns.orientationSign_turn_eq`: the sign from that of the half turn.
* `FloerTheory.RectangleSigns.exists_orientationSign_turn`: there is one.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FloerAnalysis.StripTurn (turn turn_turn turn_apply turn_mem_strip_iff contDiff_turn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The negated shift. -/
theorem shiftEnd_neg_neg (k : ℤ) (θ : Fin d → ℝ) : shiftEnd (-k) (-θ) = -shiftEnd k θ := by
  funext i
  simp only [shiftEnd, Pi.neg_apply]
  split_ifs <;> push_cast <;> ring

/-- A rotation read backwards, from the rotation at one by the angles before a shift. -/
theorem endRotation_one_sub (k : ℤ) (θ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation (shiftEnd k θ) (1 - s) =
      TR.endRotation θ 1 * TR.endRotation (-shiftEnd k θ) s := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp only [mul_apply_eq_comp, TR.endRotation_apply, shiftEnd, Pi.neg_apply, ← mul_assoc,
    ← Complex.exp_add]
  congr 1
  split_ifs
  · rw [show ((θ i + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * ((1 - s : ℝ) : ℂ) =
        (θ i : ℂ) * Complex.I * ((1 : ℝ) : ℂ) +
          ((-(θ i + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I * (s : ℂ) +
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · congr 1
    push_cast
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {k : ℤ}

/-- **The turned gauge.** -/
theorem isGauge_turn (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    IsGauge (shiftAngle (reversedTori F) (-k)) (turnRep r) y x k fun p => G (turn p) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hm : ∀ {p : ℝ × ℝ}, p ∈ strip → turn p ∈ strip := fun hp => turn_mem_strip_iff.2 hp
  have hlim : ∀ {z : X} (_ : z ∈ Tα ∩ Tβ) {σ : ℤˣ} {n : ℤ},
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => ((F.frameβ z).restrictScalars ℝ).comp
          (TR.endRotation (shiftEnd n (F.angle z)) s)) σ →
      ConvergesAtEnd (fun p => ((turnRep r).frameInChart z p).comp (G (turn p)))
        (fun s => ((F.frameα z).restrictScalars ℝ).comp
          (TR.endRotation (-shiftEnd n (F.angle z)) s)) (-σ) := fun {z} hz {σ n} h => by
    refine convergesAtEnd_congr_limit (convergesAtEnd_turn h) fun s _ => ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      endRotation_one_sub n (F.angle z) s, mul_apply_eq_comp, F.rotation z hz]
  refine ⟨hG.contDiffOn.comp contDiff_turn.contDiffOn fun _ hp => hm hp,
    fun p hp => hG.bijective _ (hm hp), fun p hp v => hG.map_smul_I _ (hm hp) v,
    fun t v => ?_, fun t v => ?_, ?_, ?_⟩
  · simpa [turn_apply, shiftAngle, reversedTori] using hG.edge_one (-t) v
  · simpa [turn_apply, shiftAngle, reversedTori] using hG.edge_zero (-t) v
  · have h := hlim hyI hG.right
    rw [← shiftEnd_neg_neg] at h
    exact h
  · have h := hlim hxI (n := 0) (σ := -1) (by rw [shiftEnd_zero]; exact hG.left)
    rw [neg_neg, shiftEnd_zero] at h
    have e : shiftEnd k (shiftEnd (-k) (-F.angle x)) = -F.angle x := by
      rw [shiftEnd_add, add_neg_cancel, shiftEnd_zero]
    show ConvergesAtEnd _ (fun s => ((F.frameα x).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd k (shiftEnd (-k) (-F.angle x))) s)) 1
    rw [e]
    exact h

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential in the turned gauge is the turned potential. -/
theorem gaugePotential_turn (hG : ContDiffOn ℝ ∞ G strip) :
    EqOn (gaugePotential (turnRep r) fun p => G (turn p)) (flipField (gaugePotential r G))
      strip := fun p hp => by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gaugePotential, flipField, fderivWithin_comp_turn hG hp,
    ContinuousLinearMap.comp_apply, add_apply, neg_apply, frame_turnRep, coframe_turnRep,
    potential_turnRep, map_add, map_neg]
  abel

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Turning and changing commute. -/
theorem changeBorder_turn (f : StripBorder d) :
    changeBorder (fun p => G (turn p)) (fun p => Ring.inverse (G (turn p))) (turnBorder f) =
      (changeBorder G (fun p => Ring.inverse (G p)) f).transport (flipOut d) (flipBack d) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  simp only [changeBorder, turnBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d))
    (funext fun j => funext fun p => ?_) (funext fun u => congrArg Q (funext fun p => ?_))
  · simp [flipOut, flipBack]
  · simp [flipBack, turn_turn]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The index of a framing gives the shift of a gauge. -/
theorem gauge_shift_index [NeZero d] (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    (b.n : ℤ) - b.m = levelSum F y - levelSum F x + 2 * k := by
  have hI := hJ.complex
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have hi := (hG.isModelFraming hI hF hr hf).index_eq (F.isGeneric x hxI)
    (isGeneric_shiftEnd k (F.isGeneric y hyI)) (hG.isPotential hr)
  change (n : ℤ) - m = _ at hi
  obtain ⟨h, hc⟩ := realises_scaled_family (r := fun _ => r) (J := fun _ : ℝ => J) (c := fun t => t)
    (g := fun _ : ℝ => (0 : ℝ)) (K := Icc (0 : ℝ) 1) hF isCompact_Icc continuousOn_const
    (fun _ _ => hJ) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr) (isContinuousFamily_const hr)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e := (realisation d).index_eq_of_continuousOn (D := scalingOperator r J)
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hc h0 h1
  rw [(realisation d).index_eq_of_isFraming (h 0 h0).1 (h 0 h0).2 (f := ⟨m, n, ψ, Q, M⟩)
      (show Border.IsFraming ⟨m, n, ψ, Q, M⟩ (scalingOperator r J 0) _ _ _ by
        rw [scalingOperator_zero]; exact hf),
    (realisation d).index_eq_of_isFraming (h 1 h1).1 (h 1 h1).2 (f := b)
      (show b.IsFraming (scalingOperator r J 1) _ _ _ by
        rw [hJ.scalingOperator_one]; exact hb)] at e
  change (n : ℤ) - m = _ at e
  rw [sum_floor_shiftEnd] at hi
  simp only [levelSum]
  omega

/-- **The orientation of a half turned disc from the sign of the half turn** between the two
crossings at the shift of the index. -/
theorem orientationSign_turn_eq [NeZero d] (hsys : IsSignSystem sgn) (hF : F.ExtendsLocally)
    {μ k : ℤ} (hkμ : levelSum F y - levelSum F x + 2 * k = μ) {c : ℤ}
    (hcs : ∀ S g, IsPotential (F.angle x) (shiftEnd k (F.angle y)) S → IsModelFraming g S →
      sgn (-shiftEnd k (F.angle y)) (-F.angle x) (flipField S)
          (g.transport (flipOut d) (flipBack d)) =
        c * sgn (F.angle x) (shiftEnd k (F.angle y)) S g)
    (hJ : IsTamedPath Tα Tβ J) (hJ' : IsTamedPath Tβ Tα (revPath J)) (hr : r.IsOver φ)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hμ : (b.n : ℤ) - b.m = μ) :
    orientationSign sgn (reversedTori F) y x (revPath J) (turnRep r) (turnBorder b) =
      c * orientationSign sgn F x y J r b := by
  have hsgn : IsModelSigns sgn := hsys.isModelSign
  obtain ⟨k', G, hG, -⟩ := exists_gauge hF hr
  obtain rfl : k' = k := by
    have := gauge_shift_index hF hJ hr hG hb
    omega
  have hI := hJ.complex
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  have hFR : (reversedTori F).ExtendsLocally := hF.symm
  have hFs : (shiftAngle (reversedTori F) (-k')).ExtendsLocally := hFR
  have hr' := isOver_turnRep hr
  have hG' := isGauge_turn hr hG
  have hop : r.operator (complexPath d X) = scalingOperator r J 0 := (scalingOperator_zero r J).symm
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, (FarFloer.Signs.turnChange d).Intertwines (scalingOperator r J t)
      (scalingOperator (turnRep r) (revPath J) t) := fun t ht =>
    intertwines_turnRep r (Scaling.scaledPath (fun _ _ => t) J) fun ξ hξ =>
      ((hJ.scaled ht).realises two_lt_four four_ne_top hF hr).mapsTo ⟨ξ, hξ⟩
  have hf₀ : f.IsFraming (scalingOperator r J 0) (stripSections d) (stripTargets d)
      (stripForms d) := hop ▸ hf
  have hb₁ : b.IsFraming (scalingOperator r J 1) (stripSections d) (stripTargets d)
      (stripForms d) := (hJ.scalingOperator_one r).symm ▸ hb
  have hσ' : TransportSign (scalingOperator (turnRep r) (revPath J)) (stripSections d)
      (stripTargets d) (stripForms d) (turnBorder f) (turnBorder b) σ :=
    (FarFloer.Signs.turnChange d).transportSign hm hf₀ hb₁ hσ
  have hf' : (turnBorder f).IsFraming ((turnRep r).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d) := by
    have := (FarFloer.Signs.turnChange d).isFraming (hm 0 (left_mem_Icc.2 zero_le_one)) hf₀
    rwa [scalingOperator_zero] at this
  rw [← orientationSign_shiftAngle hJ' hFR hr' hsys (-k') (b := turnBorder b),
    orientationSign_eq hJ' hFs hr' hsgn hG' hf' hσ', orientationSign_eq hJ hF hr hsgn hG hf hσ,
    mul_left_comm c]
  refine congrArg (σ * ·) ?_
  have hgen := isGeneric_ends (F := shiftAngle (reversedTori F) (-k')) hr' k'
  have hends : shiftEnd k' ((shiftAngle (reversedTori F) (-k')).angle x) = -F.angle x := by
    show shiftEnd k' (shiftEnd (-k') (-F.angle x)) = _
    rw [shiftEnd_add, add_neg_cancel, shiftEnd_zero]
  have hstart : (shiftAngle (reversedTori F) (-k')).angle y = -shiftEnd k' (F.angle y) :=
    shiftEnd_neg_neg k' _
  rw [gaugeSign, gaugeSign, changeBorder_turn, hends, hstart,
    ← hcs _ _ (hG.isPotential hr) (hG.isModelFraming hI hF hr hf)]
  have hS := hG'.isPotential hr'
  have hMf := hG'.isModelFraming hJ'.complex hFs hr' hf'
  rw [changeBorder_turn] at hMf
  rw [hends, hstart] at hS hgen
  exact ((hsgn _ _ hgen.1 hgen.2).congr hgen.1 hgen.2 hS
    (fun p hp => (gaugePotential_turn hG.contDiffOn hp).symm) hMf).symm

/-- **The orientation of a half turned disc**: one sign for two crossings and an index times that
of the disc. -/
theorem exists_orientationSign_turn [NeZero d] (hsys : IsSignSystem sgn) (hF : F.ExtendsLocally)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (μ : ℤ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (φ : WhitneyClass Tα Tβ x y) (r : StripRep d X)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (b : StripBorder d),
      IsTamedPath Tα Tβ J → IsTamedPath Tβ Tα (revPath J) → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      (b.n : ℤ) - b.m = μ →
      orientationSign sgn (reversedTori F) y x (revPath J) (turnRep r) (turnBorder b) =
        c * orientationSign sgn F x y J r b := by
  by_cases hk : ∃ k : ℤ, levelSum F y - levelSum F x + 2 * k = μ
  swap
  · refine ⟨1, Or.inl rfl, fun φ r J b hJ _ hr hb hμ => (hk ?_).elim⟩
    obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
    exact ⟨k, (gauge_shift_index hF hJ hr hG hb).symm.trans hμ⟩
  obtain ⟨k, hkμ⟩ := hk
  have hgx := F.isGeneric x hx
  have hgy := isGeneric_shiftEnd k (F.isGeneric y hy)
  obtain ⟨c, hc, hcs⟩ := exists_flipSign hgx hgy (hsys.isModelSign _ _ hgx hgy)
    (hsys.isModelSign _ _ (isGeneric_neg hgy) (isGeneric_neg hgx))
  exact ⟨c, hc, fun φ r J b hJ hJ' hr hb hμ =>
    orientationSign_turn_eq hsys hF hkμ hcs hJ hJ' hr hb hμ⟩

end FloerTheory.RectangleSigns

end
