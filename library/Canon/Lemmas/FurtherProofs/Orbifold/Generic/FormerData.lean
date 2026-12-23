/-
Cylindrical families and sliced data over orbifolds for a changed metric, in the given frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Products

/-!
# Cylindrical families in the former frames over orbifolds

The metric of a four-orbifold with ends is changed before the start of the ends.  A family of
equations in the frames of the new metric is one in the given frames.  It is cylindrical again, and
its terms along the slices of products stay so.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsProductSystem.of_stretch`: products.
* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.exists_former`: **the family in the given
  frames**.
-/

open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G G₂ : T.Stretch} {G₁ : (T.stretch G).Stretch}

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
  refine ⟨(MetricFrame.isProductSystem_stretch G₂).2 ((MetricFrame.isProductSystem_stretch G).1
    ((MetricFrame.isProductSystem_stretch G₁).1 h.toIsProductSystem)), fun {x} hx => ?_,
      fun {x} hx hx' => h.mem ((h0 x).symm ▸ hx) ((h0 x).symm ▸ hx'), fun k => ?_⟩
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

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The family in the given frames** is cylindrical after the same time if straight lines of
metrics join the given one to those of the family. -/
theorem Family.IsCylindricalAfter.exists_former {P : Family (F.stretch G) Λ} {R : ℝ}
    (hP : P.IsCylindricalAfter (W.stretch le_rfl hG) R) (hR : 0 ≤ R)
    (hd : ∀ l x, IsStraight ((P.metric l).toFun x * G.toFun x)) :
    ∃ P' : Family F Λ, P'.IsCylindricalAfter W R ∧
      (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
      (∀ l A, P'.term l A = P.term l (G.components A)) ∧ ∀ C, P.IsWithin C → P'.IsWithin C := by
  obtain ⟨P', h0, h1, h2, h3, -, h4, hC⟩ := P.exists_former (W.isEndSystem.isCompact_le 0)
    fun x hx => hG x (not_le.1 hx)
  have h5 : (W.stretch le_rfl hG).time = W.time := funext fun x => sub_zero _
  have h6 := hP.isLocalOver
  have h7 := hP.isLocalOver_localTerm
  rw [h5] at h6 h7
  refine ⟨P', ⟨fun l x => h1 l x ▸ hd l x, fun {x} hx => ?_, fun k A hA t y ht => ?_, (h4 _).1 h6,
    (h4 _).2 h7⟩, h1, h2, hC⟩
  · rw [h0] at hx
    exact hx.elim (fun hx => h5 ▸ hP.time_le hx) fun hx => le_trans hx hR
  have h8 := hP.isSliceTermAfter k _ ((F.isConnection_components G).2 hA) t y ht
  rw [W.slice_stretch le_rfl hG A (hR.trans_lt ht), mul_zero, add_zero] at h8
  rw [h3]
  refine Eq.trans (congrArg (P.fixedTerm.toFun (G.components A)) ?_) h8
  show _ = (W.endAt k).map (t + ε k * 0, y)
  rw [mul_zero, add_zero]
  rfl

/-- **The family in the given frames** is cylindrical if straight lines of metrics join the given
one to those of the family. -/
theorem Family.IsCylindrical.exists_former {P : Family (F.stretch G) Λ}
    (hP : P.IsCylindrical (W.stretch le_rfl hG))
    (hd : ∀ l x, IsStraight ((P.metric l).toFun x * G.toFun x)) :
    ∃ P' : Family F Λ, P'.IsCylindrical W ∧
      (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
      (∀ l A, P'.term l A = P.term l (G.components A)) ∧ ∀ C, P.IsWithin C → P'.IsWithin C :=
  let ⟨_, hR, h0⟩ := (hP.eventually.and (Filter.eventually_ge_atTop 0)).exists
  let ⟨P', h1, h2⟩ := hR.exists_former h0 hd
  ⟨P', h1.isCylindrical, h2⟩

end FurtherProofs.Orbifold
