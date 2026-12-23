/-
The lines along a disc of the symplectisation are a disc in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Disc
import Canon.Lemmas.KnotContact.SphereDisc.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LineRate
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries

/-!
# The lines along a disc

For a structure that is lifted from the cotangent bundle of the sphere the lines along a disc of the
symplectisation are a disc there.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

namespace IsConicalDisc

variable {J : Phase → Phase →L[ℝ] Phase} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {k : ℕ}
  {x : Fin k → ℝ} {u : ℂ → Phase} {b : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}
  (D : IsConicalDisc J B x u b ℓ)

include D

/-- Along a curve that runs into an end the unit covectors tend to a point of the chord. -/
theorem tendsto_unitCovector (e : Option (Fin k)) {l : Filter ℝ} {w : ℝ → ℂ}
    (hw : ∀ᶠ s in l, w s ∈ endStrip) (hre : Tendsto (fun s => endSign e * (w s).re) l atTop) {θ : ℝ}
    (him : ∀ s, (w s).im = θ) (h : ∀ᶠ s : ℝ in l, endPoint x e (w s) = s) :
    Tendsto (fun s : ℝ => unitCovector (u s)) l
      (𝓝 (unitCovector (flowCylinder (b e) (ℓ e) (θ * I)))) := by
  have hσ : endSign e ≠ 0 := by rcases endSign_eq e with h | h <;> simp [h]
  obtain ⟨R, -, hu⟩ := D.isDisc.exists_contDiffOn_exp (e.elim 0 x) hσ
  refine ((D.asymptotic e).tendsto_unitCovector
    (D.isCylinderMap e) (endSign_eq e) hu hw hre
      (tendsto_const_nhds.congr fun s => (him s).symm)).congr' ?_
  filter_upwards [h] with s hs
  rw [← hs]
  rfl

theorem tendsto_right (e : Option (Fin k)) :
    Tendsto (fun s : ℝ => unitCovector (u s)) (e.elim atTop fun i => 𝓝[>] (x i))
      (𝓝 (b e)) := by
  have h1 : ∀ᶠ s in e.elim atTop fun i => 𝓝[>] (x i), (e.elim 0 x : ℝ) < s := by
    cases e
    exacts [eventually_gt_atTop _, self_mem_nhdsWithin]
  have hn := D.norm_start e
  have h2 := D.tendsto_unitCovector e (w := fun s => (Real.log (s - (e.elim 0 x : ℝ)) : ℝ))
    (.of_forall fun s => by simp [endStrip, Real.pi_pos.le]) (θ := 0) (l := _) ?_
    (fun s => Complex.ofReal_im _) (h1.mono fun s hs => ?_)
  · simpa [unitCovector, flowCylinder, hn] using h2
  · cases e with
    | none => simpa [endSign] using Real.tendsto_log_atTop
    | some i =>
      have h3 : Tendsto (fun s => s - x i) (𝓝[>] x i) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right _).tendsto' _ _ (sub_self _)).mono_left
          nhdsWithin_le_nhds, h1.mono fun s => sub_pos.2⟩
      simpa [endSign, Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp h3
  · rw [endPoint, ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 hs)]
    simp

theorem tendsto_left (e : Option (Fin k)) :
    Tendsto (fun s : ℝ => unitCovector (u s)) (e.elim atBot fun i => 𝓝[<] (x i))
      (𝓝 (reebFlow (ℓ e) (b e))) := by
  have h1 : ∀ᶠ s in e.elim atBot fun i => 𝓝[<] (x i), s < (e.elim 0 x : ℝ) := by
    cases e
    exacts [eventually_lt_atBot _, self_mem_nhdsWithin]
  have hn := D.norm_start e
  have h2 := D.tendsto_unitCovector e (w := fun s =>
    (Real.log ((e.elim 0 x : ℝ) - s) : ℝ) + Real.pi * I)
    (.of_forall fun s => by simp [endStrip, Real.pi_pos.le]) (θ := Real.pi) (l := _) ?_
    (fun s => by simp) (h1.mono fun s hs => ?_)
  · simpa [unitCovector, flowCylinder, hn, ReebChord.finish, reebFlow, Real.pi_ne_zero] using h2
  · cases e with
    | none =>
      simpa [endSign, Function.comp_def] using
        Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop
    | some i =>
      have h3 : Tendsto (fun s => x i - s) (𝓝[<] x i) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_left _).tendsto' _ _ (sub_self _)).mono_left
          nhdsWithin_le_nhds, h1.mono fun s => sub_pos.2⟩
      simpa [endSign, Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp h3
  · rw [endPoint, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log (sub_pos.2 hs)]
    simp

/-- The lines along the disc tend to those of the chords. -/
theorem isExpDecaying_orientedLine (e : Option (Fin k)) : IsExpDecaying (endSign e) fun w =>
    orientedLine (u (endPoint x e w)) - orientedLine (b e) := by
  have hσ : endSign e ≠ 0 := by rcases endSign_eq e with h | h <;> simp [h]
  obtain ⟨R, -, hu⟩ := D.isDisc.exists_contDiffOn_exp (e.elim 0 x) hσ
  have hn := D.norm_start e
  refine (isExpDecaying_comp (G := orientedLine) (fun x hx =>
    (contDiffAt_orientedLine hx).contDiffWithinAt) (fun c y hc _ => orientedLine_scaleFibre hc y)
      (D.isCylinderMap e) (endSign_eq e) hu
        (D.asymptotic e)).congr (R := 0) fun w _ _ => ?_
  have h1 : flowCylinder (b e) (ℓ e) (w.im * I) =
      reebFlow (w.im / Real.pi * ℓ e) (b e) := by
    simp [flowCylinder, reebFlow]
  rw [h1, orientedLine_reebFlow hn]
  rfl

/-- **The lines along a disc** of the symplectisation, for a lifted structure. -/
theorem isSphereDisc {Λ : Set Phase} (hl : IsLifted J)
    (hΛ : ∀ s : ℝ, (∀ i, s ≠ x i) → unitCovector (u s) ∈ Λ) (hb : ∀ e, b e ∈ Λ)
    (hf : ∀ e, reebFlow (ℓ e) (b e) ∈ Λ) : IsSphereDisc Λ (sphereStructure J) x
      (fun z => orientedLine (u z)) (fun s => unitCovector (u s)) b ℓ where
  strictMono := D.isDisc.strictMono
  contDiffOn z hz := (contDiffAt_orientedLine (D.isDisc.fibre_ne_zero z hz)).comp_contDiffWithinAt z
    (D.isDisc.contDiffOn z hz)
  mem z hz := orientedLine_mem_cotangentSphere (D.isDisc.fibre_ne_zero z hz)
  holomorphic z hz := by
    have h0 := D.isDisc.fibre_ne_zero z hz
    rw [fderivWithin_orientedLine hz (differentiableWithinAt_half D.isDisc.contDiffOn hz) h0
      fun _ _ => rfl]
    have h1 := D.cylindrical.fderiv_orientedLine_map hl h0 (fderivWithin ℝ u upperHalf z I)
    refine (congrArg (_ + ·) h1.symm).trans ?_
    rw [ContinuousLinearMap.comp_apply, ← map_add, D.isDisc.holomorphic z hz, map_zero]
  lift_mem := hΛ
  orientedLine_lift s hs :=
    orientedLine_scaleFibre (inv_pos.2 (norm_pos_iff.2 (D.isDisc.boundary s hs))) _
  continuousAt_lift s hs := by
    have hm {t : ℝ} (ht : ∀ i, t ≠ x i) : (t : ℂ) ∈ puncturedHalf x :=
      ⟨by simp, fun i h => ht i (Complex.ofReal_injective h)⟩
    exact (continuousAt_unitCovector (D.isDisc.boundary s hs)).tendsto.comp
      ((D.isDisc.contDiffOn.continuousOn _ (hm hs)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨Complex.continuous_ofReal.tendsto s, (eventually_all.2 fun i =>
          isOpen_ne.mem_nhds (hs i)).mono fun t ht => hm ht⟩))
  start_mem := hb
  finish_mem := hf
  length_pos := D.length_pos
  lift_right := D.tendsto_right
  lift_left := D.tendsto_left
  decay := D.isExpDecaying_orientedLine

end IsConicalDisc

end KnotContact

end
