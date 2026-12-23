/-
Translates of twisted curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.WindingStable
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Translates of twisted curves

A twisted curve moved up is one for the twist moved up with it, and for the same twist if this does
not depend on the height.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.translate_of_eq`,
  `BorderedFloer.Isotopy.IsSimpleCurve.translate_of_eq`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsCurve.translate_of_eq`: translates, for any twist that is
  moved with them.
* `BorderedFloer.Isotopy.IsSimpleCurve.translate`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsCurve.translate`: for the shifted twist.
* `BorderedFloer.Isotopy.hasWindingAt_translate`: the windings of a translated map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

/-- **Translates wind as often** about the divisor of a point that the boundary avoids. -/
theorem hasWindingAt_translate {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {d : ℕ} {a : S} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (hn : HasWindingAt a w n)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → a ∉ SymmetricProductSpace.points (diskExtension w z)) (τ : ℝ) :
    HasWindingAt a (translate τ w) n := by
  have hb' : ∀ (τ : ℝ) (z : ℂ), ‖z‖ = 1 →
      a ∉ SymmetricProductSpace.points (diskExtension (translate τ w) z) := fun τ z hz => by
    have h1 := norm_diskTranslationFun_eq (abs_shiftParam_lt τ) hz
    have h := hb _ h1
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 h1.le)] at h
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
    exact h
  have hc : Continuous fun τ => translate τ w := by
    simp only [translate_eq_comp_diskShift]
    exact continuous_comp_diskShift.comp (continuous_id.prodMk continuous_const)
  have hopen : ∀ m, IsOpen {τ | HasWindingAt a (translate τ w) m} := fun m =>
    isOpen_iff_mem_nhds.2 fun τ hτ =>
      (hc.tendsto τ).eventually (HasWindingAt.eventually_nhds hτ (hb' τ))
  have hclosed : IsClosed {τ | HasWindingAt a (translate τ w) n} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun τ hτ => ?_)
    obtain ⟨m, hm⟩ := exists_hasWindingAt (w := a) (u := translate τ w) fun z hz p hp i hi =>
      hb' τ z hz (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩)
    filter_upwards [(hopen m).mem_nhds hm] with σ hσ hσn
    exact hτ ((HasWindingAt.unique hσ hσn) ▸ hm)
  refine eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen n⟩ ⟨0, ?_⟩) τ
  show HasWindingAt a (translate 0 w) n
  rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]

variable {k : ℕ} {Z : PointedMatchedCircle k}

section Twist

variable {H : AnalyticBorderedDiagram Z} {T T' : Twist H} {r : ℝ}

/-- A twist moved up is the same far down. -/
theorem Twist.bot_eq_of_translate (h : ∀ z, T' (z + r * Complex.I) = T z) (z : ℂ) :
    T'.bot z = T.bot z := by
  set t : ℝ := -(|T.height| + |T'.height| + |r|)
  have h1 : T'.bot z = T' (z.re + (t + r : ℝ) * Complex.I) :=
    T'.apply_eq_of_re_eq (by simp) (.inr ⟨by simp, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [le_abs_self T'.height, le_abs_self r, abs_nonneg T.height]⟩)
  have h2 : T.bot z = T (z.re + t * Complex.I) :=
    T.apply_eq_of_re_eq (by simp) (.inr ⟨by simp, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [le_abs_self T.height, abs_nonneg r, abs_nonneg T'.height]⟩)
  rw [h1, h2, ← h]
  congr 1
  push_cast
  ring

/-- And far up. -/
theorem Twist.top_eq_of_translate (h : ∀ z, T' (z + r * Complex.I) = T z) (z : ℂ) :
    T'.top z = T.top z := by
  set t : ℝ := |T.height| + |T'.height| + |r|
  have h1 : T'.top z = T' (z.re + (t + r : ℝ) * Complex.I) :=
    T'.apply_eq_of_re_eq (by simp) (.inl ⟨by simp, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [le_abs_self T'.height, neg_abs_le r, abs_nonneg T.height]⟩)
  have h2 : T.top z = T (z.re + t * Complex.I) :=
    T.apply_eq_of_re_eq (by simp) (.inl ⟨by simp, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [le_abs_self T.height, abs_nonneg r, abs_nonneg T'.height]⟩)
  rw [h1, h2, ← h]
  congr 1
  push_cast
  ring

end Twist

variable {H : AnalyticBorderedDiagram Z} {T T' : Twist H}
  {c : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ}
  {c' : IsConnected (H.alphaSet ∪ T'.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T'.support)ᶜ}
  {f : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support}
  {f' : ∀ a ∈ H.alphaSet, a ∈ T'.bot 0 '' H.betaSet → a ∉ T'.support}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {r : ℝ}

/-- The data of a translate, for a twist that is moved with it. -/
theorem IsCurveData.translate_of_eq (h : IsCurveData ⟨H, T, c, f⟩ J x y ρs Pm Pp E u v)
    (hT : ∀ z, T' (z + r * Complex.I) = T z) :
    IsCurveData ⟨H, T', c', f'⟩ J x y ρs Pm Pp E u fun q => v q + r * Complex.I where
  source := h.source
  punctures := h.punctures
  continuous := ⟨h.continuous.1, h.continuous.2.add continuousOn_const⟩
  holomorphic e he := by
    obtain ⟨h1, h2, h3⟩ := h.holomorphic e he
    intro s U W
    have hU : U = fun z => T ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
        ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z) := funext fun z => congrFun (hT _) _
    clear_value U
    subst hU
    exact ⟨h1, h2.add_const _, fun z hz => by simpa [Function.comp_def, W] using h3 z hz⟩
  strip q hq := by simpa using h.strip q hq
  boundary q hq := by simpa using h.boundary q hq
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := ⟨fun q hq => by simpa using tendsto_atBot_add_const_right _ r (h.tendsto.1 q hq),
    fun q hq => by simpa using tendsto_atTop_add_const_right _ r (h.tendsto.2 q hq)⟩
  asymptotic := h.asymptotic
  fixed := by
    simp only [Twist.bot_eq_of_translate hT, Twist.top_eq_of_translate hT]
    exact h.fixed
  branchedCover := by
    obtain ⟨hc, B, hB, hn⟩ := h.branchedCover
    refine ⟨hc, (fun z => z - r * Complex.I) ⁻¹' B,
      hB.preimage (sub_left_injective.injOn), fun z hz hzB => ?_⟩
    rw [← hn (z - r * Complex.I) (by simpa using hz) hzB]
    simp only [eq_sub_iff_add_eq]
  monotone t := by
    have hshift : ∀ (a : ℂ) q, v q + r * Complex.I = a + t * Complex.I ↔
        v q = a + ((t - r : ℝ) : ℂ) * Complex.I := fun a q => by
      constructor <;> intro e <;> push_cast at e ⊢ <;> linear_combination e
    obtain ⟨hb, ha, harc⟩ := h.monotone (t - r)
    have e0 : ∀ q, v q + r * Complex.I = t * Complex.I ↔ v q = ((t - r : ℝ) : ℂ) * Complex.I :=
      fun q => by simpa using hshift 0 q
    simp only [e0, hshift 1]
    exact ⟨hb, ha, harc⟩
  avoids := h.avoids
  chords := by
    obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    refine ⟨fun i => t i + r, lab, ht.add_const r, hlab, fun q => ⟨?_, (hq q).2⟩⟩
    rw [(hq q).1]
    push_cast
    ring

/-- A translate of a simple curve, for a twist that is moved with it. -/
theorem IsSimpleCurve.translate_of_eq (h : IsSimpleCurve ⟨H, T, c, f⟩ J x y ρs Pm Pp E u v)
    (hT : ∀ z, T' (z + r * Complex.I) = T z) :
    IsSimpleCurve ⟨H, T', c', f'⟩ J x y ρs Pm Pp E u fun q => v q + r * Complex.I where
  toIsCurveData := h.toIsCurveData.translate_of_eq hT
  simple := h.simple.subset fun _ hq =>
    ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, add_right_cancel hq.2.2.2.2⟩

/-- A translate of an embedded curve, for a twist that is moved with it. -/
theorem TwistedDiagram.IsCurve.translate_of_eq
    (h : TwistedDiagram.IsCurve ⟨H, T, c, f⟩ J x y ρs Pm Pp E u v)
    (hT : ∀ z, T' (z + r * Complex.I) = T z) :
    TwistedDiagram.IsCurve ⟨H, T', c', f'⟩ J x y ρs Pm Pp E u fun q => v q + r * Complex.I :=
  { (isSimpleCurve_of_isCurve h).toIsCurveData.translate_of_eq (c' := c') (f' := f') hT with
    holomorphic := fun e he => by
      obtain ⟨h1, h2, h3⟩ := h.holomorphic e he
      intro s U W
      have hU : U = fun z => T ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
          ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z) := funext fun z => congrFun (hT _) _
      clear_value U
      subst hU
      exact ⟨h1, h2.add_const _, fun z hz => by
        simpa [Function.comp_def, deriv_add_const, W] using h3 z hz⟩
    embedded := fun a ha b hb hab => h.embedded ha hb
      (Prod.ext (congrArg Prod.fst hab :) (add_right_cancel (congrArg Prod.snd hab :)))
    nonempty_chords := h.nonempty_chords }

variable {H : TwistedDiagram Z} {J : H.StructureFamily} {x y : H.Generator} {u : X → H.Surface}

/-- **A simple curve moved up** is one for the twist moved up. -/
theorem IsSimpleCurve.translate (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (r : ℝ) :
    IsSimpleCurve (H.shift r) J x y ρs Pm Pp E u fun q => v q + r * Complex.I :=
  h.translate_of_eq fun z => by simp [Twist.shift]

/-- **An embedded curve moved up** is one for the twist moved up. -/
theorem TwistedDiagram.IsCurve.translate (h : H.IsCurve J x y ρs Pm Pp E u v) (r : ℝ) :
    (H.shift r).IsCurve J x y ρs Pm Pp E u fun q => v q + r * Complex.I :=
  h.translate_of_eq fun z => by simp [Twist.shift]

end BorderedFloer.Isotopy
