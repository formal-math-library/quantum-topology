/-
The fields of a gauge glued at an infinite end against those of the two pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.DiscModulus
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearFields
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscPiece
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.FramedEnd
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedFirst
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexHeight

/-!
# Fields of a gauge glued at an infinite end

Deep at an infinite end a family over rectangles is a path moved by a parameter that tends to zero
with the time.  The coefficients of the chart family of a disc depend continuously on the parameter,
uniformly on the strip, as they do not depend on late times.  So in a gauge glued at the end the
fields are exactly those of the rectangle on its side of a long window and tend, uniformly in the
point and along the scaling, to those of the disc on the other.

## Main results

* `FloerTheory.RectangleSigns.exists_modulus_stripCoeff`: the continuity in the parameter.
* `FloerTheory.RectangleSigns.exists_discFields_modulus`: that of the fields in a gauge.
* `FloerTheory.RectangleSigns.eventually_isEndGlued_glueEnd`,
  `FloerTheory.RectangleSigns.eventually_isEndGlued_glueStart`: the fields glued at the two ends.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge
open FloerAnalysis.Punctured (moveTime)
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **Coefficients on the strip are continuous in a parameter**, uniformly in the point, with
their derivatives in the value. -/
theorem exists_modulus_stripCoeff {U : Set ℝ} {ρ R r : ℝ} {a : TR.LeadCoeff d ℝ}
    {b : TR.ZeroCoeff d ℝ} (h : TR.IsSmoothStripCoeff U ρ R a b) (h0 : (0 : ℝ) ∈ U) (hr : r < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ strip, ∀ c : ℝ, |c| ≤ η → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖a x (c, v) - a x (0, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun u => a x (c, u)) v - fderiv ℝ (fun u => a x (0, u)) v‖ ≤ ε ∧
      ‖fderiv ℝ (fun u => b x (c, u)) v - fderiv ℝ (fun u => b x (0, u)) v‖ ≤ ε := by
  obtain ⟨η₀, hη₀, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h0)
  set N := |R|
  have hRN : R ≤ N := le_abs_self R
  have hNR : -N ≤ -R := neg_le_neg hRN
  set K : Set (((ℝ × ℝ) × ℝ) × (Fin d → ℂ)) :=
    ((Icc (0 : ℝ) 1 ×ˢ Icc (-N) N) ×ˢ closedBall (0 : ℝ) η₀) ×ˢ closedBall (0 : Fin d → ℂ) r
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hKS : K ⊆ (strip ×ˢ U) ×ˢ ball 0 ρ := fun z hz =>
    ⟨⟨⟨hz.1.1.1, mem_univ _⟩, hball hz.1.2⟩, closedBall_subset_ball hr hz.2⟩
  have hS : UniqueDiffOn ℝ ((strip : Set (ℝ × ℝ)) ×ˢ U) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod h.isOpen.uniqueDiffOn
  have hassoc : ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × ℝ) × (Fin d → ℂ) =>
      ((z.1.1, (z.1.2, z.2)) : (ℝ × ℝ) × ℝ × (Fin d → ℂ)) := by fun_prop
  have hmaps : MapsTo (fun z : ((ℝ × ℝ) × ℝ) × (Fin d → ℂ) =>
      ((z.1.1, (z.1.2, z.2)) : (ℝ × ℝ) × ℝ × (Fin d → ℂ)))
      ((strip ×ˢ U) ×ˢ ball 0 ρ) (strip ×ˢ U ×ˢ ball 0 ρ) :=
    fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
  obtain ⟨η₁, hη₁, H₁⟩ := exists_modulus_section hS isOpen_ball
    (h.contDiffOn_lead.comp hassoc.contDiffOn hmaps) hK hKS hε
  obtain ⟨η₂, hη₂, H₂⟩ := exists_modulus_section hS isOpen_ball
    (h.contDiffOn_zero.comp hassoc.contDiffOn hmaps) hK hKS hε
  refine ⟨min η₀ (min η₁ η₂ / 2), lt_min hη₀ (half_pos (lt_min hη₁ hη₂)), ?_⟩
  rintro ⟨s, t⟩ hx c hc v hv
  -- a point of the compact set with the same coefficients
  obtain ⟨t', ht', he⟩ : ∃ t' ∈ Icc (-N) N, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a (s, t) z = a (s, t') z ∧ b (s, t) z = b (s, t') z := by
    rcases le_or_gt N t with ht | ht
    · refine ⟨N, ⟨neg_le_self (abs_nonneg R), le_rfl⟩, fun z hz => ?_⟩
      obtain ⟨e₁, e₂⟩ := h.static_pos s hx.1 t (hRN.trans ht) z hz
      obtain ⟨e₃, e₄⟩ := h.static_pos s hx.1 N hRN z hz
      exact ⟨e₁.trans e₃.symm, e₂.trans e₄.symm⟩
    · rcases le_or_gt t (-N) with ht'' | ht''
      · refine ⟨-N, ⟨le_rfl, neg_le_self (abs_nonneg R)⟩, fun z hz => ?_⟩
        obtain ⟨e₁, e₂⟩ := h.static_neg s hx.1 t (ht''.trans hNR) z hz
        obtain ⟨e₃, e₄⟩ := h.static_neg s hx.1 (-N) hNR z hz
        exact ⟨e₁.trans e₃.symm, e₂.trans e₄.symm⟩
      · exact ⟨t, ⟨ht''.le, ht.le⟩, fun z _ => ⟨rfl, rfl⟩⟩
  have hcη : c ∈ closedBall (0 : ℝ) η₀ :=
    mem_closedBall_zero_iff.2 ((Real.norm_eq_abs c).trans_le (hc.trans (min_le_left _ _)))
  have h0η : (0 : ℝ) ∈ closedBall (0 : ℝ) η₀ := mem_closedBall_self hη₀.le
  have hz : ((((s, t'), c) : (ℝ × ℝ) × ℝ), v) ∈ K := ⟨⟨⟨hx.1, ht'⟩, hcη⟩, hv⟩
  have hz' : ((((s, t'), (0 : ℝ)) : (ℝ × ℝ) × ℝ), v) ∈ K := ⟨⟨⟨hx.1, ht'⟩, h0η⟩, hv⟩
  have hd : dist ((((s, t'), c) : (ℝ × ℝ) × ℝ), v) ((((s, t'), (0 : ℝ)) : (ℝ × ℝ) × ℝ), v) <
      min η₁ η₂ := by
    have hlt := lt_min hη₁ hη₂
    simp only [Prod.dist_eq, dist_self, Real.dist_0_eq_abs]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hlt, (hc.trans (min_le_right _ _)).trans_lt (half_lt_self hlt)⟩, hlt⟩
  have hv' : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 v := isOpen_ball.mem_nhds (closedBall_subset_ball hr hv)
  have hvb := closedBall_subset_ball hr hv
  have eA : ∀ k ∈ U, fderiv ℝ (fun u => a (s, t) (k, u)) v =
      fderiv ℝ (fun u => a (s, t') (k, u)) v := fun k hk =>
    (eventuallyEq_of_mem hv' fun u hu => (he (k, u) ⟨hk, hu⟩).1).fderiv_eq
  have eB : ∀ k ∈ U, fderiv ℝ (fun u => b (s, t) (k, u)) v =
      fderiv ℝ (fun u => b (s, t') (k, u)) v := fun k hk =>
    (eventuallyEq_of_mem hv' fun u hu => (he (k, u) ⟨hk, hu⟩).2).fderiv_eq
  obtain ⟨p₁, p₂⟩ := H₁ _ hz _ hz' (hd.trans_le (min_le_left _ _))
  obtain ⟨-, q₂⟩ := H₂ _ hz _ hz' (hd.trans_le (min_le_right _ _))
  rw [(he (c, v) ⟨hball hcη, hvb⟩).1, (he (0, v) ⟨h0, hvb⟩).1, eA c (hball hcη), eA 0 h0,
    eB c (hball hcη), eB 0 h0]
  exact ⟨p₁, p₂, q₂⟩

section Fields

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {Tα Tβ : Set (SymmetricProductSpace D.Surface D.d)}
  {x y : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₂ R₀ r M : ℝ} {U : Set ℝ}
  {Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {f : ℝ × ℝ → Fin D.d → ℂ} {G : ℝ × ℝ → RealLinearMaps D.d}

include Δ in
/-- **The fields in a gauge along a disc are continuous in the parameter of the path**, uniformly
in the point and along the scaling. -/
theorem exists_discFields_modulus (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hpar : TR.IsStripCoeff U ρ R₂ (TR.chartLead Φ Jc) (TR.chartZero Φ Jc)) (h0 : (0 : ℝ) ∈ U)
    (hJc : ∀ s ∈ Icc (0 : ℝ) 1, Jc 0 s = K s)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K)
    (hfs : ContDiffOn ℝ ∞ f strip) (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f q = 0)
    (hfr : ∀ q ∈ strip, ‖f q‖ ≤ r) (hr : r < ρ) (hGb : HasBoundedDeriv G strip)
    (hGi : HasBoundedDeriv (fun p => Ring.inverse (G p)) strip)
    (hGu : ∀ q ∈ strip, IsUnit (G q) ∧ G q * Gauge.mulI D.d = chartI Φ (q, f q) * G q)
    (hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G (s, t) = G (s, t'))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q ∈ interior strip, ∀ c : ℝ, |c| ≤ η →
      ∀ j : ℝ × ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z,
      j q = Jc c q.1 →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (fun _ => j q) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖stripStructure strip Φ (fun z => G z.1) j f (τ, q) -
        stripStructure strip Φ (fun z => G z.1) (fun a => K a.1) f (τ, q)‖ ≤ ε) ∧
      ‖stripTerm Φ (fun z => G z.1) j f q -
        stripTerm Φ (fun z => G z.1) (fun a => K a.1) f q‖ ≤ ε := by
  -- the bounds
  obtain ⟨A₀, hA₀⟩ := hGb.2 0
  obtain ⟨I₀, hI₀⟩ := hGi.2 0
  obtain ⟨A₁, hA₁⟩ := hGb.2 1
  simp only [norm_iteratedFDerivWithin_zero] at hA₀ hI₀
  obtain ⟨F₁, hF₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(|R₀| + 1)) (b := |R₀| + 1))).exists_bound_of_continuousOn
    ((hfs.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)).mono
      (prod_mono Subset.rfl (subset_univ _)))
  set CI := max I₀ 0
  set CG := max (max A₀ A₁) 0
  set Cf := max F₁ 0
  -- the structures at the parameter zero
  set N₁ := max |R₂| (max |R₀| |M|)
  set D₀ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-N₁) N₁
  set A : ℝ × ℝ → RealLinearMaps D.d := fun q =>
    Ring.inverse (G q) * TR.chartLead Φ Jc q (0, f q) * G q with hAdef
  have hD₀ : D₀ ⊆ strip := prod_mono Subset.rfl (subset_univ _)
  have hfball : ∀ q ∈ strip, f q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q hq =>
    mem_ball_zero_iff.2 ((hfr q hq).trans_lt hr)
  have hAc : ContinuousOn A D₀ := by
    refine (((hGi.1.continuousOn.mono hD₀).mul ?_).mul (hGb.1.continuousOn.mono hD₀))
    exact hpar.continuousOn_lead.comp (f := fun q : ℝ × ℝ => (q, ((0 : ℝ), f q)))
      (continuousOn_id.prodMk (continuousOn_const.prodMk (hfs.continuousOn.mono hD₀)))
      fun q hq => ⟨hD₀ hq, h0, hfball q (hD₀ hq)⟩
  have hinv : ∀ q ∈ strip, (GLUB.fibreDeriv Φ (q, f q)).IsInvertible := fun q hq =>
    hc.isInvertible _ (hc.subset_source ⟨hq, hfball q hq⟩)
  have hAeq : ∀ q ∈ strip, A q =
      Ring.inverse (G q) * GLUB.chartA Φ (fun _ => K q.1) (q, f q) * G q := fun q hq => by
    rw [← hJc q.1 hq.1]
    rfl
  have hAu : ∀ M' ∈ A '' D₀, IsUnit (M' + Scaling.mulI (Fin D.d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation M') := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hAeq q (hD₀ hq)]
    exact isUnit_scaling_frame Δ (Q := fun z => G z.1) (z := (q, f q))
      (isNearlySymmetricPathFor_const hK (hD₀ hq).1) (hinv q (hD₀ hq)) (hGu q (hD₀ hq)).1
      (hGu q (hD₀ hq)).2
  obtain ⟨η₁, hη₁, hmod⟩ := exists_scaleToI_modulus_compact
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hAc) hAu hε
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ > 0, CI * δ * CG < η₁ ∧ CI * (Cf + 2) * CG * δ ≤ ε := by
    refine ⟨min (η₁ / (CI * CG + 1)) (ε / (CI * (Cf + 2) * CG + 1)), lt_min (by positivity)
      (by positivity), ?_, ?_⟩
    · calc CI * min (η₁ / (CI * CG + 1)) _ * CG
          ≤ CI * (η₁ / (CI * CG + 1)) * CG := by gcongr; exact min_le_left _ _
        _ < η₁ := by
            rw [mul_right_comm, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
            nlinarith
    · calc CI * (Cf + 2) * CG * min _ (ε / (CI * (Cf + 2) * CG + 1))
          ≤ CI * (Cf + 2) * CG * (ε / (CI * (Cf + 2) * CG + 1)) := by
            gcongr; exact min_le_right _ _
        _ ≤ ε := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith
  obtain ⟨η₂, hη₂, hcoef⟩ := exists_modulus_stripCoeff hpar.toIsSmoothStripCoeff h0 hr hδ
  refine ⟨η₂, hη₂, fun q hq c hc' j hjq hjs => ?_⟩
  have hqs := interior_subset hq
  obtain ⟨a₁, a₂, a₃⟩ := hcoef q hqs c hc' (f q) (mem_closedBall_zero_iff.2 (hfr q hqs))
  have ea : ∀ u, GLUB.chartA Φ (fun _ => j q) (q, u) = TR.chartLead Φ Jc q (c, u) := fun u => by
    rw [hjq]
    rfl
  have eb : ∀ u, GLUB.chartB Φ (fun _ => j q) (q, u) = TR.chartZero Φ Jc q (c, u) := fun u => by
    rw [hjq]
    rfl
  have ea0 : ∀ u, GLUB.chartA Φ (fun _ => K q.1) (q, u) = TR.chartLead Φ Jc q (0, u) := fun u => by
    rw [← hJc q.1 hqs.1]
    rfl
  have eb0 : ∀ u, GLUB.chartB Φ (fun _ => K q.1) (q, u) = TR.chartZero Φ Jc q (0, u) := fun u => by
    rw [← hJc q.1 hqs.1]
    rfl
  have hI : ‖Ring.inverse (G q)‖ ≤ CI := (hI₀ q hqs).trans (le_max_left _ _)
  have hG' : ‖G q‖ ≤ CG := (hA₀ q hqs).trans ((le_max_left _ _).trans (le_max_left _ _))
  constructor
  · intro τ hτ
    rw [stripStructure_of_mem hqs, stripStructure_of_mem hqs,
      scaledFrame_eq_scaleToI Δ hjs (hinv q hqs) (hGu q hqs).1 (hGu q hqs).2 hτ,
      scaledFrame_eq_scaleToI Δ (isNearlySymmetricPathFor_const hK hqs.1) (hinv q hqs)
        (hGu q hqs).1 (hGu q hqs).2 hτ]
    -- a point of the compact set with the same structure
    obtain ⟨q', hq', he⟩ : ∃ q' ∈ D₀, A q = A q' := by
      obtain ⟨s, t⟩ := q
      obtain ⟨hR₂, hR₀, hM⟩ : |R₂| ≤ N₁ ∧ |R₀| ≤ N₁ ∧ |M| ≤ N₁ :=
        ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
      have hN0 : 0 ≤ N₁ := (abs_nonneg _).trans hR₂
      have hkey : ∀ t', N₁ ≤ |t| → |t'| = N₁ → 0 ≤ t * t' → A (s, t) = A (s, t') := by
        intro t' h₁ h₂ h₃
        have hm : ((s, t') : ℝ × ℝ) ∈ strip := ⟨hqs.1, mem_univ _⟩
        have hf₁ := hf _ hqs (show R₀ ≤ |t| by linarith [le_abs_self R₀])
        have hf₂ := hf _ hm (show R₀ ≤ |t'| by linarith [le_abs_self R₀])
        have hz : ((0 : ℝ), (0 : Fin D.d → ℂ)) ∈ U ×ˢ ball 0 ρ :=
          ⟨h0, mem_ball_self hc.radius_pos⟩
        have hst : TR.chartLead Φ Jc (s, t) (0, 0) = TR.chartLead Φ Jc (s, t') (0, 0) := by
          rcases le_or_gt 0 t with ht | ht
          · have ht₁ : R₂ ≤ t := by rw [abs_of_nonneg ht] at h₁; linarith [le_abs_self R₂]
            have ht₂ : R₂ ≤ t' := by
              rcases (abs_eq hN0).1 h₂ with e | e
              · linarith [le_abs_self R₂]
              · subst e; rw [abs_of_nonneg ht] at h₁; nlinarith [le_abs_self R₂]
            exact (hpar.static_pos s hqs.1 t ht₁ _ hz).1.trans
              (hpar.static_pos s hqs.1 t' ht₂ _ hz).1.symm
          · have ht₁ : t ≤ -R₂ := by rw [abs_of_neg ht] at h₁; linarith [le_abs_self R₂]
            have ht₂ : t' ≤ -R₂ := by
              rcases (abs_eq hN0).1 h₂ with e | e
              · nlinarith [le_abs_self R₂]
              · linarith [le_abs_self R₂]
            exact (hpar.static_neg s hqs.1 t ht₁ _ hz).1.trans
              (hpar.static_neg s hqs.1 t' ht₂ _ hz).1.symm
        simp only [hAdef, hf₁, hf₂, hst,
          hGs s hqs.1 t t' h₃ (by linarith [le_abs_self M]) (by linarith [le_abs_self M])]
      rcases le_or_gt N₁ |t| with h | h
      · rcases le_or_gt 0 t with ht | ht
        · exact ⟨(s, N₁), ⟨hqs.1, neg_le_self hN0, le_rfl⟩,
            hkey N₁ h (abs_of_nonneg hN0) (mul_nonneg ht hN0)⟩
        · exact ⟨(s, -N₁), ⟨hqs.1, le_rfl, neg_le_self hN0⟩,
            hkey (-N₁) h (by rw [abs_neg, abs_of_nonneg hN0])
              (mul_nonneg_of_nonpos_of_nonpos ht.le (neg_nonpos.2 hN0))⟩
      · exact ⟨(s, t), ⟨hqs.1, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, rfl⟩
    rw [← hAeq q hqs, he]
    refine hmod _ ⟨q', hq', rfl⟩ _ ?_ τ hτ
    rw [← he, hAdef]
    simp only [ea]
    rw [← sub_mul, ← mul_sub]
    refine lt_of_le_of_lt ?_ hδ₁
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hI a₁ (norm_nonneg _) (le_max_right _ _))) hG' (norm_nonneg _) (by positivity))
  · have hT : FloerAnalysis.triangleStrip ∈ 𝓝 q := mem_of_superset
      (inter_mem (isOpen_interior.mem_nhds hq) (isOpen_compl_singleton.mem_nhds
        (IsGluedChart.ne_of_mem_interior hq 0))) fun y hy => ⟨interior_subset hy.1, hy.2⟩
    have hstrip : strip ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hq
    have hu : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hgt : ‖fderivWithin ℝ G strip q (0, 1)‖ ≤ CG :=
      (((fderivWithin ℝ G strip q).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hu)).trans
        (((norm_iteratedFDerivWithin_one G (uniqueDiffOn_strip q hqs)).symm.trans_le
          (hA₁ q hqs)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hw : ‖fderivWithin ℝ f strip q (0, 1)‖ ≤ Cf := by
      refine (((fderivWithin ℝ f strip q).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hu)).trans ?_
      by_cases ht : |q.2| ≤ |R₀| + 1
      · exact (hF₁ q ⟨hqs.1, abs_le.1 ht⟩).trans (le_max_left _ _)
      · have hev : f =ᶠ[𝓝 q] fun _ => 0 := by
          filter_upwards [isOpen_interior.mem_nhds hq,
            continuous_snd.abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (not_le.1 ht))]
            with z hz hzt
          exact hf z (interior_subset hz)
            (by linarith [show |R₀| + 1 < |z.2| from hzt, le_abs_self R₀])
        rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq), hev.fderiv_eq]
        simp [Cf]
    simp only [stripTerm, frameTerm, sectionTerm, fderivWithin_of_mem_nhds hT,
      ← fderivWithin_of_mem_nhds (𝕜 := ℝ) hstrip]
    refine le_trans ?_ hδ₂
    have := mul_norm_frameExpr_sub_le (I := Ring.inverse (G q)) (G := G q)
      (gs := fderivWithin ℝ G strip q (1, 0)) (gt := fderivWithin ℝ G strip q (0, 1))
      (a := GLUB.chartA Φ (fun _ => K q.1) (q, f q)) (a' := GLUB.chartA Φ (fun _ => j q) (q, f q))
      (A := fderiv ℝ (fun u => GLUB.chartA Φ (fun _ => K q.1) (q, u)) (f q))
      (A' := fderiv ℝ (fun u => GLUB.chartA Φ (fun _ => j q) (q, u)) (f q))
      (D := fderiv ℝ (fun u => GLUB.chartB Φ (fun _ => K q.1) (q, u)) (f q))
      (D' := fderiv ℝ (fun u => GLUB.chartB Φ (fun _ => j q) (q, u)) (f q))
      (w := fderivWithin ℝ f strip q (0, 1)) (σ := 1) (Cf := Cf) zero_le_one hI hG'
      (by rwa [one_mul]) (by rwa [one_mul]) (δ := δ) (by rw [ea, ea0]; exact a₁)
      (by simp only [ea, ea0]; exact a₂) (by rw [one_mul]; simp only [eb, eb0]; exact a₃)
    rwa [one_mul] at this

end Fields

section Ends

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {Tα Tβ : Set (SymmetricProductSpace D.Surface D.d)}
  {x y : SymmetricProductSpace D.Surface D.d} {φ : WhitneyClass Tα Tβ x y}
  {F₀ : FramedTori (d := D.d) Tα Tβ} {k : ℤ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Φ : ℝ → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R R₂ R₀ R' r M S h c δ η L Me : ℝ} {U : Set ℝ} {σ₁ : ℝ → ℝ}
  {Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {f₁ f₂ : ℝ × ℝ → Fin D.d → ℂ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps D.d}

include hJ in
/-- The disc side of the window: the fields of the moved family are near those of the disc. -/
theorem eventually_moved_disc_fields {lower : Bool}
    (hend : HasEndPath lower J h c Jc η Me L σ₁) (hδ : |δ - c| ≤ η) (hH : 0 < h + δ)
    (hc : TR.IsDiscChart Tα Tβ x y Φ₂ Ψ₂ V₂ W₂ ρ R)
    (hpar : TR.IsStripCoeff U ρ R₂ (TR.chartLead Φ₂ Jc) (TR.chartZero Φ₂ Jc)) (h0 : (0 : ℝ) ∈ U)
    (hJc : ∀ s ∈ Icc (0 : ℝ) 1, Jc 0 s = K s)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K)
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => K) S)
    (hr₂ : (Continuation.memberRep Φ₂ (fun _ => K) f₂).IsOver φ)
    (hfs : ContDiffOn ℝ ∞ f₂ strip) (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f₂ q = 0)
    (hfr : ∀ q ∈ strip, ‖f₂ q‖ ≤ r) (hr : r < ρ) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
    (hG : IsGauge F₀ (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') x y k G₂)
    (hGu : ∀ q ∈ strip, IsUnit (G₂ q) ∧ G₂ q * Gauge.mulI D.d = chartI Φ₂ (q, f₂ q) * G₂ q)
    (hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G₂ (s, t) = G₂ (s, t'))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ T in atTop, ∀ p ∈ interior strip, T / 2 ≤ (bif lower then -p.2 else p.2) →
      p ∈ rectangleStrip (h + δ) ∧
      ‖stripTerm Φ₂ (fun q => G₂ q.1)
          (fun a => J (h + δ, trianglePoint (a + (0, bif lower then -(2 * T) else 2 * T)))) f₂
          (p + (0, bif lower then 2 * T else -(2 * T))) -
        (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂).potential
          (p + (0, bif lower then 2 * T else -(2 * T)))‖ ≤ e ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖stripStructure strip Φ₂ (fun q => G₂ q.1)
          (fun a => J (h + δ, trianglePoint (a + (0, bif lower then -(2 * T) else 2 * T)))) f₂
          (τ, p + (0, bif lower then 2 * T else -(2 * T))) -
        lead (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂)
          (Scaling.scaledPath (fun _ _ => τ) K)
          (p + (0, bif lower then 2 * T else -(2 * T)))‖ ≤ e := by
  have hover := isOver_congr_strip hr₂ fun q hq => agreeAt_stillRep_memberRep hc hL hf h₀ hR hq
  obtain ⟨hGb, hGi⟩ := IsGauge.hasBoundedDeriv hover hG
  obtain ⟨η₀, hη₀, hmod⟩ :=
    exists_discFields_modulus Δ hc hpar h0 hJc hK hfs hf hfr hr hGb hGi hGu hGs he
  have hsmall : ∀ᶠ T : ℝ in atTop, L * Real.exp (-(π * (T / 2))) ≤ η₀ := by
    have : Tendsto (fun T : ℝ => L * Real.exp (-(π * (T / 2)))) atTop (𝓝 (L * 0)) :=
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_id.atTop_div_const two_pos).const_mul_atTop Real.pi_pos)))).const_mul L
    rw [mul_zero] at this
    exact this.eventually (eventually_le_nhds hη₀)
  filter_upwards [hsmall, eventually_gt_atTop (2 * |Me|)] with T hT hTM p hp hside
  set a := p + ((0 : ℝ), bif lower then 2 * T else -(2 * T)) with ha
  have hps := interior_subset hp
  have hmem : p ∈ rectangleStrip (h + δ) :=
    openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hp)
  have hai : a ∈ interior strip := by
    rw [HeegaardFloer.strip, interior_prod_eq, interior_univ] at hp ⊢
    exact ⟨by simpa [ha] using hp.1, mem_univ _⟩
  have hback : a + ((0 : ℝ), bif lower then -(2 * T) else 2 * T) = p := by
    cases lower <;> simp [ha, add_assoc]
  have hdisc : IsDiscSide lower Me p.2 := by
    cases lower <;> simp only [IsDiscSide, cond_true, cond_false] at hside ⊢ <;>
      linarith [le_abs_self Me, neg_le_abs Me]
  have habs : T / 2 ≤ |p.2| := hside.trans (by cases lower <;> simp [le_abs_self, neg_le_abs])
  have hc₀ : |σ₁ δ * Real.exp (-(π * |p.2|))| ≤ η₀ := by
    refine le_trans ?_ hT
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hend.bound δ hδ) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left habs Real.pi_pos.le))) (Real.exp_pos _).le
      hend.bound_nonneg
  have hj : J (h + δ, trianglePoint (a + ((0 : ℝ), bif lower then -(2 * T) else 2 * T))) =
      Jc (σ₁ δ * Real.exp (-(π * |p.2|))) a.1 := by
    rw [hback, hend.path_eq δ hδ p hps hdisc]
    simp [ha]
  obtain ⟨hs, ht⟩ := hmod a hai _ hc₀
    (fun a => J (h + δ, trianglePoint (a + ((0 : ℝ), bif lower then -(2 * T) else 2 * T)))) hj
    (hJ.nearlySymmetric _ (MultiAnalyticData.trianglePoint_mem_domain hH (hback.symm ▸ hmem)))
  refine ⟨hmem, ?_, fun τ hτ => ?_⟩
  · rwa [← (discPiece_fields hc hL hf h₀ hR (G := G₂) hai 0).2]
  · rw [← (discPiece_fields hc hL hf h₀ hR (G := G₂) hai τ).1]
    exact hs τ hτ

include hJ in
/-- **The fields glued at the last end** are those of the rectangle on its side of a long window
and tend to those of the disc on the other. -/
theorem eventually_isEndGlued_glueEnd
    (hend : HasEndPath false J h c Jc η Me L σ₁) (hδ : |δ - c| ≤ η) (hH : 0 < h + δ)
    (hc : TR.IsDiscChart Tα Tβ x y Φ₂ Ψ₂ V₂ W₂ ρ R)
    (hpar : TR.IsStripCoeff U ρ R₂ (TR.chartLead Φ₂ Jc) (TR.chartZero Φ₂ Jc)) (h0 : (0 : ℝ) ∈ U)
    (hJc : ∀ s ∈ Icc (0 : ℝ) 1, Jc 0 s = K s)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K)
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => K) S)
    (hr₂ : (Continuation.memberRep Φ₂ (fun _ => K) f₂).IsOver φ)
    (hfs : ContDiffOn ℝ ∞ f₂ strip) (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f₂ q = 0)
    (hfr : ∀ q ∈ strip, ‖f₂ q‖ ≤ r) (hr : r < ρ) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
    (hG : IsGauge F₀ (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') x y k G₂)
    (hGu : ∀ q ∈ strip, IsUnit (G₂ q) ∧ G₂ q * Gauge.mulI D.d = chartI Φ₂ (q, f₂ q) * G₂ q)
    (hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G₂ (s, t) = G₂ (s, t'))
    (hRM : R ≤ M) (hΦ : ∀ᶠ T in atTop, IsGluedChart T R (Φ T) Φ₁ Φ₂ V₁ V₂)
    (hV₁ : ∀ p ∈ interior strip, (p, f₁ p) ∈ V₁)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f₁ (s, t) = f₂ (s, t'))
    (hGg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₁ (s, t) = G₂ (s, t'))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ T in atTop, IsEndGlued 1 T e
      (gaugedStructure J (h + δ) (Φ T) (glueEnd T f₁ f₂) (glueEnd T G₁ G₂))
      (gaugedStructure J (h + δ) Φ₁ f₁ G₁)
      (fun q => lead (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂)
        (Scaling.scaledPath (fun _ _ => q.1) K) q.2)
      (gaugedTerm J (h + δ) (Φ T) (glueEnd T f₁ f₂) (glueEnd T G₁ G₂))
      (gaugedTerm J (h + δ) Φ₁ f₁ G₁)
      (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂).potential := by
  filter_upwards [eventually_moved_disc_fields Δ hJ hend hδ hH hc hpar h0 hJc hK hL hr₂ hfs hf hfr
    hr h₀ hR hG hGu hGs he, hΦ, eventually_gt_atTop (2 * |M|)] with T hT hΦT hTM
  have hMT : M ≤ T := by linarith [le_abs_self M, abs_nonneg M]
  refine ⟨fun p hp hs => ?_, fun p hp hs => ?_⟩
  · simp only [Units.val_one, Int.cast_one, one_mul] at hs
    have hmem : p ∈ rectangleStrip (h + δ) :=
      openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hp)
    have key := hΦT.fields_main (J := J) (H := h + δ) hRM hfg hGg hp hmem (hV₁ p hp)
      (by linarith [le_abs_self M, abs_nonneg M])
    exact ⟨(key 0).2, fun τ _ => (key τ).1⟩
  · simp only [Units.val_one, Int.cast_one, one_mul] at hs
    obtain ⟨hmem, ht, hst⟩ := hT p hp (by simp only [cond_false]; linarith)
    have hq : (p + ((0 : ℝ), -(2 * T)), f₂ (p + (0, -(2 * T)))) ∈ V₂ :=
      hc.subset_source ⟨⟨by simpa using (interior_subset hp).1, mem_univ _⟩,
        mem_ball_zero_iff.2 ((hfr _ ⟨by simpa using (interior_subset hp).1, mem_univ _⟩).trans_lt
          hr)⟩
    have key := hΦT.fields_moved (J := J) (H := h + δ) hRM hMT hfg hGg hp hmem hq
      (by linarith [le_abs_self M, abs_nonneg M])
    have hmove : moveTime (sideShift 1 T) p = p + (0, -(2 * T)) := by
      ext <;> simp [moveTime, sideShift, sub_eq_add_neg]
    simp only [cond_false] at ht hst
    refine ⟨?_, fun τ hτ => ?_⟩
    · rw [(key 0).2, hmove]
      exact ht
    · rw [(key τ).1, hmove]
      exact hst τ hτ

include hJ in
/-- **The fields glued at the first end** are those of the rectangle on its side of a long window
and tend to those of the disc on the other. -/
theorem eventually_isEndGlued_glueStart
    (hend : HasEndPath true J h c Jc η Me L σ₁) (hδ : |δ - c| ≤ η) (hH : 0 < h + δ)
    (hc : TR.IsDiscChart Tα Tβ x y Φ₂ Ψ₂ V₂ W₂ ρ R)
    (hpar : TR.IsStripCoeff U ρ R₂ (TR.chartLead Φ₂ Jc) (TR.chartZero Φ₂ Jc)) (h0 : (0 : ℝ) ∈ U)
    (hJc : ∀ s ∈ Icc (0 : ℝ) 1, Jc 0 s = K s)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K)
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => K) S)
    (hr₂ : (Continuation.memberRep Φ₂ (fun _ => K) f₂).IsOver φ)
    (hfs : ContDiffOn ℝ ∞ f₂ strip) (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f₂ q = 0)
    (hfr : ∀ q ∈ strip, ‖f₂ q‖ ≤ r) (hr : r < ρ) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
    (hG : IsGauge F₀ (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') x y k G₂)
    (hGu : ∀ q ∈ strip, IsUnit (G₂ q) ∧ G₂ q * Gauge.mulI D.d = chartI Φ₂ (q, f₂ q) * G₂ q)
    (hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G₂ (s, t) = G₂ (s, t'))
    (hRM : R ≤ M)
    (hΦ : ∀ᶠ T in atTop,
      IsGluedChart T R (fun q => Φ T (q.1 + (0, -(2 * T)), q.2)) Φ₂ Φ₁ V₂ V₁)
    (hV₁ : ∀ p ∈ interior strip, (p, f₁ p) ∈ V₁)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f₂ (s, t) = f₁ (s, t'))
    (hGg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₂ (s, t) = G₁ (s, t'))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ T in atTop, IsEndGlued (-1) T e
      (gaugedStructure J (h + δ) (Φ T) (glueStart T f₁ f₂) (glueStart T G₁ G₂))
      (gaugedStructure J (h + δ) Φ₁ f₁ G₁)
      (fun q => lead (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂)
        (Scaling.scaledPath (fun _ _ => q.1) K) q.2)
      (gaugedTerm J (h + δ) (Φ T) (glueStart T f₁ f₂) (glueStart T G₁ G₂))
      (gaugedTerm J (h + δ) Φ₁ f₁ G₁)
      (gaugedRep (stillRep (Continuation.memberRep Φ₂ (fun _ => K) f₂) R') K G₂).potential := by
  filter_upwards [eventually_moved_disc_fields Δ hJ hend hδ hH hc hpar h0 hJc hK hL hr₂ hfs hf hfr
    hr h₀ hR hG hGu hGs he, hΦ, eventually_gt_atTop (2 * |M|)] with T hT hΦT hTM
  have hMT : M ≤ T := by linarith [le_abs_self M, abs_nonneg M]
  refine ⟨fun p hp hs => ?_, fun p hp hs => ?_⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hs
    have hmem : p ∈ rectangleStrip (h + δ) :=
      openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hp)
    have key := hΦT.fields_main_start (J := J) (H := h + δ) hRM hMT hfg hGg hp hmem (hV₁ p hp)
      (by linarith [le_abs_self M, abs_nonneg M])
    exact ⟨(key 0).2, fun τ _ => (key τ).1⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hs
    obtain ⟨hmem, ht, hst⟩ := hT p hp (by simp only [cond_true]; linarith)
    have hq : (p + ((0 : ℝ), 2 * T), f₂ (p + (0, 2 * T))) ∈ V₂ :=
      hc.subset_source ⟨⟨by simpa using (interior_subset hp).1, mem_univ _⟩,
        mem_ball_zero_iff.2 ((hfr _ ⟨by simpa using (interior_subset hp).1, mem_univ _⟩).trans_lt
          hr)⟩
    have key := hΦT.fields_moved_start (J := J) (H := h + δ) hRM hfg hGg hp hmem hq
      (by linarith [le_abs_self M, abs_nonneg M])
    have hmove : moveTime (sideShift (-1) T) p = p + (0, 2 * T) := by
      ext <;> simp [moveTime, sideShift]
    simp only [cond_true] at ht hst
    refine ⟨?_, fun τ hτ => ?_⟩
    · rw [(key 0).2, hmove]
      exact ht
    · rw [(key τ).1, hmove]
      exact hst τ hτ

end Ends

end FloerTheory.RectangleSigns

end
