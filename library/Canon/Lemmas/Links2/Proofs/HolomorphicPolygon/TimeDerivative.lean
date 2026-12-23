import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCloseness
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleLinearization

/-!
# The derivative in the time of the equation of a triangle

Let a family of almost complex structures over the triangle depend on a time.  In a chart family
along a holomorphic triangle the derivative of the equation in the time is that of the structures,
applied to the derivative of the triangle and read in the frame, up to an invertible factor.  If the
structures do not depend on the time near the vertices, it vanishes there.

## Main definitions

* `Published2.Links.HolomorphicPolygon.timeField F τ u`: the derivative in the time of the
  structures applied to `∂u/∂y`, with a minus sign.

## Main results

* `Published2.Links.HolomorphicPolygon.fderiv_puncturedMap_time_ae`: the derivative of the equation
  by those of its coefficients.
* `Published2.Links.HolomorphicPolygon.hasDerivAt_timeField`: the structures have a derivative.
* `Published2.Links.HolomorphicPolygon.deriv_coefficients_eq`: the derivatives of the coefficients
  in the frame.
* `Published2.Links.HolomorphicPolygon.exists_triangleTargetEmb_time`: the derivative of the
  equation is a good right-hand side.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open MeasureTheory Metric Set Filter
open Complex (equivRealProdCLM)
open FloerAnalysis.Punctured (PuncturedSections puncturedMap IsPuncturedCoeff)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleWeight triangleSections
  triangleTargets)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative in a real parameter of the equation on a punctured strip is given by the
derivatives of its coefficients. -/
theorem fderiv_puncturedMap_time_ae {C : Finset ℝ} {hC : IsSpaced C} {ρ R : ℝ} (hp : 2 < p)
    (hp' : p ≠ ⊤) {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ}
    (hab : IsPuncturedCoeff C univ ρ R a b) {τ : ℝ} {ξ : PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    fderiv ℝ (puncturedMap a b) (τ, ξ) (1, 0) =ᵐ[puncturedMeasure C] fun q =>
      deriv (fun t => a q (t, Punctured.rep ξ q)) τ
          ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q).2.2 +
        Punctured.scale C q • deriv (fun t => b q (t, Punctured.rep ξ q)) τ := by
  filter_upwards [Punctured.fderiv_puncturedMap_ae hp hp' hab (z := (τ, ξ)) ⟨mem_univ _, hξ⟩ (1, 0),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure C), Punctured.rep_ae_eq ξ,
    Punctured.ae_mem_puncturedStrip C] with q e₁ e₂ e₃ hq
  rw [e₁, show ((0 : PuncturedSections d hC p) :
    Lp (TR.Jet d) p (puncturedMeasure C)) q = 0 from e₂]
  set Z : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q
  obtain ⟨r, hr, hle⟩ := hξ
  have hv : Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have e₃' : Z.1 = Punctured.rep ξ q := e₃
  have hd := (Punctured.differentiableAt_jetExpr hab (mem_univ τ) hq (z := Z) (e₃' ▸ hv)).2
  have hline : HasDerivAt (fun t : ℝ => (t, Z)) ((1 : ℝ), (0 : TR.Jet d)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ Z)
  have hin : ∀ t : ℝ, (q, t, Punctured.rep ξ q) ∈
      Punctured.puncturedStrip C ×ˢ (univ : Set ℝ) ×ˢ ball (0 : Fin d → ℂ) ρ :=
    fun t => ⟨hq, mem_univ _, hv⟩
  have hι : ContDiff ℝ ∞ fun t : ℝ => (q, t, Punctured.rep ξ q) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hA : DifferentiableAt ℝ (fun t => a q (t, Punctured.rep ξ q)) τ :=
    (contDiffOn_univ.1 (hab.contDiffOn_lead.comp hι.contDiffOn fun t _ => hin t)).differentiable
      (by simp) τ
  have hB : DifferentiableAt ℝ (fun t => b q (t, Punctured.rep ξ q)) τ :=
    (contDiffOn_univ.1 (hab.contDiffOn_zero.comp hι.contDiffOn fun t _ => hin t)).differentiable
      (by simp) τ
  refine (hd.hasFDerivAt.comp_hasDerivAt τ hline).unique ?_
  refine ((((hA.hasDerivAt.clm_apply (hasDerivAt_const τ Z.2.2)).const_add Z.2.1).add
    (hB.hasDerivAt.const_smul (Punctured.scale C q))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
  simp [TR.jetExpr, Punctured.scaledZero, e₃']

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative in the time, at the time `τ`, of the structures `F_t` applied to `∂u/∂y`, with a
minus sign: what the time adds to the right-hand side of the linearised equation. -/
def timeField (F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) (u : ℂ → X) (z : ℂ) :
    Fin d → ℂ :=
  -deriv (fun t => (show Fin d → ℂ from
    F t z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z Complex.I))) τ

/-- The structure of the family at the point `z` of the disk and `y` of the manifold, as an
endomorphism of the model space. -/
def flatStructure (F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (z : ℂ) (y : X) (t : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  F t z y

variable {F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}

/-- The structures have a derivative in the time where the coefficients have, and it gives the
derivatives of the coefficients. -/
theorem exists_hasDerivAt_flatStructure (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) univ ρ R' (triangleLead Φ F) (triangleZero Φ F))
    (τ : ℝ) {q : ℝ × ℝ} (hq : q ∈ triangleStrip) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    ∃ A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasDerivAt (flatStructure F (stripPoint q) (Φ (q, w))) A' τ ∧
      HasDerivAt (fun t => triangleLead Φ F q (t, w)) ((GLUB.fibreDeriv Φ (q, w)).inverse.comp
        (A'.comp (GLUB.fibreDeriv Φ (q, w)))) τ ∧
      HasDerivAt (fun t => triangleZero Φ F q (t, w))
        ((GLUB.fibreDeriv Φ (q, w)).inverse (A' (GLUB.baseDeriv Φ (q, w) (0, 1)))) τ := by
  set E := GLUB.fibreDeriv Φ (q, w)
  have hE : E.IsInvertible := hc.isInvertible _ (hc.subset_source ⟨hq, hw⟩)
  have hz : stripPoint q = trianglePoint q := FloerAnalysis.Orientation.stripPoint_eq_stripMap q
  have hlead : ∀ t, triangleLead Φ F q (t, w) =
      E.inverse.comp ((flatStructure F (stripPoint q) (Φ (q, w)) t).comp E) := fun t => by
    rw [hz]; rfl
  have hzero : ∀ t, triangleZero Φ F q (t, w) = E.inverse (GLUB.baseDeriv Φ (q, w) (1, 0) +
      flatStructure F (stripPoint q) (Φ (q, w)) t (GLUB.baseDeriv Φ (q, w) (0, 1))) := fun t => by
    rw [hz]; rfl
  have hd : DifferentiableAt ℝ (fun t => triangleLead Φ F q (t, w)) τ :=
    (contDiffOn_univ.1 (hab.contDiffOn_lead.comp (f := fun t : ℝ => (q, t, w))
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun t _ => ⟨puncturedStrip_zero.symm ▸ hq, mem_univ _, hw⟩)).differentiable (by simp) τ
  have hback : ∀ t, flatStructure F (stripPoint q) (Φ (q, w)) t =
      E.comp ((triangleLead Φ F q (t, w)).comp E.inverse) := fun t => by
    ext1 v
    simp [hlead, hE.self_apply_inverse]
  obtain ⟨A', hA⟩ : ∃ A', HasDerivAt (flatStructure F (stripPoint q) (Φ (q, w))) A' τ := by
    rw [show flatStructure F (stripPoint q) (Φ (q, w)) = _ from funext hback]
    exact ⟨_, (hasDerivAt_const τ E).clm_comp (hd.hasDerivAt.clm_comp
      (hasDerivAt_const τ E.inverse))⟩
  refine ⟨A', hA, ?_, ?_⟩
  · rw [funext hlead]
    exact ((hasDerivAt_const τ E.inverse).clm_comp (hA.clm_comp (hasDerivAt_const τ E))).congr_deriv
      (by simp)
  · rw [funext hzero]
    exact ((hasDerivAt_const τ E.inverse).clm_apply ((hA.clm_apply
      (hasDerivAt_const τ _)).const_add _)).congr_deriv (by simp)

variable {τ : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {ξ : PuncturedSections d isSpaced_zero p}

/-- A point of the open disk is the point of the disk of a point of the open strip. -/
private theorem exists_eq_stripPoint {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ q ∈ openStrip, stripPoint q = z := by
  have hz' := mem_ball_zero_iff.1 hz
  exact ⟨equivRealProdCLM (stripInv z), ⟨⟨HeegaardFloer.re_stripInv_pos hz',
    HeegaardFloer.re_stripInv_lt_one hz'⟩, mem_univ _⟩, by
      rw [stripPoint_eq, ContinuousLinearEquiv.symm_apply_apply,
        HeegaardFloer.stripMap_stripInv hz']⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The values of the section of a triangle. -/
theorem chart_rep_eq (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {q : ℝ × ℝ}
    (hq : q ∈ triangleStrip) : Φ (q, Punctured.rep ξ q) = diskExtension u (stripPoint q) := by
  rw [← hξ.2 q hq, FloerAnalysis.Orientation.stripPoint_eq_stripMap]
  rfl

/-- The structures applied to `∂u/∂y` have a derivative in the time. -/
theorem hasDerivAt_timeField (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) univ ρ R' (triangleLead Φ F) (triangleZero Φ F))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun t => (show Fin d → ℂ from F t z (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I)))
      (-timeField F τ (diskExtension u) z) τ := by
  obtain ⟨q, hq, rfl⟩ := exists_eq_stripPoint hz
  have hqt := openStrip_subset_triangleStrip hq
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨A', hA, -⟩ := exists_hasDerivAt_flatStructure hc hab τ hqt
    (mem_ball_zero_iff.2 ((hle q).trans_lt hr))
  rw [chart_rep_eq hξ hqt] at hA
  rw [timeField, neg_neg]
  exact (hA.clm_apply (hasDerivAt_const τ _)).differentiableAt.hasDerivAt

/-- A structure and its derivative anticommute, so numbers pass to their conjugates. -/
theorem scaleBy_anticomm {A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : ∀ w, A' (A w) = -A (A' w))
    (hA : ∀ w, A (A w) = -w) (c : ℂ) (e : Fin d → ℂ) :
    A' ((Complex.I * c).re • e + (Complex.I * c).im • A e) = scaleBy (conj c) A (A' (A e)) := by
  simp only [scaleBy, map_add, map_smul, map_neg, h, hA, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  module

/-- The derivative, in the coordinates of the strip, of a holomorphic map of the disk. -/
theorem flatDeriv_comp_stripPoint {w : ℂ → X} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hq : q ∈ openStrip) {g : ℝ × ℝ → X} (hg : g =ᶠ[𝓝 q] w ∘ stripPoint)
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w (stripPoint q))
    (hA : GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) Complex.I =
      A (GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) 1)) :
    GLUB.flatDeriv (E := Fin d → ℂ) g q (0, 1) =
      (Complex.I * stripRate q).re • GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) 1 +
        (Complex.I * stripRate q).im • A (GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) 1) := by
  have hS := hasFDerivAt_stripPoint hq
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) q hw
    hS.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hS.fderiv, ← hg.mfderiv_eq] at hcomp
  have h1 := ContinuousLinearMap.ext_iff.1 hcomp (0, 1)
  have e : ∀ c : ℂ, GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) c =
      c.re • GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) 1 +
        c.im • GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q) Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [← hA, ← e]
  refine h1.trans (congrArg (GLUB.flatDeriv (E := Fin d → ℂ) w (stripPoint q)) ?_)
  show stripRate q * equivRealProdCLM.symm (0, 1) = _
  rw [Complex.equivRealProdCLM_symm_apply]
  simp [mul_comm]

/-- **The derivative of the coefficients in the time, in the frame.**  At a holomorphic triangle the
derivatives of the two coefficients in the time add up to that of the structures, applied to `∂u/∂y`
and read in the frame, up to an invertible factor. -/
theorem deriv_coefficients_eq (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) univ ρ R' (triangleLead Φ F) (triangleZero Φ F))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
      F τ z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hsq : ∀ t, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, F t z q (F t z q w) = -w) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) :
    deriv (fun t => triangleLead Φ F q (t, Punctured.rep ξ q)) τ
          (fderiv ℝ (Punctured.rep ξ) q (0, 1)) +
        deriv (fun t => triangleZero Φ F q (t, Punctured.rep ξ q)) τ =
      -(triangleRep Φ (F τ) (Punctured.rep ξ)).coframe q
        (scaleBy (conj (stripRate q))
          (flatStructure F (stripPoint q) (diskExtension u (stripPoint q)) τ)
          (timeField F τ (diskExtension u) (stripPoint q))) := by
  have hqt : q ∈ FloerAnalysis.triangleStrip := openStrip_subset_triangleStrip hq
  have hz : stripPoint q ∈ ball (0 : ℂ) 1 := by
    rw [stripPoint_eq]
    exact FloerAnalysis.StripDisc.stripMap_mem_ball (re_symm_mem hq)
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ
  have hmem : Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  obtain ⟨A', hA, hlead, hzero⟩ := exists_hasDerivAt_flatStructure hc hab τ hqt hmem
  have hmap := chart_rep_eq hξ hqt
  rw [hmap] at hA
  have hN : timeField F τ (diskExtension u) (stripPoint q) =
      -A' (flatStructure F (stripPoint q) (diskExtension u (stripPoint q)) τ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (stripPoint q) (1 : ℂ))) := by
    rw [timeField, heq _ hz]
    exact congrArg _ ((hA.clm_apply (hasDerivAt_const τ _)).congr_deriv
      ((congrArg _ (map_zero _)).trans (add_zero _))).deriv
  have hanti : ∀ w, A' (flatStructure F (stripPoint q) (diskExtension u (stripPoint q)) τ w) =
      -flatStructure F (stripPoint q) (diskExtension u (stripPoint q)) τ (A' w) := fun w => by
    have h := hA.clm_apply (hA.clm_apply (hasDerivAt_const τ w))
    have h0 := h.unique ((hasDerivAt_const τ (-w)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hsq t _ hz _ w))
    simp only [map_zero, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hV : (q, Punctured.rep ξ q) ∈ V := hc.subset_source ⟨hqt, hmem⟩
  have hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, Punctured.rep ξ q) :=
    (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp)
  have hf : DifferentiableAt ℝ (Punctured.rep ξ) q :=
    ((Punctured.interior_strip_eq_openStrip ▸
      contDiffOn_rep_of_isTriangleSection hc hu hξ).contDiffAt
        (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp)
  have hnear : (fun p => Φ (p, Punctured.rep ξ p)) =ᶠ[𝓝 q] diskExtension u ∘ stripPoint := by
    filter_upwards [isOpen_openStrip.mem_nhds hq] with p hp
    exact chart_rep_eq hξ (openStrip_subset_triangleStrip hp)
  have hd := (GLUB.mfderiv_chart_section hΦ hf (0, 1)).symm.trans
    (flatDeriv_comp_stripPoint hq hnear
      ((hu.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) (heq _ hz))
  rw [hlead.deriv, hzero.deriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add, ← map_add, add_comm, hd, hN]
  refine (congrArg _ (scaleBy_anticomm hanti (hsq τ _ hz _) _ _)).trans ?_
  rw [map_neg, map_neg, neg_neg]
  rfl

/-- A smooth map that vanishes off a compact part of the triangle is a good right-hand side. -/
theorem mem_triangleTargets_of_isCompact {g : ℝ × ℝ → Fin d → ℂ}
    (hg : ContDiffOn ℝ ∞ g triangleStrip) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ triangleStrip) (h0 : ∀ q ∉ K, g q = 0) : g ∈ triangleTargets d := by
  refine mem_triangleTargets_iff.2 ⟨fun q hq => h0 q fun h => hq (hKs h), hg, fun σ => ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hK.isBounded.exists_norm_le
    refine (Orientation.EndLimit.const 0 σ).congr (T₀ := |S| + 1) fun q _ ht => h0 q fun h => ?_
    have h1 : ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have h2 := (norm_snd_le q).trans (hS q h)
    rw [Real.norm_eq_abs] at h2
    linarith [le_abs_self S]
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := endWeight) fun q hq =>
      (contDiffAt_endWeight (hKs hq)).continuousAt.continuousWithinAt
    refine (Orientation.EndLimit.const 0 (-1)).congr (T₀ := |M| + 2) fun q _ ht => h0 _ fun h => ?_
    have hq : |M| + 2 ≤ -q.2 := by simpa using ht
    have h1 := (abs_cornerHeight_cornerPoint (q := q) (by linarith [abs_nonneg M])).1
    have h2 := (le_endWeight (FarFloer.ContactIndependence.cornerPoint q)).2
    have h3 := (Real.le_norm_self _).trans (hM _ h)
    linarith [le_abs_self M]

/-- The derivative in an open direction of a map that is smooth up to an edge is smooth up to it. -/
theorem contDiffOn_deriv_time {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {H : (ℝ × ℝ) × ℝ → Z}
    (hH : ContDiffOn ℝ ∞ H (S ×ˢ univ)) (τ : ℝ) :
    ContDiffOn ℝ ∞ (fun q => deriv (fun t => H (q, t)) τ) S := by
  refine (((hH.fderivWithin (hS.prod uniqueDiffOn_univ) le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ × ℝ), (1 : ℝ))))).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun q hq => ⟨hq, mem_univ τ⟩).congr fun q hq => ?_
  exact (hasDerivWithinAt_univ.1 ((hH.differentiableOn (by simp) (q, τ)
    ⟨hq, mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt τ
      ((hasDerivAt_const τ q).prodMk (hasDerivAt_id τ)).hasDerivWithinAt
        fun t _ => ⟨hq, mem_univ t⟩)).deriv

/-- **The derivative in the time is a good right-hand side**, for a good unknown and structures that
do not depend on the time near the vertices.  In the frame it is, up to an invertible factor, the
derivative of the structures applied to `∂u/∂y`. -/
theorem exists_triangleTargetEmb_time (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) univ ρ R' (triangleLead Φ F) (triangleZero Φ F))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) (hf : Punctured.rep ξ ∈ triangleSections d)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
      F τ z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hsq : ∀ t, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, F t z q (F t z q w) = -w) {T : ℝ}
    (hT : ∀ t, ∀ q ∈ triangleStrip, (trianglePoint q ∈ incomingEnd T ∨
      Complex.I * trianglePoint q ∈ incomingEnd T ∨ trianglePoint q ∈ outgoingEnd T) →
        F t (trianglePoint q) = F τ (trianglePoint q)) :
    ∃ g : triangleTargetSubmodule d, triangleTargetEmb hp' g =
        fderiv ℝ (puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ) (1, 0) ∧
      ∀ q ∈ openStrip, (triangleRep Φ (F τ) (Punctured.rep ξ)).frame q
        ((g : ℝ × ℝ → Fin d → ℂ) q) = -(triangleWeight q • scaleBy (conj (stripRate q))
          (F τ (stripPoint q) (diskExtension u (stripPoint q)))
          (timeField F τ (diskExtension u) (stripPoint q))) := by
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ
  have hsm := hf.1.2.1
  have hin : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => (a.1, a.2, Punctured.rep ξ a.1))
      (triangleStrip ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (hsm.comp contDiffOn_fst fun a ha => ha.1))
  have hmaps : MapsTo (fun a : (ℝ × ℝ) × ℝ => (a.1, a.2, Punctured.rep ξ a.1))
      (triangleStrip ×ˢ univ) (Punctured.puncturedStrip {0} ×ˢ univ ×ˢ ball 0 ρ) := fun a ha =>
    ⟨puncturedStrip_zero.symm ▸ ha.1, mem_univ _, mem_ball_zero_iff.2 ((hle _).trans_lt hr)⟩
  have hA := contDiffOn_deriv_time uniqueDiffOn_triangleStrip (hab.contDiffOn_lead.comp hin hmaps) τ
  have hB := contDiffOn_deriv_time uniqueDiffOn_triangleStrip (hab.contDiffOn_zero.comp hin hmaps) τ
  have hd : ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ (Punctured.rep ξ) strip q (0, 1))
      triangleStrip := ((hsm.fderivWithin uniqueDiffOn_triangleStrip le_rfl).clm_apply
    contDiffOn_const).congr fun q hq => by rw [fderivWithin_triangleStrip _ hq]
  set G : ℝ × ℝ → Fin d → ℂ := triangleStrip.indicator fun q => triangleWeight q •
    (deriv (fun t => triangleLead Φ F q (t, Punctured.rep ξ q)) τ
      (fderivWithin ℝ (Punctured.rep ξ) strip q (0, 1)) +
        deriv (fun t => triangleZero Φ F q (t, Punctured.rep ξ q)) τ) with hGdef
  have hG : ContDiffOn ℝ ∞ G triangleStrip := (ContDiffOn.smul (fun q hq =>
    (contDiffAt_triangleWeight hq.2).contDiffWithinAt) ((hA.clm_apply hd).add hB)).congr
      fun q hq => indicator_of_mem hq _
  obtain ⟨K, hKs, hK, hend⟩ := exists_compact_of_notMem_ends T
  have h0 : ∀ q ∉ K, G q = 0 := fun q hqK => by
    by_cases hq : q ∈ triangleStrip
    · have h := fun t => hT t q hq (hend q ⟨hq, hqK⟩)
      rw [hGdef, indicator_of_mem hq]
      simp only [triangleLead, triangleZero, h, deriv_const, zero_apply, add_zero, smul_zero]
    · exact indicator_of_notMem hq _
  have hnear : ∀ q ∈ openStrip, strip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) fun a ha => ⟨Ioo_subset_Icc_self ha.1, ha.2⟩
  have hopen : ∀ q ∈ openStrip, G q = triangleWeight q •
      (deriv (fun t => triangleLead Φ F q (t, Punctured.rep ξ q)) τ
        (fderiv ℝ (Punctured.rep ξ) q (0, 1)) +
          deriv (fun t => triangleZero Φ F q (t, Punctured.rep ξ q)) τ) := fun q hq => by
    rw [hGdef, indicator_of_mem (openStrip_subset_triangleStrip hq),
      fderivWithin_of_mem_nhds (hnear q hq)]
  refine ⟨⟨G, mem_triangleTargets_of_isCompact hG hK hKs h0⟩, Lp.ext ?_, fun q hq => ?_⟩
  swap
  · show (triangleRep Φ (F τ) (Punctured.rep ξ)).frame q (G q) = _
    have hframe := (frame_comp_coframe_triangleRep (K := F τ) hc (fun q _ => (hle q).trans_lt hr)
      (openStrip_subset_triangleStrip hq)).1
    rw [hopen q hq, deriv_coefficients_eq hc hab hξ hu heq hsq hq, smul_neg, map_neg, map_smul]
    exact congrArg (fun w => -(triangleWeight q • w)) (ContinuousLinearMap.ext_iff.1 hframe _)
  filter_upwards [triangleTargetEmb_ae_eq hp' ⟨G, mem_triangleTargets_of_isCompact hG hK hKs h0⟩,
    fderiv_puncturedMap_time_ae hp hp' hab ⟨r, hr, hle⟩ (τ := τ), Punctured.jet_ae_eq_fderiv ξ
      ((hsm.mono openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)),
    ae_mem_openStrip] with q h₁ h₂ h₃ hq
  rw [h₁, h₂, h₃, map_smul, ← smul_add]
  show scaleRatio q • G q = _
  rw [hopen q hq, smul_smul, scaleRatio,
    div_mul_cancel₀ _ (triangleWeight_pos (openStrip_subset_triangleStrip hq).2).ne']

end Published2.Links.HolomorphicPolygon

end
