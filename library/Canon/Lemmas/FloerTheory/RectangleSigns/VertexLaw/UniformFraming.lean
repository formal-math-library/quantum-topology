/-
One column and the value at the disc frame the linearisations near the spliced sections.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomInverse
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.BandPrior
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.BandDerivative

/-!
# Framing near the spliced sections

The glued linearisation with the cut off column and the normalisations has an inverse bounded in
the neck.  Near the spliced section and the height of the rectangle the derivative of the equation
of nearby heights differs little from it, and its height column little from the cut off one.  So
all columns between these two and the value of a form at the point of the disc complete that
derivative to a bijection, with bounds that do not depend on the neck (Ozsváth and Szabó, proof of
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.bijective_column_form_of_near`: the perturbation.
* `FloerTheory.RectangleSigns.exists_uniform_framing`: the framing.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- An operator that, read through bijections, is near one with a bounded inverse completed by a
column and normalisations is completed by a near column and the normalisations read back. -/
theorem bijective_column_form_of_near {W' W E' E K : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {L₀ : W' →L[ℝ] E'} {col : E'} {F : W' → K} (e : (W' × ℝ) ≃L[ℝ] E' × K)
    (he : ∀ z, e z = (L₀ z.1 + z.2 • col, F z.1)) {Mi : ℝ}
    (hMi : ‖(e.symm : E' × K →L[ℝ] W' × ℝ)‖ ≤ Mi)
    {fr : W' →L[ℝ] W} (hfr : Function.Bijective fr) {Z : E →L[ℝ] E'} (hZ : Function.Bijective Z)
    {pr : K → ℝ} (hpr : Function.Bijective pr) {L : W →L[ℝ] E} {ψ : E} {g : W → ℝ}
    (hg : ∀ w, g (fr w) = pr (F w)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : ∀ w, ‖Z (L (fr w)) - L₀ w‖ ≤ a * ‖w‖) (hψ : ‖Z ψ - col‖ ≤ b)
    (hsmall : Mi * (a + b) ≤ 1 / 2) :
    Function.Bijective fun z : W × ℝ => (L z.1 + z.2 • ψ, g z.1) := by
  let D : W' × ℝ →L[ℝ] E' × K :=
    (((Z.comp (L.comp fr)) - L₀).comp (ContinuousLinearMap.fst ℝ W' ℝ) +
      (ContinuousLinearMap.snd ℝ W' ℝ).smulRight (Z ψ - col)).prod 0
  have hD : ‖D‖ ≤ a + b := ContinuousLinearMap.opNorm_le_bound _ (add_nonneg ha hb) fun z => by
    show ‖((Z (L (fr z.1)) - L₀ z.1 + z.2 • (Z ψ - col), (0 : K)) : E' × K)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), add_mul]
    refine norm_add_le_of_le ((hL z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) ha)) ?_
    rw [norm_smul, mul_comm b]
    exact mul_le_mul (norm_snd_le z) hψ (norm_nonneg _) (norm_nonneg _)
  obtain ⟨e', he', -⟩ := Punctured.exists_equiv_of_norm_mul_le e D ((mul_le_mul hD hMi
    (norm_nonneg _) (add_nonneg ha hb)).trans (by linarith))
  have hsq : (fun z => ((Z (L z.1 + z.2 • ψ) : E'), g z.1)) ∘ (fun z => (fr z.1, z.2)) =
      (fun y => (y.1, pr y.2)) ∘ e' := funext fun z => by
    show ((Z (L (fr z.1) + z.2 • ψ) : E'), g (fr z.1)) = ((e' z).1, pr (e' z).2)
    have hDz : D z = (Z (L (fr z.1)) - L₀ z.1 + z.2 • (Z ψ - col), 0) := rfl
    rw [hg, he', he, hDz, map_add, map_smul]
    refine Prod.ext ?_ (by simp)
    show _ = L₀ z.1 + z.2 • col + (Z (L (fr z.1)) - L₀ z.1 + z.2 • (Z ψ - col))
    rw [smul_sub]
    abel_nf
  have h₁ : Function.Bijective fun z : W' × ℝ => (fr z.1, z.2) :=
    hfr.prodMap Function.bijective_id
  have h₂ := (Function.bijective_id (α := E')).prodMap hpr |>.comp e'.bijective
  have h₃ : Function.Bijective fun z : W × ℝ => ((Z (L z.1 + z.2 • ψ) : E'), g z.1) :=
    (Function.Bijective.of_comp_iff _ h₁).1 (hsq ▸ h₂)
  exact ((hZ.prodMap Function.bijective_id).of_comp_iff' _).1 h₃

/-- A change of the operator in two steps, one near after division and one near outright, is a
small change. -/
theorem bijective_column_form_of_close {W' W E' E K : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {L₀ L₁' : W' →L[ℝ] E'} {col₀ : E} {F : W' → K} (S : E →L[ℝ] E') (M : E →L[ℝ] E)
    (e : (W' × ℝ) ≃L[ℝ] E' × K) (he : ∀ z, e z = (L₀ z.1 + z.2 • S col₀, F z.1)) {Mi : ℝ}
    (hMi : ‖(e.symm : E' × K →L[ℝ] W' × ℝ)‖ ≤ Mi)
    {fr : W' →L[ℝ] W} (hfr : Function.Bijective fr) {K' : ℝ} (hK' : 0 ≤ K')
    (hfrn : ∀ u, ‖fr u‖ ≤ K' * ‖u‖) (hS : Function.Bijective S) (hM : Function.Bijective M)
    {Ks : ℝ} (hSn : ‖S‖ ≤ Ks) {pr : K → ℝ} (hpr : Function.Bijective pr) {g : W → ℝ}
    (hg : ∀ u, g (fr u) = pr (F u)) (D D₁ : ℝ × W →L[ℝ] E)
    (hD₁ : ∀ u, L₁' u = S (M (D₁ (0, fr u)))) {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 ≤ b)
    (hnear : ∀ u, ‖L₁' u - L₀ u‖ ≤ b * ‖u‖) (hsec : ∀ v, ‖M (D (0, v) - D₁ (0, v))‖ ≤ θ * ‖v‖)
    (hcol : ‖M (D (1, 0)) - col₀‖ ≤ θ) {colb : E} (hcolb : M colb = col₀) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hsmall : Mi * (Ks * (θ * K') + b + Ks * θ) ≤ 1 / 2) :
    Function.Bijective fun z : W × ℝ =>
      (D (0, z.1) + z.2 • ((1 - a) • colb + a • D (1, 0)), g z.1) := by
  have hKs : 0 ≤ Ks := (norm_nonneg S).trans hSn
  refine bijective_column_form_of_near (Z := S.comp M) e he hMi hfr (hS.comp hM) hpr
    (L := D.comp (ContinuousLinearMap.inr ℝ ℝ W)) hg
    (a := Ks * (θ * K') + b) (b := Ks * θ) (by positivity) (by positivity) (fun u => ?_) ?_ hsmall
  · have e₁ : ‖S (M (D (0, fr u) - D₁ (0, fr u)))‖ ≤ Ks * (θ * K') * ‖u‖ := by
      refine (S.le_of_opNorm_le hSn _).trans ?_
      rw [mul_assoc Ks, mul_assoc θ]
      exact mul_le_mul_of_nonneg_left ((hsec (fr u)).trans
        (mul_le_mul_of_nonneg_left (hfrn u) hθ)) hKs
    show ‖S (M (D (0, fr u))) - L₀ u‖ ≤ _
    rw [show S (M (D (0, fr u))) - L₀ u =
        S (M (D (0, fr u) - D₁ (0, fr u))) + (L₁' u - L₀ u) by
      rw [hD₁ u, map_sub, map_sub]
      exact (sub_add_sub_cancel _ _ _).symm, add_mul]
    exact norm_add_le_of_le e₁ (hnear u)
  · show ‖S (M _) - S col₀‖ ≤ _
    rw [← map_sub S]
    refine (S.le_of_opNorm_le hSn _).trans (mul_le_mul_of_nonneg_left ?_ hKs)
    rw [map_add, map_smul, map_smul, hcolb,
      show (1 - a) • col₀ + a • M (D (1, 0)) - col₀ = a • (M (D (1, 0)) - col₀) by module,
      norm_smul, Real.norm_of_nonneg ha.1]
    exact (mul_le_mul ha.2 hcol (norm_nonneg _) zero_le_one).trans_eq (one_mul θ)

/-- Where one of two factors is trivial the other gives a bijection of the product. -/
theorem bijective_other_factor {G : Bool → Type*} [∀ k, AddCommGroup (G k)] {j : Bool}
    [Subsingleton (G j)] {e : G (!j) → ℝ} (he : Function.Bijective e) :
    Function.Bijective fun f : ∀ k, G k => e (f !j) := by
  refine ⟨fun f f' h => funext fun k => ?_, fun r => ?_⟩
  · rcases Bool.eq_or_eq_not k j with rfl | rfl
    · exact Subsingleton.elim _ _
    · exact he.injective h
  · obtain ⟨g, hg⟩ := he.surjective r
    exact ⟨Function.update (fun _ => 0) (!j) g, by simp [hg]⟩

/-- The linearisations at two sections near in norm, with bounded constants. -/
theorem norm_deriv_sub_le_of_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Jets μ p V W}
    {c : Coefficients μ p V} {x y : W} (hx : c.InBall J x) (hy : c.InBall J y) {Bc L A ε : ℝ}
    (hB : c.bound ≤ Bc) (hL : J.supConst ≤ L ∧ ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L) (hA : ‖J.dt x‖ ≤ A)
    (hε : ‖y - x‖ ≤ ε) (u : W) :
    ‖c.deriv J hy u - c.deriv J hx u‖ ≤ Bc * L * (2 * L + L * A + L) * ε * ‖u‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := hL
  rw [norm_sub_rev]
  refine (FarFloer.Signs.norm_deriv_sub_deriv_le_of_near hx hy u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have h₀ := J.supConst_nonneg
  have hL₀ : 0 ≤ L := h₀.trans h₁
  have hB₀ : 0 ≤ Bc := c.bound_nonneg.trans hB
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hc₀ := c.bound_nonneg
  gcongr

/-- A tolerance of the column and, for all radii of its Lipschitz bound, one of the section. -/
theorem exists_framing_constants {Mi Ks K' Bc L A Kr r δ₀ : ℝ} (hMi : 0 < Mi) (hKs : 0 ≤ Ks)
    (hK' : 0 ≤ K') (hBc : 0 ≤ Bc) (hL : 0 ≤ L) (hA : 0 ≤ A) (hKr : 0 ≤ Kr) (hr : 0 < r)
    (hδ₀ : 0 < δ₀) :
    ∃ θ > 0, ∀ ρ₁ > 0, ∃ δ₁ > 0, δ₁ < ρ₁ ∧ δ₁ ≤ δ₀ ∧ Kr * δ₁ ≤ r / 8 ∧
      Mi * (Ks * (θ * K') + Bc * L * (2 * L + L * A + L) * K' * δ₁ + Ks * θ) ≤ 1 / 2 := by
  set Q := Bc * L * (2 * L + L * A + L) * K'
  have hQ : 0 ≤ Q := by positivity
  set θ := 1 / (4 * (Mi * ((Ks + 1) * (K' + 1))))
  have hθ : 0 < θ := by positivity
  have hθd : θ * (4 * (Mi * ((Ks + 1) * (K' + 1)))) = 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨θ, hθ, fun ρ₁ hρ₁ => ?_⟩
  set δ₁ := min (min (ρ₁ / 2) δ₀) (min (r / 8 / (Kr + 1)) (1 / (4 * (Mi * Q) + 1)))
  have hδ₁ : 0 < δ₁ := by positivity
  have e₁ : δ₁ * (Kr + 1) ≤ r / 8 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ : δ₁ * (4 * (Mi * Q) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ : 0 ≤ Mi * θ * (K' + 1) := by positivity
  exact ⟨δ₁, hδ₁, ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁),
    (min_le_left _ _).trans (min_le_right _ _), by linarith, by linarith⟩

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j : Bool} {C : Bool → Finset ℝ}
  {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
  [∀ k, NormedSpace ℝ (G k)] {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- The value at the point moved beyond the neck is the glued normalisation of the disc. -/
theorem value_frameSections_eq (hC₀ : C (!j) = ∅) {T : ℝ} (hN : IsLongNeck C T) {p₀ : ℝ × ℝ}
    (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) (hTp : 4 * (|p₀.2| + 1) ≤ T) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {e₂ : G (!j) → ℝ}
    (hℓ : ∀ ζ : PuncturedSections d (hC !j) p, e₂ ((P !j).functional ζ) = ℓ (rep ζ p₀))
    (u : PuncturedSections d (hN.isSpaced hC) p) :
    ℓ (rep (frameSections hC hC₀ hN u) (p₀ + (0, 2 * GLUA.pieceShift T j))) =
      e₂ (gluedFunctional P hN (!j) u) := by
  rw [rep_frameSections]
  refine Eq.trans ?_ (hℓ _).symm
  refine congrArg ℓ (Eq.trans ?_ (rep_shiftSections_res hN hC₀ hp₀ hTp u).symm)
  cases j <;> simp [GLUA.pieceShift, glueShift, add_assoc]

/-- A section near the spliced one is the reading of a glued section near it. -/
theorem exists_glued_reading_near (hC₀ : C (!j) = ∅) {T r K' δ₁ : ℝ} (hN : IsLongNeck C T)
    (hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2) (hK' : 0 ≤ K')
    (hfr : ∀ u : PuncturedSections d (hN.isSpaced hC) p,
      ‖u‖ ≤ K' * ‖frameSections hC hC₀ hN u‖)
    {ξ : PuncturedSections d (hC j) p}
    (hξ : ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁)
    (hsmall : ∀ q, ‖rep (ξ - frameSections hC hC₀ hN (gluedSection P hN)) q‖ ≤ r / 8) :
    ∃ ζ : PuncturedSections d (hN.isSpaced hC) p,
      frameSections hC hC₀ hN (gluedSection P hN + ζ) = ξ ∧ ‖ζ‖ ≤ K' * δ₁ ∧
      (∀ q, ‖rep ξ q‖ ≤ 5 * r / 8) ∧ ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ 5 * r / 8 := by
  set ξT := frameSections hC hC₀ hN (gluedSection P hN) with hξTd
  obtain ⟨ζ, hζ⟩ := (bijective_frameSections (d := d) (p := p) hC₀ hN).2 (ξ - ξT)
  have hξr : ∀ q, ‖rep ξ q‖ ≤ 5 * r / 8 := fun q => by
    have e := norm_add_le (rep ξT q) (rep (ξ - ξT) q)
    rw [← Pi.add_apply, ← map_add rep, add_sub_cancel] at e
    have h₀ : ‖rep ξT q‖ ≤ r / 2 :=
      (congrArg norm (rep_frameSections hC₀ hN _ q)).trans_le (hbase _)
    linarith [hsmall q]
  have hfr₁ : frameSections hC hC₀ hN (gluedSection P hN + ζ) = ξ :=
    ((frameSections hC hC₀ hN).map_add _ _).trans
      ((congrArg (ξT + ·) hζ).trans (add_sub_cancel ξT ξ))
  refine ⟨ζ, hfr₁, (hfr ζ).trans (mul_le_mul_of_nonneg_left (hζ ▸ hξ) hK'), hξr, fun q => ?_⟩
  have e : rep (gluedSection P hN + ζ) q = rep ξ (q + (0, -glueShift T j)) := by
    rw [← hfr₁, rep_frameSections, add_assoc]
    simp [← Prod.zero_eq_mk]
  rw [e]
  exact hξr _

/-- The move of the values to the glued strip is a bijection. -/
theorem bijective_shiftValue_translate {C C' : Finset ℝ} (hC : IsSpaced C)
    (hC' : IsSpaced C') {τ : ℝ} (h : C' = C.image (· + τ)) :
    Function.Bijective (shiftValue (isShiftCut_translate h) :
      Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')) := by
  obtain ⟨-, Z, -, hZ, -⟩ := FarFloer.Signs.exists_equiv_translate (d := d) (p := p) hC hC' h
  have e : (Z : Lp (Fin d → ℂ) p (puncturedMeasure C) → _) =
      shiftValue (isShiftCut_translate h) := funext hZ
  exact e ▸ Z.bijective

/-- **The perturbation at one neck.**  Near the spliced section and the height the derivative of
the equation, completed by a column near the given one and the form at the point, is bijective. -/
theorem bijective_near_glued [∀ k, CompleteSpace (G k)] [Subsingleton (G j)] {U : Set ℝ}
    {ρ R r T c₀ t : ℝ} {aT : TR.LeadCoeff d ℝ} {bT : TR.ZeroCoeff d ℝ} {w : ℝ → ℝ}
    (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff (C j) U ρ R aT bT) (hcU : c₀ ∈ U) (htU : t ∈ U) (hw : Continuous w)
    {Bw : ℝ} (hBw : ∀ s, |w s| ≤ Bw) (hne : ∀ s, 1 + c₀ * w s ≠ 0) (hr0 : 0 < r) (hr : r < ρ)
    {M₀ : Lp (Fin d → ℂ) p (puncturedMeasure (C j)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hM₀ : ∀ f, M₀ f =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * w q.2)⁻¹ • f q)
    (hM₀b : Function.Bijective M₀)
    {Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p)} (hst : IsStoredJets Jt)
    {c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)}
    (hca : ∀ q e, c.a q e = (1 + c₀ * w (moveTime (glueShift T j) q).2)⁻¹ •
      aT (moveTime (glueShift T j) q) (c₀, e))
    (hcb : ∀ q e, c.b q e = (1 + c₀ * w (moveTime (glueShift T j) q).2)⁻¹ •
      scaledZero (C j) bT (moveTime (glueShift T j) q) (c₀, e))
    (hcr : c.radius = r) {Bc L A : ℝ} (hcB : c.bound ≤ Bc) (hL : 1 + Jt.supConst ≤ L)
    (hA : ‖Jt.dt (gluedSection P hN)‖ ≤ A)
    (hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2)
    {col' colb : Lp (Fin d → ℂ) p (puncturedMeasure (C j))} (hcolb : M₀ colb = col')
    {Mi : ℝ} {hin₀ : c.InBall Jt (gluedSection P hN)}
    (e : (PuncturedSections d (hN.isSpaced hC) p × ℝ) ≃L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k))
    (he : ∀ z, e z = (c.deriv Jt hin₀ z.1 + z.2 • shiftValue (isShiftCut_translate
      (gluePunctures_eq_image (T := T) hC₀)) col', fun k => gluedFunctional P hN k z.1))
    (hen : ‖(e.symm : Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
      PuncturedSections d (hN.isSpaced hC) p × ℝ)‖ ≤ Mi)
    {Ks K' : ℝ} (hKs : ((3 + 0 + 18 * ((C j).card : ℝ)) * (1 + 9 * (C j).card)) = Ks)
    (hK' : 0 ≤ K') (hfr : ∀ ζ : PuncturedSections d (hN.isSpaced hC) p,
      ‖frameSections hC hC₀ hN ζ‖ ≤ K' * ‖ζ‖ ∧ ‖ζ‖ ≤ K' * ‖frameSections hC hC₀ hN ζ‖)
    {θ ρ₁ : ℝ} (hθ : 0 ≤ θ)
    (hlip : ∀ z ∈ closedBall (0 : PuncturedSections d (hC j) p × ℝ) ρ₁,
      ∀ z' ∈ closedBall (0 : PuncturedSections d (hC j) p × ℝ) ρ₁,
      ‖M₀ (heightMap aT bT w (c₀ + z.2, frameSections hC hC₀ hN (gluedSection P hN) + z.1) -
          heightMap aT bT w (c₀, frameSections hC hC₀ hN (gluedSection P hN) + z.1)) -
        M₀ (heightMap aT bT w (c₀ + z'.2, frameSections hC hC₀ hN (gluedSection P hN) + z'.1) -
          heightMap aT bT w (c₀, frameSections hC hC₀ hN (gluedSection P hN) + z'.1)) -
        (z.2 - z'.2) • col'‖ ≤ θ * ‖z - z'‖)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) (hTp : 4 * (|p₀.2| + 1) ≤ T)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (e₂ : G (!j) ≃L[ℝ] ℝ)
    (hℓ : ∀ ζ : PuncturedSections d (hC !j) p, e₂ ((P !j).functional ζ) = ℓ (rep ζ p₀))
    {δ₁ : ℝ} (hδρ : δ₁ < ρ₁) (ht : |t - c₀| ≤ δ₁) {ξ : PuncturedSections d (hC j) p}
    (hξ : ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁)
    (hsmall : ∀ q, ‖rep (ξ - frameSections hC hC₀ hN (gluedSection P hN)) q‖ ≤ r / 8)
    (hMsmall : Mi * (Ks * (θ * K') + Bc * L * (2 * L + L * A + L) * K' * δ₁ + Ks * θ) ≤ 1 / 2)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Function.Bijective fun z : PuncturedSections d (hC j) p × ℝ =>
      (fderiv ℝ (heightMap aT bT w) (t, ξ) (0, z.1) +
        z.2 • ((1 - a) • colb + a • fderiv ℝ (heightMap aT bT w) (t, ξ) (1, 0)),
        ℓ (rep z.1 (p₀ + (0, 2 * GLUA.pieceShift T j)))) := by
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hclosed).completeSpace_coe
  have hgp : gluePunctures C T = (C j).image (· + glueShift T j) := gluePunctures_eq_image hC₀
  let fr := frameSections (d := d) (p := p) hC hC₀ hN
  let Sh : Lp (Fin d → ℂ) p (puncturedMeasure (C j)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) :=
    shiftValue (isShiftCut_translate hgp)
  have hShn : ‖Sh‖ ≤ Ks :=
    (norm_shiftValue_translate_le (hC j) (hN.isSpaced hC) hgp).trans_eq hKs
  have hShb : Function.Bijective Sh :=
    bijective_shiftValue_translate (hC j) (hN.isSpaced hC) hgp
  obtain ⟨ζ, hfr₁, hζn, hξr, hrep⟩ := exists_glued_reading_near (P := P) hC₀ hN hbase hK'
    (fun u => (hfr u).2) hξ hsmall
  obtain ⟨hin₁, hd₁⟩ := exists_deriv_eq_shiftValue hgp hp hp' hab hcU hw hBw hne hM₀ hst hca hcb
    hr hcr (m := r / 8) (by linarith) (ζ := gluedSection P hN + ζ)
    (fun q => by
      have e : ‖rep (fr (gluedSection P hN + ζ)) q‖ = ‖rep ξ q‖ :=
        congrArg (fun u => ‖rep u q‖) hfr₁
      show ‖rep (fr (gluedSection P hN + ζ)) q‖ + _ ≤ r
      linarith [hξr q])
    (fun q => by linarith [hrep q])
  have hdom : ∀ t' ∈ U, (t', ξ) ∈ puncturedDomain (d := d) (hC := hC j) (p := p) U ρ :=
    fun t' ht' => ⟨ht', r, hr, fun q => (hξr q).trans (by linarith)⟩
  obtain ⟨hcol, hsec⟩ := norm_fderiv_band_le (ξ := ξ) hp hp' hab hθ hlip hδρ ht hξ (hdom t htU)
    (hdom c₀ hcU)
  have hd₁' : ∀ u, c.deriv Jt hin₁ u =
      Sh (M₀ (fderiv ℝ (heightMap aT bT w) (c₀, ξ) (0, fr u))) := fun u =>
    (hd₁ u).trans (congrArg (fun z => Sh (M₀ (fderiv ℝ (heightMap aT bT w) (c₀, z) (0, fr u))))
      hfr₁)
  have hS₀ := Jt.supConst_nonneg
  have hL₀ : 0 ≤ L := by linarith
  have hBc : 0 ≤ Bc := c.bound_nonneg.trans hcB
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hδ₁ : 0 ≤ δ₁ := (abs_nonneg _).trans ht
  exact bijective_column_form_of_close (F := fun u k => gluedFunctional P hN k u) (fr := fr)
    (pr := fun f : ∀ k, G k => e₂ (f !j))
    (g := fun u => ℓ (rep u (p₀ + (0, 2 * GLUA.pieceShift T j)))) Sh M₀ e he hen
    (bijective_frameSections hC₀ hN) hK' (fun u => (hfr u).1) hShb hM₀b hShn
    (bijective_other_factor e₂.bijective) (value_frameSections_eq hC₀ hN hp₀ hTp hℓ) _ _ hd₁' hθ
    (b := Bc * L * (2 * L + L * A + L) * (K' * δ₁)) (by positivity)
    (norm_deriv_sub_le_of_bounds hin₀ hin₁ hcB
      ⟨by linarith, hst.norm_le.2.2.trans (by linarith), hst.norm_le.1.trans (by linarith)⟩ hA
      (by rwa [add_sub_cancel_left]))
    hsec hcol hcolb ha (by rwa [← mul_assoc (Bc * L * (2 * L + L * A + L)) K'])

/-- The spliced sections and their readings in the frame are bounded independently of the neck. -/
theorem exists_bound_frame_glued (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) {r : ℝ}
    (hrad : ∀ k, (P k).coeff.radius = r) :
    ∃ E ≥ (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ hN : IsLongNeck C T,
      (∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2) ∧
      (∀ q, 2 * ‖rep (frameSections hC hC₀ hN (gluedSection P hN)) q‖ ≤ r) ∧
      ‖frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ E := by
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) hC₀
  obtain ⟨cN, hcN, hcNb⟩ := exists_glue_norm_le p (CR.realSubspace d) hC
  refine ⟨Kf * (cN * (‖(P false).sol‖ + ‖(P true).sol‖)), mul_nonneg hKf
    (mul_nonneg (zero_le_one.trans hcN) (add_nonneg (norm_nonneg _) (norm_nonneg _))),
    fun T hT1 hN => ?_⟩
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ζ => by
    filter_upwards [hJt ζ, rep_ae_eq ζ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  have hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    norm_rep_le_of_ae_norm_le _ (half_pos hr0).le (by
      filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst, hst (gluedSection P hN)]
        with q h₁ h₂
      rwa [← h₂.1])
  refine ⟨hbase, fun q => ?_, (hfr T hN _).1.trans (mul_le_mul_of_nonneg_left ?_ hKf)⟩
  · rw [rep_frameSections]
    linarith [hbase (q + (0, glueShift T j))]
  · rw [gluedSection, Fintype.sum_bool, mul_add, add_comm]
    exact norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN false).2.2.1 _)
      (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN true).2.2.1 _)

/-- The division by the band speed has a right inverse, the multiplication, and is a bijection. -/
theorem exists_speed_multiplication {C : Finset ℝ} {w : ℝ → ℝ} {c Bw : ℝ} (hw : Continuous w)
    (hBw : ∀ s, |w s| ≤ Bw) (hne : ∀ s, 1 + c * w s ≠ 0)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun q => (1 + c * w q.2)⁻¹ • f q)
    (hM0 : ∀ f, M f = 0 → f = 0) :
    ∃ N : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      (∀ f, N f =ᵐ[puncturedMeasure C] fun q => (1 + c * w q.2) • f q) ∧ (∀ f, M (N f) = f) ∧
      Function.Bijective M := by
  obtain ⟨N, hN⟩ := exists_timeMultiplier (d := d) (p := p) (C := C)
    (m := fun s => 1 + c * w s) (continuous_const.add (continuous_const.mul hw))
    (B := 1 + |c| * Bw) fun s => (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBw s) (abs_nonneg c)))
  have hMN : ∀ f, M (N f) = f := fun f => Lp.ext (by
    filter_upwards [hM (N f), hN f] with q e₁ e₂
    rw [e₁, e₂, smul_smul, inv_mul_cancel₀ (hne _), one_smul])
  exact ⟨N, hN, hMN, (injective_iff_map_eq_zero M).2 hM0, fun f => ⟨N f, hMN f⟩⟩

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
  {h c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {ρ R R₁ R₂ r : ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} [∀ k, CompleteSpace (G k)]
  {Jc₁ Jc₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {η₁ η₂ M₁ M₂ L₁ L₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ}
  {U₁ U₂ : Set ℝ}

omit [∀ k, CompleteSpace (G k)] in
/-- The band cut off of the column is a Lipschitz column of the change of the height near all
spliced sections. -/
theorem exists_band_column_lip
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r)
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    {Kb δ₀ : ℝ} (hKb : 0 ≤ Kb) (hδ₀ : 0 < δ₀) (hδ₀r : δ₀ ≤ r / 2)
    (hδ₀U : closedBall c₀ δ₀ ⊆ Ioo (-bandRadius h) (bandRadius h))
    {F₀ : PuncturedSections d (hC j) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC j) p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z, |z.2| ≤ δ₀ → (∀ q, ‖rep z.1 q‖ ≤ δ₀) →
      ‖F₀ z‖ ≤ Kb * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        bandChange (C j) (heightLead h (Φ j) J) (heightZero h (Φ j) J)
          (deriv (rectangleBandWeight h)) c₀
          z.2 q ((((P j).sol + z.1 : PuncturedSections d (hC j) p) :
            Lp (TR.Jet d) p (puncturedMeasure (C j))) q))
    {M₀ : Lp (Fin d → ℂ) p (puncturedMeasure (C j)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hM₀ : ∀ f, M₀ f =ᵐ[puncturedMeasure (C j)] fun q =>
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • f q)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ Rb ≥ (0 : ℝ), ∃ col' : Lp (Fin d → ℂ) p (puncturedMeasure (C j)),
      ‖col' - col‖ ≤ η ∧ (col' =ᵐ[puncturedMeasure (C j)] fun q => bandCut Rb q.2 • col q) ∧
      (∀ᵐ q ∂puncturedMeasure (C j), Rb + 1 < |q.2| → col' q = 0) ∧
      ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
        ∀ z ∈ closedBall (0 : PuncturedSections d (hC j) p × ℝ) δ₁,
        ∀ z' ∈ closedBall (0 : PuncturedSections d (hC j) p × ℝ) δ₁,
        ‖M₀ (heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J)
              (deriv (rectangleBandWeight h))
              (c₀ + z.2, frameSections hC hC₀ hN (gluedSection P hN) + z.1) -
            heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J)
              (deriv (rectangleBandWeight h))
              (c₀, frameSections hC hC₀ hN (gluedSection P hN) + z.1)) -
          M₀ (heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J)
              (deriv (rectangleBandWeight h))
              (c₀ + z'.2, frameSections hC hC₀ hN (gluedSection P hN) + z'.1) -
            heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J)
              (deriv (rectangleBandWeight h))
              (c₀, frameSections hC hC₀ hN (gluedSection P hN) + z'.1)) -
          (z.2 - z'.2) • col'‖ ≤ θ * ‖z - z'‖ := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  let wf := deriv (rectangleBandWeight h)
  have hw : Continuous wf := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  obtain ⟨Bn, hBn, E₁, hE₁, hnear⟩ := H.exists_isBandNear (p := p) hCj h₁ h₂ hpar hU₁ hU₂ hU₂' hsm
    hr0 hr
  obtain ⟨E₂, hE₂, hglued⟩ := exists_bound_frame_glued (P := P) hp hp' hC₀ hrad
  let E := max E₁ E₂
  let δt := min δ₀ (min η₁ η₂)
  have hδt : 0 < δt := lt_min hδ₀ (lt_min h₁.radius_pos h₂.radius_pos)
  obtain ⟨Kt, hKt, hterm⟩ := exists_band_term_near (C := C j) (hC := hC j) (c := c₀)
    (a₀ := heightLead h (Φ j) J) (b₀ := heightZero h (Φ j) J) hp hp' hr hδt hw hBw hM₀
    (ξ₀ := (P j).sol) ((min_le_left _ _).trans hδ₀r) hKb hF₀
    (fun z ht hz => hF₀v z (ht.trans (min_le_left _ _)) fun q => (hz q).trans (min_le_left _ _))
    (B := Bn) (E := E) hBn (hE₁.trans (le_max_left _ _))
  obtain ⟨ε₁, hε₁, ρ₁, hρ₁, hterm⟩ := hterm θ hθ
  obtain ⟨Rb, hRbN, hRbh, hRb0, hRbη⟩ := ((hnear ε₁ hε₁).and ((eventually_ge_atTop (3 * h)).and
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_norm_cut_sub_le hp' col hη)))).exists
  obtain ⟨Mc, hMc⟩ := exists_timeMultiplier (d := d) (p := p) (C := C j) (m := bandCut Rb)
    (continuous_bandCut Rb) (B := 1) fun s =>
      abs_le.2 ⟨by linarith [(bandCut_mem_Icc Rb s).1], (bandCut_mem_Icc Rb s).2⟩
  have hcol'0 : ∀ᵐ q ∂puncturedMeasure (C j), Rb + 1 < |q.2| → Mc col q = 0 := by
    filter_upwards [hMc col] with q hq hlt
    rw [hq, bandCut_of_ge hlt.le, zero_smul]
  refine ⟨Rb, hRb0, Mc col, hRbη _ (hMc col), hMc col, hcol'0, min ρ₁ δt, lt_min hρ₁ hδt,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  filter_upwards [hRbN, habT, eventually_gt_atTop (Rb + 3), eventually_ge_atTop (1 : ℝ)]
    with T ⟨gJ, g, hgJ, hg0, hgle, hbn⟩ ⟨R', habG⟩ hTRb hT1 hN z hz z' hz'
  let fr := frameSections (d := d) (p := p) hC hC₀ hN
  let ξT := fr (gluedSection P hN)
  obtain ⟨-, hξT, hξTE⟩ := hglued T hT1 hN
  obtain ⟨hlip, -⟩ := hterm Rb R' (Ioo (-bandRadius h) (bandRadius h))
    (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J) habG
    ((closedBall_subset_closedBall (min_le_left _ _)).trans hδ₀U)
    (fun s hs => deriv_bandWeight_eq_zero hh (by
      rcases lt_abs.1 hs with hs | hs
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)))
    gJ (hgJ.trans (le_max_left _ _)) g hg0 hgle
    (hbn δt ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
    ξT hξT (hξTE.trans (le_max_right _ _))
    (ae_frameSections_gluedSection_eq_sol P hC₀ hN (by linarith)) (Mc col) (hMc col)
  exact hlip z (closedBall_subset_closedBall (min_le_left _ _) hz) z'
    (closedBall_subset_closedBall (min_le_left _ _) hz')

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The divided coefficients of the glued family have linearisations at the spliced sections with
bounded inverses once completed by a band column near that of the rectangle. -/
theorem exists_glued_band_inverse
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hc : |c₀| < bandRadius h)
    (hab : IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φ j) J) (heightZero h (Φ j) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (ha₁ : ∀ q e, (P j).coeff.a q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • heightLead h (Φ j) J q (c₀, e))
    (hb₁ : ∀ q e, (P j).coeff.b q e = (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
      scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (ha₂ : ∀ q e, (P !j).coeff.a q e =
      TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hreg₁ : (P j).IsNondegenerateWith col) (hreg₂ : (P !j).IsNondegenerate)
    :
    ∃ Mi > (0 : ℝ), ∃ η > (0 : ℝ), ∃ Bc L A : ℝ, 0 ≤ Bc ∧ 0 ≤ L ∧ 0 ≤ A ∧
      ∀ w₁ (col' : Lp (Fin d → ℂ) p (puncturedMeasure (C j))),
      (∀ᵐ q ∂puncturedMeasure (C j), w₁ < |q.2| → col' q = 0) → ‖col' - col‖ ≤ η →
      ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∃ (Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
          (PuncturedSections d (hN.isSpaced hC) p))
        (c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ))
        (hin : c.InBall Jt (gluedSection P hN))
        (e : (PuncturedSections d (hN.isSpaced hC) p × ℝ) ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k)),
        IsStoredJets Jt ∧
        (∀ q e, c.a q e =
          (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
          heightLead h (glueVertex j T Φ) J (moveTime (glueShift T j) q) (c₀, e)) ∧
        (∀ q e, c.b q e =
          (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
          scaledZero (C j) (heightZero h (glueVertex j T Φ) J)
            (moveTime (glueShift T j) q) (c₀, e)) ∧
        c.radius = r ∧ c.bound ≤ Bc ∧ 1 + Jt.supConst ≤ L ∧
        ‖Jt.dt (gluedSection P hN)‖ ≤ A ∧
        (∀ z, e z = (c.deriv Jt hin z.1 + z.2 • shiftValue (isShiftCut_translate
          (gluePunctures_eq_image (T := T) hC₀)) col', fun k => gluedFunctional P hN k z.1)) ∧
        ‖(e.symm : Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
          PuncturedSections d (hN.isSpaced hC) p × ℝ)‖ ≤ Mi := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  have hcU : c₀ ∈ Ioo (-bandRadius h) (bandRadius h) := ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  -- the pieces, their coefficients and the constants of the gluing
  let R₀ := max (max (R + 1) R₁) (max R₂ 0)
  have hP := H.isJoinedPieces hp hp' (R₀ := R₀)
    ((lt_add_one R).trans_le ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _)) hrad hab hcU hb₁ hb₂
  obtain ⟨B, hB⟩ := H.eventually_glued_coefficients (R₀ := R₀) (le_max_right _ _) hC₀ hCj hrad hr
    h₁ hpar hU₁ hK ha₁ hb₁ ha₂ hb₂
  obtain ⟨S₀, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨Mi, hMi, ηi, hηi, δi, hδi, hinv⟩ :=
    exists_inverse_glued_column P col hp' hclosed hP hreg₁ hreg₂ B S₀
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p (CR.realSubspace d) hC (G := G)
  refine ⟨Mi, hMi, ηi, hηi, |B| + 1, 1 + S₀, cA * (‖(P false).sol‖ + ‖(P true).sol‖),
    add_nonneg (abs_nonneg B) zero_le_one, add_nonneg zero_le_one hS₀,
    mul_nonneg (zero_le_one.trans hcA) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    fun w₁ col' hcol'0 hcolη => ?_⟩
  filter_upwards [hinv, hB δi hδi, eventually_ge_atTop (4 * w₁), eventually_ge_atTop (1 : ℝ)]
    with T hinv hcT hT4 hT1 hN
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ζ => by
    filter_upwards [hJt ζ, rep_ae_eq ζ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  have hcr : c.radius = r := (hcg.radius_eq j).trans (hrad j)
  let J' : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p) :=
    { Jt with supConst := S₀, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT1 hN Jt hst }
  have hst' : IsStoredJets J' := hst
  have hgp : gluePunctures C T = (C j).image (· + glueShift T j) := gluePunctures_eq_image hC₀
  obtain ⟨hin₀, -⟩ := FarFloer.Signs.inBall_and_inBall_add
    (ξ := gluedSection P hN) (ζ := 0) (m := 0)
    (fun ζ => (hJt ζ).mono fun q hq => hq.1) hr0.le hcr
    (half_pos hr0).le (ae_norm_val_gluedSection_le P hN hrad hst)
    (fun q => by simp)
  obtain ⟨-, e, he, hen⟩ := hinv w₁ hT4 col' hcol'0 hcolη hN J' hst' le_rfl c _ le_rfl hcg hin₀
  refine ⟨J', c, hin₀, e, hst', hca, hcb, hcr,
    hcg.bound_le.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)), le_rfl,
    (hdt P T hT1 hN J' hst').1, fun z => (he z).trans ?_, hen⟩
  rw [shiftValue_ins_eq_translate hN hgp hT4 hcol'0]

/-- **The framing near the spliced sections.**  One band cut off of the column of the rectangle
serves all long necks: near the spliced section and the height of the rectangle every column
between it and the height column of the glued equation completes the derivative in the sections
and the value of the form to a bijection. -/
theorem exists_uniform_framing
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hc : |c₀| < bandRadius h)
    (hab : IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φ j) J) (heightZero h (Φ j) J))
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (ha₁ : ∀ q e, (P j).coeff.a q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • heightLead h (Φ j) J q (c₀, e))
    (hb₁ : ∀ q e, (P j).coeff.b q e = (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
      scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (ha₂ : ∀ q e, (P !j).coeff.a q e =
      TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hreg₁ : (P j).IsNondegenerateWith col) (hreg₂ : (P !j).IsNondegenerate)
    {Kb δ₀ : ℝ} (hKb : 0 ≤ Kb) (hδ₀ : 0 < δ₀) (hδ₀r : δ₀ ≤ r / 2)
    (hδ₀U : closedBall c₀ δ₀ ⊆ Ioo (-bandRadius h) (bandRadius h))
    {F₀ : PuncturedSections d (hC j) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC j) p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z, |z.2| ≤ δ₀ → (∀ q, ‖rep z.1 q‖ ≤ δ₀) →
      ‖F₀ z‖ ≤ Kb * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        bandChange (C j) (heightLead h (Φ j) J) (heightZero h (Φ j) J)
          (deriv (rectangleBandWeight h)) c₀
          z.2 q ((((P j).sol + z.1 : PuncturedSections d (hC j) p) :
            Lp (TR.Jet d) p (puncturedMeasure (C j))) q))
    [Subsingleton (G j)] {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (e₂ : G (!j) ≃L[ℝ] ℝ)
    (hℓ : ∀ ζ : PuncturedSections d (hC !j) p, e₂ ((P !j).functional ζ) = ℓ (rep ζ p₀))
    {η : ℝ} (hη : 0 < η) :
    ∃ Rb ≥ (0 : ℝ), ∃ col' colb : Lp (Fin d → ℂ) p (puncturedMeasure (C j)),
      ‖col' - col‖ ≤ η ∧
      (col' =ᵐ[puncturedMeasure (C j)] fun q => bandCut Rb q.2 • col q) ∧
      (colb =ᵐ[puncturedMeasure (C j)] fun q =>
        (1 + c₀ * deriv (rectangleBandWeight h) q.2) • col' q) ∧
      ∃ δ₁ > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (t : ℝ)
        (ξ : PuncturedSections d (hC j) p), |t - c₀| ≤ δ₁ →
        ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁ →
        ∀ a ∈ Icc (0 : ℝ) 1, Function.Bijective fun z : PuncturedSections d (hC j) p × ℝ =>
          (fderiv ℝ (heightMap (heightLead h (glueVertex j T Φ) J)
              (heightZero h (glueVertex j T Φ) J) (deriv (rectangleBandWeight h))) (t, ξ) (0, z.1) +
            z.2 • ((1 - a) • colb + a • fderiv ℝ (heightMap (heightLead h (glueVertex j T Φ) J)
              (heightZero h (glueVertex j T Φ) J) (deriv (rectangleBandWeight h))) (t, ξ) (1, 0)),
            ℓ (rep z.1 (p₀ + (0, 2 * GLUA.pieceShift T j)))) := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  let wf := deriv (rectangleBandWeight h)
  have hw : Continuous wf := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  have hcU : c₀ ∈ Ioo (-bandRadius h) (bandRadius h) := ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
  have hlow : ∀ s, 1 / 2 ≤ 1 + c₀ * wf s := fun s => half_le_bandSpeed hh hc s
  have hne : ∀ s, 1 + c₀ * wf s ≠ 0 := fun s => by linarith [hlow s]
  obtain ⟨M₀, hM₀, hM₀0⟩ := exists_speedDivision (d := d) (p := p) (C := C j) hw hlow
  obtain ⟨N₀, hN₀, hMN, hM₀b⟩ := exists_speed_multiplication hw hBw hne hM₀ hM₀0
  obtain ⟨Mi, hMi, ηi, hηi, Bc, L', A, hBc, hL', hA, hinv⟩ := exists_glued_band_inverse H hp hp'
    hC₀ hCj hr hrad hc hab h₁ hpar hU₁ hK ha₁ hb₁ ha₂ hb₂ hreg₁ hreg₂
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) hC₀
  obtain ⟨Kr, hKr, hKrle⟩ := exists_norm_rep_le (d := d) (hC := hC j) hp hp'
  obtain ⟨Ks, hKs, hKsd⟩ : ∃ Ks ≥ (0 : ℝ),
      (3 + 0 + 18 * ((C j).card : ℝ)) * (1 + 9 * (C j).card) = Ks :=
    ⟨_, mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))), rfl⟩
  obtain ⟨K', hK', hKfK'⟩ : ∃ K' ≥ (1 : ℝ), Kf ≤ K' := ⟨_, le_max_right Kf 1, le_max_left _ _⟩
  have hK'0 : 0 < K' := one_pos.trans_le hK'
  obtain ⟨θ, hθ, hrad₁⟩ :=
    exists_framing_constants hMi hKs hK'0.le hBc hL' hA hKr hr0 hδ₀
  obtain ⟨Rb, hRb0, col', hcolη, hcol', hcol'0, ρ₁, hρ₁, hρδ, hlip⟩ := exists_band_column_lip
    H hp hp' hC₀ hCj hr hrad habT h₁ h₂ hpar hU₁ hU₂ hU₂' hsm hKb hδ₀ hδ₀r hδ₀U hF₀ hF₀v hM₀
    hθ (lt_min hη hηi)
  obtain ⟨E₂, -, hglued⟩ := exists_bound_frame_glued (P := P) hp hp' hC₀ hrad
  obtain ⟨δ₁, hδ₁, hδρ, hδt', hδr, hsmall⟩ := hrad₁ ρ₁ hρ₁
  refine ⟨Rb, hRb0, col', N₀ col', hcolη.trans (min_le_left _ _), hcol', hN₀ _, δ₁, hδ₁, ?_⟩
  filter_upwards [hinv (Rb + 1) col' hcol'0 (hcolη.trans (min_le_right _ _)), habT, hlip,
    eventually_ge_atTop (4 * (|p₀.2| + 1)), eventually_ge_atTop (1 : ℝ)]
    with T hinv ⟨R', habG⟩ hlip hTp hT1 hN t ξ ht hξ a ha
  obtain ⟨Jt, c, hin₀, e, hst, hca, hcb, hcr, hcB, hL, hA₀, he, hen⟩ := hinv hN
  obtain ⟨hbase, -, -⟩ := hglued T hT1 hN
  refine bijective_near_glued (P := P) hC₀ hN hp hp' habG hcU
    (hδ₀U (mem_closedBall.2 (ht.trans hδt'))) hw hBw hne hr0 hr hM₀ hM₀b
    hst hca hcb hcr hcB hL hA₀ hbase (hMN _) e he hen hKsd hK'0.le
    (fun ζ => ⟨(hfr T hN ζ).1.trans (mul_le_mul_of_nonneg_right hKfK' (norm_nonneg _)),
      (hfr T hN ζ).2.trans (mul_le_mul_of_nonneg_right hKfK' (norm_nonneg _))⟩)
    hθ.le (hlip hN) hp₀ hTp e₂ hℓ hδρ ht hξ
    (fun q => (hKrle _ q).trans ((mul_le_mul_of_nonneg_left hξ hKr).trans hδr)) hsmall ha

end FloerTheory.RectangleSigns

end
