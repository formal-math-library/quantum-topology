/-
One column frames the rectangles near the spliced sections at an infinite end, with a constant sign.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.GluingData
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.PointPiece
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.RectangleColumn
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.SplicedConstant

/-!
# The sign near the spliced sections at an infinite end

The data of a rigid rectangle and a disc at an infinite end give, cut off late, one column near
the height column of the rectangle.  Near the spliced sections of long necks that column and the
form at the moved point complete the linearisations, and so does the height column.  So the sign of
the border by the height column and the form at any reading there is that of the border by the one
column and the form at any other section there (Ozsváth and Szabó, proof of Theorem 8.16, with
signs).

## Main results

* `FloerTheory.RectangleSigns.bijective_slice_column`: the framing read on the rectangles.
* `FloerTheory.RectangleSigns.exists_pointed_pieces`: the pieces with the disc normalised at a
  point.
* `FloerTheory.RectangleSigns.exists_spliced_framing`: the column and the equality of the signs.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Punctured
open FloerAnalysis.Orientation (complexPath)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Plain

variable {d : ℕ}

/-- Sections with the same representative are equal. -/
theorem punctured_eq_of_rep_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {C : Finset ℝ} {hC : IsSpaced C} {ξ η : PuncturedSections d hC p} (h : rep ξ = rep η) :
    ξ = η :=
  sub_eq_zero.1 (eq_zero_of_rep_ae hp hp' (by rw [map_sub, h, sub_self]))

/-- Distances of sections are those of sections with the same values. -/
theorem norm_sub_eq_of_rep_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'} (e : C = C')
    {ξ η : PuncturedSections d hC p} {ξ' η' : PuncturedSections d hC' p}
    (hξ : rep ξ' = rep ξ) (hη : rep η' = rep η) : ‖ξ' - η'‖ = ‖ξ - η‖ := by
  subst e
  rw [punctured_eq_of_rep_eq hp hp' hξ, punctured_eq_of_rep_eq hp hp' hη]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {h : ℝ} {hh : 1 / 5 ≤ h} {J : RectangleFields S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}

/-- The linearisation in height and section is the derivative of the equation with a band term. -/
theorem heightLinearization_eq_fderiv (δ : ℝ) (ξ : RectangleW d hh) :
    heightLinearization J hh Φ δ ξ = fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J)
      (deriv (rectangleBandWeight h))) (δ, ξ) := by
  set e : ((EuclideanSpace ℝ (Fin 0) × ℝ) × RectangleW d hh) ≃L[ℝ] ℝ × RectangleW d hh :=
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ (EuclideanSpace ℝ (Fin 0))).prodCongr
      (ContinuousLinearEquiv.refl ℝ _)
  have hf : (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) =
      (heightMap (hC := isSpaced_pair hh) (p := 4) (heightLead h Φ J) (heightZero h Φ J)
        (deriv (rectangleBandWeight h))) ∘ e := funext rectangleEquation_eq_heightMap
  rw [heightLinearization, hf, e.comp_right_fderiv]
  exact ContinuousLinearMap.ext fun z => rfl

/-- **The framing read on the rectangles.** -/
theorem bijective_slice_column {C : Finset ℝ} {hC : IsSpaced C} (hCe : C = {0, h})
    {ξ : PuncturedSections d hC 4} {ξ' : RectangleW d hh} (he : rep ξ' = rep ξ) {t : ℝ}
    {colb : Lp (Fin d → ℂ) 4 (puncturedMeasure C)} {colb' : RectangleE d h}
    (hcolb : colb' =ᵐ[puncturedMeasure C] colb) {γ : RectangleW d hh →L[ℝ] ℝ}
    {g : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hγ : ∀ w, γ w = g (rep w)) {a : ℝ}
    (hbij : Function.Bijective fun z : PuncturedSections d hC 4 × ℝ =>
      (fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J) (deriv (rectangleBandWeight h)))
          (t, ξ) (0, z.1) +
        z.2 • ((1 - a) • colb + a • fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J)
          (deriv (rectangleBandWeight h))) (t, ξ) (1, 0)), g (rep z.1))) :
    Function.Bijective fun u : RectangleW d hh × ℝ =>
      (sliceLinearization J hh Φ t ξ' u.1 +
        u.2 • ((1 - a) • colb' + a • heightLinearization J hh Φ t ξ' (1, 0)), γ u.1) := by
  subst hCe
  obtain rfl : ξ' = ξ := punctured_eq_of_rep_eq (by norm_num) (by norm_num) he
  obtain rfl : colb' = colb := Lp.ext hcolb
  simpa [sliceLinearization, heightLinearization_eq_fderiv, hγ] using hbij

/-- Two pieces over one pair of strips, the disc one normalised by one value. -/
theorem exists_pointed_pieces {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : Bool} {C : Bool → Finset ℝ}
    {hC : ∀ b, IsSpaced (C b)} {m : Bool → ℕ}
    (P : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) p (Fin (m b) → ℝ))
    (Q : PuncturedPiece (CR.realSubspace d) (hC !k) p (Fin 1 → ℝ)) :
    ∃ (n : Bool → ℕ) (P' : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) p (Fin (n b) → ℝ)),
      n k = m k ∧ (P' k).coeff = (P k).coeff ∧ (P' k).sol = (P k).sol ∧
      (P' !k).coeff = Q.coeff ∧ (P' !k).sol = Q.sol ∧
      (Q.IsNondegenerate → (P' !k).IsNondegenerate) ∧
      ∃ e : (Fin (n !k) → ℝ) ≃L[ℝ] ℝ, ∀ ζ, e ((P' !k).functional ζ) = Q.functional ζ 0 := by
  cases k
  · exact ⟨fun b => bif b then 1 else m false,
      fun b => match b with | false => P false | true => Q,
      rfl, rfl, rfl, rfl, rfl, fun h => h, ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ,
      fun _ => rfl⟩
  · exact ⟨fun b => bif b then m true else 1,
      fun b => match b with | false => Q | true => P true,
      rfl, rfl, rfl, rfl, rfl, fun h => h, ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ,
      fun _ => rfl⟩

/-- Two families of pieces with the same zeros splice to the same sections. -/
theorem gluedSection_congr {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ}
    {hC : ∀ b, IsSpaced (C b)} {G G' : Bool → Type*} [∀ b, NormedAddCommGroup (G b)]
    [∀ b, NormedSpace ℝ (G b)] [∀ b, NormedAddCommGroup (G' b)] [∀ b, NormedSpace ℝ (G' b)]
    {P : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) p (G b)}
    {P' : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) p (G' b)}
    (he : ∀ b, (P' b).sol = (P b).sol) {T : ℝ} (hN : IsLongNeck C T) :
    gluedSection P' hN = gluedSection P hN := by
  simp only [gluedSection, he]

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {k : Bool} {Ta Tb Tc Td : Set X} {x y z v w : X}
  {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {u : C(closedBall (0 : ℂ) 1, X)}
  {Jr : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c₀ ρ R₀ : ℝ}
  {Φv : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψv : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {Vv : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {Wv : Bool → Set ((ℝ × ℝ) × X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} {m : Bool → ℕ}
  {P : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) p (Fin (m b) → ℝ)} {p₀ : ℝ × ℝ}
  {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The section of the data is the zero of the piece.** -/
theorem IsVertexData.bijective_sol (hp : 2 < p) (hp' : p ≠ ⊤)
    (H : IsVertexData k Ta Tb Tc Td x y z v w q u Jr K h c₀ ρ R₀ Φv Ψv Vv Wv P p₀ ℓ) :
    (∀ a, 2 * ‖rep (P k).sol a‖ ≤ ρ / 2) ∧
      IsBandSection h (Φv k) ρ c₀ (rep (P k).sol) q.2 ∧
      heightMap (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr) (deriv (rectangleBandWeight h))
        (c₀, (P k).sol) = 0 ∧
      Function.Bijective (fderiv ℝ (heightMap (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr)
        (deriv (rectangleBandWeight h))) (c₀, (P k).sol)) := by
  obtain ⟨ξ, hsec, hξ, hzero, hbij⟩ := H.bijective
  have hρ := H.joined.rectangle.radius_pos
  have hsol : ∀ a, ‖rep (P k).sol a‖ ≤ ρ / 4 :=
    norm_rep_le_of_ae_norm_le _ (by linarith) (by
      filter_upwards [(P k).ae_norm_sol_le, (P k).isStoredJets (P k).sol] with a h₁ h₂
      rw [← h₂.1]
      exact h₁.trans_eq (by rw [H.radius]; ring))
  have hbound : ∀ a, 2 * ‖rep (P k).sol a‖ ≤ ρ / 2 := fun a => by linarith [hsol a]
  obtain rfl : ξ = (P k).sol := by
    refine punctured_eq_of_rep_eq hp hp' (funext fun a => ?_)
    by_cases ha : a ∈ puncturedStrip (C k)
    · have hs : a ∈ rectangleStrip h := by
        rw [rectangleStrip_eq, ← H.punctures]
        exact ha
      have hV : ∀ e : Fin d → ℂ, ‖e‖ ≤ ρ / 4 → (a, e) ∈ Vv k := fun e he =>
        H.joined.rectangle.subset_source ⟨hs, mem_ball_zero_iff.2 (by linarith)⟩
      have e₁ := (H.joined.rectangle.left_inv _ (hV _ (hξ a))).2
      have e₂ := (H.joined.rectangle.left_inv _ (hV _ (hsol a))).2
      simp only [← hsec.2 a hs] at e₁
      simp only [← H.rectangle a hs] at e₂
      exact e₁.symm.trans e₂
    · rw [rep_of_notMem _ ha, rep_of_notMem _ ha]
  exact ⟨hbound, hsec, hzero, hbij⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **A column near the height column.**  A column that is a multiple by the speed of one near the
divided column is near the undivided one. -/
theorem norm_column_sub_le {C : Finset ℝ} {w : ℝ → ℝ} {c Bw η : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hne : ∀ s, 1 + c * w s ≠ 0)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun e => (1 + c * w e.2)⁻¹ • f e)
    {colb col' D : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hcolb : colb =ᵐ[puncturedMeasure C] fun e => (1 + c * w e.2) • col' e)
    (hη : ‖col' - M D‖ ≤ η) : ‖colb - D‖ ≤ (1 + |c| * Bw) * η := by
  have hB : 0 ≤ 1 + |c| * Bw := by
    have := mul_nonneg (abs_nonneg c) ((abs_nonneg (w 0)).trans (hBw 0))
    linarith
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1 + |c| * Bw) (g := col' - M D) ?_).trans
    (mul_le_mul_of_nonneg_left hη hB)
  filter_upwards [Lp.coeFn_sub colb D, Lp.coeFn_sub col' (M D), hcolb, hM D] with e h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄,
    show (1 + c * w e.2) • col' e - D e =
        (1 + c * w e.2) • (col' e - (1 + c * w e.2)⁻¹ • D e) by
      rw [smul_sub, smul_inv_smul₀ (hne _)], norm_smul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBw _) (abs_nonneg _))

/-- The column read on the rectangles. -/
theorem exists_column_over_pair {C : Finset ℝ} {hC : IsSpaced C} (hCe : C = {0, h})
    {ξs : PuncturedSections d hC 4} {ξ₀ : RectangleW d hh} (he : rep ξ₀ = rep ξs) {c η w₁ : ℝ}
    {colb : Lp (Fin d → ℂ) 4 (puncturedMeasure C)}
    (hnorm : ‖colb - fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J)
      (deriv (rectangleBandWeight h))) (c, ξs) (1, 0)‖ ≤ η)
    (hzero : ∀ᵐ e ∂puncturedMeasure C, w₁ < |e.2| → colb e = 0) :
    ∃ colb' : RectangleE d h, colb' =ᵐ[puncturedMeasure C] colb ∧
      ‖colb' - heightLinearization J hh Φ c ξ₀ (1, 0)‖ ≤ η ∧
      ∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb' e = 0 := by
  subst hCe
  obtain rfl : ξ₀ = ξs := punctured_eq_of_rep_eq (by norm_num) (by norm_num) he
  exact ⟨colb, EventuallyEq.rfl, by rwa [heightLinearization_eq_fderiv], hzero⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a bounded section the sections stay in a ball. -/
theorem norm_rep_le_of_near {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Kr : ℝ} (hKr : 0 ≤ Kr) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ (ζ : PuncturedSections d hC p) (e : ℝ × ℝ), ‖rep ζ e‖ ≤ Kr * ‖ζ‖)
    {ξT ξ : PuncturedSections d hC p} (hT : ∀ e, 2 * ‖rep ξT e‖ ≤ r)
    (hξ : ‖ξ - ξT‖ ≤ r / 2 / (Kr + 1)) (e : ℝ × ℝ) : ‖rep ξ e‖ ≤ r := by
  have e₁ := norm_add_le (rep ξT e) (rep (ξ - ξT) e)
  rw [← Pi.add_apply, ← map_add rep, add_sub_cancel] at e₁
  have e₃ : ‖rep (ξ - ξT) e‖ ≤ Kr * (r / 2 / (Kr + 1)) :=
    (hle (ξ - ξT) e).trans (mul_le_mul_of_nonneg_left hξ hKr)
  have e₄ : Kr * (r / 2 / (Kr + 1)) ≤ r / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  linarith [hT e]

variable {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} {m : Bool → ℕ}
  {P : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) 4 (Fin (m b) → ℝ)} {η₁ η₂ M₁ M₂ L₁ L₂ R₂ : ℝ}
  {σ₁ σ₂ : ℝ → ℝ} {U₁ U₂ : Set ℝ} {Jc₁ Jc₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The pieces of the data with the disc normalised by the value of the form at the point. -/
theorem IsVertexData.exists_framing_pieces
    (H : IsVertexData k Ta Tb Tc Td x y z v w q u Jr K h c₀ ρ R₀ Φv Ψv Vv Wv P p₀ ℓ)
    (hC₀ : C (!k) = ∅)
    (hdisc : ∃ ξ₂ : TR.StripSections d 4, EqOn (rep (P !k).sol) (CR.rep ξ₂) strip ∧
      Function.Bijective fun e : TR.StripSections d 4 =>
        (fderiv ℝ (Continuation.equation (p := 4) (Φv !k) fun _ => K) ξ₂ e, ℓ (CR.rep e p₀))) :
    ∃ (n : Bool → ℕ) (P' : ∀ b, PuncturedPiece (CR.realSubspace d) (hC b) 4 (Fin (n b) → ℝ)),
      n k = 0 ∧ (∀ i, (P' i).coeff.radius = ρ / 2) ∧ (∀ i, (P' i).sol = (P i).sol) ∧
      (P' k).coeff = (P k).coeff ∧ (P' !k).coeff = (P !k).coeff ∧ (P' !k).IsNondegenerate ∧
      ∃ e₂ : (Fin (n !k) → ℝ) ≃L[ℝ] ℝ, ∀ ζ, e₂ ((P' !k).functional ζ) = ℓ (rep ζ p₀) := by
  obtain ⟨ξ₂, hξ₂, hbij₂⟩ := hdisc
  obtain ⟨Q, hQ, hQc, hQs, hQf⟩ := exists_pointPiece (by norm_num) (by norm_num) hC₀ (P !k)
    H.lead_disc H.zero_disc hξ₂ H.point hbij₂
  obtain ⟨n, P', hn, hPc, hPs, hQc', hQs', hQn, e₂, he₂⟩ := exists_pointed_pieces P Q
  refine ⟨n, P', hn.trans H.rigid, fun i => ?_, fun i => ?_, hPc, hQc'.trans hQc, hQn hQ, e₂,
    fun ζ => (he₂ ζ).trans (hQf ζ)⟩ <;> rcases Bool.eq_or_eq_not i k with rfl | rfl
  · rw [hPc, H.radius]
  · rw [hQc', hQc, H.radius]
  · exact hPs
  · rw [hQs', hQs]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The column of the piece of the rectangle, with the band term. -/
theorem IsVertexData.exists_band_data
    (H : IsVertexData k Ta Tb Tc Td x y z v w q u Jr K h c₀ ρ R₀ Φv Ψv Vv Wv P p₀ ℓ) {R₁ : ℝ}
    (hab : IsPuncturedCoeff (C k) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Subsingleton G]
    (Q : PuncturedPiece (CR.realSubspace d) (hC k) 4 G) (hQc : Q.coeff = (P k).coeff)
    (hQs : Q.sol = (P k).sol) :
    ∃ col : Lp (Fin d → ℂ) 4 (puncturedMeasure (C k)), ∃ Bn > (0 : ℝ),
      (∀ (col' colb : Lp (Fin d → ℂ) 4 (puncturedMeasure (C k))) (η : ℝ),
        (colb =ᵐ[puncturedMeasure (C k)] fun e =>
          (1 + c₀ * deriv (rectangleBandWeight h) e.2) • col' e) → ‖col' - col‖ ≤ η →
        ‖colb - fderiv ℝ (heightMap (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr)
          (deriv (rectangleBandWeight h))) (c₀, (P k).sol) (1, 0)‖ ≤ Bn * η) ∧
      Q.IsNondegenerateWith col ∧ ∃ Kb ≥ (0 : ℝ), ∃ δ > 0, δ ≤ ρ / 2 / 2 ∧
      closedBall c₀ δ ⊆ Ioo (-bandRadius h) (bandRadius h) ∧
      ∃ F : PuncturedSections d (hC k) 4 × ℝ → Lp (Fin d → ℂ) 4 (puncturedMeasure (C k)),
        HasStrictFDerivAt F
          ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC k) 4) ℝ).smulRight col) 0 ∧
        ∀ e, |e.2| ≤ δ → (∀ a, ‖rep e.1 a‖ ≤ δ) →
          ‖F e‖ ≤ Kb * |e.2| * (1 + ‖e.1‖) ∧
          F e =ᵐ[puncturedMeasure (C k)] fun a =>
            (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ •
              bandChange (C k) (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr)
                (deriv (rectangleBandWeight h)) c₀ e.2 a
                (((Q.sol + e.1 : PuncturedSections d (hC k) 4) :
                  Lp (TR.Jet d) 4 (puncturedMeasure (C k))) a) := by
  have hρ := H.joined.rectangle.radius_pos
  have hh0 : 0 < h := H.joined.rectangle.height_pos
  have hw : Continuous (deriv (rectangleBandWeight h)) :=
    contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, hBw0, hBw⟩ := exists_bound_deriv_bandWeight hh0
  have hlow : ∀ s, 1 / 2 ≤ 1 + c₀ * deriv (rectangleBandWeight h) s := fun s =>
    half_le_bandSpeed hh0 H.abs_lt s
  have hne : ∀ s, 1 + c₀ * deriv (rectangleBandWeight h) s ≠ 0 := fun s => by
    linarith [hlow s]
  obtain ⟨M, hM, hM0⟩ := exists_speedDivision (d := d) (p := (4 : ℝ≥0∞)) (C := C k) hw hlow
  obtain ⟨-, -, -, hMb⟩ := exists_speed_multiplication hw hBw hne hM hM0
  obtain ⟨hbound, -, -, hbij⟩ := H.bijective_sol (by norm_num) (by norm_num)
  rw [← hQs] at hbound hbij ⊢
  obtain ⟨hreg, Kb, hKb, δ₀, hδ₀, hδ₀r, hδ₀U, F₀, -, hF₀, hF₀v⟩ := exists_divided_column Q
    (by norm_num) (by norm_num) hab ⟨(_root_.abs_lt.1 H.abs_lt).1, (_root_.abs_lt.1 H.abs_lt).2⟩
    hw hBw hlow hM hMb (fun e η => (congrArg (fun c => c.a e η) hQc).trans (H.lead_rectangle e η))
    (fun e η => (congrArg (fun c => c.b e η) hQc).trans (H.zero_rectangle e η))
    ((congrArg (fun c => c.radius) hQc).trans (H.radius k)) (half_lt_self hρ) hbound hbij
  exact ⟨_, 1 + |c₀| * Bw, by positivity,
    fun _ _ _ hae hle => norm_column_sub_le hBw hne hM hae hle, hreg, Kb, hKb, δ₀, hδ₀, hδ₀r,
    hδ₀U, F₀, hF₀, hF₀v⟩

/-- **The column of the data.**  As near the height column of the rectangle as wished there is a
column, zero late, that with the form at the moved point completes all derivatives near the spliced
sections of long necks, as does every column between it and their height column. -/
theorem IsVertexData.exists_uniform_column
    (H : IsVertexData k Ta Tb Tc Td x y z v w q u Jr K h c₀ ρ R₀ Φv Ψv Vv Wv P p₀ ℓ)
    (hC₀ : C (!k) = ∅) {R₁ : ℝ}
    (hab : IsPuncturedCoeff (C k) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr))
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C k) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex k T Φv) Jr) (heightZero h (glueVertex k T Φv) Jr))
    (h₁ : HasEndPath k Jr h c₀ Jc₁ η₁ M₁ L₁ σ₁) (h₂ : HasEndPath (!k) Jr h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φv !k) Jc₁) (TR.chartZero (Φv !k) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (hdisc : ∃ ξ₂ : TR.StripSections d 4, EqOn (rep (P !k).sol) (CR.rep ξ₂) strip ∧
      Function.Bijective fun e : TR.StripSections d 4 =>
        (fderiv ℝ (Continuation.equation (p := 4) (Φv !k) fun _ => K) ξ₂ e, ℓ (CR.rep e p₀)))
    {η : ℝ} (hη : 0 < η) :
    ∃ colb : Lp (Fin d → ℂ) 4 (puncturedMeasure (C k)), ∃ w₁ : ℝ, ∃ δ₁ > 0,
      ‖colb - fderiv ℝ (heightMap (heightLead h (Φv k) Jr) (heightZero h (Φv k) Jr)
        (deriv (rectangleBandWeight h))) (c₀, (P k).sol) (1, 0)‖ ≤ η ∧
      (∀ᵐ e ∂puncturedMeasure (C k), w₁ < |e.2| → colb e = 0) ∧
      ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
        (∀ ξ : PuncturedSections d (hC k) 4,
          ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁ → ∀ e, ‖rep ξ e‖ ≤ ρ / 2) ∧
        ∀ (t : ℝ) (ξ : PuncturedSections d (hC k) 4), |t - c₀| ≤ δ₁ →
          ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁ →
          ∀ a ∈ Icc (0 : ℝ) 1, Function.Bijective fun e : PuncturedSections d (hC k) 4 × ℝ =>
            (fderiv ℝ (heightMap (heightLead h (glueVertex k T Φv) Jr)
                (heightZero h (glueVertex k T Φv) Jr) (deriv (rectangleBandWeight h))) (t, ξ)
                (0, e.1) +
              e.2 • ((1 - a) • colb + a • fderiv ℝ (heightMap
                (heightLead h (glueVertex k T Φv) Jr) (heightZero h (glueVertex k T Φv) Jr)
                (deriv (rectangleBandWeight h))) (t, ξ) (1, 0)),
              ℓ (rep e.1 (p₀ + (0, 2 * GLUA.pieceShift T k)))) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hρ := H.joined.rectangle.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨n, P', hn, hrad, hsol, hPc, hQc, hreg₂, e₂, he₂⟩ := H.exists_framing_pieces hC₀ hdisc
  have : Subsingleton (Fin (n k) → ℝ) := by rw [hn]; infer_instance
  obtain ⟨col, Bn, hBn, hnear, hreg₁, Kb, hKb, δ₀, hδ₀, hδ₀r, hδ₀U, F₀, hF₀, hF₀v⟩ :=
    H.exists_band_data hab (P' k) hPc (hsol k)
  have ha₁ : ∀ e η, (P' k).coeff.a e η = _ := fun e η =>
    (congrArg (fun c => c.a e η) hPc).trans (H.lead_rectangle e η)
  have hb₁ : ∀ e η, (P' k).coeff.b e η = _ := fun e η =>
    (congrArg (fun c => c.b e η) hPc).trans (H.zero_rectangle e η)
  obtain ⟨Rb, -, col', colb, hcol, hcol', hcolb, δ₁, hδ₁, hfr⟩ :=
    exists_uniform_framing (P := P') H.joined hp hp' hC₀ H.punctures hr hrad H.abs_lt hab habT h₁
      h₂ hpar hU₁ hU₂ hU₂' hsm hK ha₁ hb₁
      (fun e η => (congrArg (fun c => c.a e η) hQc).trans (H.lead_disc e η))
      (fun e η => (congrArg (fun c => c.b e η) hQc).trans (H.zero_disc e η))
      hreg₁ hreg₂ hKb hδ₀ hδ₀r hδ₀U hF₀ hF₀v H.point e₂ he₂ (div_pos hη hBn)
  obtain ⟨Kr, hKr, hKrle⟩ := exists_norm_rep_le (d := d) (hC := hC k) hp hp'
  obtain ⟨E, -, hglued⟩ := exists_bound_frame_glued (P := P') hp hp' hC₀ hrad
  refine ⟨colb, Rb + 1, min δ₁ (ρ / 2 / 2 / (Kr + 1)), lt_min hδ₁ (by positivity), ?_, ?_, ?_⟩
  · exact (hnear col' colb _ hcolb hcol).trans_eq (mul_div_cancel₀ _ hBn.ne')
  · filter_upwards [hcolb, hcol'] with e e₁ e₂ hlt
    rw [e₁, e₂, bandCut_of_ge hlt.le, zero_smul, smul_zero]
  filter_upwards [hfr, eventually_ge_atTop (1 : ℝ)] with T hfr hT1 hN
  rw [← gluedSection_congr hsol hN]
  refine ⟨fun ξ hξ e => ?_, fun t ξ ht hξ =>
    hfr hN t ξ (ht.trans (min_le_left _ _)) (hξ.trans (min_le_left _ _))⟩
  exact norm_rep_le_of_near hKr (half_pos hρ).le hKrle (hglued T hT1 hN).2.1
    (hξ.trans (min_le_right _ _)) e

end Plain

section Near

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ ς J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r : ℝ}
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)

include Δ hP hJ hS hF hsgn hφ hc in
/-- **The sign in a ball.**  Where one column and the height columns frame in a ball, the border by
the height column at one section has the sign of that by the column at another. -/
theorem rectangleOrientation_coordinateBorder_eq_near (hr : r < ρ) {C : Finset ℝ} {hC : IsSpaced C}
    (hCe : C = {0, h}) {ξT : PuncturedSections D.d hC 4} {c₀ δ₁ δ₂ : ℝ} (hδ₂ : δ₂ ≤ δ₁)
    (hc₀ : δ₂ < bandRadius h - |c₀|) (hc₀' : δ₂ ≤ h + c₀ - 1 / 5)
    (hle : ∀ ζ : PuncturedSections D.d hC 4, ‖ζ - ξT‖ ≤ δ₁ → ∀ e, ‖rep ζ e‖ ≤ r)
    {colb₀ : Lp (Fin D.d → ℂ) 4 (puncturedMeasure C)} {g : (ℝ × ℝ → Fin D.d → ℂ) → ℝ}
    (hbij : ∀ (t : ℝ) (ζ : PuncturedSections D.d hC 4), |t - c₀| ≤ δ₁ → ‖ζ - ξT‖ ≤ δ₁ →
      ∀ a ∈ Icc (0 : ℝ) 1, Function.Bijective fun e : PuncturedSections D.d hC 4 × ℝ =>
        (fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J)
            (deriv (rectangleBandWeight h))) (t, ζ) (0, e.1) +
          e.2 • ((1 - a) • colb₀ + a • fderiv ℝ (heightMap (heightLead h Φ J) (heightZero h Φ J)
            (deriv (rectangleBandWeight h))) (t, ζ) (1, 0)), g (rep e.1)))
    {colb : RectangleE D.d h} (hcolb : colb =ᵐ[puncturedMeasure C] colb₀)
    {γ : RectangleW D.d hh →L[ℝ] ℝ} (hγ : ∀ e, γ e = g (rep e))
    {δ δ' : ℝ} (hδ : |δ - c₀| ≤ δ₂) (hδ' : |δ' - c₀| ≤ δ₂) {ξ ξ' : PuncturedSections D.d hC 4}
    (hξ : ‖ξ - ξT‖ ≤ δ₂) (hξ' : ‖ξ' - ξT‖ ≤ δ₂) {η η' : RectangleW D.d hh}
    (he : rep η = rep ξ) (he' : rep η' = rep ξ') {ρ₁ ρ₂ : ℝ}
    (hd : IsDecayingSection hh ρ₁ η) (hd' : IsDecayingSection hh ρ₂ η') :
    IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ η) 0 γ)
        (sliceLinearization J hh Φ δ η) ∧
      IsRectangleFraming ⟨1, 1, fun _ => colb, fun e _ => γ e, fun _ _ => 0⟩
        (sliceLinearization J hh Φ δ' η') ∧
      rectangleOrientation J F sgn x y z v h hh Φ δ η
          (coordinateBorder (heightLinearization J hh Φ δ η) 0 γ) =
        rectangleOrientation J F sgn x y z v h hh Φ δ' η'
          ⟨1, 1, fun _ => colb, fun e _ => γ e, fun _ _ => 0⟩ := by
  have hdel : ∀ {t}, |t - c₀| ≤ δ₂ → |t| < bandRadius h ∧ 1 / 5 ≤ h + t := fun {t} ht =>
    ⟨by linarith [abs_sub_abs_le_abs_sub t c₀], by linarith [(_root_.abs_le.1 ht).1]⟩
  have hb : ∀ {η₀ : RectangleW D.d hh} {ζ : PuncturedSections D.d hC 4}, rep η₀ = rep ζ →
      ‖ζ - ξT‖ ≤ δ₂ → ∀ e, ‖rep η₀ e‖ ≤ r := fun {η₀ ζ} heq hζ e =>
    (congrArg (fun f => ‖f e‖) heq).trans_le (hle ζ (hζ.trans hδ₂) e)
  refine rectangleOrientation_coordinateBorder_eq Δ hP hJ hS hF hsgn hφ hc hr
    ⟨hd.smooth, ⟨r, hr, hb he hξ⟩, hd.decay⟩
    ⟨hd'.smooth, ⟨r, hr, hb he' hξ'⟩, hd'.decay⟩ (hb he hξ)
    (hb he' hξ') (hdel hδ) (hdel hδ') fun s hs a ha => ?_
  have hball : ‖(1 - s) • ξ' + s • ξ - ξT‖ ≤ δ₁ :=
    (mem_closedBall_iff_norm.1 ((convex_closedBall ξT δ₂) (mem_closedBall_iff_norm.2 hξ')
      (mem_closedBall_iff_norm.2 hξ) (sub_nonneg.2 hs.2) hs.1 (by ring))).trans hδ₂
  have htime : |(1 - s) * δ' + s * δ - c₀| ≤ δ₁ :=
    (mem_closedBall_iff_norm.1 ((convex_closedBall c₀ δ₂) (mem_closedBall_iff_norm.2 hδ')
      (mem_closedBall_iff_norm.2 hδ) (sub_nonneg.2 hs.2) hs.1 (by ring))).trans hδ₂
  exact bijective_slice_column hCe (ξ := (1 - s) • ξ' + s • ξ)
    (by rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, he, he']) hcolb hγ
    (hbij _ _ htime hball a ha)

end Near

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {a b c g : Fin N}
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ ς J)
  {W' : Type*} [MetricSpace W'] {f₀ : SymmetricProductSpace D.Surface D.d → W'}
  (hemb : Topology.IsEmbedding f₀)
  {x y z v w : SymmetricProductSpace D.Surface D.d} {k : Bool}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve a) (D.curve b) (D.curve c) (D.curve g) J
    (bif k then w else x) y z (bif k then v else w) M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ m, IsRectangleSignSystem
    (F.angles (bif k then w else x) y z (bif k then v else w) m)
    (sgn (F.angles (bif k then w else x) y z (bif k then v else w) m)))
  (hφ : ∀ m, IsGenericEnds (F.angles (bif k then w else x) y z (bif k then v else w) m))

include Δ hP hJ hS hF hsgn hφ hemb in
/-- **The column and the sign.**  As near the height column of the rectangle as wished there is a
column, zero late, that with the form at the moved point frames the linearisations near the spliced
sections; at two sections there the border by the height column at the first and by that column at
the second have one sign. -/
theorem exists_spliced_framing (hga : a ≠ bif k then b else g) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {h c₀ ρ R₀ : ℝ}
      (hh : 1 / 5 ≤ h) (_hpos : 1 / 5 < h + c₀)
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} (hC₀ : C (!k) = ∅) {m : Bool → ℕ}
      {P : ∀ b, PuncturedPiece (CR.realSubspace D.d) (hC b) 4 (Fin (m b) → ℝ)} {p₀ : ℝ × ℝ}
      {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData k (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z v w q u J
        (P₀ (bif k then 0 else 3)) h c₀ ρ R₀ Φ Ψ V W P p₀ ℓ →
      (∃ ξ₂ : TR.StripSections D.d 4, EqOn (rep (P !k).sol) (CR.rep ξ₂) strip ∧
        Function.Bijective fun e : TR.StripSections D.d 4 =>
          (fderiv ℝ (Continuation.equation (p := 4) (Φ !k)
            fun _ => P₀ (bif k then 0 else 3)) ξ₂ e, ℓ (CR.rep e p₀))) →
      ∀ (ξ₀ : RectangleW D.d hh), rep ξ₀ = rep (P k).sol → ∀ η > 0,
      ∃ colb : RectangleE D.d h, ∃ w₁ : ℝ, ∃ δ₁ > 0,
        ‖colb - heightLinearization J hh (Φ k) c₀ ξ₀ (1, 0)‖ ≤ η ∧
        (∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0) ∧
        ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T, ∀ (δ δ' : ℝ)
          (ξ ξ' : PuncturedSections D.d (hC k) 4) (η₁ η₂ : RectangleW D.d hh),
          |δ - c₀| ≤ δ₁ → |δ' - c₀| ≤ δ₁ →
          ‖ξ - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁ →
          ‖ξ' - frameSections hC hC₀ hN (gluedSection P hN)‖ ≤ δ₁ →
          rep η₁ = rep ξ → rep η₂ = rep ξ' →
          ∀ {ρ₁ ρ₂ : ℝ}, IsDecayingSection hh ρ₁ η₁ → IsDecayingSection hh ρ₂ η₂ →
          IsRectangleFraming (coordinateBorder
              (heightLinearization J hh (glueVertex k T Φ) δ η₁) 0
              (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T k)))))
              (sliceLinearization J hh (glueVertex k T Φ) δ η₁) ∧
            IsRectangleFraming ⟨1, 1, fun _ => colb,
              fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T k)))) e,
              fun _ _ => 0⟩ (sliceLinearization J hh (glueVertex k T Φ) δ' η₂) ∧
            rectangleOrientation J F sgn (bif k then w else x) y z (bif k then v else w) h hh
                (glueVertex k T Φ) δ η₁ (coordinateBorder
                  (heightLinearization J hh (glueVertex k T Φ) δ η₁) 0
                  (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T k))))) =
              rectangleOrientation J F sgn (bif k then w else x) y z (bif k then v else w) h hh
                (glueVertex k T Φ) δ' η₂ ⟨1, 1, fun _ => colb,
                  fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T k)))) e,
                  fun _ _ => 0⟩ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro q u h c₀ ρ R₀ hh hpos Φ Ψ V W C hC hC₀ m P p₀ ℓ H hdisc ξ₀ hξ₀ η hη
  have hJ₀ := H.joined
  have hρ := hJ₀.rectangle.radius_pos
  have hdiscChart : TR.IsDiscChart (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v)
      (bif k then x else w) (Φ !k) (Ψ !k) (V !k) (W !k) ρ R₀ := by
    cases k <;> exact hJ₀.disc
  obtain ⟨R₁, hab⟩ := hS.coeff _ _ _ _ h hh _ _ _ _ _ _ hJ₀.rectangle
  have habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C k) (Ioo (-bandRadius h) (bandRadius h)) ρ
      R' (heightLead h (glueVertex k T Φ) J) (heightZero h (glueVertex k T Φ) J) := by
    filter_upwards [eventually_ge_atTop (|h| + R₀ + 1)] with T hT
    obtain ⟨R', hR'⟩ := hS.coeff _ _ _ _ h hh _ _ _ _ _ _ (hJ₀.isRectangleChart_glue hT)
    exact ⟨R', H.punctures.symm ▸ isPuncturedCoeff_height hR'⟩
  obtain ⟨η₁, M₁, L₁, σ₁, -, hend₁⟩ := hJ.exists_hasEndPath (by linarith : 0 < h + c₀) k
  obtain ⟨η₂, M₂, L₂, σ₂, -, hend₂⟩ := hJ.exists_hasEndPath (by linarith : 0 < h + c₀) (!k)
  have hI : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨colb₀, w₁, δ₁, hδ₁, hnorm, hzero, hfr⟩ := H.exists_uniform_column hC₀
    (H.punctures.symm ▸ isPuncturedCoeff_height hab) habT hend₁ hend₂
    (Δ.isStripCoeff_movedPath hga k (hP _) hdiscChart) hI isOpen_Ioo hI
    (fun x₀ => contDiffOn_coefficients_movedPath (!k) (hP _).1 x₀)
    (fun s _hs => movedPath_zero k _ _hs) hdisc hη
  obtain ⟨colb, hcolb, hnorm', hzero'⟩ := exists_column_over_pair H.punctures hξ₀ hnorm hzero
  obtain ⟨δ₂, hδ₂, hδ₂₁, hδ₂c, hδ₂h⟩ : ∃ δ₂ > 0, δ₂ ≤ δ₁ ∧ δ₂ < bandRadius h - |c₀| ∧
      δ₂ ≤ h + c₀ - 1 / 5 := by
    have e₁ : 0 < bandRadius h - |c₀| := sub_pos.2 H.abs_lt
    exact ⟨min (min δ₁ ((bandRadius h - |c₀|) / 2)) (h + c₀ - 1 / 5),
      lt_min (lt_min hδ₁ (half_pos e₁)) (sub_pos.2 hpos),
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self e₁), min_le_right _ _⟩
  refine ⟨colb, w₁, δ₂, hδ₂, hnorm', hzero', ?_⟩
  filter_upwards [hfr, eventually_ge_atTop (|h| + R₀ + 1)]
    with T hfr hTR hN δ δ' ξ ξ' η₁ η₂ hδ hδ' hξ hξ' he₁ he₂ ρ₁ ρ₂ hd₁ hd₂
  obtain ⟨hle, hbij⟩ := hfr hN
  exact rectangleOrientation_coordinateBorder_eq_near Δ hP hJ hS hF hsgn hφ
    (hJ₀.isRectangleChart_glue hTR) (half_lt_self hρ) H.punctures hδ₂₁ hδ₂c hδ₂h hle
    (g := fun f => ℓ (f (p₀ + (0, 2 * GLUA.pieceShift T k)))) hbij hcolb (fun _ => rfl)
    hδ hδ' hξ hξ' he₁ he₂ hd₁ hd₂

end Multi

end FloerTheory.RectangleSigns

end
