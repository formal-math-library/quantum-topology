/-
The fields in the glued gauge of a family with coefficients near those of the pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.GaugeBounds
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearOperator
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ScaledFields
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFramedSection
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedZeros
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedEnds

/-!
# Fields near the glued ones in the glued gauge

The scalings of a piece are uniformly continuous in its structure, and the term of order zero of a
linearisation changes by at most the coefficients against bounds of the gauge and of the section.
So, along glued sections in the glued gauge, a family over rectangles whose coefficients in the
glued chart tend to those of the pieces has, almost everywhere where a piece is seen, structures
that tend to those of the piece uniformly and terms that do so against the scale.

## Main results

* `FloerTheory.RectangleSigns.exists_scaleToI_modulus_compact`,
  `FloerTheory.RectangleSigns.exists_scaleToI_modulus`: the scalings, of a piece.
* `FloerTheory.RectangleSigns.mul_norm_frameExpr_sub_le`: the change of a framed term.
* `FloerTheory.RectangleSigns.scale_norm_stripTerm_sub_le`: the change of the term.
* `FloerTheory.RectangleSigns.eventually_gaugedFields_near`: the fields.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.GLUB (fibreDeriv chartA chartB)
open FloerAnalysis.IndexBridge (chartI isUnit_of_isInvertible)
open FloerAnalysis.MultiAnalyticData (trianglePoint_mem_domain)
open FloerAnalysis.Punctured (moveTime glueShift scale neckSide scaledZero IsFramedStrip
  gluePunctures
  PuncturedPiece IsLongNeck)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip frameStructure IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- In the gauge the derivative inside the strip is that of any field equal near the point. -/
theorem fderivWithin_eq_of_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ × ℝ → V} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hS : S ∈ 𝓝 p) (he : f =ᶠ[𝓝 p] g) :
    fderivWithin ℝ f S p = fderiv ℝ g p := by
  rw [fderivWithin_of_mem_nhds hS, he.fderiv_eq]


/-- The change of a framed term against a weight is bounded by that of its coefficients. -/
theorem mul_norm_frameExpr_sub_le {I G gs gt a a' D D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {w : Fin d → ℂ}
    {σ δ CI CG Cf : ℝ} (hσ : 0 ≤ σ) (hI : ‖I‖ ≤ CI) (hG : ‖G‖ ≤ CG) (hgt : σ * ‖gt‖ ≤ CG)
    (hw : σ * ‖w‖ ≤ Cf) (ha : ‖a' - a‖ ≤ δ) (hA : ‖A' - A‖ ≤ δ) (hD : σ * ‖D' - D‖ ≤ δ) :
    σ * ‖I * (gs + a' * gt + ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp A' + D') * G) -
      I * (gs + a * gt + ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp A + D) * G)‖ ≤
      CI * (Cf + 2) * CG * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha
  have hW : ‖(ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp (A' - A)‖ ≤ ‖w‖ * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖(A' - A) v w‖ ≤ ‖(A' - A) v‖ * ‖w‖ := ((A' - A) v).le_opNorm w
      _ ≤ δ * ‖v‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((A' - A).le_of_opNorm_le hA v) (norm_nonneg _)
      _ = ‖w‖ * δ * ‖v‖ := by ring
  have e : I * (gs + a' * gt + ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp A' + D') * G) -
      I * (gs + a * gt + ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp A + D) * G) =
      I * ((a' - a) * gt +
        ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) w).comp (A' - A) + (D' - D)) * G) := by
    rw [ContinuousLinearMap.comp_sub]
    simp only [mul_sub, sub_mul, mul_add, add_mul]
    abel
  rw [e]
  have hCI : 0 ≤ CI := (norm_nonneg _).trans hI
  have hCG : 0 ≤ CG := (norm_nonneg _).trans hG
  have hCf : 0 ≤ Cf := (mul_nonneg hσ (norm_nonneg _)).trans hw
  calc σ * ‖_‖
      ≤ σ * (CI * (δ * ‖gt‖ + (‖w‖ * δ + ‖D' - D‖) * CG)) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hI
          ((norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
            ((norm_mul_le _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add hW le_rfl))
              hG (norm_nonneg _) (by positivity))))) (norm_nonneg _) hCI)) hσ
    _ = CI * (δ * (σ * ‖gt‖) + (σ * ‖w‖ * δ + σ * ‖D' - D‖) * CG) := by ring
    _ ≤ CI * (δ * CG + (Cf * δ + δ) * CG) := by gcongr
    _ = CI * (Cf + 2) * CG * δ := by ring

/-- Scaling is uniformly continuous at a compact set of structures on which it is defined. -/
theorem exists_scaleToI_modulus_compact {S : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
    (hS : IsCompact S) (hu : ∀ M ∈ S, IsUnit (M + Scaling.mulI (Fin d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ M ∈ S, ∀ A, ‖A - M‖ < η → ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Scaling.scaleToI τ A - Scaling.scaleToI τ M‖ ≤ ε := by
  obtain ⟨η, hη, hη'⟩ := Metric.mem_uniformity_dist.1 ((isCompact_Icc.prod hS)
    |>.uniformContinuousAt_of_continuousAt
      (fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI q.1 q.2)
      (fun q hq => continuousAt_scaleToI (hu _ hq.2).1 ((hu _ hq.2).2 _ hq.1))
      (Metric.dist_mem_uniformity hε))
  refine ⟨η, hη, fun M hM A hA τ hτ => ?_⟩
  have hd : dist (τ, M) (τ, A) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
    exact hA
  rw [← dist_eq_norm, dist_comm]
  exact (hη' hd ⟨hτ, hM⟩).le

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The change of the term of order zero** against the scale is bounded by that of the
coefficients. -/
theorem scale_norm_stripTerm_sub_le {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {j : ℝ × ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f f' : ℝ × ℝ → Fin d → ℂ}
    {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {s σ δ CI CG Cf : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ interior strip) (hσ₀ : 0 ≤ σ)
    (eG : G' =ᶠ[𝓝 x] fun q => G (moveTime s q)) (ef : f' =ᶠ[𝓝 x] fun q => f (moveTime s q))
    (hI : ‖Ring.inverse (G (moveTime s x))‖ ≤ CI) (hG : ‖G (moveTime s x)‖ ≤ CG)
    (hGd : σ * ‖fderiv ℝ G (moveTime s x)‖ ≤ CG) (hfd : σ * ‖fderiv ℝ f (moveTime s x)‖ ≤ Cf)
    (ha : ‖chartA Φ' (fun _ => j x) (x, f' x) -
      chartA Φ (fun _ => K (trianglePoint (moveTime s x))) (moveTime s x, f (moveTime s x))‖ ≤ δ)
    (hDa : ‖fderiv ℝ (fun u => chartA Φ' (fun _ => j x) (x, u)) (f' x) -
      fderiv ℝ (fun u => chartA Φ (fun _ => K (trianglePoint (moveTime s x))) (moveTime s x, u))
        (f (moveTime s x))‖ ≤ δ)
    (hDb : σ * ‖fderiv ℝ (fun u => chartB Φ' (fun _ => j x) (x, u)) (f' x) -
      fderiv ℝ (fun u => chartB Φ (fun _ => K (trianglePoint (moveTime s x))) (moveTime s x, u))
        (f (moveTime s x))‖ ≤ δ) :
    σ * ‖FloerAnalysis.stripTerm Φ' (fun q => G' q.1) j f' x -
      pieceTerm (triangleRep Φ K f) K G (moveTime s x)‖ ≤ CI * (Cf + 2) * CG * δ := by
  set m := moveTime s x with hm
  have em : ∀ q : ℝ × ℝ, q + (0, -s) = moveTime s q := fun q => by
    ext <;> simp [moveTime, sub_eq_add_neg]
  have hms : strip ∈ 𝓝 m := by
    refine mem_interior_iff_mem_nhds.1 ?_
    rw [HeegaardFloer.strip, interior_prod_eq, interior_univ] at hx ⊢
    exact ⟨hx.1, mem_univ _⟩
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝 x := by
    rw [Punctured.interior_strip_eq_openStrip] at hx
    exact mem_of_superset (isOpen_openStrip.mem_nhds hx)
      FloerAnalysis.openStrip_subset_triangleStrip
  have dG : fderiv ℝ (fun q => G (moveTime s q)) x = fderiv ℝ G m := by
    simp only [← em, fderiv_comp_add_right, hm]
  have df : fderiv ℝ (fun q => f (moveTime s q)) x = fderiv ℝ f m := by
    simp only [← em, fderiv_comp_add_right, hm]
  have hpot : (triangleRep Φ K f).potential m =
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderivWithin ℝ f strip m (0, 1))).comp
          (fderiv ℝ (fun u => chartA Φ (fun _ => K (trianglePoint m)) (m, u)) (f m)) +
        fderiv ℝ (fun u => chartB Φ (fun _ => K (trianglePoint m)) (m, u)) (f m) := by
    rw [potential_triangleRep, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
    rfl
  rw [FloerAnalysis.stripTerm, frameTerm, sectionTerm, fderivWithin_eq_of_interior hT eG,
    fderivWithin_eq_of_interior hT ef, dG, df, eG.eq_of_nhds, pieceTerm, triangleGaugedTerm,
    frameStructure_triangleRep, triangleLead, hpot, fderivWithin_of_mem_nhds hms,
    fderivWithin_of_mem_nhds hms]
  set a' := chartA Φ' (fun _ => j x) (x, f' x)
  set a := chartA Φ (fun _ => K (trianglePoint m)) (m, f m)
  set A' := fderiv ℝ (fun u => chartA Φ' (fun _ => j x) (x, u)) (f' x)
  set A := fderiv ℝ (fun u => chartA Φ (fun _ => K (trianglePoint m)) (m, u)) (f m)
  set D' := fderiv ℝ (fun u => chartB Φ' (fun _ => j x) (x, u)) (f' x)
  set D := fderiv ℝ (fun u => chartB Φ (fun _ => K (trianglePoint m)) (m, u)) (f m)
  set w := fderiv ℝ f m (0, 1)
  set gt := fderiv ℝ G m (0, 1)
  have hu : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hgt : σ * ‖gt‖ ≤ CG := (mul_le_mul_of_nonneg_left
    (((fderiv ℝ G m).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) hσ₀).trans hGd
  have hw : σ * ‖w‖ ≤ Cf := (mul_le_mul_of_nonneg_left
    (((fderiv ℝ f m).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) hσ₀).trans hfd
  exact mul_norm_frameExpr_sub_le hσ₀ hI hG hgt hw ha hDa hDb

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x₀ y₀ v₀ : X} {rp : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x₀ y₀ v₀} {F₀ : FramedTriple (d := d) Tα Tβ Tγ}
  {k₀ : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The scalings of a piece are uniformly continuous in its structure.** -/
theorem exists_scaleToI_modulus (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle rp K ψ)
    (hG : IsTriangleGauge F₀ (scaledTriangleRep rp K 0) x₀ y₀ v₀ k₀ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ p ∈ interior strip, ∀ A, ‖A - triangleGaugedLead (frameStructure rp K) G p‖ < η →
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖Scaling.scaleToI τ A - pieceFamily rp K G (τ, p)‖ ≤ ε := by
  have hF := isFramedStrip_piece hK hr hG
  obtain ⟨M, hM⟩ := exists_bound_family hF isSpaced_zero
  obtain ⟨δ, hδ, hclose⟩ := exists_close_family hF isSpaced_zero one_pos
  set S := triangleGaugedLead (frameStructure rp K) G '' interior strip
  have hmem : ∀ {p}, p ∈ interior strip → p ∈ triangleStrip := fun {p} hp =>
    Punctured.interior_strip_subset hp |> fun h =>
      (Set.ext_iff.1 FloerAnalysis.puncturedStrip_zero p).1 h
  have heq : ∀ {p}, p ∈ interior strip → ∀ τ, pieceFamily rp K G (τ, p) =
      Scaling.scaleToI τ (triangleGaugedLead (frameStructure rp K) G p) := fun {p} hp τ =>
    if_pos (show (τ, p).2 ∈ triangleStrip from hmem hp)
  obtain ⟨hcpt, hcl⟩ := isCompact_closure_scaling (S := S) (B := M) (σ₀ := min (δ / 2) 1)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG (hmem hp)
      exact ⟨hβ.sq, (hβ.isUnit (right_mem_Icc.2 zero_le_one)).1, fun σ hσ => (hβ.isUnit hσ).2⟩)
    (lt_min (half_pos hδ) one_pos) (min_le_right _ _)
    (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨fun σ hσ => heq hp σ ▸ hM σ hσ p (Punctured.interior_strip_subset hp), ?_⟩
      have h := hclose (min (δ / 2) 1) ⟨(lt_min (half_pos hδ) one_pos).le, min_le_right _ _⟩
        0 (left_mem_Icc.2 zero_le_one) (by
          rw [Real.dist_0_eq_abs, abs_of_pos (lt_min (half_pos hδ) one_pos)]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)) p (Punctured.interior_strip_subset hp)
      rwa [heq hp, heq hp, Scaling.scaleToI_zero] at h)
  obtain ⟨η, hη, hη'⟩ := exists_scaleToI_modulus_compact hcpt
    (fun M hM => ⟨(hcl M hM).1, fun σ hσ => (hcl M hM).2 σ hσ⟩) hε
  refine ⟨η, hη, fun p hp A hA τ hτ => ?_⟩
  rw [heq hp]
  exact hη' _ (subset_closure ⟨p, hp, rfl⟩) A hA τ hτ

section Multi

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

include Δ in
/-- In a frame the scaled structures are the scalings of one structure conjugated by a complex
linear map, on which scaling is defined. -/
theorem exists_conj_scaledFrame
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d}
    {j : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hj : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => j)
    {z : (ℝ × ℝ) × (Fin D.d → ℂ)} (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * Gauge.mulI D.d = chartI Φ z * Q z) :
    ∃ (m : (RealLinearMaps D.d)ˣ) (M : RealLinearMaps D.d),
      (↑m⁻¹ : RealLinearMaps D.d) * Scaling.mulI (Fin D.d → ℂ) =
        Scaling.mulI (Fin D.d → ℂ) * ↑m⁻¹ ∧
      IsUnit (M + Scaling.mulI (Fin D.d → ℂ)) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation M)) ∧
      Ring.inverse (Q z) * chartA Φ (fun _ => j) z * Q z = ↑m⁻¹ * M * m ∧
      ∀ τ, scaledFrame Φ Q τ j z = ↑m⁻¹ * Scaling.scaleToI τ M * m := by
  obtain ⟨k, k', hkk⟩ := MultiAnalyticData.exists_families_ne D
  have hs := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) =>
    (Δ.pairData k k' hkk).toNearlySymmetricData.isUnit_scaling hj (left_mem_Icc.2 zero_le_one)
      (Φ z) ht
  obtain ⟨-, hI, hS⟩ := fibreFrame_scaledFrame (j := j) hinv hu hi
  obtain ⟨m, hm⟩ := (isUnit_of_isInvertible hinv).mul hu
  set Jm := Scaling.modelMap (j (Φ z))
  have hmI : (m : RealLinearMaps D.d) * Scaling.mulI (Fin D.d → ℂ) =
      Scaling.mulI (Fin D.d → ℂ) * m := hm ▸ ContinuousLinearMap.ext hI
  have h1 : Scaling.scaleToI 1 (Scaling.modelMap (j (Φ z))) = Scaling.modelMap (j (Φ z)) :=
    Scaling.scaleToI_one (ContinuousLinearMap.ext fun v =>
      hj.1.1 0 (left_mem_Icc.2 zero_le_one) (Φ z) v) (hs (right_mem_Icc.2 zero_le_one)).1
  have key : ∀ σ, scaledFrame Φ Q σ j z = ↑m⁻¹ * Scaling.scaleToI σ Jm * m := fun σ => by
    rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    exact hm ▸ ContinuousLinearMap.ext (hS σ)
  refine ⟨m, Jm, (Commute.units_inv_left hmI).eq, (hs (left_mem_Icc.2 zero_le_one)).1,
    fun σ hσ => (hs hσ).2, ?_, key⟩
  rw [← MultiAnalyticData.scaledFrame_one Δ (Q := Q) hj, key, h1]

include Δ in
/-- In a frame the scaled structure is the scaling of the structure. -/
theorem scaledFrame_eq_scaleToI
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d}
    {j : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hj : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => j)
    {z : (ℝ × ℝ) × (Fin D.d → ℂ)} (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * Gauge.mulI D.d = chartI Φ z * Q z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    scaledFrame Φ Q τ j z =
      Scaling.scaleToI τ (Ring.inverse (Q z) * chartA Φ (fun _ => j) z * Q z) := by
  obtain ⟨m, M, hmI, hM, hMσ, hone, key⟩ := exists_conj_scaledFrame Δ hj hinv hu hi
  rw [hone, key]
  simpa using (Scaling.scaleToI_conj m⁻¹ hmI τ hM (hMσ τ hτ)).symm

include Δ in
/-- Scaling is defined on a structure in a frame. -/
theorem isUnit_scaling_frame
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d}
    {j : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hj : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => j)
    {z : (ℝ × ℝ) × (Fin D.d → ℂ)} (hinv : (fibreDeriv Φ z).IsInvertible) (hu : IsUnit (Q z))
    (hi : Q z * Gauge.mulI D.d = chartI Φ z * Q z) :
    IsUnit (Ring.inverse (Q z) * chartA Φ (fun _ => j) z * Q z + Scaling.mulI (Fin D.d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ •
        Scaling.deviation (Ring.inverse (Q z) * chartA Φ (fun _ => j) z * Q z)) := by
  obtain ⟨m, M, hmI, hM, hMσ, hone, -⟩ := exists_conj_scaledFrame Δ hj hinv hu hi
  have hdev := Scaling.deviation_conj m⁻¹ hmI hM
  simp only [inv_inv] at hdev
  rw [hone]
  refine ⟨?_, fun σ hσ => ?_⟩
  · have e : (↑m⁻¹ : RealLinearMaps D.d) * M * m + Scaling.mulI (Fin D.d → ℂ) =
        ↑m⁻¹ * (M + Scaling.mulI (Fin D.d → ℂ)) * m := by
      rw [mul_add, add_mul, hmI, mul_assoc _ (↑m⁻¹ : RealLinearMaps D.d), m.inv_mul, mul_one]
    rw [e]
    exact (m⁻¹.isUnit.mul hM).mul m.isUnit
  · have e : 1 + σ • ((↑m⁻¹ : RealLinearMaps D.d) * Scaling.deviation M * m) =
        ↑m⁻¹ * (1 + σ • Scaling.deviation M) * m := by
      rw [mul_add, add_mul, mul_one, m.inv_mul]
      congr 1
      exact ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp]
    rw [hdev, e]
    exact (m⁻¹.isUnit.mul (hMσ σ hσ)).mul m.isUnit

variable {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {x y w z v : SymmetricProductSpace D.Surface D.d}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (h : IsJoinedPair (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y w z v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  {K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ψ₁ : FloerAnalysis.TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y w}
  {ψ₂ : FloerAnalysis.TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
    (torus (range ∘ D.curve o)) w z v}
  {f₁ f₂ : ℝ × ℝ → Fin D.d → ℂ} {k₁ k₂ : ℤ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps D.d}
  {N₀ S r R₀ B L TJ : ℝ}
  {Kn : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Bool → Type*} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℝ (E k)]
  {Pc : ∀ k, PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (E k)}

include Δ hJ h in
/-- **The fields are near those of each piece where it is seen.** -/
theorem eventually_gaugedFields_near
    (hK₁ : IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K₁)
    (hK₂ : IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) K₂)
    (hr₁ : IsOverTriangle (triangleRep Φ₁ K₁ f₁) K₁ ψ₁)
    (hr₂ : IsOverTriangle (triangleRep Φ₂ K₂ f₂) K₂ ψ₂)
    (hG₁ : IsTriangleGauge F.abc (scaledTriangleRep (triangleRep Φ₁ K₁ f₁) K₁ 0) x y w k₁ G₁)
    (hG₂ : IsTriangleGauge (F.acd.turnFirst k₁) (scaledTriangleRep (triangleRep Φ₂ K₂ f₂) K₂ 0)
      w z v k₂ G₂)
    (hsmall : ∀ p, ‖f₁ p‖ < r ∧ ‖f₂ p‖ < r) (hr : r < ρ)
    (hreal : ∀ p ∈ FloerAnalysis.triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      f₁ p ∈ realVectors D.d ∧ f₂ p ∈ realVectors D.d)
    (hN : 1 ≤ N₀) (hRN : R < N₀)
    (hzero : ∀ p ∈ FloerAnalysis.triangleStrip, (N₀ ≤ |p.2| ∨ (cornerCoord p).2 ≤ -N₀) →
      f₁ p = 0 ∧ f₂ p = 0)
    (hbd : ∀ p ∈ interior strip, scale ({0} : Finset ℝ) p * ‖fderiv ℝ f₁ p‖ ≤ L ∧
      scale ({0} : Finset ℝ) p * ‖fderiv ℝ f₂ p‖ ≤ L)
    (hfS : IsJoinedBeyond S f₁ f₂) (hGS : IsJoinedBeyond S G₁ G₂) (hRS : R + 1 ≤ S)
    (hrad : ∀ k, (Pc k).coeff.radius = r)
    (ha₁ : ∀ x z, (Pc false).coeff.a x z =
      triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K₁) x (0, z))
    (hb₁ : ∀ x z, (Pc false).coeff.b x z =
      scaledZero {0} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K₁) x (0, z))
    (ha₂ : ∀ x z, (Pc true).coeff.a x z =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K₂) x (0, z))
    (hb₂ : ∀ x z, (Pc true).coeff.b x z =
      scaledZero {0} (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K₂) x (0, z))
    (hcoef : HasNeckCoefficients Pc Φ₁ Φ₂ Kn R₀ B)
    (hJK : ∀ T > TJ, ∀ p, (2 * T, p) ∈ rectangleDomain → J (2 * T, p) = Kn T p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ k, ∀ᵐ q ∂puncturedMeasure ({0, 2 * T} : Finset ℝ), q.2 ∈ neckSide T k →
      (∀ τ ∈ Icc (0 : ℝ) 1,
        ‖gaugedStructure J (2 * T) (glueTop T Φ₁ Φ₂) (glueField T f₁ f₂) (glueField T G₁ G₂)
            (τ, q) -
          cond k (pieceFamily (triangleRep Φ₂ K₂ f₂) K₂ G₂)
            (pieceFamily (triangleRep Φ₁ K₁ f₁) K₁ G₁) (τ, moveTime (glueShift T k) q)‖ ≤ ε) ∧
      scale ({0, 2 * T} : Finset ℝ) q *
        ‖gaugedTerm J (2 * T) (glueTop T Φ₁ Φ₂) (glueField T f₁ f₂) (glueField T G₁ G₂) q -
          cond k (pieceTerm (triangleRep Φ₂ K₂ f₂) K₂ G₂)
            (pieceTerm (triangleRep Φ₁ K₁ f₁) K₁ G₁) (moveTime (glueShift T k) q)‖ ≤ ε := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hgG₁, hgI₁⟩ := hG₁.isScaledGauge (hK₁.isOverTriangle_scaled hr₁ h0)
    (isComplexFamily_scaledFamily_zero K₁)
  obtain ⟨hgG₂, hgI₂⟩ := hG₂.isScaledGauge (hK₂.isOverTriangle_scaled hr₂ h0)
    (isComplexFamily_scaledFamily_zero K₂)
  obtain ⟨A₁, hA₁⟩ := hgG₁.bounded
  obtain ⟨I₁, hI₁⟩ := hgI₁.bounded
  obtain ⟨A₂, hA₂⟩ := hgG₂.bounded
  obtain ⟨I₂, hI₂⟩ := hgI₂.bounded
  set CG := max (max A₁ A₂) 0
  set CI := max (max I₁ I₂) 0
  set CL := max L 0
  obtain ⟨η₁, hη₁, hmod₁⟩ := exists_scaleToI_modulus hK₁ hr₁ hG₁ hε
  obtain ⟨η₂, hη₂, hmod₂⟩ := exists_scaleToI_modulus hK₂ hr₂ hG₂ hε
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  set δ := min (η / (2 * (CI * CG + 1))) (ε / (CI * (CL + 2) * CG + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [hcoef δ hδ, eventually_gt_atTop (2 * S), eventually_ge_atTop (S + 1),
    eventually_gt_atTop TJ, eventually_ge_atTop (5 : ℝ)] with T hT hT2S hTS hTJ hT5
  have hR := h.fst.time_nonneg
  have hT4 : 4 ≤ T := by linarith
  have hLN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T :=
    ⟨hT4, fun _ c hc => by rw [Finset.mem_singleton.1 hc]; simp; linarith⟩
  have hpair := gluePunctures_pair T
  set C' := gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T
  obtain ⟨c, ⟨hcr, -, hnear⟩, hca, hcb⟩ := hT hLN
  have hchart := h.isRectangleChart_glue (T := T) (by linarith)
  have hgauge := isRectangleGauge_glue (F := F) h hK₁ hK₂ hr₁ hr₂ hG₁ hG₂
    (fun p => ⟨(hsmall p).1.trans hr, (hsmall p).2.trans hr⟩) hreal hN hRN hzero hfS hGS hRS hTS
  -- the piece that is seen
  let Φk : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d :=
    fun k => cond k Φ₂ Φ₁
  let Kk : Bool → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun k => cond k K₂ K₁
  let fk : Bool → ℝ × ℝ → Fin D.d → ℂ := fun k => cond k f₂ f₁
  let Gk : Bool → ℝ × ℝ → RealLinearMaps D.d := fun k => cond k G₂ G₁
  intro k
  rw [show puncturedMeasure ({0, 2 * T} : Finset ℝ) = puncturedMeasure C' by rw [← hpair]]
  filter_upwards [Punctured.ae_mem_interior C', hnear k, c.ae_hasFDeriv_a, c.ae_hasFDeriv_b,
    Punctured.ae_moveTime (Pc k).coeff.ae_hasFDeriv_a C' (glueShift T k),
    Punctured.ae_moveTime (Pc k).coeff.ae_hasFDeriv_b C' (glueShift T k)]
    with q hq hnq hdA hdB hdA' hdB' hqk
  -- the open heights at which the glued fields are those of the piece
  set U : Set ℝ := cond k (Ioi S) (Iio (2 * T - S))
  have hU : IsOpen U := by cases k <;> [exact isOpen_Iio; exact isOpen_Ioi]
  have hqU : q.2 ∈ U := by
    cases k <;> simp only [U, neckSide, cond_false, cond_true, mem_Iic, mem_Ici, mem_Iio,
      mem_Ioi] at hqk ⊢ <;> linarith
  set m := moveTime (glueShift T k) q with hm
  have hmi : m ∈ interior strip := by
    rw [HeegaardFloer.strip, interior_prod_eq, interior_univ] at hq ⊢
    exact ⟨hq.1, mem_univ _⟩
  have hqs : q ∈ rectangleStrip (2 * T) :=
    openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hq)
  -- the glued fields near the point
  have hev : ∀ᶠ a in 𝓝 q, a.1 ∈ Icc (0 : ℝ) 1 ∧ a.2 ∈ U := by
    filter_upwards [isOpen_interior.mem_nhds hq,
      (hU.preimage continuous_snd).mem_nhds hqU] with a ha ha'
    exact ⟨(interior_subset ha).1, ha'⟩
  have hglue : ∀ {Y : Type} {u₁ u₂ : ℝ × ℝ → Y}, IsJoinedBeyond S u₁ u₂ →
      glueField T u₁ u₂ =ᶠ[𝓝 q] fun a => cond k u₂ u₁ (moveTime (glueShift T k) a) :=
    fun hu => hev.mono fun a ha => by
      obtain ⟨e₁, e₂⟩ := hu.glueField_eq (T := T) (by linarith) ha.1
      have hat := ha.2
      cases k <;> simp only [U, cond_false, cond_true, mem_Iio, mem_Ioi] at hat ⊢
      · rw [moveTime_glueShift_false]
        exact e₁ (by linarith)
      · exact e₂ (by linarith)
  have eG := hglue hGS
  have ef := hglue hfS
  have hfq : glueField T f₁ f₂ q = fk k m := ef.eq_of_nhds
  have hGq : glueField T G₁ G₂ q = Gk k m := eG.eq_of_nhds
  have hfr : ‖fk k m‖ < r := by cases k <;> [exact (hsmall m).1; exact (hsmall m).2]
  have hball : fk k m ∈ closedBall (0 : Fin D.d → ℂ) r :=
    mem_closedBall_zero_iff.2 hfr.le
  have hnhds : closedBall (0 : Fin D.d → ℂ) r ∈ 𝓝 (fk k m) :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hfr)) ball_subset_closedBall
  obtain ⟨n₁, n₂, n₃, -⟩ := hnq hqk (fk k m) (by rw [hrad]; exact hball)
  have hrc : c.radius = r := (hcr k).trans (hrad k)
  have dA := (hdA (fk k m) (by rw [hrc]; exact hball)).hasFDerivAt (hrc ▸ hnhds)
  have dB := (hdB (fk k m) (by rw [hrc]; exact hball)).hasFDerivAt (hrc ▸ hnhds)
  have dA' := (hdA' (fk k m) (by rw [hrad]; exact hball)).hasFDerivAt (hrad k ▸ hnhds)
  have dB' := (hdB' (fk k m) (by rw [hrad]; exact hball)).hasFDerivAt (hrad k ▸ hnhds)
  have eJ : J (2 * T, trianglePoint q) = Kn T (trianglePoint q) :=
    hJK T hTJ _ (trianglePoint_mem_domain (by linarith) hqs)
  have ea' : c.a q = fun u =>
      chartA (glueTop T Φ₁ Φ₂) (fun _ => J (2 * T, trianglePoint q)) (q, u) :=
    funext fun u => by rw [hca, eJ]; rfl
  have eb' : c.b q = fun u => scale C' q •
      chartB (glueTop T Φ₁ Φ₂) (fun _ => J (2 * T, trianglePoint q)) (q, u) :=
    funext fun u => by rw [hcb, eJ]; rfl
  have ea : (Pc k).coeff.a m = fun u => chartA (Φk k) (fun _ => Kk k (trianglePoint m)) (m, u) :=
    funext fun u => by cases k <;> [(rw [ha₁]; rfl); (rw [ha₂]; rfl)]
  have eb : (Pc k).coeff.b m = fun u => scale ({0} : Finset ℝ) m •
      chartB (Φk k) (fun _ => Kk k (trianglePoint m)) (m, u) :=
    funext fun u => by cases k <;> [(rw [hb₁]; rfl); (rw [hb₂]; rfl)]
  have hσ : 0 < scale C' q := (Punctured.scale_spec C' q).1
  have hσm : 0 < scale ({0} : Finset ℝ) m := (Punctured.scale_spec _ m).1
  have hratio : Punctured.scaleRatio ({0} : Finset ℝ) C' (glueShift T k) q *
      scale ({0} : Finset ℝ) m = scale C' q := by
    rw [Punctured.scaleRatio, ← hm, mul_assoc, mul_comm (Punctured.unscale _ _),
      (Punctured.scale_spec _ m).2.2, mul_one]
  have hσle : scale C' q ≤ scale ({0} : Finset ℝ) m := by
    rw [← hratio]
    exact mul_le_of_le_one_left hσm.le
      (Punctured.scaleRatio_le_one (fun _ : Bool => ({0} : Finset ℝ)) T k q)
  rw [ea'] at n₁ dA
  rw [ea] at n₁ dA'
  rw [eb'] at dB
  rw [eb] at dB'
  have eDb := (dB.const_smul (scale C' q)⁻¹).fderiv
  have eDb' := (dB'.const_smul (scale ({0} : Finset ℝ) m)⁻¹).fderiv
  simp only [Pi.smul_def, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at eDb
  simp only [Pi.smul_def, smul_smul, inv_mul_cancel₀ hσm.ne', one_smul] at eDb'
  have hDb : scale C' q *
      ‖fderiv ℝ (fun u => chartB (glueTop T Φ₁ Φ₂) (fun _ => J (2 * T, trianglePoint q)) (q, u))
          (glueField T f₁ f₂ q) -
        fderiv ℝ (fun u => chartB (Φk k) (fun _ => Kk k (trianglePoint m)) (m, u)) (fk k m)‖ ≤
      δ := by
    rw [hfq, eDb, eDb', ← Real.norm_of_nonneg hσ.le, ← norm_smul, smul_sub, smul_smul,
      smul_smul, Real.norm_of_nonneg hσ.le, mul_inv_cancel₀ hσ.ne', one_smul]
    conv_lhs => rw [← hratio, mul_assoc, mul_inv_cancel₀ hσm.ne', mul_one]
    exact n₃
  have hs : scale ({0, 2 * T} : Finset ℝ) q = scale C' q := by rw [← hpair]
  obtain ⟨g₁, g₂, g₃, g₄⟩ : ‖Gk k m‖ ≤ CG ∧
      scale ({0} : Finset ℝ) m * ‖fderiv ℝ (Gk k) m‖ ≤ CG ∧
      ‖Ring.inverse (Gk k m)‖ ≤ CI ∧
      scale ({0} : Finset ℝ) m * ‖fderiv ℝ (fk k) m‖ ≤ CL := by
    have hmo : m ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hmi
    cases k
    · exact ⟨(hA₁ m hmo).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hA₁ m hmo).2.trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hI₁ m hmo).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hbd m hmi).1.trans (le_max_left _ _)⟩
    · exact ⟨(hA₂ m hmo).1.trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hA₂ m hmo).2.trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hI₂ m hmo).1.trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hbd m hmi).2.trans (le_max_left _ _)⟩
  have htermle := scale_norm_stripTerm_sub_le (Φ := Φk k) (K := Kk k)
    (j := fun a => J (2 * T, trianglePoint a)) hq hσ.le eG ef g₃ g₁
    ((mul_le_mul_of_nonneg_right hσle (ContinuousLinearMap.opNorm_nonneg _)).trans g₂)
    ((mul_le_mul_of_nonneg_right hσle (ContinuousLinearMap.opNorm_nonneg _)).trans g₄)
    (by rw [hfq]; exact n₁) (by rw [hfq, dA.fderiv, dA'.fderiv]; exact n₂) hDb
  refine ⟨fun τ hτ => ?_, ?_⟩
  · obtain ⟨hu, hi⟩ := hgauge.frame q hqs
    have hinv := hchart.isInvertible _ (hchart.subset_source (mk_mem_prod hqs
      (mem_ball_zero_iff.2 (hfq.symm ▸ hfr.trans hr :
        ‖glueField T f₁ f₂ q‖ < ρ))))
    have hlead : ‖Ring.inverse (Gk k m) *
          chartA (glueTop T Φ₁ Φ₂) (fun _ => J (2 * T, trianglePoint q)) (q, fk k m) * Gk k m -
        Ring.inverse (Gk k m) *
          chartA (Φk k) (fun _ => Kk k (trianglePoint m)) (m, fk k m) * Gk k m‖ < η := by
      rw [← sub_mul, ← mul_sub]
      calc ‖_‖ ≤ CI * δ * CG := (norm_mul_le _ _).trans (mul_le_mul
            ((norm_mul_le _ _).trans (mul_le_mul g₃ n₁ (norm_nonneg _) (le_max_right _ _))) g₁
            (norm_nonneg _) (by positivity))
        _ ≤ (CI * CG + 1) * (η / (2 * (CI * CG + 1))) := by
            rw [mul_right_comm]
            exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_left _ _) hδ.le
              (by positivity)
        _ = η / 2 := by
            have hne : CI * CG + 1 ≠ 0 := by positivity
            field_simp
        _ < η := half_lt_self hη
    rw [gaugedStructure, stripStructure_of_mem hqs, scaledFrame_eq_scaleToI Δ
      (hJ.nearlySymmetric _ (trianglePoint_mem_domain (by linarith) hqs)) hinv hu hi hτ,
      hfq, hGq]
    cases k
    · refine hmod₁ m hmi _ ?_ τ hτ
      rw [triangleGaugedLead, frameStructure_triangleRep, triangleLead]
      exact hlead.trans_le (min_le_left _ _)
    · refine hmod₂ m hmi _ ?_ τ hτ
      rw [triangleGaugedLead, frameStructure_triangleRep, triangleLead]
      exact hlead.trans_le (min_le_right _ _)
  · rw [gaugedTerm, hs]
    refine le_trans ?_ (show CI * (CL + 2) * CG * δ ≤ ε from ?_)
    · cases k <;> exact htermle
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ CI * (CL + 2) * CG by positivity]

end Multi

end FloerTheory.RectangleSigns

end
