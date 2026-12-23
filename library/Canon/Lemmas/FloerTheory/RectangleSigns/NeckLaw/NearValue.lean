/-
The orientation at glued sections for coefficients near those of the pieces.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedValue
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearFields
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PieceProduct
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces

/-!
# The orientation at glued sections near the plumbed family

For a family with moved coordinates whose coefficients in the glued chart tend to those of two
triangles, as those of a small turned family do, the gauged fields at glued late sections tend to
those of each piece where it is seen.  So for long necks, for a system of orientations normalised
there, the value of the border without unknown and equation, where it frames such a section, is
the product of the orientations of the two triangles.

## Main results

* `FloerTheory.RectangleSigns.exists_scale_fderiv_le_of_late`: a late section has a bounded
  derivative.
* `FloerTheory.RectangleSigns.eventually_rectangleOrientation_glue_near`: the product.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Complex (equivRealProdCLM)
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (moveTime IsFramedStrip scale scaledZero PuncturedPiece core)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **A smooth section that vanishes late has a bounded derivative.** -/
theorem exists_scale_fderiv_le_of_late {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip) {N : ℝ}
    (hzero : ∀ p ∈ FloerAnalysis.triangleStrip, (N ≤ |p.2| ∨ (cornerCoord p).2 ≤ -N) → f p = 0) :
    ∃ L, ∀ p ∈ interior strip, scale ({0} : Finset ℝ) p * ‖fderiv ℝ f p‖ ≤ L := by
  have hsub : core ({0} : Finset ℝ) N ⊆ FloerAnalysis.triangleStrip :=
    FloerAnalysis.puncturedStrip_zero ▸ Punctured.core_subset
  obtain ⟨L, hL⟩ := (Punctured.isCompact_core ({0} : Finset ℝ) N).exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin FarFloer.Signs.uniqueDiffOn_triangleStrip (by simp)).mono hsub)
  refine ⟨max L 0, fun p hp => ?_⟩
  refine (mul_le_of_le_one_left (norm_nonneg _) (Punctured.scale_spec _ p).2.1).trans ?_
  rw [Punctured.interior_strip_eq_openStrip] at hp
  have hnhds : FloerAnalysis.triangleStrip ∈ 𝓝 p := mem_of_superset (isOpen_openStrip.mem_nhds hp)
    FloerAnalysis.openStrip_subset_triangleStrip
  by_cases hc : p ∈ core ({0} : Finset ℝ) N
  · rw [← fderivWithin_of_mem_nhds hnhds]
    exact (hL p hc).trans (le_max_left _ _)
  · have hev : f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hnhds, (Punctured.isCompact_core ({0} : Finset ℝ) N).isClosed
        |>.isOpen_compl.mem_nhds hc] with q hq hqc
      refine hzero q hq ?_
      by_contra hcon
      push Not at hcon
      refine hqc ⟨⟨hq.1.1, abs_le.1 hcon.1.le⟩, fun c hc => ?_⟩
      rw [Finset.mem_singleton.1 hc, cornerSize, Complex.normSq_eq_norm_sq,
        ← exp_pi_mul_cornerCoord_snd hq, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [Real.pi_pos]
    rw [hev.fderiv_eq, fderiv_fun_const]
    simp

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {x y w z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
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
  {N₀ S r R₀ B TJ : ℝ}
  {Kn : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) →
    (ℝ × ℝ → RealLinearMaps D.d) → StripBorder D.d → ℤ}
  {sgnR : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Bool → Type*} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℝ (E k)]
  {Pc : ∀ k, PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (E k)}

include Δ hP hJ hS hF h in
/-- **The orientation at glued late sections near the plumbed family** is the product of those of
the two triangles. -/
theorem eventually_rectangleOrientation_glue_near
    (hsgn : IsTriangleModelSigns sgn)
    (hsR : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
    (hone : ∀ (a b m c e : Fin D.d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (sgn a b m) (sgn m c e)
        (fun T => sgnR ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (hK₁ : IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K₁)
    (hK₂ : IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) K₂)
    (hrad : ∀ k, (Pc k).coeff.radius = r) (hr : r < ρ)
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
    (hr₁ : IsOverTriangle (triangleRep Φ₁ K₁ f₁) K₁ ψ₁)
    (hr₂ : IsOverTriangle (triangleRep Φ₂ K₂ f₂) K₂ ψ₂)
    (hG₁ : IsTriangleGauge F.abc (scaledTriangleRep (triangleRep Φ₁ K₁ f₁) K₁ 0) x y w k₁ G₁)
    (hG₂ : IsTriangleGauge (F.acd.turnFirst k₁) (scaledTriangleRep (triangleRep Φ₂ K₂ f₂) K₂ 0)
      w z v k₂ G₂)
    (hsmall : ∀ p, ‖f₁ p‖ < r ∧ ‖f₂ p‖ < r)
    (hsmooth : ContDiffOn ℝ ∞ f₁ FloerAnalysis.triangleStrip ∧
      ContDiffOn ℝ ∞ f₂ FloerAnalysis.triangleStrip)
    (hreal : ∀ p ∈ FloerAnalysis.triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      f₁ p ∈ realVectors D.d ∧ f₂ p ∈ realVectors D.d)
    (hN : 1 ≤ N₀) (hRN : R < N₀)
    (hzero : ∀ p ∈ FloerAnalysis.triangleStrip, (N₀ ≤ |p.2| ∨ (cornerCoord p).2 ≤ -N₀) →
      f₁ p = 0 ∧ f₂ p = 0)
    (hfS : IsJoinedBeyond S f₁ f₂) (hGS : IsJoinedBeyond S G₁ G₂) (hRS : R + 1 ≤ S)
    (hex : ∀ᶠ T in atTop, ∀ (_ : Punctured.IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (hh : 1 / 5 ≤ 2 * T), ∃ ζ : RectangleW D.d hh,
      Punctured.rep ζ = glueField T f₁ f₂ ∧ IsDecayingSection hh ρ ζ)
    (hb₁' : (noBorder D.d).IsFraming (triangleOperator (triangleRep Φ₁ K₁ f₁) K₁)
      (triangleSections D.d) (triangleTargets D.d) (triangleForms D.d))
    (hb₂' : (noBorder D.d).IsFraming (triangleOperator (triangleRep Φ₂ K₂ f₂) K₂)
      (triangleSections D.d) (triangleTargets D.d) (triangleForms D.d)) :
    ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T) (ζ : RectangleW D.d hh),
      Punctured.rep ζ = glueField T f₁ f₂ → IsDecayingSection hh ρ ζ →
      IsRectangleFraming emptyColumns (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ζ) →
      rectangleOrientation J F sgnR x y z v (2 * T) hh (glueTop T Φ₁ Φ₂) 0 ζ emptyColumns =
        triangleOrientationSign sgn F.abc x y w K₁ (triangleRep Φ₁ K₁ f₁) (noBorder D.d) *
          triangleOrientationSign sgn (F.acd.turnFirst k₁) w z v K₂ (triangleRep Φ₂ K₂ f₂)
            (noBorder D.d) := by
  set φ : Fin 4 → Fin D.d → ℝ := F.angles x y z v k₂ with hφdef
  have hangle : (F.acd.turnFirst k₁).ab.angle w = shiftEnd k₁ (F.abc.ac.angle w) := by
    show shiftEnd k₁ (F.acd.ab.angle w) = _
    rw [F.ac_eq]
  obtain ⟨ga, gb, gm⟩ := isGeneric_corners (F := F.abc) hr₁ k₁
  obtain ⟨-, gc, ge⟩ := isGeneric_corners (F := F.acd.turnFirst k₁) hr₂ k₂
  have hF₂ : (F.acd.turnFirst k₁).ExtendsLocally := hF.2.1
  obtain ⟨L₁, hL₁⟩ :=
    exists_scale_fderiv_le_of_late hsmooth.1 fun q hq hl => (hzero q hq hl).1
  obtain ⟨L₂, hL₂⟩ :=
    exists_scale_fderiv_le_of_late hsmooth.2 fun q hq hl => (hzero q hq hl).2
  have hR := h.fst.time_nonneg
  -- the gauged fields are framed strips
  have hG : ∀ᶠ T in atTop, IsFramedStrip ({0, 2 * T} : Finset ℝ)
      (gaugedStructure J (2 * T) (glueTop T Φ₁ Φ₂) (glueField T f₁ f₂) (glueField T G₁ G₂))
      (gaugedTerm J (2 * T) (glueTop T Φ₁ Φ₂) (glueField T f₁ f₂) (glueField T G₁ G₂))
      (φ 3) (φ 0) (cornerEnds (2 * T) φ) := by
    filter_upwards [hex, eventually_ge_atTop (S + 1), eventually_ge_atTop (5 : ℝ)]
      with T hT hTS hT5
    obtain ⟨ζ, hrep, hζ⟩ := hT
      ⟨by linarith, fun _ c hc => by rw [Finset.mem_singleton.1 hc]; simp; linarith⟩ (by linarith)
    have hgauge := isRectangleGauge_glue (F := F) h hK₁ hK₂ hr₁ hr₂ hG₁ hG₂
      (fun q => ⟨(hsmall q).1.trans hr, (hsmall q).2.trans hr⟩) hreal hN hRN hzero hfS hGS hRS hTS
    rw [← hrep] at hgauge ⊢
    obtain ⟨r', hr', hle⟩ := hζ.norm_le
    obtain ⟨K', κ, hκ, hd⟩ := hζ.decay
    exact (hgauge.isFramedStrip Δ hP hJ (h.isRectangleChart_glue (T := T) (by linarith)) hF hr' hle
      hζ.smooth (fun q _ he m => Punctured.rep_mem_edge ζ he m) hκ hd (by linarith)).1
  have hprod := eventually_rectangleFramedSign_near_pieces hK₁ hK₂ hr₁ hr₂ hF.1 hF₂ hG₁ hG₂ hangle
    hsgn (sgnR := sgnR φ) (fun H hH => (hsR φ (hφ k₂)).1 H hH) (hone _ _ _ _ _ ga gb gm gc ge)
    hb₁' hb₂' hG fun ε hε => eventually_gaugedFields_near Δ hJ h hK₁ hK₂ hr₁ hr₂ hG₁ hG₂ hsmall hr
      hreal hN hRN hzero (L := max L₁ L₂)
      (fun q hq => ⟨(hL₁ q hq).trans (le_max_left _ _), (hL₂ q hq).trans (le_max_right _ _)⟩)
      hfS hGS hRS hrad ha₁ hb₁ ha₂ hb₂ hcoef hJK hε
  filter_upwards [hprod, eventually_ge_atTop (S + 1), eventually_ge_atTop (4 : ℝ)]
    with T hT hTS hT4 hh ζ hrep hζ hbij
  obtain ⟨-, hval⟩ := hT hh
  have hR := h.fst.time_nonneg
  have hchart := h.isRectangleChart_glue (T := T) (by linarith)
  have hgauge := isRectangleGauge_glue (F := F) h hK₁ hK₂ hr₁ hr₂ hG₁ hG₂
    (fun q => ⟨(hsmall q).1.trans hr, (hsmall q).2.trans hr⟩) hreal hN hRN hzero hfS hGS hRS hTS
  rw [← hrep] at hgauge
  have hrad' : |(0 : ℝ)| < bandRadius (2 * T) := by
    rw [abs_zero]
    exact bandRadius_pos (by linarith)
  have hGR := hgauge.isGaugedReading Δ hP hJ hchart hζ hF hrad' (by linarith)
  rw [hGR.rectangleOrientation_eq Δ hP hJ hS hF hchart hζ
      (fun k => hsR _ (hφ k)) hφ hbij, gaugedBandSign_zero]
  have e : (fun q => glueField T G₁ G₂ (movePoint (bandBack (2 * T) 0) q)) = glueField T G₁ G₂ :=
    funext fun q => by rw [bandBack_zero]; rfl
  rw [e, ← hval]
  simp only [hrep, φ]

end FloerTheory.RectangleSigns

end
