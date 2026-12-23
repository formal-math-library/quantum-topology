/-
The sign of the border by a column and a form at cut sections glued at the first end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.FramedEnd
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedColumn
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming

/-!
# The sign at the glued cut section of the first end

Let gauged readings along sections glued at the first end have fields glued from those of a framed
strip and of a disc piece.  A column that vanishes late is read by them as by the first piece, and
the form at the moved point as the form at the point read in the gauge of the disc.  So the border
by the two has minus the product of the sign of the gluing and the signs of the pieces (Ozsváth
and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.gaugeBorder_glueStart_column`: the border in the glued gauge.
* `FloerTheory.RectangleSigns.exists_value_glueStart`: **the sign**.
-/

open Set Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open FloerAnalysis.Continuation (evalBorder)
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Border

variable {d : ℕ} {h c₀ T M w₁ : ℝ} {hh : 1 / 5 ≤ h} (hc : |c₀| < bandRadius h)
  {hH : 1 / 5 ≤ h + c₀} {G₁ G₂ : ℝ × ℝ → RealLinearMaps d}
  (hG₁ : IsInvertibleGauge (h + c₀) G₁) (hGT : IsInvertibleGauge (h + c₀) (glueStart T G₁ G₂))
  (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₂ (s, t) = G₁ (s, t'))
  {colb : RectangleE d h}
  (hcol : ∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0)
include hc hG₁ hGT hG hcol

/-- **The moved column in the glued gauge** is that in the gauge of the rectangle, and its own
cut. -/
theorem gaugeFields_glueStart_column (hMT : M ≤ T) (hw : 2 * |w₁| + 2 ≤ T) (hT : 4 ≤ T)
    (hF : IsFarBelow ({0, h + c₀} : Finset ℝ) T) :
    let u := moveFields (isHeightMove_bandBack hh hc) hH hh colb
    (gaugeFields hH hGT).symm u = (gaugeFields hH hG₁).symm u ∧
      (endPatching d 4 (-1) (isSpaced_pair hH) le_rfl hT hF).cutE ((gaugeFields hH hG₁).symm u) =
        (gaugeFields hH hG₁).symm u := by
  intro u
  have hw₁ := le_abs_self w₁
  have hu : ∀ᵐ x ∂puncturedMeasure ({0, h + c₀} : Finset ℝ), x.2 ≤ -T / 2 → u x = 0 := by
    filter_upwards [coeFn_moveTarget (isHeightMove_bandBack hh hc) hH hh colb,
      ae_movePoint (isHeightMove_bandBack hh hc) hH hh hcol] with x hx h0 ht
    have e : bandBack h c₀ x.2 = x.2 := bandBack_of_le hh hc (by linarith [abs_nonneg w₁])
    show (moveTarget (isHeightMove_bandBack hh hc) hH hh colb) x = 0
    rw [hx, h0 (by
      rw [movePoint, e]
      linarith [neg_le_abs x.2]), smul_zero]
  refine ⟨gaugeFields_symm_congr hGT hG₁ ?_, endPatching_cutE_eq_self le_rfl hT hF ?_⟩
  · filter_upwards [hu, ae_mem_interior ({0, h + c₀} : Finset ℝ)] with x h₁ hx hne
    exact glueStart_eq_main hG hMT (interior_subset hx)
      (by
        by_contra! hlt
        exact hne (h₁ (by linarith [abs_nonneg w₁])))
  · filter_upwards [hu, coeFn_gaugeFields hH hG₁ ((gaugeFields hH hG₁).symm u),
      ae_mem_interior ({0, h + c₀} : Finset ℝ)] with x h₁ h₂ hx ht
    rw [ContinuousLinearEquiv.apply_symm_apply, h₁ (by simp at ht; linarith)] at h₂
    have hc' := DFunLike.congr_fun
      (Ring.inverse_mul_cancel _ (hG₁.isUnit x (interior_strip_eq_openStrip ▸ hx)))
      (((gaugeFields hH hG₁).symm u) x)
    rw [mul_apply_eq_comp, ← h₂, map_zero, one_apply_eq_self] at hc'
    exact hc'.symm

/-- **The border in the glued gauge**: the column of the rectangle and the form at the moved point
read in the gauge of the disc. -/
theorem gaugeBorder_glueStart_column (hMT : M ≤ T) (hw : 2 * |w₁| + 2 ≤ T) (hT : 4 ≤ T)
    (hF : IsFarBelow ({0, h + c₀} : Finset ℝ) T) {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1)
    (hpT : p₀.2 ≤ 2 * T - M) (hM : 0 ≤ M) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (D : ℝ × RectangleW d hH →L[ℝ] RectangleE d (h + c₀))
    (hD : D (1, 0) =
      (gaugeFields hH hG₁).symm (moveFields (isHeightMove_bandBack hh hc) hH hh colb)) :
    gaugeBorder hH hGT (moveBorder (isHeightMove_bandBack hh hc) hH hh ⟨1, 1, fun _ => colb,
        fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T true)))) e,
        fun _ _ => 0⟩) =
      coordinateBorder D 0 ((ℓ.comp (G₂ p₀)).comp
        (rectangleEval hH (p₀ + (0, sideShift (-1) T)))) := by
  have epos : p₀ + (0, sideShift (-1) T) = p₀ + (0, 2 * GLUA.pieceShift T true) := by
    simp [sideShift, GLUA.pieceShift]
  rw [epos]
  set q := p₀ + (0, 2 * GLUA.pieceShift T true)
  have hq₂ : q.2 = p₀.2 - 2 * T := by simp [q, GLUA.pieceShift]; ring
  have hq : q ∈ interior strip := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨by simpa [q] using hp₀, mem_univ _⟩
  refine gaugeBorder_moveBorder_column hGT hh (isHeightMove_bandBack hh hc) D colb _ _
    (hD.trans (gaugeFields_glueStart_column hc hG₁ hGT hG hcol hMT hw hT hF).1.symm) fun u => ?_
  have hG₂ : glueStart T G₁ G₂ q = G₂ p₀ := by
    rw [glueStart_eq_moved hG (interior_subset hq) (by linarith)]
    congr 1
    ext <;> simp [q, GLUA.pieceShift]
  simp only [ContinuousLinearMap.comp_apply, rectangleEval_apply]
  rw [rep_moveSections_symm_gaugeSections hGT hh (isHeightMove_bandBack hh hc) hq
    (bandBack_of_le hh hc (by linarith)), hG₂]

end Border

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {y z v w : SymmetricProductSpace D.Surface D.d}
  {S : Set (ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J w y z v S)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {k : ℤ} (hφ : IsGenericEnds (F.angles w y z v k))
  (hsgn : IsRectangleSignSystem (F.angles w y z v k) (sgn (F.angles w y z v k)))
  {h c₀ ρ M w₁ : ℝ} {hh : 1 / 5 ≤ h} (hc : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀)
  {φ₁ : Fin 4 → Fin D.d → ℝ} {φm φp : Fin D.d → ℝ}
  {sgn₁ : (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  {s : (ℝ × ℝ → RealLinearMaps D.d) → HeegaardFloer.StripBorder D.d → ℤ} {κ ε₁ ε₂ : ℤ}
  (hφ₁ : IsGenericEnds φ₁) (hs₁ : IsRectangleModelSign hH φ₁ sgn₁)
  (hv : IsVertexSign (-1) hH φ₁ (F.angles w y z v k) φm φp s sgn₁
    (sgn (F.angles w y z v k) (h + c₀) hH) κ)
  {K₁ K₂ : ℝ × ℝ × ℝ → RealLinearMaps D.d} {B₁ B₂ : ℝ × ℝ → RealLinearMaps D.d}
  (hK₁ : IsFramedStrip ({0, h + c₀} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds (h + c₀) φ₁))
  {G₁ G₂ : ℝ × ℝ → RealLinearMaps D.d} (hG₁ : IsInvertibleGauge (h + c₀) G₁) (hM : 0 ≤ M)
  (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₂ (s, t) = G₁ (s, t'))
  {colb : RectangleE D.d h}
  (hcol : ∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0)
  (hf₁ : IsRectangleFraming ⟨1, 0, fun _ => (gaugeFields hH hG₁).symm
      (moveFields (isHeightMove_bandBack hh hc) hH hh colb), fun _ => Fin.elim0, 0⟩
    (rectangleFramedMap hH K₁ B₁ 1))
  (he₁ : rectangleFramedSign hH sgn₁ K₁ B₁ ⟨1, 0, fun _ => (gaugeFields hH hG₁).symm
      (moveFields (isHeightMove_bandBack hh hc) hH hh colb), fun _ => Fin.elim0, 0⟩ = ε₁)
  {L₂ : ℝ → PuncturedSections D.d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ]
    Lp (Fin D.d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))}
  {D₂ : ℝ → (ℝ × ℝ → Fin D.d → ℂ) → ℝ × ℝ → Fin D.d → ℂ}
  {o₂ : ℝ → HeegaardFloer.StripBorder D.d → ℤ}
  (hK₂ : (∃ Mb, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip, ‖K₂ (τ, x)‖ ≤ Mb) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => K₂ (τ, x)) (interior strip)) ∧
    ContinuousOn B₂ (interior strip))
  (hL₂ : ∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (fun x => K₂ (τ, x)) B₂ (L₂ τ))
  (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises (D₂ τ)
    (L₂ τ) ∧ IsFredholm (L₂ τ))
  (hc₂ : ContinuousOn L₂ (Icc 0 1))
  (ho₂ : IsPathSign (sectionSubmodule D.d) (targetSubmodule D.d) (HeegaardFloer.stripForms D.d)
    D₂ o₂)
  (hpot : IsPotential φm φp B₂) (hL₀ : L₂ 0 = spacedStripMap B₂)
  (hs₂ : ∀ g : HeegaardFloer.StripBorder D.d, g.IsFraming (D₂ 0)
    (sectionSubmodule D.d : Set (ℝ × ℝ → Fin D.d → ℂ)) (targetSubmodule D.d)
    (HeegaardFloer.stripForms D.d) → IsModelFraming g B₂ ∧ o₂ 0 g = s B₂ g)
  {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ}
  (hf₂ : (evalBorder p₀ (ℓ.comp (G₂ p₀))).IsFraming (D₂ 1)
    (sectionSubmodule D.d : Set (ℝ × ℝ → Fin D.d → ℂ)) (targetSubmodule D.d)
    (HeegaardFloer.stripForms D.d))
  (he₂ : o₂ 1 (evalBorder p₀ (ℓ.comp (G₂ p₀))) = ε₂)
  {ΦT : ℝ → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {ξT : ℝ → RectangleW D.d hh}
include Δ hP hJ hS hF hφ hsgn hc hH hφ₁ hs₁ hv hK₁ hG₁ hM hG hcol hf₁ he₁ hK₂ hL₂ hR₂ hc₂ ho₂
  hpot hL₀ hs₂ hp₀ hf₂ he₂

/-- **The sign at the glued cut sections of the first end.** -/
theorem exists_value_glueStart
    (hread : ∀ᶠ T in atTop, ∃ RT ΨT VT WT,
      IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h w y z v (ΦT T) ΨT VT WT ρ RT ∧
      IsDecayingSection hh ρ (ξT T) ∧
      IsGaugedReading F w y z v hh (ΦT T) c₀ (ξT T) k (glueStart T G₁ G₂))
    (hglue : ∀ e > 0, ∀ᶠ T in atTop, IsEndGlued (-1) T e
      (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
        (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂)) K₁ K₂
      (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
        (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂)) B₁ B₂) :
    ∀ᶠ T in atTop, ∀ hr : IsGaugedReading F w y z v hh (ΦT T) c₀ (ξT T) k (glueStart T G₁ G₂),
      gaugedBandSign J sgn hr ⟨1, 1, fun _ => colb,
          fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T true)))) e,
          fun _ _ => 0⟩ = -(κ * (ε₁ * ε₂)) := by
  set ψ := (gaugeFields hH hG₁).symm (moveFields (isHeightMove_bandBack hh hc) hH hh colb) with hψ
  have hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h + c₀} : Finset ℝ)
        (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
          (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂))
        (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
          (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂))
        (F.angles w y z v k 3) (F.angles w y z v k 0)
        (cornerEnds (h + c₀) (F.angles w y z v k)) ∧
      IsEndGlued (-1) T e
        (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
          (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂)) K₁ K₂
        (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
          (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂)) B₁ B₂ :=
    fun e he => by
      filter_upwards [hread, hglue e he] with T ⟨RT, ΨT, VT, WT, hcT, hξT, hr⟩ hgl
      exact ⟨(hr.framed Δ hP hJ hS hcT hξT hF).1, hgl⟩
  obtain ⟨η, hη, hev⟩ := exists_rectangleFramedSign_coordinateBorder hφ (hsgn.model _ hH) hφ₁ hs₁
    hK₁ hK₂ hL₂ hR₂ hc₂ ho₂ hpot hL₀ hs₂ hv hK hf₁
    (show p₀ ∈ strip from ⟨Ioo_subset_Icc_self hp₀, mem_univ _⟩) hf₂
  filter_upwards [hev, eventually_isFarBelow ({0, h + c₀} : Finset ℝ),
    eventually_ge_atTop (4 : ℝ), eventually_ge_atTop M, eventually_ge_atTop (2 * |w₁| + 2),
    eventually_ge_atTop (|p₀.2| + M)] with T hT hFar h4 hMT hwT hpT hr
  set Kf := rectangleFramedMap hH
    (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
      (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂))
    (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (ΦT T))
      (Punctured.rep (ξT T) ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂)) 1 with hKf
  set Db : ℝ × RectangleW D.d hH →L[ℝ] RectangleE D.d (h + c₀) :=
    Kf.comp (ContinuousLinearMap.snd ℝ ℝ _) + (ContinuousLinearMap.fst ℝ ℝ _).smulRight ψ with hDb
  have hD₁ : Db (1, 0) = ψ := by simp [hDb]
  have hD₂ : Db.comp (ContinuousLinearMap.inr ℝ ℝ _) = Kf :=
    ContinuousLinearMap.ext fun u => by simp [hDb]
  obtain ⟨-, hval⟩ := hT le_rfl h4 hFar Db hD₂ (by
    rw [hD₁, (gaugeFields_glueStart_column hc hG₁ hr.invertible hG hcol hMT hwT h4 hFar).2,
      sub_self, norm_zero]
    exact hη.le)
  have hborder := gaugeBorder_glueStart_column hc hG₁ hr.invertible hG hcol hMT hwT h4 hFar hp₀
    (by linarith [le_abs_self p₀.2]) hM ℓ Db hD₁
  rw [he₁, show (⟨0, 1, Fin.elim0, fun u _ => (ℓ.comp (G₂ p₀)) (u p₀), 0⟩ :
    HeegaardFloer.StripBorder D.d) = evalBorder p₀ (ℓ.comp (G₂ p₀)) from rfl, he₂] at hval
  exact (congrArg (rectangleFramedSign hH (sgn (F.angles w y z v k) (h + c₀) hH) _ _)
    hborder).trans hval

end FloerTheory.RectangleSigns

end
