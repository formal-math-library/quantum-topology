/-
The orientation along a path of readings with one border.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.CommonFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FrameContinuity
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Independence
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.LeadContinuity
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ReadingStructure
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ScaledFields

/-!
# Constancy along framed paths

Along a continuous path of small decaying sections and translations of one chart family a common
frame gives gauged readings whose framed strips, moved to the height of the family, have scalings
that form a norm continuous square.  So a border that frames all linearisations on the path has
one value at both ends.

## Main results

* `FloerTheory.RectangleSigns.IsCommonFrame.gaugedBandSign_eq`: the constancy.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r r' : ℝ}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  {k : ℤ} {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d}
  (hQ : IsCommonFrame F h Φ x y z v k r Q) (hr' : r' < r) (hr : r < ρ)
  {δ : ℝ → ℝ} {ξ : ℝ → RectangleW D.d hh}
  (hset : ∀ τ, |δ τ| < bandRadius h ∧ 1 / 5 ≤ h + δ τ ∧ IsDecayingSection hh ρ (ξ τ) ∧
    ∀ p, ‖Punctured.rep (ξ τ) p‖ ≤ r')

include hQ hr' hP hJ hF hc hset in
/-- A common frame gives gauged readings along the path. -/
theorem IsCommonFrame.isGaugedReading (τ : ℝ) :
    IsGaugedReading F x y z v hh Φ (δ τ) (ξ τ) k fun p =>
      Q (movePoint (bandBack h (δ τ)) p,
        Punctured.rep (ξ τ) (movePoint (bandBack h (δ τ)) p)) := by
  obtain ⟨hδ, hH, hξ, hle⟩ := hset τ
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  exact (hQ.gauge _ r' K κ hr' hle hξ.smooth (fun p _ he m => Punctured.rep_mem_edge _ he m) hκ
    hd).isGaugedReading Δ hP hJ hc hξ hF hδ hH

variable {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  (hδc : Continuous δ) (hξc : Continuous ξ)

include hP hJ hS hF hc hQ hr' hr hset hδc hξc in
/-- **The square of the moved scalings** of the gauged readings of a common frame is norm
continuous. -/
theorem IsCommonFrame.continuousOn_square
    (hDc : Continuous fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ))
    (hH : ∀ τ, 1 / 5 ≤ h + δ τ)
    (hg : ∀ τ, IsHeightMove h (h + δ τ) fun t => t + δ τ * rectangleBandWeight h t)
    {T : ℝ × ℝ → RectangleW D.d hh →L[ℝ] RectangleE D.d h}
    (hT : ∀ z : ℝ × ℝ, T z = moveOperator (hg z.1) hh (hH z.1) (rectangleFramedMap (hH z.1)
      (gaugedStructure J (h + δ z.1) (moveChart (bandBack h (δ z.1)) Φ)
        (Punctured.rep (ξ z.1) ∘ movePoint (bandBack h (δ z.1))) fun p =>
          Q (movePoint (bandBack h (δ z.1)) p,
            Punctured.rep (ξ z.1) (movePoint (bandBack h (δ z.1)) p)))
      (gaugedTerm J (h + δ z.1) (moveChart (bandBack h (δ z.1)) Φ)
        (Punctured.rep (ξ z.1) ∘ movePoint (bandBack h (δ z.1))) fun p =>
          Q (movePoint (bandBack h (δ z.1)) p,
            Punctured.rep (ξ z.1) (movePoint (bandBack h (δ z.1)) p))) z.2)) :
    ContinuousOn T (Icc 0 1 ×ˢ Icc 0 1) := by
  have hG := hQ.isGaugedReading Δ hP hJ hF hc hr' hset
  have hξ := fun τ => (hset τ).2.2.1
  obtain ⟨L, hL⟩ := hQ.bounded
  obtain ⟨L', hL'⟩ := hQ.inverse
  have hle : ∀ τ p, ‖Punctured.rep (ξ τ) p‖ ≤ r := fun τ p => ((hset τ).2.2.2 p).trans hr'.le
  have hback : ∀ τ p, movePoint (bandBack h (δ τ)) (bandPoint h (δ τ) p) = p := fun τ =>
    bandBack_bandPoint hh (hG τ).abs_lt
  have hI := fun τ => (hG τ).invertible.comp_move (hg τ) hh (hH τ)
  obtain ⟨hPc, hPc'⟩ := continuousOn_gauge hL hL' hQ.smooth (hξc.continuousOn (s := Icc 0 1)) hI
    fun τ _ => ⟨(hξ τ).contDiffOn_open, hle τ, fun p _ => by
      simp only [movePoint_band, hback]⟩
  have hTc : ContinuousOn (fun τ => T (τ, 1)) (Icc 0 1) :=
    (hPc'.clm_comp (hDc.continuousOn.clm_comp hPc)).congr fun τ _ =>
      (hT (τ, 1)).trans ((hG τ).moved_operator Δ hP hJ hS hF hc (hξ τ) (hI τ))
  obtain ⟨R₀, hab⟩ := hS.coeff x y z v h hh Φ Ψ V W ρ R hc
  have hlead := isFieldContinuous_framedLead hab hr (hδc.continuousOn (s := Icc 0 1))
    (fun τ _ => ⟨mem_univ _, _root_.abs_lt.1 (hset τ).1⟩) hξc.continuousOn (fun τ _ => hle τ)
    hL hL'
  have hsc := fun τ => (hG τ).scaled Δ hP hJ hS hF hc (hξ τ)
  have hlead' : IsFieldContinuous (fun τ => framedLead J h (δ τ) Φ (Punctured.rep (ξ τ))
      fun p => Q (movePoint (bandBack h (δ τ)) p,
        Punctured.rep (ξ τ) (movePoint (bandBack h (δ τ)) p))) (Icc 0 1) :=
    hlead.congr fun τ _ p _ => by simp only [framedLead, hback]
  refine continuousOn_moved_square (φ := F.angles x y z v k) hh (fun τ _ => hH τ) (fun τ _ => hg τ)
    (fun τ _ => ((hG τ).framed Δ hP hJ hS hc (hξ τ) hF).1)
    (isFieldContinuous_bandSpeed (by linarith) hδc _) ?_ (fun z _ _ => hT z) hTc
  exact (isFieldContinuous_scaled hlead' (fun τ _ p hp => ⟨((hsc τ).1 p hp).1,
      ((hsc τ).1 p hp).2.1, fun s hs => (((hsc τ).1 p hp).2.2 s hs).1⟩) fun τ _ => (hsc τ).2).congr
    fun z hz p hp => (((hsc z.1).1 p hp).2.2 z.2 hz.2).2

include hP hJ hS hF hc hQ hr' hr hset hsgn hφ hδc hξc in
/-- **A border that frames along the path has one value.** -/
theorem IsCommonFrame.gaugedBandSign_eq
    (hDc : Continuous fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ))
    {b : RectangleBorder D.d hh}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming b (sliceLinearization J hh Φ (δ τ) (ξ τ)))
    {k₀ k₁ : ℤ} {G₀ G₁ : ℝ × ℝ → RealLinearMaps D.d}
    (hG₀ : IsGaugedReading F x y z v hh Φ (δ 0) (ξ 0) k₀ G₀)
    (hG₁ : IsGaugedReading F x y z v hh Φ (δ 1) (ξ 1) k₁ G₁) :
    gaugedBandSign J sgn hG₁ b = gaugedBandSign J sgn hG₀ b := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := hQ.isGaugedReading Δ hP hJ hF hc hr' hset
  have hξ := fun τ => (hset τ).2.2.1
  rw [(hG 1).gaugedBandSign_eq Δ hP hJ hS hF hc (hξ 1) hsgn hφ hG₁ (hb 1 i1),
    (hG 0).gaugedBandSign_eq Δ hP hJ hS hF hc (hξ 0) hsgn hφ hG₀ (hb 0 i0)]
  have hH : ∀ τ, 1 / 5 ≤ h + δ τ := fun τ => (hG τ).le_height
  have hg : ∀ τ, IsHeightMove h (h + δ τ) fun t => t + δ τ * rectangleBandWeight h t :=
    fun τ => isHeightMove_band hh (hG τ).abs_lt
  have hI := fun τ => (hG τ).invertible.comp_move (hg τ) hh (hH τ)
  obtain ⟨L, hL⟩ := hQ.bounded
  obtain ⟨L', hL'⟩ := hQ.inverse
  obtain ⟨hPc, hPc'⟩ := continuousOn_gauge hL hL' hQ.smooth (hξc.continuousOn (s := Icc 0 1)) hI
    fun τ _ => ⟨(hξ τ).contDiffOn_open, fun p => ((hset τ).2.2.2 p).trans hr'.le, fun p _ => by
      simp only [movePoint_band, bandBack_bandPoint hh (hG τ).abs_lt]⟩
  have hFred : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (sliceLinearization J hh Φ (δ τ) (ξ τ)) :=
    fun τ _ => (hG τ).isFredholm_slice Δ hP hJ hS hF hc (hξ τ) (hφ k)
  have hpush := transportSign_push_family (P := fun τ => (gaugeSections hh (hI τ)).symm)
    (Q := fun τ => (gaugeFields hh (hI τ)).symm) hPc hPc' hFred hDc.continuousOn (hb 0 i0)
    (hb 1 i1) (isBanachTransport_const_border hFred hDc.continuousOn hb)
  have hbord : ∀ τ, moveBorder (hg τ) hh (hH τ) (gaugeBorder (hH τ) (hG τ).invertible
      (moveBorder (isHeightMove_bandBack hh (hG τ).abs_lt) (hH τ) hh b)) =
        conjBorder (gaugeSections hh (hI τ)).symm (gaugeFields hh (hI τ)).symm b := fun τ => by
    rw [moveBorder_gaugeBorder (hg τ) hh (hH τ) (hG τ).invertible (hI τ),
      moveBorder_bandBack (hG τ).abs_lt (hH τ)]
  have hfram : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming (gaugeBorder (hH τ) (hG τ).invertible
      (moveBorder (isHeightMove_bandBack hh (hG τ).abs_lt) (hH τ) hh b))
      (rectangleFramedMap (hH τ) (gaugedStructure J (h + δ τ) (moveChart (bandBack h (δ τ)) Φ)
        (Punctured.rep (ξ τ) ∘ movePoint (bandBack h (δ τ))) fun p =>
          Q (movePoint (bandBack h (δ τ)) p, Punctured.rep (ξ τ) (movePoint (bandBack h (δ τ)) p)))
        (gaugedTerm J (h + δ τ) (moveChart (bandBack h (δ τ)) Φ)
        (Punctured.rep (ξ τ) ∘ movePoint (bandBack h (δ τ))) fun p =>
          Q (movePoint (bandBack h (δ τ)) p,
            Punctured.rep (ξ τ) (movePoint (bandBack h (δ τ)) p))) 1) := fun τ hτ => by
    rw [← ((hG τ).framed Δ hP hJ hS hc (hξ τ) hF).2.2.1]
    exact (isRectangleFraming_gaugeBorder (hH τ) (hG τ).invertible).2
      ((hG τ).isFraming_moved Δ hP hJ hS hc (hξ τ) hF (hb τ hτ))
  have key := rectangleFramedSign_moved (hφ k) (hsgn k) hh (fun τ _ => hH τ) (fun τ _ => hg τ)
    (fun τ _ => ((hG τ).framed Δ hP hJ hS hc (hξ τ) hF).1) (fun z _ _ => rfl)
    (hQ.continuousOn_square Δ hP hJ hS hF hc hr' hr hset hδc hξc hDc hH hg fun z => rfl) i0 i1
    (hfram 0 i0) (hfram 1 i1) (σ := 1) (by
      rw [hbord, hbord]
      exact transportSign_congr (fun t _ u _ => congrArg (fun L => L u)
        ((hG t).moved_operator Δ hP hJ hS hF hc (hξ t) (hI t)).symm) hpush)
  rw [one_mul] at key
  exact key

end Multi

end FloerTheory.RectangleSigns

end
