/-
A reading of a rectangle seen at the height of the rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.HeightColumn
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Independence
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedReading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence

/-!
# Readings at the height of the rectangle

The band move carries the chart family and the section of a reading to the height of the rectangle.
It carries the derivative in the height and the section along up to a column, and a gauge along the
moved section gives at a moved framing the value of the orientation at the framing.

## Main results

* `FloerTheory.RectangleSigns.push_moveBorder`: moving back.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_heightReading`: **the reading at the height**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Back

variable {d : ℕ} {h H δ : ℝ}

/-- A border carried by a change of borders and by the inverse isomorphisms is the border. -/
theorem push_symm_push {W E W' E' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (P : W' ≃L[ℝ] W) (Q : E' ≃L[ℝ] E)
    {C : FarTopology.InstantonClosed.BorderEquiv ((⊤ : Submodule ℝ W') : Set W')
      ((⊤ : Submodule ℝ E') : Set E') (boundedForms W') ((⊤ : Submodule ℝ W) : Set W)
      ((⊤ : Submodule ℝ E) : Set E) (boundedForms W)}
    (hP : ∀ u, C.unknown u = P u) (hQ : ∀ f, C.rhs f = Q f) (b : Border W' E') :
    (operatorEquiv P.symm Q.symm).push (C.push b) = b := by
  have h₁ : (fun j => Q.symm (C.rhs (b.ψ j))) = b.ψ := funext fun j => by
    rw [hQ, Q.symm_apply_apply]
  have h₂ : (fun u => b.Q (C.unknown.symm (P.symm.symm u))) = b.Q := funext fun u => by
    rw [P.symm_symm, ← hP, LinearEquiv.symm_apply_apply]
  show (⟨b.m, b.n, fun j => Q.symm (C.rhs (b.ψ j)),
    fun u => b.Q (C.unknown.symm (P.symm.symm u)), b.M⟩ : Border W' E') = b
  rw [h₁, h₂]
  rfl

/-- A moved border carried back is the border. -/
theorem push_moveBorder {g : ℝ → ℝ} (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)
    (b : RectangleBorder d hH) :
    (operatorEquiv (moveSections hg hh hH).symm (moveFields hg hh hH).symm).push
      (moveBorder hg hh hH b) = b :=
  push_symm_push (moveSections hg hh hH) (moveFields hg hh hH) (fun _ => rfl) (fun _ => rfl) b

/-- The border moved to the height of the rectangle is the one carried by the inverse of the move
of the band. -/
theorem moveBorder_bandBack_eq_push {hh : 1 / 5 ≤ h} (hδ : |δ| < bandRadius h)
    (hH : 1 / 5 ≤ h + δ) (b : RectangleBorder d hh) :
    moveBorder (isHeightMove_bandBack hh hδ) hH hh b =
      (operatorEquiv (moveSections (isHeightMove_band hh hδ) hh hH).symm
        (moveFields (isHeightMove_band hh hδ) hh hH).symm).push b :=
  (push_moveBorder (isHeightMove_band hh hδ) hh hH _).symm.trans
    (congrArg (fun c => (operatorEquiv (moveSections (isHeightMove_band hh hδ) hh hH).symm
      (moveFields (isHeightMove_band hh hδ) hh hH).symm).push c) (moveBorder_bandBack hδ hH b))

/-- Borders carried along a correspondence are framings where they were. -/
theorem isFraming_push_of_correspondence {W E W' E' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {P : W' ≃L[ℝ] W}
    {Q : E' ≃L[ℝ] E} {D : ℝ × W →L[ℝ] E} {D' : ℝ × W' →L[ℝ] E'} {Δ : W}
    (hcor : ∀ t w, Q (D' (t, w)) = D (t, P w + t • Δ)) {b : Border W' E'}
    (hb : b.IsFraming (D'.comp (ContinuousLinearMap.inr ℝ ℝ W')) ((⊤ : Submodule ℝ W') : Set W')
      (⊤ : Submodule ℝ E') (boundedForms W')) :
    ((operatorEquiv P Q).push b).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) :=
  ((operatorEquiv P Q).isFraming_push_iff
    (apply_inr_of_correspondence (κ := 1) (Δ := Δ) fun t w => by rw [one_mul]; exact hcor t w)
    b).2 hb

end Back

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {h : ℝ}
  {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {δ : ℝ}
  {ξ : RectangleW D.d hh}

/-- The value of a gauged reading at the height of the rectangle. -/
theorem gaugedBandSign_eq_gaugedSign {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsGaugedReading F x y z v hh Φ δ ξ k G) {f : ℝ × ℝ → Fin D.d → ℂ}
    (hf : f = Punctured.rep ξ ∘ movePoint (bandBack h δ)) (b : RectangleBorder D.d hh) :
    gaugedBandSign J sgn hG b =
      gaugedSign J hG.le_height (sgn (F.angles x y z v k) (h + δ) hG.le_height)
        (moveChart (bandBack h δ) Φ) f hG.invertible
        ((operatorEquiv (moveSections (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm
          (moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm).push b) := by
  subst hf
  exact congrArg (gaugedSign J hG.le_height (sgn (F.angles x y z v k) (h + δ) hG.le_height)
    (moveChart (bandBack h δ) Φ) (Punctured.rep ξ ∘ movePoint (bandBack h δ)) hG.invertible)
    (moveBorder_bandBack_eq_push hG.abs_lt hG.le_height b)

include hP hJ hF in
/-- A decaying section in a chart family has an invertible gauge. -/
theorem exists_invertibleGauge {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
    (hξ : IsDecayingSection hh ρ ξ) :
    ∃ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d),
      IsRectangleGauge F h Φ x y z v k (Punctured.rep ξ) G ∧ IsInvertibleGauge h G := by
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨k, G, hG⟩ := exists_rectangleGauge hF hc hr hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd
  obtain ⟨-, hG₁, hG₂⟩ := hG.isFramedStrip Δ hP hJ hc hF hr hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd hh
  exact ⟨k, G, hG, hG₁, hG₂, fun p hp => (hG.frame p (openStrip_subset_rectangleStrip h hp)).1⟩

include Δ hij hjl hlo hio hP hJ hS hF hsgn hφ in
/-- **The reading at the height of the rectangle.** -/
theorem IsRectangleSpace.exists_heightReading (hq : q ∈ M)
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ)
    {H : ℝ} (hH : 1 / 5 ≤ H) (hHe : h + δ = H) :
    ∃ (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ)
      (ξH : RectangleW D.d hH) (P : RectangleW D.d hh ≃L[ℝ] RectangleW D.d hH)
      (Q : RectangleE D.d h ≃L[ℝ] RectangleE D.d H) (w : RectangleW D.d hH),
      IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v
        (moveChart (bandBack h δ) Φ) (moveChart (bandBack h δ) Ψ) V W ρ R ∧
      IsDecayingSection hH ρ ξH ∧
      (∀ p, Punctured.rep ξH p = Punctured.rep ξ (movePoint (bandBack h δ) p)) ∧
      (∀ η p, Punctured.rep (P η) p = Punctured.rep η (movePoint (bandBack h δ) p)) ∧
      (∀ p ∈ rectangleStrip H, stripForm q.2 p =
        moveChart (bandBack h δ) Φ (p, Punctured.rep ξH p)) ∧
      rectangleEquation H (moveChart (bandBack h δ) Φ)
        (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξH) = 0 ∧
      (∀ t η, Q (heightLinearization J hh Φ δ ξ (t, η)) =
        heightLinearization J hH (moveChart (bandBack h δ) Φ) 0 ξH (t, P η + t • w)) ∧
      ∀ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d) (hi : IsInvertibleGauge H G),
        IsRectangleGauge F H (moveChart (bandBack h δ) Φ) x y z v k (Punctured.rep ξH) G →
        ∀ b, IsRectangleFraming b (sliceLinearization J hh Φ δ ξ) →
          rectangleOrientation J F sgn x y z v h hh Φ δ ξ b =
            gaugedSign J hH (sgn (F.angles x y z v k) H hH) (moveChart (bandBack h δ) Φ)
              (Punctured.rep ξH) hi ((operatorEquiv P Q).push b) := by
  subst hHe
  obtain ⟨V, W, ρ, R, hc, hδ, hξ⟩ := hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr hH
  set g := isHeightMove_band hh hδ with hg
  set ξH := (moveSections g hh hH).symm ξ with hξH
  have hb := isHeightMove_bandBack hh hδ
  obtain ⟨R', hc'⟩ := hb.exists_isRectangleChart (by linarith) hc
  have e : Punctured.rep ξH = Punctured.rep (moveSections hb hH hh ξ) := by
    rw [hξH, rep_moveSections_symm, rep_moveSections]
    rfl
  have hrep : Punctured.rep ξH = Punctured.rep ξ ∘ movePoint (bandBack h δ) := by
    rw [e, rep_moveSections]
    rfl
  have hm := hξ.move hb hH
  have hη : IsDecayingSection hH ρ ξH := ⟨e ▸ hm.smooth, e ▸ hm.norm_le, e ▸ hm.decay⟩
  have hr' := hr.moved hδ hH
  obtain ⟨_, _, _, _, _, _, _, _, -, hc₀, -, -, hs₀, -⟩ := id hr
  obtain ⟨w, hw⟩ := exists_heightColumn hS hc₀ hδ hH hs₀ hξ.smooth hr'
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, hs', h0⟩ := hr'
  refine ⟨_, _, ρ, R', ξH, (moveSections g hh hH).symm, (moveFields g hh hH).symm, w, hc', hη,
    fun p => congrFun hrep p, fun η p => ?_, (isBandSection_zero.1 hs').2, h0, hw,
    fun k G hi hG b hbf => ?_⟩
  · rw [rep_moveSections_symm]
    rfl
  · have hG' : IsGaugedReading F x y z v hh Φ δ ξ k G := ⟨hδ, hH, hrep ▸ hG, hi⟩
    exact (hG'.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn hφ hbf).trans
      (gaugedBandSign_eq_gaugedSign hG' hrep b)

end Multi

end FloerTheory.RectangleSigns

end
