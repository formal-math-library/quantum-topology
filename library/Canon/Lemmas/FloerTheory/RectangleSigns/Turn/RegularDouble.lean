/-
Lemmas only: readings at the own height and regularity under two turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.RigidTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleCorrespondence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RegularReadings
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartProperty

/-!
# Readings at the own height and regular readings after two turns

Every rectangle of height at least a fifth in a moved family has a reading at that height.  Two
turns keep the height, and the correspondence of the linearisations at such readings carries
regular readings to regular readings.

## Main results

* `FloerTheory.RectangleSigns.exists_reading_ownHeight`: the reading.
* `FloerTheory.RectangleSigns.HasRegularReadings.doubleTurn`: regular readings after two turns.
* `FloerTheory.RectangleSigns.exists_bijective_ownHeight`: bijectivity moves to the own height.
* `FloerTheory.RectangleSigns.exists_bijective_doubleTurn_iff`: bijectivity and two turns.
-/

open Set Metric Filter HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A bijective operator in the height and the sections has a Fredholm part in the sections. -/
theorem isFredholm_comp_inr_of_bijective {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ × W →L[ℝ] E} (hD : Function.Bijective D) :
    (D.comp (ContinuousLinearMap.inr ℝ ℝ W)).IsFredholm := by
  refine Orientation.isFredholm_of_bordered (e := fun _ : Fin 1 => D (1, 0))
    (ℓ := fun i : Fin 0 => i.elim0) (M := Matrix.of fun i _ => i.elim0)
    ⟨fun x x' he => ?_, fun f => ?_⟩
  · simp only [Orientation.bordered_apply, Prod.mk.injEq, Fin.sum_univ_one] at he
    have e := hD.1 (a₁ := (x.2 0, x.1)) (a₂ := (x'.2 0, x'.1))
      (by simpa [apply_height_add D (x.2 0), apply_height_add D (x'.2 0)] using he.1)
    exact Prod.ext (congrArg Prod.snd e :) (funext fun i => by
      rw [Subsingleton.elim i 0]; exact (congrArg Prod.fst e :))
  · obtain ⟨⟨t, w⟩, he⟩ := hD.2 f.1
    refine ⟨(w, fun _ => t), Prod.ext ?_ (funext fun i => i.elim0)⟩
    rw [Orientation.bordered_apply]
    simpa [apply_height_add D t] using he

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x₀ y₀ z₀ v₀ : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Bijectivity moves to the own height.** -/
theorem exists_bijective_ownHeight (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ M) {h δ : ℝ}
    {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ : RectangleW d hh}
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hD : Function.Bijective (heightLinearization J hh Φ δ ξ)) {H : ℝ} (hH : 1 / 5 ≤ H)
    (hqH : q.1 = H) :
    ∃ (Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (ξ' : RectangleW d hH),
      IsRectangleReading a b c e J q hH Φ' Ψ' 0 ξ' ∧
      Function.Bijective (heightLinearization J hH Φ' 0 ξ') := by
  obtain rfl : H = h + δ := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hq', -⟩ := id hr
    exact hqH.symm.trans hq'
  have hsm := hr.contDiffOn_rep hH
  obtain ⟨x', y', z', v', V, W, ρ, R', -, hc, -, hδ, hbs, -⟩ := id hr
  have hr' := hr.moved hδ hH
  obtain ⟨w, hw⟩ := exists_heightColumn hS hc hδ hH hbs hsm hr'
  exact ⟨_, _, _, hr', bijective_target_of_correspondence
    (P := ((moveSections (d := d) (isHeightMove_band hh hδ) hh hH).symm :
      RectangleW d hh →L[ℝ] RectangleW d hH))
    (Q := (moveFields (d := d) (isHeightMove_band hh hδ) hh hH).symm)
    (ContinuousLinearEquiv.bijective _) one_ne_zero
    (fun t u => by rw [one_mul]; exact hw t u) hD⟩

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
include hij hjl hlo hio hP hJ

/-- **The reading at the own height.** -/
theorem exists_reading_ownHeight {x y z v : SymmetricProductSpace D.Surface D.d}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : IsSmoothRectangle (torus fun k => range (D.curve i k))
      (torus fun k => range (D.curve j k)) (torus fun k => range (D.curve l k))
      (torus fun k => range (D.curve o k)) J x y z v q.1 q.2)
    {H : ℝ} (hH : 1 / 5 ≤ H) (hqH : q.1 = H) :
    ∃ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (ξ : RectangleW D.d hH),
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hH Φ Ψ 0 ξ := by
  obtain ⟨h, u⟩ := q
  obtain rfl : h = H := hqH
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := Δ.hasRectangleCharts hij hjl hlo hio hP
    (p := 4) (by norm_num) σ J hJ x y z v h hH u hq
  obtain ⟨-, -, hf⟩ := id hq
  refine ⟨Φ, Ψ, ξ, x, y, z, v, V, W, ρ, R, hq, hc, (add_zero _).symm, ?_,
    isBandSection_zero.2 hξ, ?_⟩
  · simpa using bandRadius_pos (pos_of_fifth_le hH)
  · exact hc.rectangleEquation_eq_zero (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (by simpa using hf) (isBandSection_zero.2 hξ)

/-- **Regular readings after two turns.** -/
theorem HasRegularReadings.doubleTurn
    {x y z v x' y' z' v' : SymmetricProductSpace D.Surface D.d}
    {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
    (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
    (hS' : IsRectangleSpace (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J)) x' y' z' v' M')
    {o₀ : RectangleSignFunction D.Surface D.d}
    (ho : IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M o₀)
    (hreg : HasRegularReadings (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M)
    (hM : ∀ q' ∈ M', ∃ q ∈ M, turnPair (turnPair q) = q') :
    HasRegularReadings (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J)) M' := by
  rintro _ hq' H hH hqH
  obtain ⟨q, hq, rfl⟩ := hM _ hq'
  have hqH₀ : q.1 = H := by rwa [fst_turnPair_twice (hS.smooth q hq).1] at hqH
  obtain ⟨Φ, Ψ, ξ, hr, hsurj, hdim⟩ := hreg q hq H hH hqH₀
  have hF := isFredholm_slice_of_reading ho (u := ⟨q, hq⟩) hr hsurj hdim
  obtain ⟨Φ', Ψ', ξ', hr'⟩ := exists_reading_ownHeight Δ hlo hio.symm hij hjl.symm
    (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
    hJ.turned.turned (hS'.smooth _ hq') hH hqH
  obtain ⟨P₀, Q₀, hPQ, -⟩ := exists_doubleTurnConjugation hH hS hS' hr hr'
  have hsl : sliceLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ' =
      (Q₀ : RectangleE D.d H →L[ℝ] RectangleE D.d H).comp
        ((sliceLinearization J hH Φ 0 ξ).comp
          (P₀.symm : RectangleW D.d hH →L[ℝ] RectangleW D.d hH)) :=
    ContinuousLinearMap.ext fun η => by simpa using (hPQ (P₀.symm η)).symm
  have hF' : (sliceLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ').IsFredholm :=
    hsl ▸ (FloerAnalysis.isFredholm_equiv_comp hF P₀.symm Q₀).1
  obtain ⟨P₁, Q, w, hcor, -, -⟩ := exists_correspondence_doubleTurn hS hS' hr hr' hF'
  set A := heightLinearization J hH Φ 0 ξ
  set A' := heightLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ'
  let φ : (ℝ × RectangleW D.d hH) ≃ₗ[ℝ] ℝ × RectangleW D.d hH :=
    (LinearEquiv.refl ℝ ℝ).skewProd P₁.toLinearEquiv (LinearMap.toSpanSingleton ℝ _ w)
  have hφ : ∀ p, A' (φ p) = Q (A p) := fun p => by
    rw [← p.eta, hcor p.1 p.2]
    rfl
  refine ⟨Φ', Ψ', ξ', hr', fun r => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hsurj (Q.symm r)
    exact ⟨φ p, by rw [hφ, hp, Q.apply_symm_apply]⟩
  · have hker : A.ker.map (φ : (ℝ × RectangleW D.d hH) →ₗ[ℝ] ℝ × RectangleW D.d hH) = A'.ker := by
      ext p
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
      refine Iff.symm ?_
      conv_lhs => rw [← φ.apply_symm_apply p]
      exact (congrArg (· = 0) (hφ _)).to_iff.trans Q.map_eq_zero_iff
    rw [← hker, LinearEquiv.finrank_map_eq]
    exact hdim

/-- **Bijectivity and two turns.**  At the own height a rectangle has a reading with bijective
linearisation exactly when its double turn has one. -/
theorem exists_bijective_doubleTurn_iff
    {x y z v x' y' z' v' : SymmetricProductSpace D.Surface D.d}
    {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
    (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
    (hS' : IsRectangleSpace (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily J)) x' y' z' v' M')
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M)
    (hq' : turnPair (turnPair q) ∈ M') {H : ℝ} (hH : 1 / 5 ≤ H) (hqH : q.1 = H) :
    (∃ Φ Ψ ξ, IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hH Φ Ψ 0 ξ ∧
        Function.Bijective (heightLinearization J hH Φ 0 ξ)) ↔
      ∃ Φ' Ψ' ξ', IsRectangleReading (D.curve l) (D.curve o) (D.curve i) (D.curve j)
          (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hH Φ' Ψ' 0 ξ' ∧
        Function.Bijective (heightLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ') := by
  constructor
  · rintro ⟨Φ, Ψ, ξ, hr, hD⟩
    obtain ⟨Φ', Ψ', ξ', hr'⟩ := exists_reading_ownHeight Δ hlo hio.symm hij hjl.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned (hS'.smooth _ hq') hH
      ((fst_turnPair_twice (hS.smooth q hq).1).trans hqH)
    obtain ⟨P₀, Q₀, hPQ, -⟩ := exists_doubleTurnConjugation hH hS hS' hr hr'
    have hsl : sliceLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ' =
        (Q₀ : RectangleE D.d H →L[ℝ] RectangleE D.d H).comp
          ((sliceLinearization J hH Φ 0 ξ).comp
            (P₀.symm : RectangleW D.d hH →L[ℝ] RectangleW D.d hH)) :=
      ContinuousLinearMap.ext fun η => by simpa using (hPQ (P₀.symm η)).symm
    obtain ⟨P₁, Q, w, hcor, -, -⟩ := exists_correspondence_doubleTurn hS hS' hr hr'
      (hsl ▸ (FloerAnalysis.isFredholm_equiv_comp (isFredholm_comp_inr_of_bijective hD) P₀.symm
        Q₀).1)
    exact ⟨Φ', Ψ', ξ', hr', bijective_target_of_correspondence
      (P := (P₁ : RectangleW D.d hH →L[ℝ] RectangleW D.d hH)) P₁.bijective one_ne_zero
      (fun t u => by rw [one_mul]; exact hcor t u) hD⟩
  · rintro ⟨Φ', Ψ', ξ', hr', hD'⟩
    obtain ⟨Φ, Ψ, ξ, hr⟩ := exists_reading_ownHeight Δ hij hjl hlo hio hP hJ (hS.smooth _ hq) hH
      hqH
    obtain ⟨P₁, Q, w, hcor, -, -⟩ := exists_correspondence_doubleTurn hS hS' hr hr'
      (isFredholm_comp_inr_of_bijective hD')
    set φ : (ℝ × RectangleW D.d hH) ≃ₗ[ℝ] ℝ × RectangleW D.d hH :=
      (LinearEquiv.refl ℝ ℝ).skewProd P₁.toLinearEquiv (LinearMap.toSpanSingleton ℝ _ w)
    have hφ : Q ∘ heightLinearization J hH Φ 0 ξ =
        heightLinearization (turnedFamily (turnedFamily J)) hH Φ' 0 ξ' ∘ φ :=
      funext fun p => by
        rw [Function.comp_apply, ← p.eta, hcor p.1 p.2]
        rfl
    refine ⟨Φ, Ψ, ξ, hr, (Function.Bijective.of_comp_iff' Q.bijective _).1 ?_⟩
    exact hφ ▸ hD'.comp φ.bijective

end FloerTheory.RectangleSigns

end
