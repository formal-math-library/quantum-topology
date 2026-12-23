/-
The isomorphisms between the readings of a rectangle and of its turn, with the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnReading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Conjugation

/-!
# Corresponding linearisations at a rectangle and its turn

Readings of a rectangle of the dual height and of the turned rectangle give isomorphisms of the
sections and of the right-hand sides under which the derivatives in the height and the section
correspond, the rate of the height being minus the inverse rate of the dual height.  Sections and
right-hand sides move by the change between the two chart families over corresponding points.

## Main results

* `FloerTheory.RectangleSigns.mem_turnDomain_reading`: where the change is read.
* `FloerTheory.RectangleSigns.exists_correspondence_turn`: **the correspondence**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {k : ℝ} {hk : 1 / 5 ≤ k}
  {hk' : 1 / 5 ≤ dualHeight k}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A value in a fibre comes from one in another by the change between the two families. -/
theorem fibreDeriv_eq_iff {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
    {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {p y : ℝ × ℝ}
    {v v' : Fin d → ℂ} (hm : ((p, y), v) ∈ turnDomain Φ V W')
    (he : turnTransition Φ Ψ' ((p, y), v) = v') {w u : Fin d → ℂ} :
    GLUB.fibreDeriv Φ' (p, v') u = GLUB.fibreDeriv Φ (y, v) w ↔
      u = turnField Φ Ψ' ((p, y), v) w := by
  obtain ⟨A, hA⟩ := hf'.isInvertible _ (hf'.right_inv _ hm.2).1
  have h := fibreDeriv_pairChange hf hf' hm
  rw [show Ψ' (p, Φ (y, v)) = v' from he] at hA
  rw [he] at h
  rw [h, ContinuousLinearMap.comp_apply, ← hA]
  exact A.injective.eq_iff

/-- Readings of a rectangle and of one with the same values at corresponding points give a change
that takes the value of the first section to that of the second. -/
theorem mem_turnDomain_change {a' b' c' e' : Fin d → Circle → S} {J' : RectangleFields S d}
    {q' : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h h' : ℝ} {hh : 1 / 5 ≤ h}
    {hh' : 1 / 5 ≤ h'} {ζ : RectangleW d hh} {ζ' : RectangleW d hh'} {T : ℝ × ℝ → ℝ × ℝ}
    (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ζ)
    (hr' : IsRectangleReading a' b' c' e' J' q' hh' Φ' Ψ' 0 ζ')
    (hT : ∀ p ∈ openStrip, T p ∈ openStrip ∧ stripForm q'.2 p = stripForm q.2 (T p)) :
    ∃ (V V' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)),
      GLUA.IsChartFamily Φ Ψ V W ∧ GLUA.IsChartFamily Φ' Ψ' V' W' ∧
      ∀ p ∈ interior strip,
        ((p, T p), Punctured.rep ζ (T p)) ∈ turnDomain Φ V W' ∧
          turnTransition Φ Ψ' ((p, T p), Punctured.rep ζ (T p)) = Punctured.rep ζ' p := by
  obtain ⟨_, _, _, _, V, W, ρ, R, -, hc, -, -, hs, -⟩ := hr
  obtain ⟨_, _, _, _, V', W', ρ', R', -, hc', -, -, hs', -⟩ := hr'
  refine ⟨V, V', W, W', hc.isChartFamily, hc'.isChartFamily, fun p hp => ?_⟩
  have hp₁ : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
  obtain ⟨hy₀, he₀⟩ := hT p hp₁
  have hy := openStrip_subset_rectangleStrip h hy₀
  have hp₂ := openStrip_subset_rectangleStrip h' hp₁
  have he : Φ' (p, Punctured.rep ζ' p) = Φ (T p, Punctured.rep ζ (T p)) := by
    rw [← (isBandSection_zero.1 hs').2 p hp₂, he₀]
    exact (isBandSection_zero.1 hs).2 _ hy
  obtain ⟨hW', hinv⟩ := inverse_reading hc' hs' hp₂
  rw [hs'.2 p hp₂, he] at hW' hinv
  exact ⟨⟨(sectionPoint_mem hc hs (x := T p) hy).1, hW'⟩, hinv⟩

/-- **The change between the readings at corresponding points** is defined, and it takes the value
of the first section to that of the second. -/
theorem mem_turnDomain_reading (hr : IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ') :
    ∃ (V V' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)),
      GLUA.IsChartFamily Φ Ψ V W ∧ GLUA.IsChartFamily Φ' Ψ' V' W' ∧
      ∀ p ∈ interior strip,
        ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p)) ∈
            turnDomain Φ V W' ∧
          turnTransition Φ Ψ'
              ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p)) =
            Punctured.rep ξ' p := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hq, -⟩ := id hr
  exact mem_turnDomain_change hr hr' fun p hp => ⟨holoMap_turnStrip_mem hp,
    stripForm_turnPair (pos_of_fifth_le hk) (hq.trans (add_zero _))
      (Punctured.openStrip_subset_puncturedStrip hp)⟩

/-- **The correspondence.**  The linearisations in the height and the section at the readings of a
rectangle and of its turn correspond by isomorphisms given by the change between the readings. -/
theorem exists_correspondence_turn (hS : IsRectangleSpace a b c e J x y z v M)
    (hS' : IsRectangleSpace b c e a (turnedFamily J) x' y' z' v' M')
    (hr : IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ')
    (hF : (sliceLinearization (turnedFamily J) hk Φ' 0 ξ').IsFredholm) :
    ∃ (P : RectangleW d hk' ≃L[ℝ] RectangleW d hk)
      (Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k) (Δ : RectangleW d hk),
      (∀ t η, Q (heightLinearization J hk' Φ 0 ξ (t, η)) =
        heightLinearization (turnedFamily J) hk Φ' 0 ξ' (-(turnRate k)⁻¹ * t, P η + t • Δ)) ∧
      (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
        ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
        (Punctured.rep η (holoMap (turnStrip k) p))) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p => turnField Φ Ψ'
        ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
        (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
          (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) p)
          (f (holoMap (turnStrip k) p))) := by
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := exists_turnConjugation hk hk' hS hS' hr hr'
  obtain ⟨V, V', W, W', hf, hf', hdom⟩ := mem_turnDomain_reading hr hr'
  have hinv : ∀ p ∈ interior strip, ∀ w u : Fin d → ℂ,
      GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p) u = GLUB.fibreDeriv Φ
          (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p)) w ↔
        u = turnField Φ Ψ'
          ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p)) w :=
    fun p hp _ _ => fibreDeriv_eq_iff hf hf' (hdom p hp).1 (hdom p hp).2
  have hQ' : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
      (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) p)
        (f (holoMap (turnStrip k) p))) := fun f => by
    filter_upwards [hQ f, Punctured.ae_mem_interior ({0, k} : Finset ℝ)] with p hp hpi
    rw [hp]
    refine (hinv p hpi _ _).1 ?_
    obtain ⟨hm, e⟩ := hdom p hpi
    have hv := (hf'.right_inv _ hm.2).1
    rw [show Ψ' (p, Φ (holoMap (turnStrip k) p,
      Punctured.rep ξ (holoMap (turnStrip k) p))) = Punctured.rep ξ' p from e] at hv
    exact (hf'.isInvertible _ hv).self_apply_inverse _
  obtain ⟨Δ, hΔ⟩ := exists_heightLinearization_turn hk hk' hS hS' hr hr'
    (by simpa [LinearMap.coe_range] using hF.isClosed_range)
    (P : RectangleW d hk' →L[ℝ] RectangleW d hk)
    (Q : RectangleE d (dualHeight k) →L[ℝ] RectangleE d k) hPQ hQ'
  exact ⟨P, Q, Δ, hΔ, fun η p hp => (hinv p hp _ _).1 (hP η p hp), hQ'⟩

end FloerTheory.RectangleSigns

end
