/-
The coordinates of a frame and of the frame two turns away run together.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Agreement
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleCorrespondence

/-!
# A frame and the frame two turns away agree

Two turns keep the height, so the rectangles above the height a fifth in a frame are those in the
frame two turns away, and their readings correspond with the rate one of the height.  So where two
turns carry one orientation to the other with the sign `σ` on the borders, the coordinates of sign
one run together with the sign `σ`.

## Main definitions

* `FloerTheory.RectangleSigns.IsDoubleTurnSign`: two turns carry orientations with a sign.

## Main results

* `FloerTheory.RectangleSigns.runTogether_doubleTurn`: **the agreement**.
-/

open Set Metric Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- At the rectangles of `M` whose double turn is in `M₂` the change between the readings carries
the orientation `o` of the borders to `σ` times the orientation `o₂`. -/
def IsDoubleTurnSign (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
    (M M₂ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o o₂ : RectangleSignFunction S d) (σ : ℤ) : Prop :=
  ∀ (H : ℝ) (hh : 1 / 5 ≤ H), ∀ q ∈ M, turnPair (turnPair q) ∈ M₂ →
    ∀ (Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (ξ ξ' : RectangleW d hh),
    IsRectangleReading a b c e J q hh Φ Ψ 0 ξ →
    IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ' →
    ∀ (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d H ≃L[ℝ] RectangleE d H),
    (∀ η, Q (sliceLinearization J hh Φ 0 ξ η) =
      sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (P η)) →
    (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
      (Punctured.rep η (holoMap (doubleTurn H) p))) →
    (∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
      (conjAction (rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) p)
        (f (holoMap (doubleTurn H) p)))) →
    ∀ g : RectangleBorder d hh,
      IsRectangleFraming g (sliceLinearization J hh Φ 0 ξ) →
      o₂ H hh Φ' 0 ξ' ((operatorEquiv P Q).push g) = σ * o H hh Φ 0 ξ g

variable [CompactSpace S] {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v x₀ y₀ z₀ v₀ x₂ y₂ z₂ v₂ : SymmetricProductSpace S d}
  {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
  {o o₂ : RectangleSignFunction S d} {σ : ℤ}

/-- **The agreement.** -/
theorem runTogether_doubleTurn
    (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (ho : IsRectangleOrientation a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1} o)
    (hreg : HasRegularReadings a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (hS₂ : IsRectangleSpace c e a b (turnedFamily (turnedFamily J)) x₂ y₂ z₂ v₂
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1})
    (ho₂ : IsRectangleOrientation c e a b (turnedFamily (turnedFamily J))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1} o₂)
    (hreg₂ : HasRegularReadings c e a b (turnedFamily (turnedFamily J))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1})
    (hM : ∀ w : rectangleModuli J R,
      ∃ φ : OpenPartialHomeomorph (rectangleModuli J R) ℝ, w ∈ φ.source)
    (hσ : σ = 1 ∨ σ = -1)
    (hturn : IsDoubleTurnSign a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1} o o₂ σ) :
    RunTogether σ
      (pushCoordinates (inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)) 1
        (positiveRectangleCoordinates a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1} o))
      (pushCoordinates (fun w => (turnHomeomorph (J := J) R).symm
        ((turnHomeomorph (J := turnedFamily J) (turnClass R)).symm
          (inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily J))
            (turnClass (turnClass R))) fun q => 1 / 5 < q.1) w))) 1
        (positiveRectangleCoordinates c e a b (turnedFamily (turnedFamily J))
          {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
            1 / 5 < q.1} o₂)) := by
  set f := (turnHomeomorph (J := J) R).trans (turnHomeomorph (J := turnedFamily J) (turnClass R))
  have hM₂ : ∀ w : rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)),
      ∃ φ : OpenPartialHomeomorph
        (rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R))) ℝ,
        w ∈ φ.source := fun w => by
    obtain ⟨φ, hφ⟩ := hM (f.symm w)
    exact ⟨f.symm.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩
  refine runTogether_push_of_pair (isOpenEmbedding_high _)
    (f.symm.isOpenEmbedding.comp (isOpenEmbedding_high _))
    (hS.isOrientingFamily_high ho hreg hM) (hS₂.isOrientingFamily_high ho₂ hreg₂ hM₂)
    fun u w huw => ?_
  have hw : turnPair (turnPair u.1) = w.1 := congrArg Subtype.val ((congrArg f huw).trans
    (f.apply_symm_apply _))
  let g : {q ∈ rectangleModuli J R | 1 / 5 < q.1} →
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1} := fun p =>
    ⟨turnPair (turnPair p.1), turnPair_mem (turnPair_mem p.2.1),
      by rw [fst_turnPair_twice p.2.1.1]; exact p.2.2⟩
  have hg : Continuous g := (continuous_subtype_val.comp (f.continuous.comp
    (continuous_inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)))).subtype_mk _
  have hgi : Function.Injective g := fun p p' hp => by
    have e : f ⟨p.1, p.2.1⟩ = f ⟨p'.1, p'.2.1⟩ := Subtype.ext (congrArg (fun r => r.1) hp :)
    exact Subtype.ext (congrArg (fun r => r.1) (f.injective e) :)
  have hopen : IsOpenEmbedding (inclusion (Subset.refl {q ∈ rectangleModuli J R | 1 / 5 < q.1})) :=
    IsOpenEmbedding.id
  have hh : 1 / 5 ≤ u.1.1 := u.2.2.le
  obtain ⟨Φ, Ψ, ξ, hr, hD, hker⟩ := hreg u.1 u.2 _ hh rfl
  obtain ⟨Φ', Ψ', ξ', hr', hD', hker'⟩ :=
    hreg₂ (g u).1 (g u).2 _ hh (fst_turnPair_twice u.2.1.1)
  obtain ⟨P, Q, Δ, hcor, hP, hQ⟩ := exists_correspondence_doubleTurn hS hS₂ hr hr'
    (isFredholm_slice_of_reading ho₂ hr' hD' hker')
  have hPQ : ∀ η, Q (sliceLinearization J hh Φ 0 ξ η) =
      sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (P η) := fun η => by
    simpa [sliceLinearization] using hcor 0 η
  obtain ⟨cc, hcc, cd, hcd, hu₀, hw₀, V, hV, hord⟩ := hS.exists_order_pair ho hS₂ ho₂ _ hopen
    (exists_chart_high hM) (exists_chart_high hM₂) g hg hgi one_ne_zero (hasDerivAt_id u.1.1)
    (fun p => fst_turnPair_twice p.2.1.1) (u := u) hr hr' hD hker hD' hker' P Q
    (by simpa using hcor) hσ
    (hturn u.1.1 hh u.1 u.2 (g u).2 Φ Φ' Ψ Ψ' ξ ξ' hr hr' P Q hPQ hP hQ)
    fun α' p₁ hp₁ ℓ' γ t η s₀ hγ hγ₀ => by
      obtain ⟨G, m, hG, hGe, hm⟩ :=
        exists_hasDerivAt_doubleCoordinate (u := u) hr hr' hγ hγ₀ α' hp₁ ℓ'
      exact ⟨G, m, hG, hGe, fun ht => (hm ht).trans (by rw [hP η p₁ hp₁])⟩
  refine ⟨cc, hcc, cd, hcd, hu₀, (show g u = w from Subtype.ext hw) ▸ hw₀, V, hV,
    fun p hp p' hp' r r' hr₀ hr₀' => ?_⟩
  have e : ∀ (p : ↥{q ∈ rectangleModuli J R | 1 / 5 < q.1}) (r : ↥{q ∈ rectangleModuli
      (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) | 1 / 5 < q.1}),
      inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1) p =
        f.symm (inclusion (sep_subset _ fun q => 1 / 5 < q.1) r) → r = g p := fun p r h =>
    Subtype.ext (congrArg Subtype.val ((congrArg f h).trans (f.apply_symm_apply _))).symm
  rw [e p r hr₀, e p' r' hr₀']
  have key := hord p hp p' hp'
  simpa using key

end FloerTheory.RectangleSigns

end
