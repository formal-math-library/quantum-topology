/-
The coordinates of a frame and of the turned frame run together.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameDirections
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.GluedFamily
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrderPair
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnCoordinate

/-!
# A frame and the turned frame agree

The rectangles of a class above the height a fifth in the frame and in the turned frame overlap in
those between a fifth and its dual.  There the readings at the own heights correspond under the
turn with a negative rate of the height.  So where the turn carries one orientation to the other
with the sign `σ` on the borders, the coordinates of sign one run together with the sign `-σ`.

## Main definitions

* `FloerTheory.RectangleSigns.HasRegularReadings`: regular readings at the own heights.
* `FloerTheory.RectangleSigns.IsTurnSign`: the turn carries orientations with a sign.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.isOrientingFamily_high`: a frame orients its piece.
* `FloerTheory.RectangleSigns.runTogether_turn`: **the agreement**.
-/

open Set Metric Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Each rectangle of `M` of height at least a fifth has a reading at its height at which the
linearisation in the height and the section is onto with a kernel of dimension one. -/
def HasRegularReadings (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))) : Prop :=
  ∀ q ∈ M, ∀ (h : ℝ) (hh : 1 / 5 ≤ h), q.1 = h →
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (ξ : RectangleW d hh),
      IsRectangleReading a b c e J q hh Φ Ψ 0 ξ ∧
      Function.Surjective (heightLinearization J hh Φ 0 ξ) ∧
      Module.finrank ℝ (heightLinearization J hh Φ 0 ξ).ker = 1

/-- At the rectangles of `M` whose turn is in `M₁` the change between the readings carries the
orientation `o` of the borders to `σ` times the orientation `o₁`. -/
def IsTurnSign (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
    (M M₁ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o o₁ : RectangleSignFunction S d) (σ : ℤ) : Prop :=
  ∀ (k : ℝ) (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k), ∀ q ∈ M, turnPair q ∈ M₁ →
    ∀ (Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (ξ : RectangleW d hk')
      (ξ' : RectangleW d hk),
    IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ →
    IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ' →
    ∀ (P : RectangleW d hk' ≃L[ℝ] RectangleW d hk)
      (Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k),
    (∀ η, Q (sliceLinearization J hk' Φ 0 ξ η) =
      sliceLinearization (turnedFamily J) hk Φ' 0 ξ' (P η)) →
    (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
      (Punctured.rep η (holoMap (turnStrip k) p))) →
    (∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
      (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) p)
        (f (holoMap (turnStrip k) p)))) →
    ∀ g : RectangleBorder d hk',
      IsRectangleFraming g (sliceLinearization J hk' Φ 0 ξ) →
      o₁ k hk Φ' 0 ξ' ((operatorEquiv P Q).push g) = σ * o (dualHeight k) hk' Φ 0 ξ g

variable [CompactSpace S] {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v x₁ y₁ z₁ v₁ : SymmetricProductSpace S d}

/-- **A frame orients its piece.** -/
theorem IsRectangleSpace.isOrientingFamily_high
    {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    {o : RectangleSignFunction S d}
    (hS : IsRectangleSpace a b c e J x y z v {q ∈ M | 1 / 5 < q.1})
    (ho : IsRectangleOrientation a b c e J {q ∈ M | 1 / 5 < q.1} o)
    (hreg : HasRegularReadings a b c e J {q ∈ M | 1 / 5 < q.1})
    (hM : ∀ w : M, ∃ φ : OpenPartialHomeomorph M ℝ, w ∈ φ.source) :
    GLUB.IsOrientingFamily
      (positiveRectangleCoordinates a b c e J {q ∈ M | 1 / 5 < q.1} o) := by
  refine hS.isOrientingFamily_positiveRectangleCoordinates ho (exists_chart_high hM) fun w => ?_
  obtain ⟨Φ, Ψ, ξ, hr, hD, hker⟩ := hreg w.1 w.2 w.1.1 w.2.2.le rfl
  exact ⟨_, _, Φ, Ψ, 0, ξ, hr, hD, hker⟩

omit [CompactSpace S] in
/-- A framed equation makes the part in the sections Fredholm. -/
theorem isFredholm_slice_of_reading
    {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    {o : RectangleSignFunction S d} (ho : IsRectangleOrientation a b c e J M o) {u : M} {h : ℝ}
    {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ : RectangleW d hh}
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ 0 ξ)
    (hD : Function.Surjective (heightLinearization J hh Φ 0 ξ))
    (hker : Module.finrank ℝ (heightLinearization J hh Φ 0 ξ).ker = 1) :
    (sliceLinearization J hh Φ 0 ξ).IsFredholm := by
  have : Module.Free ℝ (heightLinearization J hh Φ 0 ξ).ker := Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨n, hn⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨α, p₀, ℓ, -, hfr, -⟩ := exists_interior_sign_one ho hr hD hn
    (fun h0 => hne (Subtype.ext h0))
    fun w hw => (hspan ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h
  exact isFredholm_of_isFraming_coordinateBorder hfr

variable {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
  (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
  {x₀ y₀ z₀ v₀ : SymmetricProductSpace S d} {o o₁ : RectangleSignFunction S d} {σ : ℤ}

/-- **The agreement.** -/
theorem runTogether_turn
    (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (ho : IsRectangleOrientation a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1} o)
    (hreg : HasRegularReadings a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (hS₁ : IsRectangleSpace b c e a (turnedFamily J) x₁ y₁ z₁ v₁
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1})
    (ho₁ : IsRectangleOrientation b c e a (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} o₁)
    (hreg₁ : HasRegularReadings b c e a (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1})
    (hM : ∀ w : rectangleModuli J R,
      ∃ φ : OpenPartialHomeomorph (rectangleModuli J R) ℝ, w ∈ φ.source)
    (hσ : σ = 1 ∨ σ = -1)
    (hturn : IsTurnSign a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} o o₁ σ) :
    RunTogether (-σ)
      (pushCoordinates (inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)) 1
        (positiveRectangleCoordinates a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1} o))
      (pushCoordinates (fun w => (turnHomeomorph (J := J) R).symm
        (inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
          fun q => 1 / 5 < q.1) w)) 1
        (positiveRectangleCoordinates b c e a (turnedFamily J)
          {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} o₁)) := by
  set f := turnHomeomorph (J := J) R
  have hM₁ : ∀ w : rectangleModuli (turnedFamily J) (turnClass R),
      ∃ φ : OpenPartialHomeomorph (rectangleModuli (turnedFamily J) (turnClass R)) ℝ,
        w ∈ φ.source := fun w => by
    obtain ⟨φ, hφ⟩ := hM (f.symm w)
    exact ⟨f.symm.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩
  refine runTogether_push_of_pair (isOpenEmbedding_high _)
    (f.symm.isOpenEmbedding.comp (isOpenEmbedding_high _))
    (hS.isOrientingFamily_high ho hreg hM) (hS₁.isOrientingFamily_high ho₁ hreg₁ hM₁)
    fun u w huw => ?_
  set N : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :=
    {q ∈ {q ∈ rectangleModuli J R | 1 / 5 < q.1} | 1 / 5 < dualHeight q.1}
  have hw : turnPair u.1 = w.1 := congrArg Subtype.val ((congrArg f huw).trans
    (f.apply_symm_apply _))
  have hdual : 1 / 5 < dualHeight u.1.1 := by
    rw [show dualHeight u.1.1 = w.1.1 from congrArg Prod.fst hw]
    exact w.2.2
  set u₀ : N := ⟨u.1, u.2, hdual⟩
  let g : N → {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} := fun p =>
    ⟨turnPair p.1, turnPair_mem p.2.1.1, p.2.2⟩
  have hg : Continuous g := (continuous_subtype_val.comp
    (f.continuous.comp (continuous_inclusion fun p (hp : p ∈ N) => hp.1.1))).subtype_mk _
  have hgi : Function.Injective g := fun p p' hp => by
    have e : f ⟨p.1, p.2.1.1⟩ = f ⟨p'.1, p'.2.1.1⟩ := Subtype.ext (congrArg (fun r => r.1) hp :)
    exact Subtype.ext (congrArg (fun r => r.1) (f.injective e) :)
  have hopen : IsOpenEmbedding (inclusion (sep_subset {q ∈ rectangleModuli J R | 1 / 5 < q.1}
      fun q => 1 / 5 < dualHeight q.1) : N → _) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    have h : IsOpen {q : ↥{q ∈ rectangleModuli J R | 1 / 5 < q.1} | 1 / 5 < dualHeight q.1.1} :=
      isOpen_lt continuous_const (contDiffOn_dualHeight.continuousOn.comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun q => q.2.1.1)
    convert h using 1
    ext q
    exact ⟨fun hq => hq.2, fun hq => ⟨q.2, hq⟩⟩
  set k := dualHeight u.1.1
  have hk : 1 / 5 ≤ k := hdual.le
  have hu : u.1.1 = dualHeight k := (dualHeight_dualHeight u.2.1.1).symm
  have hk' : 1 / 5 ≤ dualHeight k := hu ▸ u.2.2.le
  obtain ⟨Φ, Ψ, ξ, hr, hD, hker⟩ := hreg u.1 u.2 (dualHeight k) hk' hu
  obtain ⟨Φ', Ψ', ξ', hr', hD', hker'⟩ := hreg₁ (g u₀).1 (g u₀).2 k hk rfl
  obtain ⟨P, Q, Δ, hcor, hP, hQ⟩ := exists_correspondence_turn hS hS₁ hr hr'
    (isFredholm_slice_of_reading ho₁ hr' hD' hker')
  have hk0 := pos_of_fifth_le hk
  have hrate : -turnRate (dualHeight k) = -(turnRate k)⁻¹ := by
    rw [← mul_left_cancel₀ (turnRate_pos hk0).ne'
      ((mul_inv_cancel₀ (turnRate_pos hk0).ne').trans (turnRate_mul_dual hk0).symm)]
  have hκ : -(turnRate k)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 (turnRate_pos hk0))
  have hPQ : ∀ η, Q (sliceLinearization J hk' Φ 0 ξ η) =
      sliceLinearization (turnedFamily J) hk Φ' 0 ξ' (P η) := fun η => by
    simpa [sliceLinearization] using hcor 0 η
  obtain ⟨cc, hcc, cd, hcd, hu₀, hw₀, V, hV, hord⟩ := hS.exists_order_pair ho hS₁ ho₁ _ hopen
    (exists_chart_high hM) (exists_chart_high hM₁) g hg hgi hκ.ne
    (hrate ▸ hasDerivAt_dualHeight (pos_of_fifth_le hk')) (fun _ => rfl) (u := u₀) hr hr' hD hker
    hD' hker' P Q hcor hσ (hturn k hk hk' u.1 u.2 (g u₀).2 Φ Φ' Ψ Ψ' ξ ξ' hr hr' P Q hPQ hP hQ)
    fun α' p₁ hp₁ ℓ' γ t η s₀ hγ hγ₀ => by
      obtain ⟨G, m, hG, hGe, hm⟩ :=
        exists_hasDerivAt_turnCoordinate (u := u₀) hr hr' hγ hγ₀ α' hp₁ ℓ'
      exact ⟨G, m, hG, hGe, fun ht => (hm ht).trans (by rw [hP η p₁ hp₁])⟩
  refine ⟨cc, hcc, cd, hcd, hu₀, (show g u₀ = w from Subtype.ext hw) ▸ hw₀, inclusion _ '' V,
    hopen.isOpenMap.image_mem_nhds hV, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ r r' hr₀ hr₀'
  have e : ∀ (p : N) (r : ↥{q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1}),
      inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1) ⟨p.1, p.2.1⟩ =
        f.symm (inclusion (sep_subset _ fun q => 1 / 5 < q.1) r) → r = g p := fun p r h =>
    Subtype.ext (congrArg Subtype.val ((congrArg f h).trans (f.apply_symm_apply _))).symm
  rw [e p r hr₀, e p' r' hr₀']
  have key := hord p hp p' hp'
  rwa [sign_neg hκ, show (σ * ((-1 : SignType) : ℤ)) = -σ by simp] at key

end FloerTheory.RectangleSigns

end
