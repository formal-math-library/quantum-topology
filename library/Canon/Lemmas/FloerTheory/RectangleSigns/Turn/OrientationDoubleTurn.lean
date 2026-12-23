/-
Two turns carry the orientations of a framed quadruple and of the one turned twice into each other.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleAgreement
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnedValue
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationTurn

/-!
# Two turns and the orientations of rectangles

Along rectangles with gauges of one shift `n` two turns carry the orientation of a framed quadruple
to that of the quadruple turned twice with one sign: that with which the rotation by `n` whole
turns between the origin and the upper end, followed by two turns, carries the orientation of the
potentials with the ends of the first to that with the ends of the second.

## Main results

* `FloerTheory.RectangleSigns.isDoubleTurnSign_rectangleOrientation`: **the sign on the rectangles**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ ς J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M M₂ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hS₂ : IsRectangleSpace (D.curve l) (D.curve o) (D.curve i) (D.curve j)
    (turnedFamily (turnedFamily J)) z v x y M₂)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o))
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ m, IsRectangleSignSystem (F.angles x y z v m) (sgn (F.angles x y z v m)))
  (hsgn₂ : ∀ m, IsRectangleSignSystem (F.turned.turned.angles z v x y m)
    (sgn (F.turned.turned.angles z v x y m)))

include Δ hP hJ hS hS₂ hF hx hy hz hv hsgn₂ in
/-- The gauge read through two turns gives at a border carried along by the change between the
readings the value of the gauge times the sign of the rotation and two turns on the potentials. -/
theorem exists_gaugedSign_doubleTurned {H : ℝ} (hh : 1 / 5 ≤ H)
    {Φ Φ' : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V V' : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ ρ' R R' : ℝ}
    (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v Φ Ψ V W ρ R)
    (hc' : IsRectangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) H z v x y Φ' Ψ' V' W' ρ' R')
    {ξ ξ' : RectangleW D.d hh} (hξ : IsDecayingSection hh ρ ξ)
    (hξ' : IsDecayingSection hh ρ' ξ')
    (heq : ∀ p ∈ rectangleStrip H, Φ' (p, Punctured.rep ξ' p) =
      Φ (holoMap (doubleTurn H) p, Punctured.rep ξ (holoMap (doubleTurn H) p)))
    {P : RectangleW D.d hh ≃L[ℝ] RectangleW D.d hh}
    {Q : RectangleE D.d H ≃L[ℝ] RectangleE D.d H}
    (hPQ : ∀ η, Q (sliceLinearization J hh Φ 0 ξ η) =
      sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (P η))
    (hPr : ∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
      (Punctured.rep η (holoMap (doubleTurn H) p)))
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
      (conjAction (rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) p)
        (f (holoMap (doubleTurn H) p))))
    {n : ℤ} {σ : ℤ} (hσ : IsDoubleTurnModelSign n (F.angles x y z v n)
      (sgn (F.angles x y z v n)) (sgn (F.turned.turned.angles z v x y n)) σ)
    {G : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsRectangleGauge F H Φ x y z v n (Punctured.rep ξ) G) :
    ∃ (G' : ℝ × ℝ → RealLinearMaps D.d) (hi : IsInvertibleGauge H G)
      (hi' : IsInvertibleGauge H G'),
      IsRectangleGauge F.turned.turned H Φ' z v x y n (Punctured.rep ξ') G' ∧
      ∀ g, IsRectangleFraming g (sliceLinearization J hh Φ 0 ξ) →
        gaugedSign (turnedFamily (turnedFamily J)) hh
            (sgn (F.turned.turned.angles z v x y n) H hh) Φ'
            (Punctured.rep ξ') hi' ((operatorEquiv P Q).push g) =
          σ * gaugedSign J hh (sgn (F.angles x y z v n) H hh) Φ (Punctured.rep ξ) hi g := by
  have hH : 0 < H := pos_of_fifth_le hh
  have hP' := fun m => isNearlySymmetricPathFor_turnedPaths
    (fun m => isNearlySymmetricPathFor_turnedPaths hP m) m
  have hJ' := hJ.turned.turned
  obtain ⟨r, hρ, hle⟩ := hξ.norm_le
  obtain ⟨K₁, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨r', hρ', hle'⟩ := hξ'.norm_le
  obtain ⟨K₂, κ', hκ', hd'⟩ := hξ'.decay
  have hball : ∀ p, Punctured.rep ξ p ∈ ball (0 : Fin D.d → ℂ) ρ := fun p =>
    mem_ball_zero_iff.2 ((hle p).trans_lt hρ)
  have hball' : ∀ p, Punctured.rep ξ' p ∈ ball (0 : Fin D.d → ℂ) ρ' := fun p =>
    mem_ball_zero_iff.2 ((hle' p).trans_lt hρ')
  obtain ⟨G', hGdef, hG'⟩ : ∃ G' : ℝ × ℝ → RealLinearMaps D.d,
      (∀ p, G' p = turnField Φ Ψ'
          ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p)) *
        (G (holoMap (doubleTurn H) p) * cornerRotation D.d n (holoMap (doubleTurn H) p))) ∧
      IsRectangleGauge F.turned.turned H Φ' z v x y n (Punctured.rep ξ') G' :=
    ⟨_, fun _ => rfl, hG.doubleTurned hh hc hc' hy hv (fun p _ => hball p) (fun p _ => hball' p)
      (fun p _ he m => Punctured.rep_mem_edge ξ' he m) hξ.smooth hκ hd heq⟩
  obtain ⟨hK, hi₁, hi₂⟩ := hG.isFramedStrip Δ hP hJ hc hF hρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd hh
  obtain ⟨hK', hi₁', hi₂'⟩ := hG'.isFramedStrip Δ hP' hJ' hc' hF.turned.turned hρ' hle'
    hξ'.smooth (fun p _ he m => Punctured.rep_mem_edge ξ' he m) hκ' hd' hh
  have hi : IsInvertibleGauge H G :=
    ⟨hi₁, hi₂, fun p hp => (hG.frame p (openStrip_subset_rectangleStrip _ hp)).1⟩
  have hi' : IsInvertibleGauge H G' :=
    ⟨hi₁', hi₂', fun p hp => (hG'.frame p (openStrip_subset_rectangleStrip _ hp)).1⟩
  refine ⟨G', hi, hi', hG', fun g hg => ?_⟩
  have hone : IsUnscaled J H Φ (Punctured.rep ξ) G := fun p hp =>
    stripStructure_one Δ hJ hH (openStrip_subset_rectangleStrip _ hp)
  have hone' : IsUnscaled (turnedFamily (turnedFamily J)) H Φ' (Punctured.rep ξ') G' :=
    fun p hp => stripStructure_one Δ hJ' hH (openStrip_subset_rectangleStrip _ hp)
  obtain ⟨R₁, hab⟩ := hS.coeff x y z v H hh Φ Ψ V W ρ R hc
  obtain ⟨R₂, hab'⟩ := hS₂.coeff z v x y H hh Φ' Ψ' V' W' ρ' R' hc'
  have hU : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius H) (bandRadius H) :=
    ⟨mem_univ _, neg_lt_zero.2 (bandRadius_pos hH), bandRadius_pos hH⟩
  have hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ),
      gaugedStructure (turnedFamily (turnedFamily J)) H Φ' (Punctured.rep ξ') G' (τ, p) =
        cornerRotatedStructure n (fun u => gaugedStructure J H Φ (Punctured.rep ξ) G (τ, u))
          (holoMap (doubleTurn H) p) := fun τ _ p hp => by
    have hp' : p ∈ rectangleStrip H := rectangleStrip_eq H ▸ hp
    have hy' : holoMap (doubleTurn H) p ∈ rectangleStrip H :=
      rectangleStrip_eq H ▸ mapsTo_doubleTurn_puncturedStrip hH hp
    obtain ⟨-, h₁, h₂⟩ := fibreDeriv_mul_turnField hc hc' hp' hy' (hball _) (hball' p) (heq p hp')
    exact gaugedStructure_doubleTurned J hH hp τ
      (isUnit_of_isInvertible (hc.isInvertible _ (hc.subset_source ⟨hy', hball _⟩))) h₁
      (hG.frame _ hy').1 (heq p hp') (by rw [hGdef, ← mul_assoc, h₂])
  obtain ⟨Q₁, hQ₁, hPe, hQe⟩ := exists_doubleTurnedConjugation (n := n) (hh := hh) hi hi'
    (N := fun p => turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p)))
    (A := fun p => rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
    (K := fun p => gaugedStructure (turnedFamily (turnedFamily J)) H Φ' (Punctured.rep ξ') G'
      (1, p))
    (fun p _ => hGdef p)
    (fun p hp => by
      have hy' : holoMap (doubleTurn H) p ∈ openStrip :=
        holoMap_doubleTurn_mem (Punctured.interior_strip_eq_openStrip ▸ hp)
      have hu : IsUnit (cornerRotation D.d n (holoMap (doubleTurn H) p)) := isUnit_zeroRotation _ _
      rw [hKK 1 (right_mem_Icc.2 zero_le_one) p (Punctured.interior_strip_subset hp)]
      simp only [cornerRotatedStructure, rectangleLead, rectanglePoint, hone _ hy',
        ← inverse_cornerRotation, add_zero, bandPoint_zero]
      simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ hu,
        Ring.mul_inverse_cancel_left _ _ (hi.isUnit _ hy')]) P Q hPr hQ
  have hD := gaugeOperator_sliceLinearization hab hU hξ.norm_le hξ.contDiffOn_open hi hK hone
  have hD' := gaugeOperator_sliceLinearization hab' hU hξ'.norm_le hξ'.contDiffOn_open hi'
    hK' hone'
  have e := turnedEnds_cornerRotatedEnds_angles F x y z v n
  rw [← e] at hK'
  exact rectangleFramedSign_gauge_doubleTurned hQ₁ hPe hQe hK hK' hKK hD hD' hPQ
    (F.isGenericEnds_angles hx hy hz hv n) (e ▸ (hsgn₂ n).1 H hh) hσ hg

include Δ hij hjl hlo hio hP hJ hS hS₂ hF hx hy hz hv hsgn hsgn₂ in
/-- **Two turns carry the orientation of the frame to that of the frame turned twice** along
rectangles whose gauges have the shift `n`, with the sign of the rotation and two turns on the
potentials. -/
theorem isDoubleTurnSign_rectangleOrientation {n : ℤ} {σ : ℤ}
    (hσ : IsDoubleTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.turned.angles z v x y n)) σ)
    (hn : ∀ q ∈ M, ∀ (h : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (ξ : RectangleW D.d hh),
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ 0 ξ →
      ∀ (m : ℤ) G, IsGaugedReading F x y z v hh Φ 0 ξ m G → m = n) :
    IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M M₂
      (rectangleOrientation J F sgn x y z v)
      (rectangleOrientation (turnedFamily (turnedFamily J)) F.turned.turned sgn z v x y) σ := by
  intro H hh q hq hq₂ Φ Φ' Ψ Ψ' ξ ξ' hr hr' P Q hPQ hPr hQ g hg
  have hH : 0 < H := pos_of_fifth_le hh
  have hP' := fun m => isNearlySymmetricPathFor_turnedPaths
    (fun m => isNearlySymmetricPathFor_turnedPaths hP m) m
  obtain ⟨V, W, ρ, R, hc, hb, hξ⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr (by simpa using hh)
  obtain ⟨V', W', ρ', R', hc', hb', hξ'⟩ :=
    hS₂.isDecayingSection Δ hlo hio.symm hij hjl.symm hP' hJ.turned.turned hq₂ hr'
      (by simpa using hh)
  obtain ⟨r, hρ, hle⟩ := hξ.norm_le
  obtain ⟨K₁, κ, hκ, hd⟩ := hξ.decay
  have heq : ∀ p ∈ rectangleStrip H, Φ' (p, Punctured.rep ξ' p) =
      Φ (holoMap (doubleTurn H) p, Punctured.rep ξ (holoMap (doubleTurn H) p)) := fun p hp => by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hqk, -, hs, -⟩ := id hr
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, hs', -⟩ := id hr'
    rw [← (isBandSection_zero.1 hs').2 p hp,
      stripForm_turnPair_twice hH (hqk.trans (add_zero _)) (rectangleStrip_eq H ▸ hp)]
    exact (isBandSection_zero.1 hs).2 _ (rectangleStrip_eq H ▸
      mapsTo_doubleTurn_puncturedStrip hH (rectangleStrip_eq H ▸ hp))
  obtain ⟨m, G, hG⟩ := exists_rectangleGauge hF hc hρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd
  have hgr := hG.isGaugedReading Δ hP hJ hc hξ hF hb (by simpa using hh)
  obtain rfl := hn q hq _ hh Φ Ψ ξ hr m _ hgr
  obtain ⟨G', hi, hi', hG', hval⟩ := exists_gaugedSign_doubleTurned Δ hP hJ hS hS₂ hF hx hy hz hv
    hsgn₂ hh hc hc' hξ hξ' heq hPQ hPr hQ hσ hG
  have hgr' := hG'.isGaugedReading Δ hP' hJ.turned.turned hc' hξ' hF.turned.turned hb'
    (by simpa using hh)
  have eG : ∀ (h : ℝ) (G : ℝ × ℝ → RealLinearMaps D.d),
      (fun p => G (movePoint (bandBack h 0) p)) = G := fun h G => by
    rw [bandBack_zero]
    rfl
  rw [eG] at hgr hgr'
  have hg' : IsRectangleFraming ((operatorEquiv P Q).push g)
      (sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ') :=
    ((operatorEquiv P Q).isFraming_push_iff (fun u => (hPQ u).symm) g).2 hg
  rw [hgr.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn
      (F.isGenericEnds_angles hx hy hz hv) hg,
    hgr'.rectangleOrientation_eq Δ hP' hJ.turned.turned hS₂ hF.turned.turned hc' hξ' hsgn₂
      (F.turned.turned.isGenericEnds_angles hz ⟨hv.2, hv.1⟩ hx ⟨hy.2, hy.1⟩) hg',
    gaugedBandSign_zero_border J sgn hgr hi,
    gaugedBandSign_zero_border (turnedFamily (turnedFamily J)) sgn hgr' hi']
  exact hval g hg

end FloerTheory.RectangleSigns

end
