/-
The turn carries the orientations of a framed quadruple and of the turned one into each other.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedValue
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Independence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Agreement
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RotationSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedValue

/-!
# The turn and the orientations of rectangles

Along rectangles with gauges of one shift `n` the turn carries the orientation of a framed
quadruple to that of the turned quadruple with one sign: the sign with which whole turns across
the strip, followed by the turn, carry the orientation of the potentials with the ends of the
quadruple to that with the ends of the turned one.  It does not depend on the rectangle.

## Main results

* `FloerTheory.RectangleSigns.exists_isTurnModelSign`: there is one.
* `FloerTheory.RectangleSigns.isTurnSign_rectangleOrientation`: **the sign on the rectangles**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Model

variable {d : ℕ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}
  {s s' s₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}

/-- **There is one sign** for the turn of rotated potentials at all heights. -/
theorem exists_isTurnModelSign (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ s)
    (hs₂ : IsRectangleSignSystem (rotatedEnds n φ) s₂)
    (hs' : IsRectangleSignSystem (turnedEnds (rotatedEnds n φ)) s') :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsTurnModelSign n φ s s' σ := by
  obtain ⟨η₂, h₂, e₂⟩ := exists_rotation_sign hφ hs hs₂
  obtain ⟨η₁, h₁, e₁⟩ := exists_turn_sign_eq_mul (isGenericEnds_rotatedEnds n hφ) hs₂ hs'
  refine ⟨η₁ * η₂, by rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂],
    fun k hk hk' B f hB hf => ?_⟩
  have hk0 : dualHeight k ≠ 0 := (pos_of_fifth_le hk').ne'
  rw [e₁ k hk hk' _ _ (isRectanglePotential_rotated hk0 n hB) (by
    rw [← gaugeOperator_rotation_model hk' n hB]
    exact (isRectangleFraming_gaugeBorder _ _).2 hf), e₂ _ hk' B f hB hf, mul_assoc]

end Model

section Value

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {x y z v : SymmetricProductSpace S d}

/-- At band shift zero the value of a gauge is the sign of the border in that gauge. -/
theorem gaugedBandSign_zero_border (J : RectangleFields S d)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {ξ : RectangleW d hh} {k : ℤ} {G : ℝ × ℝ → RealLinearMaps d}
    (hr : IsGaugedReading F x y z v hh Φ 0 ξ k G) (hG : IsInvertibleGauge h G)
    (b : RectangleBorder d hh) :
    gaugedBandSign J sgn hr b =
      gaugedSign J hh (sgn (F.angles x y z v k) h hh) Φ (Punctured.rep ξ) hG b := by
  have key : ∀ g : ℝ → ℝ, g = id → ∀ (H : ℝ) (hH : 1 / 5 ≤ H), H = h →
      ∀ (hg : IsHeightMove H h g) (hi : IsInvertibleGauge H G),
        gaugedSign J hH (sgn (F.angles x y z v k) H hH) (moveChart g Φ)
            (Punctured.rep ξ ∘ movePoint g) hi (moveBorder hg hH hh b) =
          gaugedSign J hh (sgn (F.angles x y z v k) h hh) Φ (Punctured.rep ξ) hG b := by
    rintro g rfl H hH rfl hg hi
    have hW : ∀ η : RectangleW d hh, moveSections hg hh hh η = η := fun η =>
      Subtype.ext (by rw [coe_moveSections, moveJets_eq_self hg fun _ => rfl])
    have h₁ : (fun j => moveFields hg hh hh (b.ψ j)) = b.ψ := funext fun j => by
      rw [coe_moveFields]
      exact moveTarget_eq_self hg (fun _ => rfl) _
    have h₂ : (fun u => b.Q ((moveSections hg hh hh).symm u)) = b.Q := funext fun u =>
      congrArg b.Q ((moveSections hg hh hh).injective (by
        rw [ContinuousLinearEquiv.apply_symm_apply, hW]))
    have hb : moveBorder hg hh hh b = b := by
      show (⟨b.m, b.n, fun j => moveFields hg hh hh (b.ψ j),
        fun u => b.Q ((moveSections hg hh hh).symm u), b.M⟩ : RectangleBorder d hh) = b
      rw [h₁, h₂]
      rfl
    rw [hb]
    rfl
  exact key _ (bandBack_zero h) _ hr.le_height (add_zero h) _ _

end Value

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ ς J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M M₁ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hS₁ : IsRectangleSpace (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily J)
    y z v x M₁)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o))
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ m, IsRectangleSignSystem (F.angles x y z v m) (sgn (F.angles x y z v m)))
  (hsgn₁ : ∀ m,
    IsRectangleSignSystem (F.turned.angles y z v x m) (sgn (F.turned.angles y z v x m)))

include Δ hP hJ hS hS₁ hF hx hy hz hv hsgn₁ in
/-- The gauge read through the turn gives at a border carried along by the change between the
readings the value of the gauge times the sign of the turn on the potentials. -/
theorem exists_gaugedSign_turned {k : ℝ} (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    {Φ Φ' : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V V' : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ ρ' R R' : ℝ}
    (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (dualHeight k) x y z v Φ Ψ V W ρ R)
    (hc' : IsRectangleChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) k y z v x Φ' Ψ' V' W' ρ' R')
    {ξ : RectangleW D.d hk'} {ξ' : RectangleW D.d hk} (hξ : IsDecayingSection hk' ρ ξ)
    (hξ' : IsDecayingSection hk ρ' ξ')
    (heq : ∀ p ∈ rectangleStrip k, Φ' (p, Punctured.rep ξ' p) =
      Φ (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p)))
    {P : RectangleW D.d hk' ≃L[ℝ] RectangleW D.d hk}
    {Q : RectangleE D.d (dualHeight k) ≃L[ℝ] RectangleE D.d k}
    (hPQ : ∀ η, Q (sliceLinearization J hk' Φ 0 ξ η) =
      sliceLinearization (turnedFamily J) hk Φ' 0 ξ' (P η))
    (hPr : ∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
      (Punctured.rep η (holoMap (turnStrip k) p)))
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
      (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) p)
        (f (holoMap (turnStrip k) p))))
    {n : ℤ} {σ : ℤ} (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ) {G : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsRectangleGauge F (dualHeight k) Φ x y z v n (Punctured.rep ξ) G) :
    ∃ (G' : ℝ × ℝ → RealLinearMaps D.d) (hi : IsInvertibleGauge (dualHeight k) G)
      (hi' : IsInvertibleGauge k G'),
      IsRectangleGauge F.turned k Φ' y z v x n (Punctured.rep ξ') G' ∧
      ∀ g, IsRectangleFraming g (sliceLinearization J hk' Φ 0 ξ) →
        gaugedSign (turnedFamily J) hk (sgn (F.turned.angles y z v x n) k hk) Φ'
            (Punctured.rep ξ') hi' ((operatorEquiv P Q).push g) =
          σ * gaugedSign J hk' (sgn (F.angles x y z v n) (dualHeight k) hk') Φ (Punctured.rep ξ)
            hi g := by
  have hk0 : 0 < k := pos_of_fifth_le hk
  have hP' := fun m => isNearlySymmetricPathFor_turnedPaths hP m
  have hJ' := hJ.turned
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
          ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p)) *
        (G (holoMap (turnStrip k) p) * rotationField D.d n (holoMap (turnStrip k) p))) ∧
      IsRectangleGauge F.turned k Φ' y z v x n (Punctured.rep ξ') G' :=
    ⟨_, fun _ => rfl, hG.turned hk hk' hc hc' hx hv (fun p _ => hball p) (fun p _ => hball' p)
      (fun p _ he m => Punctured.rep_mem_edge ξ' he m) hξ.smooth hκ hd heq⟩
  obtain ⟨hK, hi₁, hi₂⟩ := hG.isFramedStrip Δ hP hJ hc hF hρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd hk'
  obtain ⟨hK', hi₁', hi₂'⟩ := hG'.isFramedStrip Δ hP' hJ' hc' hF.turned hρ' hle' hξ'.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ' he m) hκ' hd' hk
  have hi : IsInvertibleGauge (dualHeight k) G :=
    ⟨hi₁, hi₂, fun p hp => (hG.frame p (openStrip_subset_rectangleStrip _ hp)).1⟩
  have hi' : IsInvertibleGauge k G' :=
    ⟨hi₁', hi₂', fun p hp => (hG'.frame p (openStrip_subset_rectangleStrip _ hp)).1⟩
  refine ⟨G', hi, hi', hG', fun g hg => ?_⟩
  have hone : IsUnscaled J (dualHeight k) Φ (Punctured.rep ξ) G := fun p hp =>
    stripStructure_one Δ hJ (pos_of_fifth_le hk') (openStrip_subset_rectangleStrip _ hp)
  have hone' : IsUnscaled (turnedFamily J) k Φ' (Punctured.rep ξ') G' := fun p hp =>
    stripStructure_one Δ hJ' hk0 (openStrip_subset_rectangleStrip _ hp)
  obtain ⟨R₁, hab⟩ := hS.coeff x y z v (dualHeight k) hk' Φ Ψ V W ρ R hc
  obtain ⟨R₂, hab'⟩ := hS₁.coeff y z v x k hk Φ' Ψ' V' W' ρ' R' hc'
  have hU : ∀ {h : ℝ}, 1 / 5 ≤ h → ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h) := fun hh =>
    ⟨mem_univ _, neg_lt_zero.2 (bandRadius_pos (pos_of_fifth_le hh)),
      bandRadius_pos (pos_of_fifth_le hh)⟩
  have hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      gaugedStructure (turnedFamily J) k Φ' (Punctured.rep ξ') G' (τ, p) = rotatedStructure n
        (fun u => gaugedStructure J (dualHeight k) Φ (Punctured.rep ξ) G (τ, u))
        (holoMap (turnStrip k) p) := fun τ _ p hp => by
    have hp' : p ∈ rectangleStrip k := rectangleStrip_eq k ▸ hp
    have hy' : holoMap (turnStrip k) p ∈ rectangleStrip (dualHeight k) :=
      rectangleStrip_eq (dualHeight k) ▸ mapsTo_turnStrip_puncturedStrip hk0 hp
    obtain ⟨-, h₁, h₂⟩ := fibreDeriv_mul_turnField hc hc' hp' hy' (hball _) (hball' p) (heq p hp')
    exact gaugedStructure_turned J hk0 hp τ
      (isUnit_of_isInvertible (hc.isInvertible _ (hc.subset_source ⟨hy', hball _⟩))) h₁
      (hG.frame _ hy').1 (heq p hp') (by rw [hGdef, ← mul_assoc, h₂])
  obtain ⟨Q₁, hQ₁, hPe, hQe⟩ := exists_turnedConjugation (n := n) (hk' := hk') hi hi'
    (N := fun p => turnField Φ Ψ'
      ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p)))
    (A := fun p => rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
    (K := fun p => gaugedStructure (turnedFamily J) k Φ' (Punctured.rep ξ') G' (1, p))
    (fun p _ => hGdef p)
    (fun p hp => by
      have hy' : holoMap (turnStrip k) p ∈ openStrip :=
        holoMap_turnStrip_mem (Punctured.interior_strip_eq_openStrip ▸ hp)
      rw [hKK 1 (right_mem_Icc.2 zero_le_one) p (Punctured.interior_strip_subset hp)]
      simp only [rotatedStructure, rectangleLead, rectanglePoint, hone _ hy',
        ← inverse_zeroRotation, rotationField, add_zero, bandPoint_zero]
      simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ (isUnit_zeroRotation n _),
        Ring.mul_inverse_cancel_left _ _ (hi.isUnit _ hy')]) P Q hPr hQ
  have hD := gaugeOperator_sliceLinearization hab (hU hk') hξ.norm_le hξ.contDiffOn_open hi hK
    hone
  have hD' := gaugeOperator_sliceLinearization hab' (hU hk) hξ'.norm_le hξ'.contDiffOn_open hi'
    hK' hone'
  have e := turnedEnds_rotatedEnds_angles F x y z v n
  rw [← e] at hK'
  exact rectangleFramedSign_gauge_turned hQ₁ hPe hQe hK hK' hKK hD hD' hPQ
    (F.isGenericEnds_angles hx hy hz hv n) (e ▸ (hsgn₁ n).1 k hk) hσ hg

include Δ hij hjl hlo hio hP hJ hS hS₁ hF hx hy hz hv hsgn hsgn₁ in
/-- **The turn carries the orientation of the frame to that of the turned frame** along rectangles
whose gauges have the shift `n`, with the sign of the turn on the potentials. -/
theorem isTurnSign_rectangleOrientation {n : ℤ} {σ : ℤ}
    (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ)
    (hn : ∀ q ∈ M, ∀ (h : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (ξ : RectangleW D.d hh),
      IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ 0 ξ →
      ∀ (m : ℤ) G, IsGaugedReading F x y z v hh Φ 0 ξ m G → m = n) :
    IsTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M M₁
      (rectangleOrientation J F sgn x y z v) (rectangleOrientation (turnedFamily J) F.turned sgn
        y z v x) σ := by
  intro k hk hk' q hq hq₁ Φ Φ' Ψ Ψ' ξ ξ' hr hr' P Q hPQ hPr hQ g hg
  have hk0 : 0 < k := pos_of_fifth_le hk
  have hP' := fun m => isNearlySymmetricPathFor_turnedPaths hP m
  obtain ⟨V, W, ρ, R, hc, hb, hξ⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr (by simpa using hk')
  obtain ⟨V', W', ρ', R', hc', hb', hξ'⟩ :=
    hS₁.isDecayingSection Δ hjl hlo hio.symm hij.symm hP' hJ.turned hq₁ hr' (by simpa using hk)
  obtain ⟨r, hρ, hle⟩ := hξ.norm_le
  obtain ⟨K₁, κ, hκ, hd⟩ := hξ.decay
  have heq : ∀ p ∈ rectangleStrip k, Φ' (p, Punctured.rep ξ' p) =
      Φ (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p)) := fun p hp => by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hqk, -, hs, -⟩ := id hr
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, hs', -⟩ := id hr'
    rw [← (isBandSection_zero.1 hs').2 p hp,
      stripForm_turnPair hk0 (hqk.trans (add_zero _)) (rectangleStrip_eq k ▸ hp)]
    exact (isBandSection_zero.1 hs).2 _ (rectangleStrip_eq (dualHeight k) ▸
      mapsTo_turnStrip_puncturedStrip hk0 (rectangleStrip_eq k ▸ hp))
  obtain ⟨m, G, hG⟩ := exists_rectangleGauge hF hc hρ hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd
  have hgr := hG.isGaugedReading Δ hP hJ hc hξ hF hb (by simpa using hk')
  obtain rfl := hn q hq _ hk' Φ Ψ ξ hr m _ hgr
  obtain ⟨G', hi, hi', hG', hval⟩ := exists_gaugedSign_turned Δ hP hJ hS hS₁ hF hx hy hz hv
    hsgn₁ hk hk' hc hc' hξ hξ' heq hPQ hPr hQ hσ hG
  have hgr' := hG'.isGaugedReading Δ hP' hJ.turned hc' hξ' hF.turned hb' (by simpa using hk)
  have eG : ∀ (h : ℝ) (G : ℝ × ℝ → RealLinearMaps D.d),
      (fun p => G (movePoint (bandBack h 0) p)) = G := fun h G => by
    rw [bandBack_zero]
    rfl
  rw [eG] at hgr hgr'
  have hg' : IsRectangleFraming ((operatorEquiv P Q).push g)
      (sliceLinearization (turnedFamily J) hk Φ' 0 ξ') :=
    ((operatorEquiv P Q).isFraming_push_iff (fun u => (hPQ u).symm) g).2 hg
  rw [hgr.rectangleOrientation_eq Δ hP hJ hS hF hc hξ hsgn
      (F.isGenericEnds_angles hx hy hz hv) hg,
    hgr'.rectangleOrientation_eq Δ hP' hJ.turned hS₁ hF.turned hc' hξ' hsgn₁
      (F.turned.isGenericEnds_angles hy hz ⟨hv.2, hv.1⟩ ⟨hx.2, hx.1⟩) hg',
    gaugedBandSign_zero_border J sgn hgr hi,
    gaugedBandSign_zero_border (turnedFamily J) sgn hgr' hi']
  exact hval g hg

end Multi

end FloerTheory.RectangleSigns

end
