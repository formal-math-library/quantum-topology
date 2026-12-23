import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Definite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Exists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.FramedTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.SaddleFlow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.RootedFillings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.SaddleShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.Member
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightPole
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.SpinorLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GreatCircleTubes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Squash

/-!
# The classes under a negative surgery on the unknot

For `n < 0` the trace of the surgery with coefficient `n` on the great circle is negative definite.
Off the great circle every class of its outgoing end is joined to the pole, and loops put before
the joining move the number of the glued structure by multiples of `2 n`.  So some structure over
the class has a number of length at most `-n`, and its square is at least `n`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareFilling.exists_negativeUnknot_classes`: the trace
  and the structures. -/

open Set Function Metric AlgebraicTopology SingularSimplex

open Canon (coreCircle circleDir)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso traceSphere HasTwoHandles)
open FloerAnalysis (IsNegativeDefinite IsChernSquare RestrictsTo SpinCStructure BasedThreeManifold)

open FloerTheory.NegativeDefinite FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
  FloerTheory.NegativeDefinite.SpinC FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC
  FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open PoleDegree

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareFilling

open FurtherProofs.DInvariant

/-- A tube scaled down and squeezed to radius one reads off the unit circle as the tube scaled to
the radius of one over the root of two. -/
theorem squash_one_apply_of_norm_eq_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    (T.scale ε hε.ne').squash (fun _ => 1) (fun _ => zero_le_one) 0 (t, w) =
      T.scale (ε / √2) (div_pos hε (by positivity)).ne' 0 (t, w) := by
  rw [Knot.Tube.squash_apply, Knot.Tube.scale_apply, Knot.Tube.scale_apply, Knot.radialShrink,
    Complex.normSq_eq_norm_sq, hw, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    one_pow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num, div_eq_mul_inv]

/-- The two tubes have one exterior. -/
theorem exterior_squash_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {ε : ℝ}
    (hε : 0 < ε) :
    (T.scale (ε / √2) (div_pos hε (by positivity)).ne').exterior =
      ((T.scale ε hε.ne').squash (fun _ => 1) fun _ => zero_le_one).exterior := by
  refine congrArg compl (iUnion_congr fun i => ?_)
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    rw [mem_ball_zero_iff] at hv
    set c : ℝ := (√(2 - ‖v‖ ^ 2))⁻¹ with hc
    have hpos : (0 : ℝ) < 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hc0 : 0 < c := by positivity
    have hc2 : c ^ 2 * (2 - ‖v‖ ^ 2) = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hcv : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc0.le]
    refine ⟨(t, c • v), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, hcv]
      have h1 : 0 < 1 - ‖v‖ ^ 2 := by
        linarith [(sq_lt_one_iff₀ (norm_nonneg v)).2 hv]
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [one_pow, mul_pow]
      nlinarith [mul_pos (pow_pos hc0 2) h1]
    · rw [Knot.Tube.squash_apply, Knot.Tube.scale_apply, Knot.Tube.scale_apply, Knot.radialShrink,
        Complex.normSq_eq_norm_sq, hcv, smul_smul, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul]
      have h1 : 1 + 1 * (c * ‖v‖) ^ 2 = (c * √2) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]
        linarith [show c ^ 2 * 2 - c ^ 2 * ‖v‖ ^ 2 = 1 by linarith [mul_sub (c ^ 2) 2 (‖v‖ ^ 2)]]
      rw [h1, Real.sqrt_sq (by positivity)]
      congr 4
      field_simp
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw
    refine ⟨(t, (√2 : ℂ) * Knot.radialShrink 1 w), ⟨mem_univ _, ?_⟩, ?_⟩
    · have h := Knot.mul_normSq_radialShrink_lt zero_le_one w
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le,
        Knot.radialShrink, norm_smul, Real.norm_of_nonneg (by positivity),
        Complex.normSq_eq_norm_sq, one_mul]
      set ρ := √(1 + ‖w‖ ^ 2)
      have hρ : 0 < ρ := by positivity
      have hρ2 : ρ ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [← mul_assoc, mul_comm (√2), mul_assoc, inv_mul_lt_iff₀ hρ, mul_one]
      refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
      rw [mul_pow, hsq, hρ2]
      nlinarith [norm_nonneg w]
    · rw [Knot.Tube.squash_apply, Knot.Tube.scale_apply, Knot.Tube.scale_apply, ← mul_assoc,
        ← Complex.ofReal_mul, div_mul_cancel₀ ε h2.ne']

/-- **The framing of the squeezed tube.**  For a zero-framed tube twisted `n` times it is `-n`. -/
theorem apply_longitude_squash {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
    (h0 : T.IsZeroFramed) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    let T₁ := ((T.twist fun _ => n).scale ε hε.ne').squash (fun _ => 1) fun _ => zero_le_one
    ∀ g ∈ SingularCochain.oneCocycles ↥T₁.exterior ℚ, ∀ (y : ↥T₁.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T₁ 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval, (m t : M) = T₁ 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = -(n : ℚ) * g (ofPath m) := by
  intro T₁
  rw [← exterior_squash_one (T.twist fun _ => n) hε]
  intro g hg y l m hl hm
  refine Trace.apply_longitude_eq_of_isZeroFramed h0 n (div_pos hε (by positivity)) hg l m
    (fun t => (hl t).trans (squash_one_apply_of_norm_eq_one _ hε _ norm_one)) fun t =>
      (hm t).trans (squash_one_apply_of_norm_eq_one _ hε _ ?_)
  simp [Complex.norm_exp]

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {ι : U → W.carrier} {φ : ℝ → U → U} {Z : U → EuclideanSpace ℝ (Fin 4)}
  {b : ℂ × ℂ → U} {p : U} {κ : M.carrier → U} {κ' : N.carrier → U}
  {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}

/-- An integer multiple of `2 p` moves a number to a length of at most `p`. -/
theorem exists_abs_add_le {n : ℤ} (hn : n < 0) (Λ : ℚ) :
    ∃ m : ℤ, |Λ + 2 * (n * m : ℤ)| ≤ -(n : ℚ) := by
  have hn' : (0 : ℚ) < -(n : ℚ) := by exact_mod_cast neg_pos.2 hn
  refine ⟨round (Λ / (2 * -(n : ℚ))), ?_⟩
  have h := abs_sub_round (Λ / (2 * -(n : ℚ)))
  set m : ℤ := round (Λ / (2 * -(n : ℚ)))
  have e : Λ + 2 * ((n * m : ℤ) : ℚ) = 2 * -(n : ℚ) * (Λ / (2 * -(n : ℚ)) - m) := by
    rw [mul_sub, mul_div_cancel₀ _ (by linarith : (2 * -(n : ℚ)) ≠ 0)]
    push_cast
    ring
  rw [e, abs_mul, abs_of_pos (show (0 : ℚ) < 2 * -(n : ℚ) by linarith)]
  nlinarith

variable [Nonempty M.carrier] [Nonempty N.carrier]

/-- **The structures over the classes.**  Let the framing of the framed low circle be `-n > 0`,
let every map of the outgoing end be joined to the pole and let `χ` turn `n` times on the
longitude.  Then every class of the outgoing end lies under a structure of square at least `n`. -/
theorem exists_classes_of_isSaddleFlow (S : IsSaddleFlow W ι φ Z b p κ κ' oU C C')
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} (hT : T.PreservesOrientation M.orientation)
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → Fs.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {n : ℤ} (hn : n < 0)
    (hjoin : ∀ D : TraceModel W.carrier M.carrier N.carrier,
      D.core = coreCircle (lowFoot φ κ b) →
      ∀ a : N.carrier → ℝ × ℂ, Continuous a → (∀ z, a z ≠ 0) →
      ∃ (P : Finset (ℝ × M.carrier)) (J : D.JoinData (P : Set (ℝ × M.carrier))),
        J.lowerMap = (fun _ => (1, 0)) ∧ J.upperMap = a)
    {χ : M.carrier → Circle} (hχ : ContinuousOn χ (coreCircle (lowFoot φ κ b))ᶜ)
    (hdir : ∀ θ, χ (T 0 (θ, 1)) = Circle.exp (n * θ))
    (ha : ∀ g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M.carrier) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M.carrier) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = -(n : ℚ) * g (ofPath m)) :
    IsNegativeDefinite W.orientation ∧ ∀ u, ∃ s t₀ q,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t₀ ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s u ∧
      IsChernSquare W.orientation s q ∧
      (n : ℚ) + 1 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have hS := S.isTraceWith hlow
  have hn' : (0 : ℚ) < -(n : ℚ) := by exact_mod_cast neg_pos.2 hn
  have hframe : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = -(n : ℚ) * g (seg (meridianLoop Fs) 0 1) :=
    fun _ hg => apply_longitude_eq_of_tube hTS ha hg
  have hneg := Trace.isNegativeDefinite_of_framing_pos hS hM hN hn' hframe
  refine ⟨hneg, fun u => ?_⟩
  obtain ⟨Y, hY⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    M T hT
    (p := fun _ => 1) (q := fun _ => 1) fun _ => isCoprime_one_left
  obtain ⟨K', T', -, F₀, F₁, -, -, hB, -, -, hmer⟩ := S.exists_rootedFillings hlow hTS hY
  obtain ⟨FM⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace M.orientation
  obtain ⟨FN⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N.orientation
  set D := traceModelOfFlow S FM FN
  obtain ⟨hlo, hup⟩ := isPositive_traceModelOfFlow S FM FN
  have hD := isRegular_traceModelOfFlow S FM FN
  have hDcore : D.core = coreCircle (lowFoot φ κ b) := traceModelOfFlow_core S FM FN
  have hrange : D.across '' D.coreᶜ = F₁.coreCircleᶜ :=
    (image_across_traceModelOfFlow S FM FN).trans (by rw [hB])
  have hlong := S.meridianBack_eq_longitude FM FN hlow hrange hmer
  have hfootM := fun y => ((traceModelOfFlow_inEnd S FM FN y).imp_right fun h =>
    (⟨h.1, h.2.1⟩ : D.lower.base (W.inEnd y) = y ∧ D.lower.time (W.inEnd y) = 0))
  have hfootN := fun y => ((traceModelOfFlow_outEnd S FM FN y).imp_right fun h =>
    (⟨h.1, h.2.1⟩ : D.upper.base (W.outEnd y) = y ∧ D.upper.time (W.outEnd y) = 0))
  obtain ⟨γ, hγ⟩ := exists_outLoop hS
  obtain ⟨A, hA, hAb⟩ := exists_cylinderChain hS γ fun t _ => hγ t
  obtain ⟨C₀, hC₀⟩ := exists_annulusChain
  have hband := TraceModel.hasTraceValue_band_iff hS hfootM hfootN hM hN hrange hlong
    (fun u σ => traceModelOfFlow_cylinder S FM FN (_, σ)) (fun t _ => hγ t) hA hAb hC₀
  obtain ⟨g⟩ : Nonempty (Metric4 W.carrier) :=
    FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  -- the class, joined to the pole
  obtain ⟨v, hv, rfl⟩ : ∃ (v : ∀ z : N.carrier, TangentSpace (𝓡 3) z)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      Manifold.VectorFieldClass.mk v hv = u := by
    induction u using Quotient.inductionOn with
    | h v => exact ⟨v.1, v.2, rfl⟩
  obtain ⟨hvc, hv0⟩ := continuous_frameMap_field FN.isFrame hv
  obtain ⟨P, F, hFl, hFu⟩ := hjoin D hDcore _ hvc hv0
  have hP : ∀ w ∈ P, w.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint w) := fun w hw hy =>
    TraceModel.isInteriorPoint_phasePoint hD (F.mem_Ioo w hw) hy
  -- the direction turns `n` times on the longitude
  have hturn : ∀ θ, χ (TraceModel.meridianBack hrange 0 one_pos (Circle.exp θ)) =
      Circle.exp (n * θ) := fun θ => by
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, 2 * π * x = θ :=
      ⟨θ / (2 * π), mul_div_cancel₀ θ (by positivity)⟩
    refine (congrArg χ ((hlong x).trans ((hTS _ _ (2 * π * x) (by simp [coe_circlePoint])
      (by simp [coe_circlePoint])).trans (congrArg (fun z => T 0 (2 * π * x, z))
        (Complex.ext ?_ ?_ : _ = (1 : ℂ)))))).trans (hdir _) <;> simp [unitVector, circlePoint_zero]
  have hwinds : Winds (fun θ => (χ (TraceModel.meridianBack hrange 0 one_pos
      (Circle.exp θ)) : ℂ)) n :=
    ⟨fun θ => ((n * θ : ℝ) : ℂ) * Complex.I, by fun_prop,
      fun θ => (Circle.coe_exp (n * θ)).symm.trans (congrArg Subtype.val (hturn θ)).symm,
      by push_cast; ring⟩
  obtain ⟨Λ, hΛ⟩ := exists_hasTraceValue hM hN γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A
    (pairOfFields W.orientation g (TraceModel.gluedFields F hP)).spinC
  obtain ⟨m, hm⟩ := exists_abs_add_le hn Λ
  obtain ⟨P', G, hP', hGl, hGu, hG⟩ := TraceModel.exists_joinData_loop hD hlo hup hfootM hfootN
    hM hN hrange hC₀ hFl (hDcore ▸ hχ)
    hwinds ((hband _ _).1 hΛ) m
  set s := (pairOfFields W.orientation g (TraceModel.gluedFields G hP')).spinC
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨q, hq, -⟩ := FloerAnalysis.existsUnique_isChernSquare
    (FloerAnalysis.isRelativeRestrictionBijective_bordism W hM hN) hz s
  have hsq := ((hband _ _).2 hG).mul_chernSquare_eq hS hM hN hframe (fun t _ => hγ t) hA hAb hq
  have h00 : ((0 : EuclideanHalfSpace 1).1 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
  have hin := TraceModel.restrictsTo_gluedFields_lower (D := D) (oX := W.orientation) (g := g)
    (F := G) (hP := hP') (FloerAnalysis.isEndFrame_inEnd W (0 : EuclideanHalfSpace 1)
      (FloerAnalysis.isPositiveFrame_frameMap FM))
    (FloerAnalysis.isBoundaryPiece_inEnd W h00) coordEquiv (ι := ContinuousMap.id _)
    (fun y => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact ⟨(hfootM y).1, (hfootM y).2.1, (hfootM y).2.2⟩)
    (fun y u => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.2 u)
    (fun y => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.1)
  have hout := TraceModel.restrictsTo_gluedFields_upper (D := D) (oX := W.orientation) (g := g)
    (F := G) (hP := hP') (FloerAnalysis.isEndFrame_outEnd W (0 : EuclideanHalfSpace 1)
      (FloerAnalysis.isPositiveFrame_frameMap FN))
    (FloerAnalysis.isBoundaryPiece_outEnd W h00) coordEquiv (ι := ContinuousMap.id _)
    (fun y => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact ⟨(hfootN y).1, (hfootN y).2.1, (hfootN y).2.2⟩)
    (fun y u => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact (traceModelOfFlow_outEnd S FM FN y).2.2.2.2 u)
    (fun y => by
      rw [CorrectionTermInvariance.halfLine_zero]
      exact (traceModelOfFlow_outEnd S FM FN y).2.2.2.1)
  refine ⟨s, _, q, hin, ?_, hq, ?_⟩
  · convert hout using 2
    all_goals first | rfl | skip
    funext y
    show v y = FloerAnalysis.frameMap FN y (coordEquiv.symm (G.upperMap y))
    rw [frameMap_coordEquiv_symm, hGu, hFu]
    show v y = FloerAnalysis.SpinClass.frameVector FN.toFun y
      (FloerAnalysis.SpinClass.frameMap FN.isFrame y (v y))
    rw [FloerAnalysis.SpinClass.frameMap_apply, FloerAnalysis.SpinClass.frameVector_frameCoord]
  · rw [finrank_secondCohomology_eq_one hS hM, Nat.cast_one]
    nlinarith [sq_le_sq' (neg_le_of_abs_le hm) (le_of_abs_le hm)]

omit [Nonempty M.carrier] [Nonempty N.carrier] in
/-- **The classes under a negative surgery on the unknot.**  For `n < 0` the surgery with
coefficient `n` on the great circle is the outgoing end of a negative definite two-handle from the
three-sphere in which every class lies under a structure of square at least `n`. -/
theorem exists_negativeUnknot_classes (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {n : ℤ} (hn : n < 0)
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => n) (fun _ => 1) N.orientation) :
    ∃ W : BordismB
        { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
          orientation := Manifold.sphereOrientation 3 } N,
      IsNegativeDefinite W.orientation ∧ HasTwoHandles W 1 ∧ ∀ u, ∃ s t₀ q,
        RestrictsTo (Manifold.sphereOrientation 3) (fun x => W.inCollar (0, x)) s t₀ ∧
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s u ∧
        IsChernSquare W.orientation s q ∧
        (n : ℚ) + 1 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) := by
  let M : BordismB.ClosedOrientedManifold 3 :=
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩
  have hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier :=
    FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _)
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  set V := (Knot.SphereTube.tube 0).twist fun _ => n
  have h' : Manifold3.IsOrientedDehnSurgery M.orientation V (fun _ => 0) (fun _ => 1)
      N.orientation :=
    (FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff 0 n).2 (by simpa using h)
  obtain ⟨σ, ψ, g⟩ := Manifold3.isFramedSurgery_of_isOrientedDehnSurgery _ h'
  rw [show V.circleTube = fun _ : Fin 1 => V.circleTube 0 from
    funext fun i => by rw [Subsingleton.elim i 0]] at g
  obtain ⟨W, ι', δ, F, Z', L, e, r, -, hflow⟩ := Trace.exists_isTraceFlow g
  obtain ⟨U', _, _, _, _, ι, φ, X, b, p, κ, κ', oU, C, C', ε, S, hε, hfoot⟩ :=
    hflow.exists_isSaddleFlow
  set T₁ := (V.scale ε hε.ne').squash (fun _ => 1) fun _ => zero_le_one
  have hT₁ : T₁.PreservesOrientation M.orientation :=
    Knot.Tube.squash_preservesOrientation
      (FloerTheory.NegativeDefinite.Trace.preservesOrientation_scale h'.2.1 hε) _ _
  have hS₀ : IsSaddleFlow W ι φ X (fun z => b (z.1, Canon.Link.discFlip true z.2)) p κ κ' oU C C' :=
    { S with isNarrowBox := isNarrowBox_discFlip S.isNarrowBox true }
  let B : BasedThreeManifold := { M with basepoint := Classical.arbitrary M.carrier }
  let Fs : Manifold.FramedSphere.Embedding M.orientation 1 2 := traceSphere (X := B) T₁ hT₁
  have hlow : IsLowSphere φ κ (fun z => b (z.1, Canon.Link.discFlip true z.2)) Fs := fun u v => by
    obtain ⟨t, ht⟩ := FloerTheory.NegativeDefinite.exists_plane_circle_eq u
    show FloerAnalysis.attach (X := B) T₁ (planeIso (u : EuclideanSpace ℝ (Fin 2)),
      planeIso (v : EuclideanSpace ℝ (Fin 2))) = _
    rw [ht, FloerAnalysis.attach_exp (X := B), lowFoot,
      BordismPresentation.Signature.sideCoord_discFlip,
      show Complex.exp ((t : ℂ) * Complex.I) = ((Circle.exp t : Circle) : ℂ) from
        (Circle.coe_exp t).symm, circleDir_coe_circle]
    show T₁ 0 (t, _) = lowFoot φ κ b (Circle.exp t, _)
    rw [hfoot, Knot.Tube.circleTube_exp, Knot.Tube.squash_apply, Knot.Tube.scale_apply]
    simp [BordismPresentation.Signature.squeeze_one, BordismPresentation.Signature.squeezeScale,
      Knot.radialShrink, Complex.normSq_eq_norm_sq, Canon.Link.discFlip, Complex.real_smul]
    ring_nf
  have hcore : coreCircle (lowFoot φ κ fun z => b (z.1, Canon.Link.discFlip true z.2)) =
      range (Knot.SphereTube.greatCircle 0) := by
    rw [← V.range_circleTube_core 0]
    refine congrArg range (funext fun z => ?_)
    rw [lowFoot, BordismPresentation.Signature.sideCoord_discFlip]
    show lowFoot φ κ b (z, _) = _
    simp [hfoot, BordismPresentation.Signature.squeeze_one]
  have hdir : ∀ θ, linkDir (T₁ 0 (θ, 1)) = Circle.exp (n * θ) := fun θ => by
    rw [squash_one_apply_of_norm_eq_one _ hε _ norm_one, Knot.Tube.scale_apply,
      Knot.Tube.twist_apply, ← linkDir_tube θ (div_pos hε (Real.sqrt_pos.2 two_pos))
        (Circle.exp (n * θ)), Circle.coe_exp, mul_one, mul_comm]
    push_cast
    rfl
  obtain ⟨hW, hu⟩ := exists_classes_of_isSaddleFlow hS₀ hT₁ hlow
    (fun u v _ h0 h1 => FloerAnalysis.traceSphere_apply_of_cos_sin (X := B) T₁ hT₁ u v h0 h1) hM hN
    hn (fun D hD a ha ha0 => exists_joinData_pole D (hD.trans hcore) ha ha0)
    (hcore ▸ continuousOn_linkDir) hdir (apply_longitude_squash ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl) n hε)
  exact ⟨W, hW, hflow.hasTwoHandles, hu⟩

end FurtherProofs.DInvariant.FloerTheory.PoincareFilling

end
