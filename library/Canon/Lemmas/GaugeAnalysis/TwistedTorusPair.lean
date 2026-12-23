/-
Two marked connections of the twisted three-torus with one underlying connection.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusMarking

/-!
# Two classes over one connection of the twisted three-torus

Changing the sign of the lift along the third period gives a second marking of the twisted flat
connection by the same circle.  The underlying bundles and connections are equal, so the full gauge
group identifies the two marked connections; no isomorphism of marked connections does, since the
rotation would be constant and its lift would have to change sign along the third period.  Both are
critical and non-degenerate without perturbation.

## Main results

* `GaugeAnalysis.TwistedTorus.isMarking_parityTwist`: the twisted lift marks by the same circle.
* `GaugeAnalysis.TwistedTorus.flippedConnection_not_isIso`: the two are not isomorphic.
* `GaugeAnalysis.TwistedTorus.exists_pair`: the summary.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel
open FarTopology.Excision.ParallelFrame (exists_lifts)
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-! ### Changing a lift along the third period -/

/-- The sign of a translation along the third period. -/
def periodSign (x y : Coord 3) : ℝ := parity ((y - x) 2)

/-- The sign squares to one. -/
theorem periodSign_sq (x y : Coord 3) : periodSign x y * periodSign x y = 1 := parity_sq _

/-- The sign multiplies along points over one point. -/
theorem periodSign_mul {i j k : atlas.Index} {x y z : Coord 3}
    (hxy : atlas.chart i x = atlas.chart j y) (hyz : atlas.chart j y = atlas.chart k z) :
    periodSign y z * periodSign x y = periodSign x z := by
  rw [periodSign, periodSign, periodSign, ← parity_add (int_sub hyz 2) (int_sub hxy 2)]
  congr 1
  simp

/-- A point has sign one with itself. -/
theorem periodSign_self (x : Coord 3) : periodSign x x = 1 := by
  simp [periodSign, parity]

/-- A scaling by a sign lies over the same rotation. -/
theorem liftsRotation_periodSign {q : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) (x y : Coord 3) :
    LiftsRotation (periodSign x y • q) h := by
  rcases mul_self_eq_one_iff.1 (periodSign_sq x y) with e | e
  · simpa [e] using hq
  · exact ⟨by simp [e, hq.1], fun v => by simpa [e] using hq.2 v⟩

/-- Along a change of charts the sign is locally constant. -/
theorem continuousAt_periodSign {i j : atlas.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : atlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    ContinuousAt (fun t => periodSign t (ψ t)) r :=
  (continuousAt_const (y := periodSign r (ψ r))).congr
    ((lift_eventuallyEq hl hr).fun_comp fun v : Coord 3 => parity (v 2)).symm

/-- The lift with the sign changed along the third period. -/
def parityTwist {R : Set Torus} (L : SpinLift bundle R) : SpinLift bundle R where
  pieces := L.pieces
  isOpen_piece := L.isOpen_piece
  exists_piece := L.exists_piece
  lift p q x y := periodSign x y • L.lift p q x y
  liftsRotation p hp q hq x hx y hy e :=
    liftsRotation_periodSign (L.liftsRotation p hp q hq x hx y hy e) x y
  lift_comp p hp q hq o ho x hx y hy z hz hxy hyz := by
    rw [smul_mul_smul_comm, periodSign_mul hxy hyz,
      L.lift_comp p hp q hq o ho x hx y hy z hz hxy hyz]
  continuousOn_lift p hp q hq U ψ hl r hr :=
    (continuousAt_periodSign hl hr.1.1).continuousWithinAt.smul
      (L.continuousOn_lift p hp q hq U ψ hl r hr)

/-- A comparison of two lifts gives one of the changed lifts. -/
theorem isCompatible_parityTwist {R R' T : Set Torus} {L : SpinLift bundle R}
    {L' : SpinLift bundle R'} {τ : FrameZeroForm atlas} (h : L.IsCompatible L' T τ) :
    (parityTwist L).IsCompatible (parityTwist L') T τ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  refine ⟨fun p q x y => periodSign x y • u p q x y, ?_, ?_, ?_⟩
  · exact fun p hp q hq x hx y hy e hT =>
      liftsRotation_periodSign (hu1 p hp q hq x hx y hy e hT) x y
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
    show periodSign x' y' • _ * periodSign x x' • _ = periodSign y y' • _ * periodSign x y • _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, periodSign_mul e (e.symm.trans e''),
      periodSign_mul e' (e'.symm.trans e''),
      hu2 p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT]
  · exact fun p hp q hq U ψ hl r hr =>
      (continuousAt_periodSign hl hr.1.1).continuousWithinAt.smul (hu3 p hp q hq U ψ hl r hr)

/-- Changed twice, a lift is itself. -/
theorem parityTwist_parityTwist {R : Set Torus} (L : SpinLift bundle R) :
    parityTwist (parityTwist L) = L := by
  have h : (fun p q x y => periodSign x y • periodSign x y • L.lift p q x y) = L.lift := by
    funext p q x y
    rw [smul_smul, periodSign_sq, one_smul]
  cases L
  simp only [parityTwist] at h ⊢
  simp only [h]

/-- The changed lift has the same monodromy. -/
theorem isMarking_parityTwist {U w : Set Torus} {L : SpinLift bundle (U \ (∅ ∪ w))}
    (h : L.IsMarking U w) : (parityTwist L).IsMarking U w :=
  ⟨rfl, fun m hm => ⟨(h.2 m hm).1, fun N hN hmN hNU L' hc =>
    (h.2 m hm).2 N hN hmN hNU (parityTwist L')
      (by simpa [parityTwist_parityTwist] using isCompatible_parityTwist hc)⟩⟩

/-- The flat connection with the lift changed along the third period. -/
def flippedConnection : MarkedConnection atlas univ dualCircle where
  bundle := bundle
  form := 0
  isConnection := isConnection_zero
  spin := parityTwist circleLift
  isMarking := isMarking_parityTwist isMarking_circleLift

/-! ### The two marked connections -/

/-- The point at height `t` on a line off the integers of the second coordinate. -/
def heightLine (t : ℝ) : Coord 3 :=
  EuclideanSpace.single 1 (1 / 2 : ℝ) + EuclideanSpace.single 2 t

/-- The piece round a point of the line. -/
def linePiece (t : ℝ) : atlas.Index × Set (Coord 3) :=
  ((heightLine t : atlas.Index), Metric.ball (heightLine t) (1 / 2) ∩ offInteger 1)

/-- A point of the line lies in its piece. -/
theorem heightLine_mem (t : ℝ) : heightLine t ∈ (linePiece t).2 := by
  refine ⟨Metric.mem_ball_self (by norm_num), fun m e => ?_⟩
  simp [heightLine] at e
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

/-- Along the line the lift of the circle does not change. -/
theorem lift_linePiece (s t a b : ℝ) :
    circleLift.lift (linePiece s) (linePiece t) (heightLine a) (heightLine b) = 1 := by
  have hs : ∀ r, pieceSign (linePiece r) = fun _ => (1 : ℝ) := fun r => funext fun _ => by
    rw [pieceSign, if_pos]
    exact inter_subset_right
  have hf : frameJI (heightLine b) = frameJI (heightLine a) := by
    simp [frameJI, heightLine]
  show circleFrame _ _ * (circleFrame _ _)⁻¹ = 1
  rw [circleFrame, circleFrame, hs, hs, hf, one_smul, mul_inv_cancel₀ (frameJI_ne_zero _)]

/-- A rotation of the frames that fixes the connection is constant. -/
theorem exists_eq_const_of_carries {τ : FrameZeroForm atlas} (hb : bundle.IsBundleIso bundle τ)
    (hc : Carries τ (0 : FrameOneForm atlas) (0 : FrameOneForm atlas)) :
    ∃ R : End3, IsRotation R ∧ ∀ i, ∀ x ∈ atlas.domain i, τ i x = R := by
  have hsame : ∀ i (x : Coord 3), x ∈ atlas.domain i → τ i x = τ x x := fun i x hx => by
    have h := hb.2.2 i x x x ⟨hx, isFree_empty x⟩ ⟨self_mem_domain x, isFree_empty x⟩ rfl
    simpa [bundle, twist_zero] using h
  have hd : ∀ z, HasFDerivAt (fun y : Coord 3 => τ y y) (0 : Coord 3 →L[ℝ] End3) z := by
    intro z
    have hn := (atlas.isOpen_domain z).mem_nhds (self_mem_domain z)
    have h1 : DifferentiableAt ℝ (τ z) z :=
      ((hb.1 z).differentiableOn (by simp)).differentiableAt hn
    have h0 : fderiv ℝ (τ z) z = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
      have := hc z z (self_mem_domain z) μ
      rw [show (0 : FrameOneForm atlas) z z μ = 0 from rfl, zero_mul, mul_zero] at this
      simpa [pderiv, eq_comm] using this
    exact (h0 ▸ h1.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem hn fun y hy => (hsame z y hy).symm)
  refine ⟨τ (0 : Coord 3) 0, hb.2.1 _ _ (self_mem_domain _), fun i x hx => ?_⟩
  rw [hsame i x hx]
  exact is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).fderiv) x 0

/-- No isomorphism of marked connections joins the two. -/
theorem flippedConnection_not_isIso (τ : FrameZeroForm atlas) :
    ¬ circleConnection.IsIso flippedConnection τ := by
  rintro ⟨hb, hc, u, hu1, hu2, hu3⟩
  obtain ⟨R, hR, hτ⟩ := exists_eq_const_of_carries hb hc
  obtain ⟨g, hg⟩ := exists_lifts hR
  set f : ℝ → ℍ[ℝ] := fun t => u (linePiece t) (linePiece t) (heightLine t) (heightLine t) with hf
  have hp : ∀ t, linePiece t ∈ circleLift.pieces := fun t => Or.inl (Or.inl ⟨_, rfl⟩)
  have hT : ∀ s, ∀ x ∈ (linePiece s).2,
      atlas.chart (linePiece s).1 x ∈ (univ : Set Torus) \ (∅ ∪ dualCircle) :=
    fun s x hx => ((circleLift.isOpen_piece _ (hp s)).2 x hx).2
  have hval : ∀ t, f t = g ∨ f t = -g := fun t => by
    have h := hu1 _ (hp t) _ (hp t) _ (heightLine_mem t) _ (heightLine_mem t) rfl
      (hT t _ (heightLine_mem t))
    rw [hτ (linePiece t).1 _ (heightLine_mem t).1] at h
    refine eq_or_neg_of_lifts ?_ hg
    simpa [flippedConnection, circleConnection, bundle, twist_zero] using h
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have hh : Continuous heightLine := by
      have e : heightLine = fun t =>
          EuclideanSpace.single 1 (1 / 2 : ℝ) + t • EuclideanSpace.single 2 (1 : ℝ) :=
        funext fun t => coord_ext fun k => by fin_cases k <;> simp [heightLine]
      rw [e]
      fun_prop
    have hn : ∀ᶠ t in 𝓝 t₀, heightLine t ∈ (linePiece t₀).2 :=
      hh.continuousAt.eventually
        ((circleLift.isOpen_piece _ (hp t₀)).1.mem_nhds (heightLine_mem t₀))
    have hu := (hu3 _ (hp t₀) _ (hp t₀) _ id (isLift_id (linePiece t₀).1 (heightLine t₀)))
    have hx : heightLine t₀ ∈ atlas.domain (linePiece t₀).1 ∩ atlas.domain (heightLine t₀) :=
      ⟨self_mem_domain _, self_mem_domain _⟩
    refine ((hu.continuousAt (mem_of_superset (inter_mem
      (((atlas.isOpen_domain _).inter (atlas.isOpen_domain _)).mem_nhds hx)
      ((circleLift.isOpen_piece _ (hp t₀)).1.mem_nhds (heightLine_mem t₀)))
      fun x hx' => ⟨hx', hx'.2, hT t₀ x hx'.2⟩)).comp hh.continuousAt).congr ?_
    filter_upwards [hn] with t ht
    have h := hu2 _ (hp t₀) _ (hp t) _ (hp t₀) _ (hp t) _ ht _ (heightLine_mem t) _ ht _
      (heightLine_mem t) rfl rfl rfl (hT t₀ _ ht)
    change u (linePiece t) (linePiece t) (heightLine t) (heightLine t) *
      circleLift.lift (linePiece t₀) (linePiece t) (heightLine t) (heightLine t) =
      (periodSign (heightLine t) (heightLine t) •
        circleLift.lift (linePiece t₀) (linePiece t) (heightLine t) (heightLine t)) *
      u (linePiece t₀) (linePiece t₀) (heightLine t) (heightLine t) at h
    rw [lift_linePiece, periodSign_self, one_smul, one_mul, mul_one] at h
    exact h.symm
  have hone : f 1 = f 0 := isPreconnected_univ.constant_of_mapsTo (T := ({g, -g} : Set ℍ[ℝ]))
    (Set.toFinite _).isDiscrete hcont.continuousOn (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hv : heightLine 1 = heightLine 0 + EuclideanSpace.single 2 (1 : ℝ) := by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [heightLine]
  have he : atlas.chart (linePiece 0).1 (heightLine 0) =
      atlas.chart (linePiece 1).1 (heightLine 1) := by
    rw [hv]
    exact (Manifold.FlatTorus.proj_add_single_one _ _).symm
  have h := hu2 _ (hp 0) _ (hp 1) _ (hp 0) _ (hp 1) _ (heightLine_mem 0) _ (heightLine_mem 1) _
    (heightLine_mem 0) _ (heightLine_mem 1) he rfl he (hT 0 _ (heightLine_mem 0))
  change f 1 * circleLift.lift (linePiece 0) (linePiece 1) (heightLine 0) (heightLine 1) =
    (periodSign (heightLine 0) (heightLine 1) •
      circleLift.lift (linePiece 0) (linePiece 1) (heightLine 0) (heightLine 1)) * f 0 at h
  have hs : periodSign (heightLine 0) (heightLine 1) = -1 := by
    rw [periodSign, hv, add_sub_cancel_left]
    simp [parity]
  rw [lift_linePiece, hs, mul_one, neg_smul, one_smul, neg_one_mul, hone] at h
  have h2 : (2 : ℝ) • f 0 = 0 := (two_smul ℝ (f 0)).trans (eq_neg_iff_add_eq_zero.1 h)
  have h3 : f 0 = 0 := by simpa using h2
  have hg0 : g ≠ 0 := fun e => by simpa [e] using hg.1
  rcases hval 0 with e | e
  · exact hg0 (e ▸ h3)
  · exact hg0 (neg_eq_zero.1 (e ▸ h3))

/-- Two critical non-degenerate marked connections with odd circle on the three-torus: one
underlying connection, two classes. -/
theorem exists_pair :
    ∃ c c' : MarkedConnection atlas (univ : Set Torus) dualCircle,
      (c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin ∧
        IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) c.spin c.form) ∧
      (c'.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c'.spin ∧
        IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) c'.spin c'.form) ∧
      c.bundle = c'.bundle ∧ c.form = c'.form ∧ ∀ τ, ¬ c.IsIso c' τ :=
  ⟨circleConnection, flippedConnection, circleConnection_nondegenerate,
    ⟨zero_mem_criticalSet _, isNondegenerate_zero _⟩, rfl, rfl, flippedConnection_not_isIso⟩

end GaugeAnalysis.TwistedTorus

end
