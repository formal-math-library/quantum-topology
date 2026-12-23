/-
An instanton on the twisted four-torus counted modulo a group of classes.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedCobordism
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual

/-!
# A count in the enlarged gauge group

On the twisted four-torus the lift with the sign changed along the last period gives a second
marked connection with the same bundle and the same flat connection.  The winding of the last
coordinate modulo two identifies the two, and no isomorphism of determinant one does.  So with
that class in the group of the cobordism they are one point of the moduli space, counted with the
sign one, and this point is no class of the gauge group of determinant one.

## Main results

* `GaugeAnalysis.Excision.TwistedGroup.exists_isCounted_pair`: one counted point contains both.
* `GaugeAnalysis.Excision.TwistedGroup.not_exists_isTwistedIso_bot_pair`: no class modulo the trivial
  group contains both.
-/

noncomputable section

namespace GaugeAnalysis.Excision.TwistedGroup

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.EmptyModel
open InstantonWeb.FlatModel hiding twistedLift
open FarTopology.Excision FarTopology.Excision.FourTorus
open FarTopology.Excision.CircleModel (winding winding_eq exists_lift eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame (exists_lifts)
open FarTopology.Excision.TorusModel (windingClass)
open GaugeAnalysis.TwistedTorus (parity parity_intCast parity_add parity_sq)
open GaugeAnalysis.Excision.TwistedTorus
open _root_.Manifold.FlatTorus (proj proj_eq_proj_iff continuous_proj)

attribute [local instance] isEmpty_emptyLink

/-! ### The sign of the last period -/

/-- Lifts of one point differ by periods. -/
theorem int_sub {x y : Coord 4} (h : proj x = proj y) (k : Fin 4) : ∃ n : ℤ, (y - x) k = n := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h k
  exact ⟨n, by simpa using hn⟩

/-- The sign of a translation along the last period. -/
def periodSign (x y : Coord 4) : ℝ := parity ((y - x) 3)

/-- The sign multiplies along points over one point. -/
theorem periodSign_mul {x y z : Coord 4} (hxy : proj x = proj y) (hyz : proj y = proj z) :
    periodSign y z * periodSign x y = periodSign x z := by
  rw [periodSign, periodSign, periodSign, ← parity_add (int_sub hyz 3) (int_sub hxy 3)]
  congr 1
  simp

/-- A point has sign one with itself. -/
theorem periodSign_self (x : Coord 4) : periodSign x x = 1 := by
  simp [periodSign, parity]

/-- A scaling by a sign lies over the same rotation. -/
theorem liftsRotation_smul {q : ℍ[ℝ]} {h : End3} {c : ℝ} (hc : c * c = 1)
    (hq : LiftsRotation q h) : LiftsRotation (c • q) h := by
  rcases mul_self_eq_one_iff.1 hc with e | e
  · simpa [e] using hq
  · exact ⟨by simp [e, hq.1], fun v => by simpa [e] using hq.2 v⟩

/-- Along a change of charts the sign is locally constant. -/
theorem continuousAt_periodSign {i j : torusAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ContinuousAt (fun t => periodSign t (ψ t)) r := by
  obtain ⟨n, hn⟩ := eventually_translation hl hr
  refine (continuousAt_const (y := parity (n 3 : ℝ))).congr (hn.mono fun t ht => ?_)
  simp [periodSign, ht 3]

/-- The lift with the sign changed along the last period. -/
def parityTwist {R : Set Torus} (L : SpinLift twistedBundle R) : SpinLift twistedBundle R where
  pieces := L.pieces
  isOpen_piece := L.isOpen_piece
  exists_piece := L.exists_piece
  lift p q x y := periodSign x y • L.lift p q x y
  liftsRotation p hp q hq x hx y hy e :=
    liftsRotation_smul (parity_sq _) (L.liftsRotation p hp q hq x hx y hy e)
  lift_comp p hp q hq o ho x hx y hy z hz hxy hyz := by
    rw [smul_mul_smul_comm, periodSign_mul hxy hyz,
      L.lift_comp p hp q hq o ho x hx y hy z hz hxy hyz]
  continuousOn_lift p hp q hq U ψ hl r hr :=
    (continuousAt_periodSign hl hr.1.1).continuousWithinAt.smul
      (L.continuousOn_lift p hp q hq U ψ hl r hr)

/-- A comparison of two lifts gives one of the changed lifts. -/
theorem isCompatible_parityTwist {R R' T : Set Torus} {L : SpinLift twistedBundle R}
    {L' : SpinLift twistedBundle R'} {τ : FrameZeroForm torusAtlas}
    (h : L.IsCompatible L' T τ) : (parityTwist L).IsCompatible (parityTwist L') T τ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  refine ⟨fun p q x y => periodSign x y • u p q x y, ?_, ?_, ?_⟩
  · exact fun p hp q hq x hx y hy e hT =>
      liftsRotation_smul (parity_sq _) (hu1 p hp q hq x hx y hy e hT)
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
    show periodSign x' y' • _ * periodSign x x' • _ = periodSign y y' • _ * periodSign x y • _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, periodSign_mul e (e.symm.trans e''),
      periodSign_mul e' (e'.symm.trans e''),
      hu2 p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT]
  · exact fun p hp q hq U ψ hl r hr =>
      (continuousAt_periodSign hl hr.1.1).continuousWithinAt.smul (hu3 p hp q hq U ψ hl r hr)

/-- Changed twice, a lift is itself. -/
theorem parityTwist_parityTwist {R : Set Torus} (L : SpinLift twistedBundle R) :
    parityTwist (parityTwist L) = L := by
  have h : (fun p q x y => periodSign x y • periodSign x y • L.lift p q x y) = L.lift := by
    funext p q x y
    rw [smul_smul, show periodSign x y * periodSign x y = 1 from parity_sq _, one_smul]
  cases L
  simp only [parityTwist] at h ⊢
  simp only [h]

/-- The twisted connection with the lift changed along the last period. -/
def flippedConnection : MarkedConnection torusAtlas univ dualTorus where
  bundle := twistedBundle
  form := 0
  isConnection := twistedConnection.isConnection
  spin := parityTwist twistedLift
  isMarking := ⟨rfl, fun m hm => ⟨(isMarking_twistedLift.2 m hm).1, fun N hN hmN hNU L' hc =>
    (isMarking_twistedLift.2 m hm).2 N hN hmN hNU (parityTwist L')
      (by simpa [parityTwist_parityTwist] using isCompatible_parityTwist hc)⟩⟩

/-! ### No isomorphism of determinant one -/

/-- The point at height `t` on a line off the integers of the second coordinate. -/
def heightLine (t : ℝ) : Coord 4 :=
  EuclideanSpace.single 1 (1 / 2 : ℝ) + EuclideanSpace.single 3 t

/-- The piece round a point of the line. -/
def linePiece (t : ℝ) : torusAtlas.Index × Set (Coord 4) :=
  ((heightLine t : torusAtlas.Index), Metric.ball (heightLine t) (1 / 4) ∩ offSecond)

/-- A point of the line lies in its piece. -/
theorem heightLine_mem (t : ℝ) : heightLine t ∈ (linePiece t).2 := by
  refine ⟨Metric.mem_ball_self (by norm_num), fun m e => ?_⟩
  simp [heightLine] at e
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

/-- On the line the frames of the pieces are one. -/
theorem pieceFrame_linePiece (s a : ℝ) : pieceFrame (linePiece s).2 (heightLine a) = 1 := by
  rw [pieceFrame, if_pos (show (linePiece s).2 ⊆ offSecond from inter_subset_right)]
  have h2 : ⌊(2 : ℝ)⁻¹⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
  simp [heightLine, powI, powJ, h2]

/-- Along the line the lift does not change. -/
theorem lift_linePiece (s t a b : ℝ) :
    twistedLift.lift (linePiece s) (linePiece t) (heightLine a) (heightLine b) = 1 := by
  show pieceFrame _ _ * (pieceFrame _ _)⁻¹ = 1
  rw [pieceFrame_linePiece, pieceFrame_linePiece, inv_one, mul_one]

/-- A rotation of the frames that fixes the connection is constant. -/
theorem exists_eq_const_of_carries {τ : FrameZeroForm torusAtlas}
    (hb : twistedBundle.IsBundleIso twistedBundle τ)
    (hc : Carries τ (0 : FrameOneForm torusAtlas) (0 : FrameOneForm torusAtlas)) :
    ∃ R : End3, IsRotation R ∧ ∀ i, ∀ x ∈ torusAtlas.domain i, τ i x = R := by
  have self : ∀ x : Coord 4, x ∈ torusAtlas.domain x := fun x => Metric.mem_ball_self (by norm_num)
  have hsame : ∀ i (x : Coord 4), x ∈ torusAtlas.domain i → τ i x = τ x x := fun i x hx => by
    have h := hb.2.2 i x x x ⟨hx, isFree_empty x⟩ ⟨self x, isFree_empty x⟩ rfl
    simpa [twistedBundle, frameTurn, turn_mul_self] using h
  have hd : ∀ z, HasFDerivAt (fun y : Coord 4 => τ y y) (0 : Coord 4 →L[ℝ] End3) z := by
    intro z
    have hn := (torusAtlas.isOpen_domain z).mem_nhds (self z)
    have h1 : DifferentiableAt ℝ (τ z) z :=
      ((hb.1 z).differentiableOn (by simp)).differentiableAt hn
    have h0 : fderiv ℝ (τ z) z = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun μ => ?_)
      have := hc z z (self z) μ
      rw [show (0 : FrameOneForm torusAtlas) z z μ = 0 from rfl, zero_mul, mul_zero] at this
      simpa [pderiv, eq_comm] using this
    exact (h0 ▸ h1.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem hn fun y hy => (hsame z y hy).symm)
  refine ⟨τ (0 : Coord 4) 0, hb.2.1 _ _ (self _), fun i x hx => ?_⟩
  rw [hsame i x hx]
  exact is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).fderiv) x 0

/-- No isomorphism of marked connections joins the two. -/
theorem flippedConnection_not_isIso (τ : FrameZeroForm torusAtlas) :
    ¬ twistedConnection.IsIso flippedConnection τ := by
  rintro ⟨hb, hc, u, hu1, hu2, hu3⟩
  obtain ⟨R, hR, hτ⟩ := exists_eq_const_of_carries hb hc
  obtain ⟨g, hg⟩ := exists_lifts hR
  let f : ℝ → ℍ[ℝ] := fun t => u (linePiece t) (linePiece t) (heightLine t) (heightLine t)
  have hp : ∀ t, linePiece t ∈ twistedLift.pieces := fun t => Or.inl ⟨_, rfl⟩
  have hT : ∀ s, ∀ x ∈ (linePiece s).2,
      torusAtlas.chart (linePiece s).1 x ∈ (univ : Set Torus) \ (∅ ∪ dualTorus) :=
    fun s x hx => ((twistedLift.isOpen_piece _ (hp s)).2 x hx).2
  have hval : ∀ t, f t = g ∨ f t = -g := fun t => by
    have h := hu1 _ (hp t) _ (hp t) _ (heightLine_mem t) _ (heightLine_mem t) rfl
      (hT t _ (heightLine_mem t))
    rw [hτ (linePiece t).1 _ (heightLine_mem t).1,
      show flippedConnection.bundle.transition (linePiece t).1 (linePiece t).1 (heightLine t)
        (heightLine t) = 1 from turn_mul_self _ _, one_mul] at h
    exact eq_or_neg_of_lifts h hg
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have hh : Continuous heightLine := by
      have e : heightLine = fun t =>
          EuclideanSpace.single 1 (1 / 2 : ℝ) + t • EuclideanSpace.single 3 (1 : ℝ) :=
        funext fun t => coord_ext fun k => by fin_cases k <;> simp [heightLine]
      rw [e]
      fun_prop
    have hO := (twistedLift.isOpen_piece _ (hp t₀)).1.mem_nhds (heightLine_mem t₀)
    have hn : ∀ᶠ t in 𝓝 t₀, heightLine t ∈ (linePiece t₀).2 := hh.continuousAt.eventually hO
    have hu := hu3 _ (hp t₀) _ (hp t₀) _ id ⟨torusAtlas.isOpen_domain (linePiece t₀).1,
      subset_rfl, fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩
    refine ((hu.continuousAt (mem_of_superset hO
      fun x hx' => ⟨⟨hx'.1, hx'⟩, hx', hT t₀ x hx'⟩)).comp hh.continuousAt).congr ?_
    filter_upwards [hn] with t ht
    have h := hu2 _ (hp t₀) _ (hp t) _ (hp t₀) _ (hp t) _ ht _ (heightLine_mem t) _ ht _
      (heightLine_mem t) rfl rfl rfl (hT t₀ _ ht)
    change u (linePiece t) (linePiece t) (heightLine t) (heightLine t) *
      twistedLift.lift (linePiece t₀) (linePiece t) (heightLine t) (heightLine t) =
      (periodSign (heightLine t) (heightLine t) •
        twistedLift.lift (linePiece t₀) (linePiece t) (heightLine t) (heightLine t)) *
      u (linePiece t₀) (linePiece t₀) (heightLine t) (heightLine t) at h
    rw [lift_linePiece, periodSign_self, one_smul, one_mul, mul_one] at h
    exact h.symm
  have hone : f 1 = f 0 := isPreconnected_univ.constant_of_mapsTo (T := ({g, -g} : Set ℍ[ℝ]))
    (Set.toFinite _).isDiscrete hcont.continuousOn (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hv : heightLine 1 = heightLine 0 + EuclideanSpace.single 3 (1 : ℝ) := by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [heightLine]
  have he : torusAtlas.chart (linePiece 0).1 (heightLine 0) =
      torusAtlas.chart (linePiece 1).1 (heightLine 1) := by
    rw [hv]
    exact (Manifold.FlatTorus.proj_add_single_one _ _).symm
  have h := hu2 _ (hp 0) _ (hp 1) _ (hp 0) _ (hp 1) _ (heightLine_mem 0) _ (heightLine_mem 1) _
    (heightLine_mem 0) _ (heightLine_mem 1) he rfl he (hT 0 _ (heightLine_mem 0))
  change f 1 * twistedLift.lift (linePiece 0) (linePiece 1) (heightLine 0) (heightLine 1) =
    (periodSign (heightLine 0) (heightLine 1) •
      twistedLift.lift (linePiece 0) (linePiece 1) (heightLine 0) (heightLine 1)) * f 0 at h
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

/-- The two-torus is closed. -/
theorem isClosed_dualTorus : IsClosed dualTorus := by
  have h : dualTorus = {m : Torus | m 0 = 0 ∧ m 1 = 0} := by
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨a, ha⟩, b, hb⟩ : (∃ a : ℤ, x 0 = a) ∧ ∃ b : ℤ, x 1 = b := by
        simpa [offFirst, offSecond] using hx
      exact ⟨(AddCircle.coe_eq_zero_iff 1).2 ⟨a, by simp [ha]⟩,
        (AddCircle.coe_eq_zero_iff 1).2 ⟨b, by simp [hb]⟩⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨x, rfl⟩ : ∃ x, proj x = m := ⟨_, Manifold.FlatTorus.proj_lift m⟩
      obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
      obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
      refine ⟨x, ⟨fun h => h a ?_, fun h => h b ?_⟩, rfl⟩
      exacts [by simpa using ha.symm, by simpa using hb.symm]
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Modulo the trivial group an isomorphism has determinant one. -/
theorem isIso_of_isTwistedIso_bot {c c' : MarkedConnection torusAtlas univ dualTorus}
    {τ : FrameZeroForm torusAtlas}
    (h : IsTwistedIso (⊥ : AddSubgroup (signClasses Torus)) c c' τ) : c.IsIso c' τ := by
  obtain ⟨hb, hc, s, hs, ho⟩ := h
  obtain rfl := AddSubgroup.mem_bot.1 hs
  exact ⟨hb, hc, (ho _ (isOpen_univ.sdiff (isClosed_empty.union isClosed_dualTorus)) subset_rfl).2
    fun _ _ _ => rfl⟩

/-- No class modulo the trivial group contains both connections. -/
theorem not_exists_isTwistedIso_bot_pair :
    ¬ ∃ c : MarkedConnection torusAtlas univ dualTorus,
      (∃ τ, IsTwistedIso (⊥ : AddSubgroup (signClasses Torus)) c twistedConnection τ) ∧
        ∃ τ, IsTwistedIso (⊥ : AddSubgroup (signClasses Torus)) c flippedConnection τ :=
  fun ⟨_, ⟨_, h⟩, _, h'⟩ => flippedConnection_not_isIso _
    (BifoldConnection.isIso_trans
      (BifoldConnection.isIso_symm (isIso_of_isTwistedIso_bot h)) (isIso_of_isTwistedIso_bot h'))

/-! ### The class of the last coordinate -/

/-- The angle of the last coordinate of a point of the torus. -/
def lastAngle : C(Torus, Circle) :=
  ⟨fun m => AddCircle.toCircle (T := (1 : ℝ)) (m 3),
    AddCircle.continuous_toCircle.comp (continuous_apply 3)⟩

/-- The class of its winding modulo two. -/
def lastClass : signClasses Torus := windingClass lastAngle

/-- In the charts the angle is the exponential of the coordinate. -/
theorem lastAngle_proj (x : Coord 4) : lastAngle (proj x) = Circle.exp (2 * Real.pi * x 3) := by
  show AddCircle.toCircle ((x 3 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- Along a loop covered by a path the class is the parity of the change of the last
coordinate. -/
theorem lastClass_eq {m : Torus} (γ : Path m m) {x y : Coord 4} (P : Path x y)
    (hP : ∀ t, proj (P t) = γ t) {n : ℤ} (hn : (y - x) 3 = n) :
    lastClass.1 m γ = (n : ZMod 2) := by
  show (winding (γ.map lastAngle.continuous) : ZMod 2) = _
  refine congrArg Int.cast (winding_eq ⟨2 * Real.pi * x 3, 2 * Real.pi * y 3,
    P.map (f := fun z : Coord 4 => 2 * Real.pi * z 3) (by fun_prop), fun t => ?_, ?_⟩)
  · show Circle.exp (2 * Real.pi * P t 3) = lastAngle (γ t)
    rw [← hP, lastAngle_proj]
  · rw [← hn]
    simp
    ring

/-- A loop is covered by a path of space. -/
theorem exists_path_lift {m : Torus} (γ : Path m m) :
    ∃ (x y : Coord 4) (P : Path x y), ∀ t, proj (P t) = γ t := by
  let ang : Fin 4 → C(Torus, Circle) := fun k => ⟨fun m => AddCircle.toCircle (T := (1 : ℝ)) (m k),
    AddCircle.continuous_toCircle.comp (continuous_apply k)⟩
  choose a ha using fun k => Circle.exp_surjective (ang k m)
  choose b Γ hb hΓ using fun k => exists_lift (γ.map (ang k).continuous) (a k) (ha k)
  refine ⟨_, _, ⟨⟨fun t => WithLp.toLp 2 fun k => Γ k t / (2 * Real.pi),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ((Γ k).continuous.div_const _))⟩,
    rfl, rfl⟩, fun t => ?_⟩
  refine funext fun k => AddCircle.injective_toCircle one_ne_zero ?_
  refine Eq.trans ?_ (hΓ k t)
  show AddCircle.toCircle ((Γ k t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]
  congr 1
  field_simp

/-- The periods. -/
def IsPeriod (v : Coord 4) : Prop := ∀ k, ∃ n : ℤ, v k = n

/-- A translation by periods does not move the point below. -/
theorem proj_add_period {v : Coord 4} (hv : IsPeriod v) (x : Coord 4) : proj (x + v) = proj x :=
  (proj_eq_proj_iff.2 fun k => by simpa using hv k).symm

/-- The points joined to a translate of `x` over a set. -/
def reaches (N : Set Torus) (x z : Coord 4) : Prop :=
  ∃ v, IsPeriod v ∧ JoinedIn (proj ⁻¹' N) z (x + v)

/-- A translation by periods carries joined points over a set to joined points. -/
theorem joinedIn_add {N : Set Torus} {x y v : Coord 4} (hv : IsPeriod v)
    (h : JoinedIn (proj ⁻¹' N) x y) : JoinedIn (proj ⁻¹' N) (x + v) (y + v) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P.map (f := fun z => z + v) (by fun_prop), fun t => ?_⟩
  show proj (P t + v) ∈ N
  rw [proj_add_period hv]
  exact hP t

/-- Translating by periods does not change what reaches a point. -/
theorem reaches_add {N : Set Torus} {x z w : Coord 4} (hw : IsPeriod w) :
    reaches N (x + w) z ↔ reaches N x z := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨w + v, fun k => ?_, by rwa [← add_assoc]⟩
    obtain ⟨a, ha⟩ := hw k
    obtain ⟨b, hb⟩ := hv k
    exact ⟨a + b, by simp [ha, hb]⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v - w, fun k => ?_, by rwa [add_assoc, add_sub_cancel]⟩
    obtain ⟨a, ha⟩ := hw k
    obtain ⟨b, hb⟩ := hv k
    exact ⟨b - a, by simp [ha, hb]⟩

open Classical in
/-- A sign over a set that changes with the last period. -/
def componentParity (N : Set Torus) (x : Coord 4) : ℝ :=
  if h : reaches N x (Classical.epsilon (reaches N x)) then parity (h.choose 3) else 1

/-- The sign is plus or minus one. -/
theorem componentParity_sq (N : Set Torus) (x : Coord 4) :
    componentParity N x * componentParity N x = 1 := by
  unfold componentParity
  split_ifs
  exacts [parity_sq _, one_mul 1]

/-- Where the class vanishes, every translation that reaches a point has the same parity. -/
theorem componentParity_eq {N : Set Torus} (hN : VanishesOn lastClass N) {x v : Coord 4}
    (hv : IsPeriod v)
    (h : JoinedIn (proj ⁻¹' N) (Classical.epsilon (reaches N x)) (x + v)) :
    componentParity N x = parity (v 3) := by
  have hr : reaches N x (Classical.epsilon (reaches N x)) := ⟨v, hv, h⟩
  rw [componentParity, dif_pos hr]
  obtain ⟨hw, hj⟩ := hr.choose_spec
  obtain ⟨P, hP⟩ := hj.symm.trans h
  obtain ⟨a, ha⟩ := hw 3
  obtain ⟨b, hb⟩ := hv 3
  have h0 := hN _ ((P.map continuous_proj).cast (proj_add_period hw x).symm
    (proj_add_period hv x).symm) (by
      rintro _ ⟨t, rfl⟩
      exact hP t)
  rw [lastClass_eq _ P (fun t => rfl) (n := b - a) (by simp [ha, hb]),
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have he : Even (b - a) := even_iff_two_dvd.2 h0
  rw [ha, hb, parity_intCast, parity_intCast, show b = a + (b - a) by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), he.neg_one_zpow, mul_one]

/-- The chosen point reaches. -/
theorem epsilon_reaches {N : Set Torus} {x : Coord 4} (hx : proj x ∈ N) :
    reaches N x (Classical.epsilon (reaches N x)) :=
  Classical.epsilon_spec (p := reaches N x) ⟨x, 0, fun k => ⟨0, by simp⟩, by
    rw [add_zero]; exact JoinedIn.refl hx⟩

/-- The sign changes with the last period. -/
theorem componentParity_add {N : Set Torus} (hN : VanishesOn lastClass N) {x w : Coord 4}
    (hx : proj x ∈ N) (hw : IsPeriod w) :
    componentParity N (x + w) = parity (w 3) * componentParity N x := by
  have hxw : proj (x + w) ∈ N := by rwa [proj_add_period hw]
  have e : reaches N (x + w) = reaches N x := funext fun z => propext (reaches_add hw)
  obtain ⟨v, hv, h⟩ := epsilon_reaches hxw
  have hwv : IsPeriod (w + v) := fun k => by
    obtain ⟨a, ha⟩ := hw k
    obtain ⟨b, hb⟩ := hv k
    exact ⟨a + b, by simp [ha, hb]⟩
  have h' := h
  rw [e, add_assoc] at h'
  rw [componentParity_eq hN hv h, componentParity_eq hN hwv h', PiLp.add_apply,
    parity_add (hw 3) (hv 3), ← mul_assoc, parity_sq, one_mul]

/-- Where the class vanishes the sign is locally constant. -/
theorem eventually_componentParity_eq {N : Set Torus} (hNo : IsOpen N)
    (hN : VanishesOn lastClass N) {x : Coord 4} (hx : proj x ∈ N) :
    ∀ᶠ y in 𝓝 x, componentParity N y = componentParity N x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hNo.preimage continuous_proj) x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hj : JoinedIn (proj ⁻¹' N) x y :=
    (((convex_ball x ε).isPathConnected ⟨x, Metric.mem_ball_self hε⟩).joinedIn x
      (Metric.mem_ball_self hε) y hy).mono hball
  have e : reaches N y = reaches N x := funext fun z => propext
    ⟨fun ⟨v, hv, hz⟩ => ⟨v, hv, hz.trans (joinedIn_add hv hj.symm)⟩,
      fun ⟨v, hv, hz⟩ => ⟨v, hv, hz.trans (joinedIn_add hv hj)⟩⟩
  obtain ⟨v, hv, h⟩ := epsilon_reaches hx
  have h' : JoinedIn (proj ⁻¹' N) (Classical.epsilon (reaches N y)) (y + v) := by
    rw [e]
    exact h.trans (joinedIn_add hv hj)
  rw [componentParity_eq hN hv h, componentParity_eq hN hv h']

/-- Where the class vanishes, the identity lifts between the two lifts. -/
theorem isCompatible_of_vanishesOn {N : Set Torus} (hNo : IsOpen N)
    (hN : VanishesOn lastClass N) :
    twistedLift.IsCompatible (parityTwist twistedLift) N fun _ _ => 1 := by
  refine ⟨fun p q x y => componentParity N y • twistedLift.lift p q x y, ?_, ?_, ?_⟩
  · intro p hp q hq x hx y hy e hT
    rw [mul_one]
    exact liftsRotation_smul (componentParity_sq N y)
      (twistedLift.liftsRotation p hp q hq x hx y hy e)
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
    have eyy : proj y = proj y' := e'.symm.trans e''
    have hyN : proj y ∈ N := by
      rw [← show proj x = proj y from e']
      exact hT
    have hf : componentParity N y' = periodSign y y' * componentParity N y := by
      conv_lhs => rw [← add_sub_cancel y y']
      exact componentParity_add hN hyN (int_sub eyy)
    show componentParity N y' • twistedLift.lift p' q' x' y' * twistedLift.lift p p' x x' =
      periodSign y y' • twistedLift.lift q q' y y' *
        componentParity N y • twistedLift.lift p q x y
    rw [smul_mul_assoc, smul_mul_smul_comm, hf,
      twistedLift.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      twistedLift.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' eyy]
  · intro p hp q hq U ψ hl r hr
    have hψ : proj (ψ r) ∈ N := by
      rw [show proj (ψ r) = proj r from hl.2.2.2.2 r hr.1.1]
      exact hr.2.2
    have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr.1.1)
    have h1 : ContinuousAt (fun t => componentParity N (ψ t)) r :=
      (continuousAt_const (y := componentParity N (ψ r))).congr
        ((hc.eventually (eventually_componentParity_eq hNo hN hψ)).mono fun _ h => h.symm)
    exact h1.continuousWithinAt.smul ((twistedLift.continuousOn_lift p hp q hq U ψ hl r
      ⟨hr.1, hr.2.1⟩).mono fun t ht => ⟨ht.1, ht.2.1⟩)

/-- If the identity lifts between the two lifts over a set off the two-torus, the last coordinate
winds evenly along its loops. -/
theorem vanishesOn_of_isCompatible {N : Set Torus} (hN : N ⊆ univ \ (∅ ∪ dualTorus))
    (h : twistedLift.IsCompatible (parityTwist twistedLift) N fun _ _ => 1) :
    VanishesOn lastClass N := by
  intro m γ hγ
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  obtain ⟨x, y, P, hP⟩ := exists_path_lift γ
  have hxy : proj x = proj y :=
    calc proj x = proj (P 0) := by rw [P.source]
      _ = γ 0 := hP 0
      _ = γ 1 := γ.source.trans γ.target.symm
      _ = proj (P 1) := (hP 1).symm
      _ = proj y := by rw [P.target]
  obtain ⟨n, hn⟩ := int_sub hxy 3
  rw [lastClass_eq γ P hP hn]
  have piece : ∀ t, ∃ p ∈ twistedLift.pieces, P t ∈ p.2 := fun t => by
    have hmem := hN (hγ ⟨t, rfl⟩)
    rw [← hP t] at hmem
    by_cases h1 : P t ∈ offSecond
    · exact ⟨_, Or.inl ⟨P t, rfl⟩, Metric.mem_ball_self (by norm_num), h1⟩
    · by_cases h0 : P t ∈ offFirst
      · exact ⟨_, Or.inr ⟨P t, rfl⟩, Metric.mem_ball_self (by norm_num), h0⟩
      · exact absurd (Or.inr ⟨_, ⟨h0, h1⟩, rfl⟩) hmem.2
  choose pc hpc hmem using piece
  let g : unitInterval → ℍ[ℝ] := fun t => u (pc t) (pc t) (P t) (P t)
  have hN' : ∀ t (p : torusAtlas.Index × Set (Coord 4)), torusAtlas.chart p.1 (P t) ∈ N :=
    fun t p => by
      show proj (P t) ∈ N
      rw [hP]
      exact hγ ⟨t, rfl⟩
  have hval : ∀ t, g t = 1 ∨ g t = -1 := fun t => by
    have h1 := hu1 _ (hpc t) _ (hpc t) _ (hmem t) _ (hmem t) rfl (hN' t _)
    rw [show twistedBundle.transition (pc t).1 (pc t).1 (P t) (P t) = 1 from turn_mul_self _ _,
      one_mul] at h1
    exact eq_or_neg_of_lifts h1 liftsRotation_one
  have hscal : ∀ t (q : ℍ[ℝ]), g t * q = q * g t := fun t q => by
    rcases hval t with e | e <;> simp [e]
  have hlift : ∀ (p q : torusAtlas.Index × Set (Coord 4)) (a b : Coord 4),
      twistedLift.lift p q a b ≠ 0 := fun p q a b =>
    mul_ne_zero (pieceFrame_ne_zero q.2 b) (inv_ne_zero (pieceFrame_ne_zero p.2 a))
  have hsame : ∀ t, ∀ p ∈ twistedLift.pieces, P t ∈ p.2 → u p p (P t) (P t) = g t := by
    intro t p hp hz
    have h2 := hu2 _ (hpc t) p hp _ (hpc t) p hp _ (hmem t) _ hz _ (hmem t) _ hz rfl rfl rfl
      (hN' t _)
    change u p p (P t) (P t) * _ = periodSign (P t) (P t) • _ * g t at h2
    rw [periodSign_self, one_smul, ← hscal] at h2
    exact mul_right_cancel₀ (hlift _ _ _ _) h2
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have hn0 := (twistedLift.isOpen_piece _ (hpc t₀)).1.mem_nhds (hmem t₀)
    have hd := ((twistedLift.isOpen_piece _ (hpc t₀)).2 _ (hmem t₀)).1.1
    have hu := hu3 _ (hpc t₀) _ (hpc t₀) _ id ⟨torusAtlas.isOpen_domain (pc t₀).1, subset_rfl,
      fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩
    have hcw := (hu (P t₀) ⟨⟨hd, hmem t₀⟩, hmem t₀, hN' t₀ _⟩)
    have hmaps : ∀ᶠ t in 𝓝 t₀, P t ∈ (pc t₀).2 := P.continuous.continuousAt.eventually hn0
    refine ((hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨P.continuous.continuousAt,
      hmaps.mono fun t ht => ⟨⟨((twistedLift.isOpen_piece _ (hpc t₀)).2 _ ht).1.1, ht⟩, ht,
        hN' t _⟩⟩)).congr' ?_)
    filter_upwards [hmaps] with t ht
    exact hsame t _ (hpc t₀) ht
  have hone : g 1 = g 0 := isPreconnected_univ.constant_of_mapsTo (T := ({1, -1} : Set ℍ[ℝ]))
    (Set.toFinite _).isDiscrete hg.continuousOn (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hP01 : torusAtlas.chart (pc 0).1 (P 0) = torusAtlas.chart (pc 1).1 (P 1) := by
    show proj (P 0) = proj (P 1)
    rw [hP, hP, γ.source, γ.target]
  have h2 := hu2 _ (hpc 0) _ (hpc 1) _ (hpc 0) _ (hpc 1) _ (hmem 0) _ (hmem 1) _ (hmem 0) _
    (hmem 1) hP01 rfl hP01 (hN' 0 _)
  change g 1 * _ = periodSign (P 0) (P 1) • _ * g 0 at h2
  have hs : periodSign (P 0) (P 1) = (-1 : ℝ) ^ n := by
    rw [periodSign, P.source, P.target, hn, parity_intCast]
  rcases Int.even_or_odd n with he | ho
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.1 he
  · exfalso
    rw [hs, ho.neg_one_zpow, hscal, hone, smul_mul_assoc, neg_smul, one_smul] at h2
    have h3 : (2 : ℝ) • (twistedLift.lift (pc 0) (pc 1) (P 0) (P 1) * g 0) = 0 :=
      (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h2)
    simp only [smul_eq_zero, OfNat.ofNat_ne_zero, false_or, mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact hlift _ _ _ _ h3
    · rcases hval 0 with e | e <;> simp [e] at h3

/-- The class of the last coordinate identifies the two marked connections. -/
theorem isTwistedIso_flipped :
    IsTwistedIso (⊤ : AddSubgroup (signClasses Torus)) twistedConnection flippedConnection
      fun _ _ => 1 := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_one, fun i j x y _ _ _ => ?_⟩,
    fun i x _ μ => ?_, lastClass, AddSubgroup.mem_top _, fun N hNo hN =>
      ⟨vanishesOn_of_isCompatible hN, isCompatible_of_vanishesOn hNo⟩⟩
  · exact (mul_one _).trans (one_mul _).symm
  · show (0 : End3) * 1 = 1 * 0 - pderiv μ (fun _ => (1 : End3)) x
    simp [pderiv]

/-- The identity identifies a connection with itself in every enlarged group. -/
theorem isTwistedIso_refl (φ : AddSubgroup (signClasses Torus)) :
    IsTwistedIso φ twistedConnection twistedConnection fun _ _ => 1 :=
  ⟨BifoldConnection.isBundleIso_refl _, BifoldConnection.carries_refl _, 0, zero_mem _,
    fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ => BifoldConnection.isCompatible_refl _⟩⟩

/-! ### The count -/

/-- The twisted four-torus as a cobordism without ends, with all classes in its group. -/
abbrev fullCobordism : CobordismData baseTwisted baseTwisted noEnd noEnd (∅ : Set Torus)
    dualTorus (⊤ : AddSubgroup (signClasses Torus)) where
  atlas := torusAtlas
  isConical := torusCobordism.isConical
  isOriented := torusCobordism.isOriented
  isConvex := torusCobordism.isConvex
  metric := torusMetric
  leftEnd := emptyEnd _ ⟨_, .inl rfl⟩
  rightEnd := emptyEnd _ ⟨_, .inr rfl⟩
  isEndPair := torusCobordism.isEndPair
  isSurface := twistedCobordism.isSurface
  meetsInCurves := ⟨fun _ _ y => (no_point y).elim, fun _ _ y => (no_point y).elim⟩
  classes_left _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  surjective_left _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  classes_right _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  surjective_right _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  leftTerm := emptyTerm
  rightTerm := emptyTerm
  isInvariant_left := torusCobordism.isInvariant_left
  isInvariant_right := torusCobordism.isInvariant_right
  complexField := torusField
  hasField_left i := i.elim
  hasField_right i := i.elim

/-- The group of classes does not enter the deformed operators. -/
theorem deformed_full (α β : MarkedConnection _ _ _) (s : Torus → ℝ) :
    fullCobordism.deformed α β twistedConnection s =
      twistedCobordism.deformed α β twistedConnection s := by
  have e : fullCobordism.linearised α β twistedConnection =
      twistedCobordism.linearised α β twistedConnection := rfl
  funext u
  simp only [CobordismData.deformed, e]

/-- The instanton has the sign one in the larger group as well. -/
theorem isInstantonSign_full (p q : baseTwisted.OrientedPoint) :
    fullCobordism.IsInstantonSign twistedConnection p q 1 := by
  have h := isInstantonSign_twisted p q
  unfold CobordismData.IsInstantonSign at h ⊢
  simp only [deformed_full]
  exact h

/-- One counted point, of sign one, contains both connections. -/
theorem exists_isCounted_pair (p q : baseTwisted.OrientedPoint) :
    ∃ O, fullCobordism.IsCounted p O q 1 ∧ twistedConnection ∈ O ∧ flippedConnection ∈ O :=
  ⟨_, ⟨twistedConnection, isInstanton_twisted p.connection q.connection,
      hasIndex_twisted p.connection q.connection, rfl, isInstantonSign_full p q⟩,
    ⟨(isInstanton_twisted p.connection q.connection).1, _, isTwistedIso_refl _⟩,
    ⟨⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩,
      _, isTwistedIso_flipped⟩⟩

end GaugeAnalysis.Excision.TwistedGroup

end
