/-
The classes of the boundary arcs of a disc count its meetings with the rays of a field.
-/
import Canon.Lemmas.KnotContact.DualField.Argument
import Canon.Lemmas.KnotContact.DualField.LocalCrossing
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Official

/-!
# Boundary arcs and meetings with rays

Quaternion frames `Q` over three-space, with the first vector opposite to a field `w`, and frames of
a disc over its covectors differ by a quaternion whose complex part vanishes where the disc meets
the rays of `w`.  If `w` points against the knot, then the complex part turns along each boundary
arc as often as the three classes of the arc say together, where the framed chords are adapted to
`Q`.

## Main definitions

* `KnotContact.LinkCoordinates.IsFrameLog S Q L`: `L` is a doubly periodic logarithm over the torus.
* `KnotContact.LinkCoordinates.FramedChord.IsAdapted`: framed chords along which the complex part
  turns as their coordinates tell.

## Main results

* `KnotContact.ConeDisc.exists_sum_classes_eq`
-/

open Complex Filter Metric Quaternion Set Topology
open scoped ContDiff Quaternion Real RealInnerProductSpace

noncomputable section

namespace KnotContact

theorem complexPart_star_halfTurn_mul (φ : ℝ) (q : ℍ[ℝ]) :
    complexPart (star (halfTurn φ : ℍ[ℝ]) * q) = exp (-((φ : ℂ) / 2 * I)) * complexPart q := by
  have e : exp (-((φ : ℂ) / 2 * I)) = ⟨Real.cos (φ / 2), -Real.sin (φ / 2)⟩ := by
    rw [show -((φ : ℂ) / 2 * I) = ((-(φ / 2) : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [exp_ofReal_mul_I_im, Real.sin_neg]
  have key : ∀ r : ℍ[ℝ], r.re = Real.cos (φ / 2) → r.imI = Real.sin (φ / 2) → r.imJ = 0 →
      r.imK = 0 → complexPart (star r * q) =
        (⟨Real.cos (φ / 2), -Real.sin (φ / 2)⟩ : ℂ) * complexPart q := by
    intro r h₀ h₁ h₂ h₃
    apply Complex.ext <;> simp [complexPart, h₀, h₁, h₂, h₃]
  rw [e]
  exact key _ rfl rfl rfl rfl

theorem norm_complexPart_le (q : ℍ[ℝ]) : ‖complexPart q‖ ≤ ‖q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    normSq_apply]
  simp only [complexPart]
  nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]

/-- A continuous map is uniformly continuous near a compact set. -/
theorem tendsto_dist_comp {X Y α : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : Continuous f) {C : Set X} (hC : IsCompact C) {F : Filter α} {a b : α → X}
    (hb : ∀ᶠ z in F, b z ∈ C) (h : Tendsto (fun z => dist (a z) (b z)) F (𝓝 0)) :
    Tendsto (fun z => dist (f (a z)) (f (b z))) F (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun z => hr.trans_le dist_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, H⟩ := Metric.mem_uniformity_dist.1 (hC.uniformContinuousAt_of_continuousAt f
    (fun x _ => hf.continuousAt) (Metric.dist_mem_uniformity hε))
  filter_upwards [hb, h.eventually (gt_mem_nhds hδ)] with z h1 h2
  rw [dist_comm]
  exact H (by rwa [dist_comm]) h1

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)

/-- The frames `Q` over space, relative to the frames of the torus, have the doubly periodic
logarithm `L`. -/
structure IsFrameLog (Q : Space → sphere (0 : ℍ[ℝ]) 1) (L : ℝ × ℝ → ℂ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous L
  /-- It is periodic along the knot. -/
  periodic_left : ∀ t : ℝ × ℝ, L (t.1 + 2 * π, t.2) = L t
  /-- It is periodic about the knot. -/
  periodic_right : ∀ t : ℝ × ℝ, L (t.1, t.2 + 2 * π) = L t
  /-- It is a logarithm. -/
  exp_eq : ∀ t, exp (L t) =
    exp ((t.1 + t.2 : ℝ) / 2 * I) * complexPart (star (S.frame t : ℍ[ℝ]) * Q (K 0 t.1))

/-- The logarithm at the point with the coordinates `v`. -/
def logAt (L : ℝ × ℝ → ℂ) (v : Fin 3 → ℝ) : ℂ := L (v 0, v 1) - (v 0 + v 1 + v 2 : ℝ) * I

variable {S} {Q : Space → sphere (0 : ℍ[ℝ]) 1} {L : ℝ × ℝ → ℂ}

theorem IsFrameLog.exp_logAt (hL : S.IsFrameLog Q L) (v : Fin 3 → ℝ) :
    exp (logAt L v) = complexPart (star (S.frameAt v : ℍ[ℝ]) * Q (K 0 (v 0))) := by
  have e : (S.frameAt v : ℍ[ℝ]) = S.frame (v 0, v 1) * halfTurn (v 0 + v 1 + 2 * v 2) := rfl
  rw [logAt, exp_sub, hL.exp_eq, e, star_mul, mul_assoc, complexPart_star_halfTurn_mul,
    div_eq_iff (exp_ne_zero _), mul_right_comm, ← exp_add]
  congr 2
  push_cast
  ring

theorem IsFrameLog.logAt_add_turns (hL : S.IsFrameLog Q L) (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    logAt L (v + turns n) = logAt L v - (n 0 + n 1 + n 2 : ℤ) * (2 * π * I) := by
  have h1 : ∀ (a b : ℝ) (n : ℤ), L (a + 2 * π * n, b) = L (a, b) := fun a b n => by
    have : Function.Periodic (fun s => L (s, b)) (2 * π) := fun s => hL.periodic_left (s, b)
    rw [mul_comm]
    exact this.int_mul n a
  have h2 : ∀ (a b : ℝ) (n : ℤ), L (a, b + 2 * π * n) = L (a, b) := fun a b n => by
    have : Function.Periodic (fun s => L (a, s)) (2 * π) := fun s => hL.periodic_right (a, s)
    rw [mul_comm]
    exact this.int_mul n b
  simp only [logAt, turns, Pi.add_apply, h1, h2]
  push_cast
  ring

/-- Along the framed chord the complex part turns from the value at the coordinates of the right end
to that at the coordinates of the left end. -/
def FramedChord.IsAdapted (e : S.FramedChord) (Q : Space → sphere (0 : ℍ[ℝ]) 1)
    (L : ℝ × ℝ → ℂ) : Prop :=
  ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 π) ∧
    (∀ t ∈ Icc 0 π, exp (ℓ t) = complexPart (star (e.frame : ℍ[ℝ]) * Q (e.curve t).1)) ∧
    ℓ 0 = logAt L e.right ∧ ℓ π = logAt L e.left

/-- Near an end of a disc the complex part is near that along the framed chord. -/
theorem FramedChord.tendsto_complexPart {e : S.FramedChord} {u : ℂ → Phase} {F : Filter ℂ}
    {θ : ℂ → ℝ} (hθ : ∀ᶠ z in F, θ z ∈ Icc 0 π)
    (hu : Tendsto (fun z => dist (unitCovector (u z)) (e.curve (θ z))) F (𝓝 0))
    {T : ℂ → sphere (0 : ℍ[ℝ]) 1} (hT : Tendsto T F (𝓝 e.frame)) (hQ : Continuous Q) {ℓ : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc 0 π))
    (h : ∀ t ∈ Icc 0 π, exp (ℓ t) = complexPart (star (e.frame : ℍ[ℝ]) * Q (e.curve t).1)) :
    Tendsto (fun z => complexPart (star (T z : ℍ[ℝ]) * Q (u z).1) / exp (ℓ (θ z))) F (𝓝 1) := by
  have h1 : Tendsto (fun z => dist (Q (u z).1) (Q (e.curve (θ z)).1)) F (𝓝 0) :=
    tendsto_dist_comp hQ (isCompact_Icc.image_of_continuousOn
      (continuous_fst.comp_continuousOn e.continuousOn)) (hθ.mono fun z hz => ⟨θ z, hz, rfl⟩)
      (squeeze_zero (fun z => dist_nonneg) (fun z => le_max_left _ _) hu)
  have h2 : Tendsto (fun z => dist (T z) e.frame) F (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hT
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hℓ.neg.cexp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (h2.add h1).mul_const M
  rw [add_zero, zero_mul] at h3
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ h3
  filter_upwards [hθ] with z hz
  have h4 : complexPart (star (T z : ℍ[ℝ]) * Q (u z).1) / exp (ℓ (θ z)) - 1 =
      complexPart (star (T z : ℍ[ℝ]) * Q (u z).1 -
        star (e.frame : ℍ[ℝ]) * Q (e.curve (θ z)).1) * exp (-ℓ (θ z)) := by
    have h5 := complexPartLM.map_sub (star (T z : ℍ[ℝ]) * Q (u z).1)
      (star (e.frame : ℍ[ℝ]) * Q (e.curve (θ z)).1)
    refine Eq.trans ?_ (congrArg (· * exp (-ℓ (θ z))) h5).symm
    have h6 : complexPartLM (star (e.frame : ℍ[ℝ]) * Q (e.curve (θ z)).1) = exp (ℓ (θ z)) :=
      (h _ hz).symm
    simp only [h6, sub_mul, ← exp_add, add_neg_cancel, exp_zero]
    rw [div_eq_mul_inv, ← exp_neg]
    rfl
  rw [h4, norm_mul]
  refine mul_le_mul ((norm_complexPart_le _).trans ?_) (hM _ hz) (norm_nonneg _)
    (add_nonneg dist_nonneg dist_nonneg)
  have h5 : star (T z : ℍ[ℝ]) * Q (u z).1 - star (e.frame : ℍ[ℝ]) * Q (e.curve (θ z)).1 =
      star ((T z : ℍ[ℝ]) - e.frame) * Q (u z).1 +
        star (e.frame : ℍ[ℝ]) * ((Q (u z).1 : ℍ[ℝ]) - Q (e.curve (θ z)).1) := by
    rw [star_sub]
    noncomm_ring
  rw [h5]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_star, norm_star, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    mul_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]

end LinkCoordinates

/-- How the map `u` meets the rays of the field `w` at `z`: positive if the derivative of the
difference keeps the orientation of the planes normal to `w`, negative if it reverses it. -/
def meeting (u : ℂ → Phase) (w : Space → Space) (z : ℂ) : ℝ :=
  ⟪w (u z).1, cross
    ((fderiv ℝ u z 1).2 - (‖(u z).2‖ / ‖w (u z).1‖) • fderiv ℝ w (u z).1 (fderiv ℝ u z 1).1)
    ((fderiv ℝ u z I).2 - (‖(u z).2‖ / ‖w (u z).1‖) • fderiv ℝ w (u z).1 (fderiv ℝ u z I).1)⟫

/-- A frame over a vector is the nearest frame to itself. -/
theorem nearestFrame_self {P : ℍ[ℝ]} {g : sphere (0 : ℍ[ℝ]) 1} (h : (adPair g).1 = P)
    (hP : P ≠ -P) : nearestFrame P g = g := by
  subst h
  refine ((eq_nearestFrame_iff hP).2 ?_).symm
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere, mul_one,
    Quaternion.coe_one]
  exact ⟨one_pos, rfl⟩

namespace ConeDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {S : LinkCoordinates K p}
  (D : ConeDisc K J) {Q : Space → sphere (0 : ℍ[ℝ]) 1} {L : ℝ × ℝ → ℂ} {w : Space → Space}

/-- **The classes count the meetings with rays.** -/
theorem exists_sum_classes_eq (hL : S.IsFrameLog Q L) (hQ : Continuous Q) (hw : Differentiable ℝ w)
    (hw₀ : ∀ q, w q ≠ 0) (hQw : ∀ q, (adPair (Q q)).1 = imQuat (-(‖w q‖⁻¹ • w q)))
    {e : Fin D.arity → S.FramedChord} {c : S.FramedChord}
    (hD : S.IsFramedDisc D.toFun D.puncture e c)
    (he : ∀ i, (adPair (e i).frame).1 = imQuat (D.negative i).start.2 ∧ (e i).IsAdapted Q L)
    (hc : (adPair c.frame).1 = imQuat D.positive.start.2 ∧ c.IsAdapted Q L)
    {A : Fin (D.arity + 1) → Fin 3 → ℤ} (hA : S.HasClasses D.toFun D.puncture e c A)
    (h0 : ∀ z : ℂ, 0 < z.im → direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1 →
      meeting D.toFun w z ≠ 0) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ 0 < z.im ∧
        direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1) ∧
      ∑ j, ∑ l, A j l = -∑ z ∈ Z, (SignType.sign (meeting D.toFun w z) : ℤ) := by
  obtain ⟨G, lift, hG, hne, hfar, hnear, hlift, hbot, htop, hpunc⟩ := hA
  choose ℓ hℓ hℓe hℓ0 hℓπ using fun i => (he i).2
  obtain ⟨ℓ', hℓ', hℓe', hℓ0', hℓπ'⟩ := hc.2
  set T : ℂ → sphere (0 : ℍ[ℝ]) 1 := D.nearestFrames G with hT
  set h : ℂ → ℂ := fun z => complexPart (star (T z : ℍ[ℝ]) * Q (D.toFun z).1) with hh
  have hTu : ∀ z ∈ puncturedHalf D.puncture,
      (adPair (T z)).1 = imQuat (direction (D.toFun z)) := fun z hz => by
    rw [hT, nearestFrames, (eventually_extendedDirection D hz.2).eq_of_nhds]
    exact adPair_nearestFrame (D.imQuat_direction_mul_self hz) (hne z hz.1 hz.2)
  have hTc : ContinuousOn T (puncturedHalf D.puncture) := fun z hz =>
    tendsto_nearestFrame ((continuous_imQuat.tendsto _).comp
      ((continuousOn_extendedDirection D z hz.1).mono fun v hv => hv.1)) hG.continuousWithinAt (by
        rw [(eventually_extendedDirection D hz.2).eq_of_nhds]
        exact hne z hz.1 hz.2)
  have hcoord : ∀ t : ℝ, (∀ i, t ≠ D.puncture i) →
      torusPoint K S.normal (lift t 0) (lift t 1) = unitCovector (D.toFun t) ∧
        S.frameAt (lift t) = T t := fun t ht => by
    have ht' : ∀ i, (t : ℂ) ≠ D.puncture i := fun i h => ht i (Complex.ofReal_injective h)
    rw [hT, nearestFrames, (eventually_extendedDirection D ht').eq_of_nhds]
    refine (LinkCoordinates.hasCoordinates_iff (fun h => ?_)
      (hne t (by simp [upperHalf]) ht')).1 (hlift t ht).2
    obtain ⟨-, s, hs, -⟩ := D.boundary t ht
    exact S.ne s (hs.trans h)
  have hP : ∀ c : ReebChord K, imQuat c.start.2 ≠ -imQuat c.start.2 := fun c h => by
    obtain ⟨-, -, h1, -⟩ := c.start_mem
    have h2 : c.start.2 = -c.start.2 := by
      rw [← imVector_imQuat c.start.2, ← imVector_imQuat (-_)]
      exact congrArg _ (h.trans (imQuatLM.map_neg _).symm)
    have h3 : (2 : ℝ) • c.start.2 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h2
    rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hTnear : ∀ i, Tendsto T (𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ))
      (𝓝 (e i).frame) := fun i => by
    have h1 := (continuousOn_extendedDirection D (D.puncture i) (by simp [upperHalf])).mono
      (sdiff_subset (s := upperHalf) (t := {(D.puncture i : ℂ)}))
    have h2 := tendsto_nearestFrame ((continuous_imQuat.tendsto _).comp h1)
      (hG.continuousWithinAt (x := (D.puncture i : ℂ))) (by
        rw [extendedDirection_puncture, (hnear i).self_of_nhds, (he i).1]
        exact hP _)
    rwa [extendedDirection_puncture, (hnear i).self_of_nhds,
      nearestFrame_self (he i).1 (hP _)] at h2
  have hTfar : Tendsto T farEnd (𝓝 c.frame) := by
    have h2 := tendsto_nearestFrame ((continuous_imQuat.tendsto _).comp
      (tendsto_extendedDirection D)) (tendsto_const_nhds.congr' (EventuallyEq.symm
        (hfar.filter_mono inf_le_left))) (by rw [hc.1]; exact hP _)
    rwa [nearestFrame_self hc.1 (hP _)] at h2
  have hzero : ∀ z ∈ puncturedHalf D.puncture, h z = 0 ↔
      direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1 := fun z hz =>
    complexPart_eq_zero_iff (hTu z hz) (hQw _)
  have hφ : Continuous (LinkCoordinates.logAt L) := by
    have := hL.continuous
    unfold LinkCoordinates.logAt
    fun_prop
  have hnhds : ∀ z : ℂ, 0 < z.im → puncturedHalf D.puncture ∈ 𝓝 z := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz]
      with v (hv : 0 < v.im)
    exact ⟨hv.le, fun i h => by simp [h] at hv⟩
  have huc : ContinuousOn (fun z => (D.toFun z).1) (puncturedHalf D.puncture) :=
    continuous_fst.comp_continuousOn D.contDiffOn.continuousOn
  have hhc : ContinuousOn h (puncturedHalf D.puncture) := continuous_complexPart.comp_continuousOn
    ((continuous_star.comp_continuousOn (continuous_subtype_val.comp_continuousOn hTc)).mul
      ((continuous_subtype_val.comp hQ).comp_continuousOn huc))
  have hcross : ∀ z : ℂ, 0 < z.im → h z = 0 →
      CrossesZero h z (decide (0 < meeting D.toFun w z)) := fun z hz h1 => by
    have hz' := mem_of_mem_nhds (hnhds z hz)
    have h2 := (hzero z hz').1 h1
    have hu : DifferentiableAt ℝ D.toFun z :=
      (D.contDiffOn.contDiffAt (hnhds z hz)).differentiableAt (by simp)
    have hn := norm_pos_iff.2 (D.fibre_ne_zero z hz')
    have hn' := norm_pos_iff.2 (hw₀ (D.toFun z).1)
    refine crossesZero_rays hu.hasFDerivAt (hw _).hasFDerivAt (hw₀ _) (div_pos hn hn') ?_
      (hTc.continuousAt (hnhds z hz)) (hQ.continuousAt.comp (huc.continuousAt (hnhds z hz)))
      (eventually_of_mem (hnhds z hz) hTu) (Eventually.of_forall fun v => hQw _) _ ?_
    · rw [div_eq_mul_inv, mul_smul, ← h2, direction, smul_inv_smul₀ hn.ne']
    · rcases (h0 z hz h2).lt_or_gt with h3 | h3
      · rw [decide_eq_false h3.not_gt, cond_false]
        exact mul_pos_of_neg_of_neg neg_one_lt_zero h3
      · rw [decide_eq_true h3, cond_true, one_mul]
        exact h3
  have hnear' : ∀ i, Tendsto (fun z => h z / exp (ℓ i (arg (z - D.puncture i))))
      (𝓝[upperHalf \ {(D.puncture i : ℂ)}] (D.puncture i : ℂ)) (𝓝 1) := fun i =>
    LinkCoordinates.FramedChord.tendsto_complexPart (e := e i)
      (θ := fun z => arg (z - D.puncture i)) (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact arg_mem_of_upperHalf (sub_mem_upperHalf hz.1 _)) (hD.tendsto i) (hTnear i) hQ (hℓ i)
          (hℓe i)
  have hfar' : Tendsto (fun z => h z / exp (ℓ' (arg z))) farEnd (𝓝 1) :=
    LinkCoordinates.FramedChord.tendsto_complexPart (e := c) (θ := fun z => arg z) (by
      filter_upwards [eventually_far 0] with z hz
      exact arg_mem_of_upperHalf hz.1) hD.tendsto_top hTfar hQ hℓ' hℓe'
  have hlog : ∀ t : ℝ, (∀ i, t ≠ D.puncture i) →
      ContinuousAt (fun t => LinkCoordinates.logAt L (lift t)) t ∧
        exp (LinkCoordinates.logAt L (lift t)) = h t := fun t ht => by
    obtain ⟨h1, h2⟩ := hcoord t ht
    refine ⟨hφ.continuousAt.comp (hlift t ht).1, ?_⟩
    rw [hL.exp_logAt, h2]
    exact congrArg (fun q => complexPart (star (T t : ℍ[ℝ]) * Q q)) (congrArg Prod.fst h1)
  have hturns : ∀ (v : Fin 3 → ℝ) (n : Fin 3 → ℤ), LinkCoordinates.logAt L (v + turns n) =
      LinkCoordinates.logAt L v + (-∑ l, n l : ℤ) * (2 * π * I) := fun v n => by
    rw [hL.logAt_add_turns, Fin.sum_univ_three]
    push_cast
    ring
  obtain ⟨Z, hZ, hsum⟩ := exists_sum_turns_eq D.puncture_strictMono hhc hcross hℓ hℓ' hnear' hfar'
    hlog (m := fun i => -∑ l, A i.castSucc l) (m' := -∑ l, A (Fin.last _) l)
    (hℓπ' ▸ (hφ.tendsto _).comp hbot) (by
      rw [hℓ0', ← hturns]
      exact (hφ.tendsto _).comp htop) (fun i => by
      rw [hℓπ, ← hturns]
      exact (hφ.tendsto _).comp (hpunc i).1) fun i => hℓ0 i ▸ (hφ.tendsto _).comp (hpunc i).2
  have hZ' : ∀ z, z ∈ Z ↔ 0 < z.im ∧
      direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1 := fun z =>
    (hZ z).trans (and_congr_right fun hz => hzero z (mem_of_mem_nhds (hnhds z hz)))
  refine ⟨Z, hZ', ?_⟩
  have h1 : ∀ z ∈ Z, (SignType.sign (meeting D.toFun w z) : ℤ) =
      bif decide (0 < meeting D.toFun w z) then 1 else -1 := fun z hz => by
    obtain ⟨h1, h2⟩ := (hZ' z).1 hz
    rcases (h0 z h1 h2).lt_or_gt with h3 | h3
    · simp [sign_neg h3, h3.not_gt]
    · simp [sign_pos h3, h3]
  rw [Finset.sum_congr rfl h1, ← hsum, Fin.sum_univ_castSucc, Finset.sum_neg_distrib]
  ring

end ConeDisc

end KnotContact
