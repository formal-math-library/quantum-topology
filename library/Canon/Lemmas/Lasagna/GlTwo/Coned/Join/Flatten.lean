/-
A germ of a change of the ball at a point of the sphere, realised near that point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Basic
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Germ
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceModel
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Germs at a point of the sphere

The inversion about a point `e` of the sphere, turned and shifted, flattens the sphere near
another point `q` to the wall of `R3 × ℝ`, the ball to the side of negative times.  So a change of
the ball that fixes `q` has near `q` the values of the end of a path of changes that fix `q` and
start at the identity.

## Main definitions and results

* `Lasagna.GlTwo.flatten`, `Lasagna.GlTwo.unflatten`: the chart.
* `Lasagna.GlTwo.BallChange.exists_path_germ`: the path.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric CompactFamily

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The turned inversion about `e`, sending `q` to the origin. -/
def flatten (e q : S3) (x : E4) : R3 × ℝ :=
  spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) x)) -
    spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) q))

/-- The point it does not reach. -/
def flatPuncture (e q : S3) : R3 × ℝ :=
  spaceTime (Pole.turn e (e : E4)) - spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) q))

/-- The inverse of the flattening. -/
def unflatten (e q : S3) (v : R3 × ℝ) : E4 :=
  TopManifold.inversion (-(e : E4)) ((Pole.turn e).symm
    (spaceTime.symm (v + spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) q)))))

variable {e q : S3}

theorem spaceTime_turn_snd (e : S3) (x : E4) :
    (spaceTime (Pole.turn e x)).2 = ⟪x, (e : E4)⟫ := by
  rw [← (Pole.turn e).inner_map_map x e, Pole.turn_self, Pole.pole,
    EuclideanSpace.inner_single_right]
  simp
  rfl

/-- The height of an inverted point over the wall. -/
theorem spaceTime_turn_inversion_snd (e : S3) {x : E4} (hx : x ≠ e) :
    (spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) x))).2 =
      (‖x‖ ^ 2 - 1) / ‖x - (e : E4)‖ ^ 2 := by
  have h := TopManifold.inner_inversion (p := -(e : E4))
    (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 e.2) (x := x) (by rwa [neg_neg])
  rw [inner_neg_right, ← sub_eq_add_neg] at h
  rw [spaceTime_turn_snd, ← neg_sub (1 : ℝ) (‖x‖ ^ 2), neg_div, ← h, neg_neg]

theorem flatten_snd (hne : q ≠ e) {x : E4} (hx : x ≠ e) :
    (flatten e q x).2 = (‖x‖ ^ 2 - 1) / ‖x - (e : E4)‖ ^ 2 := by
  rw [flatten, Prod.snd_sub, spaceTime_turn_inversion_snd e hx,
    spaceTime_turn_inversion_snd e (fun hq => hne (Subtype.ext hq) : (q : E4) ≠ e),
    mem_sphere_zero_iff_norm.1 q.2]
  simp

theorem flatten_self (e q : S3) : flatten e q q = 0 := sub_self _

theorem flatPuncture_snd (hne : q ≠ e) : (flatPuncture e q).2 = 1 := by
  rw [flatPuncture, Prod.snd_sub, spaceTime_turn_snd e (e : E4), real_inner_self_eq_norm_sq,
    spaceTime_turn_inversion_snd e (fun hq => hne (Subtype.ext hq) : (q : E4) ≠ e),
    mem_sphere_zero_iff_norm.1 e.2, mem_sphere_zero_iff_norm.1 q.2]
  simp

theorem norm_flatPuncture (hne : q ≠ e) : 1 ≤ ‖flatPuncture e q‖ := by
  have h := norm_snd_le (flatPuncture e q)
  rwa [flatPuncture_snd hne, norm_one] at h

theorem unflatten_flatten {x : E4} (hx : x ≠ e) : unflatten e q (flatten e q x) = x := by
  rw [unflatten, flatten, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  exact TopManifold.inversion_inversion (by rwa [neg_neg])

theorem ne_of_unflatten_aux {v : R3 × ℝ} (hv : v ≠ flatPuncture e q) :
    (Pole.turn e).symm (spaceTime.symm
      (v + spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) q)))) ≠ (e : E4) := fun h => by
  refine hv ?_
  rw [flatPuncture, eq_sub_iff_add_eq]
  have h' := congrArg (fun y => spaceTime (Pole.turn e y)) h
  simp only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h'
  exact h'

theorem unflatten_ne {v : R3 × ℝ} (hv : v ≠ flatPuncture e q) : unflatten e q v ≠ e := by
  have h := TopManifold.inversion_ne (p := -(e : E4)) (x := (Pole.turn e).symm (spaceTime.symm
    (v + spaceTime (Pole.turn e (TopManifold.inversion (-(e : E4)) q)))))
    (by rw [neg_neg]; exact ne_of_unflatten_aux hv)
  rwa [neg_neg] at h

theorem flatten_unflatten {v : R3 × ℝ} (hv : v ≠ flatPuncture e q) :
    flatten e q (unflatten e q v) = v := by
  rw [flatten, unflatten,
    TopManifold.inversion_inversion (by rw [neg_neg]; exact ne_of_unflatten_aux hv),
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel_right]

theorem flatten_ne {x : E4} (hx : x ≠ e) : flatten e q x ≠ flatPuncture e q := fun h => by
  rw [flatten, flatPuncture, sub_left_inj] at h
  have h' := TopManifold.inversion_ne (p := -(e : E4)) (x := x) (by rwa [neg_neg])
  rw [neg_neg] at h'
  exact h' ((Pole.turn e).injective (spaceTime.injective h))

theorem contDiffAt_flatten {x : E4} (hx : x ≠ e) : ContDiffAt ℝ ∞ (flatten e q) x :=
  ((spaceTime.contDiff.comp (Pole.turn e).contDiff).contDiffAt.comp x
    ((contDiffOn_inversion (-(e : E4))).contDiffAt
      (isOpen_ne.mem_nhds (show x ≠ -(-(e : E4)) by rwa [neg_neg])))).sub contDiffAt_const

theorem contDiffAt_unflatten {v : R3 × ℝ} (hv : v ≠ flatPuncture e q) :
    ContDiffAt ℝ ∞ (unflatten e q) v :=
  ((contDiffOn_inversion (-(e : E4))).contDiffAt (isOpen_ne.mem_nhds
    (show _ ≠ -(-(e : E4)) by rw [neg_neg]; exact ne_of_unflatten_aux hv))).comp v
    (((Pole.turn e).symm.contDiff.comp spaceTime.symm.contDiff).contDiffAt.comp v
      (contDiffAt_id.add contDiffAt_const))

theorem unflatten_zero (hne : q ≠ e) : unflatten e q 0 = q := by
  rw [← flatten_self e q]
  exact unflatten_flatten fun hq => hne (Subtype.ext hq)

theorem snd_nonpos_iff (hne : q ≠ e) {x : E4} (hx : x ≠ e) :
    (flatten e q x).2 ≤ 0 ↔ ‖x‖ ≤ 1 := by
  rw [flatten_snd hne hx, div_nonpos_iff]
  have h : 0 < ‖x - (e : E4)‖ ^ 2 := by
    have : x - (e : E4) ≠ 0 := sub_ne_zero.2 hx
    positivity
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · linarith
    · exact (sq_le_one_iff₀ (norm_nonneg x)).1 (by linarith)
  · exact fun h' => Or.inr ⟨by linarith [(sq_le_one_iff₀ (norm_nonneg x)).2 h'], h.le⟩

theorem snd_eq_zero_iff (hne : q ≠ e) {x : E4} (hx : x ≠ e) :
    (flatten e q x).2 = 0 ↔ ‖x‖ = 1 := by
  rw [flatten_snd hne hx, div_eq_zero_iff, sub_eq_zero]
  have h : ‖x - (e : E4)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  simp [h, sq_eq_one_iff, (norm_nonneg x).trans_lt' (neg_one_lt_zero (R := ℝ)) |>.ne']

/-- A family in the chart, completed by the identity at `e`. -/
def implant (e q : S3) (φ : ℝ → R3 × ℝ → R3 × ℝ) (x : ℝ × E4) : E4 :=
  if x.2 = e then x.2 else unflatten e q (φ x.1 (flatten e q x.2))

section Implant

variable {φ : ℝ → R3 × ℝ → R3 × ℝ}

theorem apply_ne_flatPuncture (hne : q ≠ e) (hφ : IsIsotopy (closedBall 0 (1 / 2)) φ) (s : ℝ)
    {v : R3 × ℝ} (hv : v ≠ flatPuncture e q) : φ s v ≠ flatPuncture e q := fun h => by
  have ha : φ s (flatPuncture e q) = flatPuncture e q := hφ.eq_self s _ fun hm => by
    linarith [mem_closedBall_zero_iff.1 hm, norm_flatPuncture hne]
  exact hv ((hφ.bijective s).1 (h.trans ha.symm))

theorem implant_ne (hne : q ≠ e) (hφ : IsIsotopy (closedBall 0 (1 / 2)) φ) (s : ℝ) {x : E4}
    (hx : x ≠ e) : implant e q φ (s, x) ≠ e := by
  rw [implant, if_neg hx]
  exact unflatten_ne (apply_ne_flatPuncture hne hφ s (flatten_ne hx))

theorem implant_implant {ψ : ℝ → R3 × ℝ → R3 × ℝ} (hne : q ≠ e)
    (hφ : IsIsotopy (closedBall 0 (1 / 2)) φ) (hinv : ∀ s v, ψ s (φ s v) = v) (s : ℝ) (x : E4) :
    implant e q ψ (s, implant e q φ (s, x)) = x := by
  rcases eq_or_ne x e with hx | hx
  · simp [implant, hx]
  · have h := implant_ne hne hφ s hx
    rw [implant, if_neg h, implant, if_neg hx,
      flatten_unflatten (apply_ne_flatPuncture hne hφ s (flatten_ne hx)), hinv,
      unflatten_flatten hx]

theorem contDiff_implant (hne : q ≠ e) (hφ : IsIsotopy (closedBall 0 (1 / 2)) φ) :
    ContDiff ℝ ∞ (implant e q φ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x.2 e with hx | hx
  · set S := unflatten e q '' closedBall 0 (1 / 2)
    have hS : IsCompact S := (isCompact_closedBall (0 : R3 × ℝ) (1 / 2)).image_of_continuousOn
      fun v hv => ((contDiffAt_unflatten fun h => by
        linarith [mem_closedBall_zero_iff.1 hv, h ▸ norm_flatPuncture hne]
        ).continuousAt).continuousWithinAt
    have heS : (e : E4) ∉ S := by
      rintro ⟨v, hv, h⟩
      exact unflatten_ne (fun h' => by
        linarith [mem_closedBall_zero_iff.1 hv, h' ▸ norm_flatPuncture hne]) h
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hS.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (show x.2 ∈ Sᶜ from hx ▸ heS)] with y hy
    rw [implant]
    split_ifs with h
    · rfl
    · rw [hφ.eq_self y.1 _ fun hm => hy ⟨_, hm, unflatten_flatten h⟩, unflatten_flatten h]
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × E4 => flatten e q y.2) x :=
      (contDiffAt_flatten hx).comp x contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × E4 => φ y.1 (flatten e q y.2)) x :=
      hφ.contDiff.contDiffAt.comp x (contDiffAt_fst.prodMk h1)
    refine ((contDiffAt_unflatten
      (apply_ne_flatPuncture hne hφ x.1 (flatten_ne hx))).comp x h2).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy
    rw [implant, if_neg hy]
    rfl

theorem norm_implant_le (hne : q ≠ e) (hφ : IsIsotopy (closedBall 0 (1 / 2)) φ)
    (hk : ∀ s, KeepsSides (φ s)) (s : ℝ) {x : E4} (hx : ‖x‖ ≤ 1) :
    ‖implant e q φ (s, x)‖ ≤ 1 := by
  rcases eq_or_ne x e with h | h
  · simp [implant, h]
  · rw [← snd_nonpos_iff hne (implant_ne hne hφ s h), implant, if_neg h,
      flatten_unflatten (apply_ne_flatPuncture hne hφ s (flatten_ne h)), ← not_lt,
      ((hk s).2 _).1, not_lt, snd_nonpos_iff hne h]
    exact hx

end Implant

namespace BallChange

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **A change fixing a point of the sphere is near it the end of a path of changes fixing it.** -/
theorem exists_path_germ (A : BallChange P) (p : P) {e q : S3} (hne : q ≠ e)
    (hq : A.coord (p, (q : E4)) = q) :
    ∃ G : BallChange ℝ, G.chart.source = univ ∧ (∀ y, G.coord (0, y) = y) ∧
      (∀ s, G.coord (s, (q : E4)) = q) ∧
      ∀ᶠ y in 𝓝 (q : E4), G.coord (1, y) = A.coord (p, y) := by
  have hqe : (q : E4) ≠ e := fun h => hne (Subtype.ext h)
  have hqn : ‖(q : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  set h : E4 → E4 := fun y => A.coord (p, y)
  set N : Set (R3 × ℝ) := {v | v ≠ flatPuncture e q ∧ (p, unflatten e q v) ∈ A.chart.source ∧
    h (unflatten e q v) ≠ e}
  have h0a : (0 : R3 × ℝ) ≠ flatPuncture e q := fun h => by
    have := norm_flatPuncture hne
    rw [← h, norm_zero] at this
    linarith
  have hu0 := unflatten_zero hne
  have hqs : (p, (q : E4)) ∈ A.chart.source := A.mem_source' p _ hqn.le
  have hhc : ContDiffAt ℝ ∞ h q :=
    (A.contDiffAt_coord hqs).comp (q : E4) (contDiffAt_const.prodMk contDiffAt_id)
  have hN : N ∈ 𝓝 (0 : R3 × ℝ) := by
    have hc : ContinuousAt (fun v => (p, unflatten e q v)) 0 :=
      continuousAt_const.prodMk (contDiffAt_unflatten h0a).continuousAt
    filter_upwards [isOpen_ne.mem_nhds h0a,
      hc (A.chart.open_source.mem_nhds (show (p, unflatten e q 0) ∈ _ by rwa [hu0])),
      ((show ContinuousAt h (unflatten e q 0) by rw [hu0]; exact hhc.continuousAt).comp
        (contDiffAt_unflatten h0a).continuousAt) (isOpen_ne.mem_nhds (show (h ∘ unflatten e q) 0 ≠
          (e : E4) by simpa [h, hu0, hq] using hqe))] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨O, hON, hO, h0O⟩ := _root_.mem_nhds_iff.1 hN
  set f : R3 × ℝ → R3 × ℝ := fun v => flatten e q (h (unflatten e q v))
  have hf : ContDiffOn ℝ ∞ f O := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := hON hv
    exact ((contDiffAt_flatten h3).comp v (((A.contDiffAt_coord h2).comp (unflatten e q v)
      (contDiffAt_const.prodMk contDiffAt_id)).comp v
        (contDiffAt_unflatten h1))).contDiffWithinAt
  have hf0 : f 0 = 0 := by
    simp only [f, h, hu0, hq]
    exact flatten_self e q
  have hw : ∀ v ∈ O, v.2 = 0 → (f v).2 = 0 := fun v hv hv2 => by
    obtain ⟨h1, -, h3⟩ := hON hv
    rw [snd_eq_zero_iff hne h3]
    exact A.norm_coord_eq_one p ((snd_eq_zero_iff hne (unflatten_ne h1)).1
      (by rwa [flatten_unflatten h1]))
  have hdF : DifferentiableAt ℝ (flatten e q) (q : E4) :=
    (contDiffAt_flatten hqe).differentiableAt (by simp)
  have hdU : DifferentiableAt ℝ (unflatten e q) (0 : R3 × ℝ) :=
    (contDiffAt_unflatten h0a).differentiableAt (by simp)
  set DF := fderiv ℝ (flatten e q) (q : E4)
  set DU := fderiv ℝ (unflatten e q) (0 : R3 × ℝ)
  have hFU : ∀ v, DF (DU v) = v := fun v => by
    have h := fderiv_comp (0 : R3 × ℝ) (hu0.symm ▸ hdF) hdU
    have hev : flatten e q ∘ unflatten e q =ᶠ[𝓝 0] id :=
      eventually_of_mem (isOpen_ne.mem_nhds h0a) fun v hv => flatten_unflatten hv
    rw [hu0, hev.fderiv_eq, fderiv_id] at h
    exact (congrArg (fun L : R3 × ℝ →L[ℝ] R3 × ℝ => L v) h).symm
  have hUF : ∀ y, DU (DF y) = y := fun y => by
    have h := fderiv_comp (q : E4) ((flatten_self e q).symm ▸ hdU) hdF
    have hev : unflatten e q ∘ flatten e q =ᶠ[𝓝 (q : E4)] id :=
      eventually_of_mem (isOpen_ne.mem_nhds hqe) fun y hy => unflatten_flatten hy
    rw [flatten_self, hev.fderiv_eq, fderiv_id] at h
    exact (congrArg (fun L : E4 →L[ℝ] E4 => L y) h).symm
  let T : E4 ≃ₗ[ℝ] R3 × ℝ := LinearEquiv.ofLinearMap DF.toLinearMap DU.toLinearMap
    (LinearMap.ext hFU) (LinearMap.ext hUF)
  have hdA : DifferentiableAt ℝ h q := hhc.differentiableAt (by simp)
  have hfd : fderiv ℝ f 0 = DF.comp ((fderiv ℝ h q).comp DU) := by
    have h1 : HasFDerivAt (h ∘ unflatten e q) ((fderiv ℝ h q).comp DU) 0 :=
      (show HasFDerivAt h (fderiv ℝ h q) (unflatten e q 0) by
        rw [hu0]; exact hdA.hasFDerivAt).comp 0 hdU.hasFDerivAt
    exact ((show HasFDerivAt (flatten e q) DF ((h ∘ unflatten e q) 0) by
      simpa [h, hu0, hq] using hdF.hasFDerivAt).comp 0 h1).fderiv
  have hdet : 0 < (fderiv ℝ f 0).det := by
    have e1 : (fderiv ℝ f 0).toLinearMap =
        T.toLinearMap ∘ₗ (fderiv ℝ h q).toLinearMap ∘ₗ T.symm.toLinearMap := by
      rw [hfd]
      rfl
    rw [ContinuousLinearMap.det, e1, LinearMap.det_conj]
    exact A.det_pos p hqn.le
  have hside : 0 < (fderiv ℝ f 0 (0, 1)).2 := by
    have hfd' : HasFDerivAt f (fderiv ℝ f 0) 0 :=
      ((hf.contDiffAt (hO.mem_nhds h0O)).differentiableAt (by simp)).hasFDerivAt
    have hne0 : (fderiv ℝ f 0 (0, 1)).2 ≠ 0 := fun h0 => by
      have hLw : ∀ v : R3 × ℝ, v.2 = 0 → (fderiv ℝ f 0 v).2 = 0 :=
        snd_fderiv_eq_zero (hO.mem_nhds h0O) hfd' hw
      simpa using snd_eq_zero_of_apply hdet.ne' hLw h0
    refine hne0.symm.lt_of_le ?_
    have hl : HasDerivAt (fun s : ℝ => ((0 : R3), s)) ((0 : R3), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : R3)).prodMk (hasDerivAt_id 0)
    have hd := (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hfd'.comp_hasDerivAt_of_eq 0 hl rfl)
    have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Iio (0 : ℝ)) fun s hs => hs.ne)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hl.continuousAt.tendsto.eventually (hO.mem_nhds h0O))] with s hs hsO
    rw [slope_def_field]
    refine div_nonneg_of_nonpos ?_ (by simpa using le_of_lt hs)
    have e0 : (f ((0 : R3), (0 : ℝ))).2 = 0 := by
      rw [show ((0 : R3), (0 : ℝ)) = 0 from rfl, hf0]
      rfl
    simp only [comp_apply, ContinuousLinearMap.coe_snd', e0, sub_zero]
    obtain ⟨h1, -, h3⟩ := hON hsO
    exact (snd_nonpos_iff hne h3).2 (A.norm_coord_le p ((snd_nonpos_iff hne (unflatten_ne h1)).1
      (by rw [flatten_unflatten h1]; exact le_of_lt hs)))
  obtain ⟨φ, hφ, hk, hφe⟩ := exists_isIsotopy_wall_germ hO h0O hf hf0 hdet hw hside one_half_pos
  have hψ := hφ.inverse
  have hr : ∀ s v, φ s (invFun (φ s) v) = v := fun s =>
    rightInverse_invFun (hφ.bijective s).2
  have hl : ∀ s v, invFun (φ s) (φ s v) = v := fun s => leftInverse_invFun (hφ.bijective s).1
  have hk' : ∀ s, KeepsSides (invFun (φ s)) := fun s => by
    refine ⟨?_, fun v => ?_⟩
    · conv_lhs => rw [← (hk s).1]
      exact hl s 0
    · have h := (hk s).2 (invFun (φ s) v)
      rw [hr] at h
      exact ⟨h.1.symm, h.2.symm⟩
  have hid : ∀ y, implant e q φ (0, y) = y := fun y => by
    rw [implant]
    split_ifs with h'
    · rfl
    · rw [hφ.zero, unflatten_flatten h']
  refine ⟨ofMaps (implant e q φ) (implant e q fun s => invFun (φ s)) isOpen_univ isOpen_univ
    (contDiff_implant hne hφ).contDiffOn (contDiff_implant hne hψ).contDiffOn
    (fun x _ => ⟨mem_univ _, implant_implant hne hφ hl x.1 x.2⟩)
    (fun x _ => ⟨mem_univ _, implant_implant hne hψ hr x.1 x.2⟩)
    (fun s _ hy => ⟨mem_univ _, norm_implant_le hne hφ hk s hy⟩)
    (fun s _ hy => ⟨mem_univ _, norm_implant_le hne hψ hk' s hy⟩)
    (det_fderiv_pos_of_family (fun _ => (contDiff_implant hne hφ).contDiffAt)
      (fun _ => (contDiff_implant hne hψ).contDiffAt)
      (fun s => Eventually.of_forall fun y => implant_implant hne hφ hl s y) hid),
    rfl, hid, fun s => ?_, ?_⟩
  · show implant e q φ (s, (q : E4)) = q
    rw [implant, if_neg hqe, flatten_self, (hk s).1, unflatten_zero hne]
  · have hF : Tendsto (flatten e q) (𝓝 (q : E4)) (𝓝 0) := by
      have h := (contDiffAt_flatten (q := q) hqe).continuousAt.tendsto
      rwa [flatten_self] at h
    filter_upwards [isOpen_ne.mem_nhds hqe, hF.eventually hφe,
      hhc.continuousAt (isOpen_ne.mem_nhds (show h q ≠ (e : E4) by simpa [h, hq] using hqe))]
      with y hy hy' hy''
    show implant e q φ (1, y) = h y
    rw [implant, if_neg hy, hy']
    simp only [f, unflatten_flatten hy]
    exact unflatten_flatten hy''

end BallChange

end Lasagna.GlTwo

end
