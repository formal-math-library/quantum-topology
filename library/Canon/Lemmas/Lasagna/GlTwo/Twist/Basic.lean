/-
Twists: families of diffeomorphisms of the three-sphere that make a moving cone point upwards.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.GlTwo.Twist.Squeeze

/-!
# Twists

A twist over parameters is a moving aim and a moving positive scale.  It gives the diffeomorphisms
`gamma p` of the sphere, the rotation of the aimed point to the pole followed by the similarity of
the scale, and from the identity the family `toDiffeo p`: a path to `gamma p` under the squeeze.
It fits a set when `gamma p` carries the set into the open southern hemisphere; the last stage
then carries the set to upward directions, exactly as `gamma p` read in space.

## Main definitions and results

* `Lasagna.GlTwo.Twist`, `Twist.gamma`, `Twist.toDiffeo`, `Twist.Fits`;
* `Twist.Fits.toDiffeo_apply`, `Twist.toDiffeo_symm_upPoint`: the last stage;
* `Twist.exists_link`: the moving link of space that a fitting twist gives.
-/

open Set Filter Metric Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem contMDiff_turnedPole : ContMDiff (𝓡 3) (𝓡 3) ∞ turnedPole :=
  contDiff_coe_turnedPole.contMDiff.codRestrict_sphere fun c => (turnedPole c).2

/-- A twist: for every parameter a point to be aimed at the pole and a scale. -/
structure Twist (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The parameter of the aimed point. -/
  aim : P → R3
  /-- It moves smoothly. -/
  aim_contDiff' : ContDiff ℝ ∞ aim
  /-- The scale. -/
  scale : P → ℝ
  /-- It moves smoothly. -/
  scale_contDiff' : ContDiff ℝ ∞ scale
  /-- It is positive. -/
  scale_pos' : ∀ p, 0 < scale p

namespace Twist

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (T : Twist P)

/-- The scale at a time of the path. -/
private def scaleAt (p : P) (r : ℝ) : ℝ := 1 + smoothTransition r * (T.scale p - 1)

private theorem scaleAt_pos (p : P) (r : ℝ) : 0 < T.scaleAt p r := simScale_pos (T.scale_pos' p) r

private theorem contDiff_scaleAt : ContDiff ℝ ∞ fun q : P × ℝ => T.scaleAt q.1 q.2 :=
  contDiff_const.add ((smoothTransition.contDiff.comp contDiff_snd).mul
    ((T.scale_contDiff'.comp contDiff_fst).sub contDiff_const))

/-- The aimed point at a time of the path. -/
private def aimAt (p : P) (r : ℝ) : S3 := turnedPole (smoothTransition r • T.aim p)

private theorem contMDiff_aimAt :
    ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 3) ∞ fun q : P × ℝ => T.aimAt q.1 q.2 :=
  contMDiff_turnedPole.comp
    ((smoothTransition.contDiff.comp contDiff_snd).smul
      (T.aim_contDiff'.comp contDiff_fst)).contMDiff

/-- The path from the identity to `gamma p`. -/
def view (p : P) (r : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (Pole.sphereTurn (T.aimAt p r)).trans (similarity 0 (T.scaleAt p r) (T.scaleAt_pos p r))

private theorem view_apply (p : P) (r : ℝ) (x : S3) :
    T.view p r x = simSphere 0 (T.scaleAt_pos p r) (Pole.sphereTurn (T.aimAt p r) x) := rfl

private theorem view_symm_apply (p : P) (r : ℝ) (x : S3) :
    (T.view p r).symm x = (Pole.sphereTurn (T.aimAt p r)).symm
      (simSphere 0 (inv_pos.2 (T.scaleAt_pos p r)) x) := by
  show (Pole.sphereTurn (T.aimAt p r)).symm
    (simSphere (-(T.scaleAt p r • 0)) (inv_pos.2 (T.scaleAt_pos p r)) x) = _
  rw [smul_zero, neg_zero]

theorem view_of_nonpos (p : P) {r : ℝ} (hr : r ≤ 0) (x : S3) : T.view p r x = x := by
  have h0 : smoothTransition r = 0 := smoothTransition.zero_of_nonpos hr
  have ha : T.aimAt p r = Pole.pole := by rw [aimAt, h0, zero_smul, turnedPole_zero]
  rw [view_apply, ha, Pole.sphereTurn_pole,
    simSphere_zero_one x (T.scaleAt_pos p r) (by simp [scaleAt, h0])]

theorem view_of_one_le (p : P) {r : ℝ} (hr : 1 ≤ r) (x : S3) : T.view p r x = T.view p 1 x := by
  have h1 : smoothTransition r = smoothTransition 1 := by
    rw [smoothTransition.one_of_one_le hr, smoothTransition.one_of_one_le le_rfl]
  refine Subtype.ext ?_
  simp only [view_apply, simSphere, aimAt, scaleAt, h1]

theorem contMDiff_view :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => T.view q.1.1 q.1.2 q.2 := by
  refine (contMDiff_simSphere_zero (s := fun q : (P × ℝ) × S3 => T.scaleAt q.1.1 q.1.2)
    (T.contDiff_scaleAt.contMDiff.comp contMDiff_fst) (fun q => T.scaleAt_pos _ _)
    (Pole.contMDiff_sphereTurn.comp
      ((T.contMDiff_aimAt.comp contMDiff_fst).prodMk contMDiff_snd))).congr fun q => ?_
  exact T.view_apply q.1.1 q.1.2 q.2

theorem contMDiff_view_symm :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => (T.view q.1.1 q.1.2).symm q.2 := by
  refine (Pole.contMDiff_sphereTurn_symm.comp ((T.contMDiff_aimAt.comp contMDiff_fst).prodMk
    (contMDiff_simSphere_zero (s := fun q : (P × ℝ) × S3 => (T.scaleAt q.1.1 q.1.2)⁻¹)
      ((T.contDiff_scaleAt.inv fun q => (T.scaleAt_pos q.1 q.2).ne').contMDiff.comp contMDiff_fst)
      (fun q => inv_pos.2 (T.scaleAt_pos _ _)) contMDiff_snd))).congr fun q => ?_
  exact T.view_symm_apply _ _ _

/-- The diffeomorphism that reads the sphere from the aimed point at the scale. -/
def gamma (p : P) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := T.view p 1

theorem contMDiff_gamma :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => T.gamma q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
      fun q : P × S3 => ((q.1, (1 : ℝ)), q.2) :=
    ((contMDiff_fst.prodMk_space contMDiff_const)).prodMk contMDiff_snd
  exact (T.contMDiff_view.comp h).congr fun _ => rfl

theorem contMDiff_gamma_symm :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => (T.gamma q.1).symm q.2 := by
  have h : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
      fun q : P × S3 => ((q.1, (1 : ℝ)), q.2) :=
    ((contMDiff_fst.prodMk_space contMDiff_const)).prodMk contMDiff_snd
  exact (T.contMDiff_view_symm.comp h).congr fun _ => rfl

theorem gamma_apply (p : P) (x : S3) :
    T.gamma p x = similarity 0 (T.scale p) (T.scale_pos' p)
      (Pole.sphereTurn (turnedPole (T.aim p)) x) := by
  refine Subtype.ext ?_
  show simMap 0 (T.scaleAt p 1) (Pole.sphereTurn (T.aimAt p 1) x) =
    simMap 0 (T.scale p) (Pole.sphereTurn (turnedPole (T.aim p)) x)
  simp only [aimAt, scaleAt, smoothTransition.one_of_one_le le_rfl, one_smul, one_mul,
    add_sub_cancel]

/-- The twist at a parameter and a time: the identity up to time `0`. -/
def toDiffeo (p : P) (r : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := (T.view p r).trans (squeeze r)

theorem toDiffeo_of_nonpos (p : P) {r : ℝ} (hr : r ≤ 0) (x : S3) : T.toDiffeo p r x = x := by
  show squeeze r (T.view p r x) = x
  rw [T.view_of_nonpos p hr, squeeze_of_nonpos hr]

theorem toDiffeo_of_one_le (p : P) {r : ℝ} (hr : 1 ≤ r) (x : S3) :
    T.toDiffeo p r x = T.toDiffeo p 1 x := by
  show squeeze r (T.view p r x) = squeeze 1 (T.view p 1 x)
  rw [T.view_of_one_le p hr, squeeze_of_one_le hr]

theorem contMDiff_toDiffeo :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => T.toDiffeo q.1.1 q.1.2 q.2 := by
  have h : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : (P × ℝ) × S3 => q.1.2 :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  exact (contMDiff_squeeze.comp (h.prodMk T.contMDiff_view)).congr fun _ => rfl

theorem contMDiff_toDiffeo_symm :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => (T.toDiffeo q.1.1 q.1.2).symm q.2 := by
  have h : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : (P × ℝ) × S3 => q.1.2 :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have h' := contMDiff_squeeze_symm.comp (h.prodMk contMDiff_snd)
  exact (T.contMDiff_view_symm.comp (contMDiff_fst.prodMk h')).congr fun _ => rfl

private theorem contMDiff_timeSlice (p : P) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × S3 => ((p, q.1), q.2) :=
  (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd

theorem preserves_view (p : P) (r : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (T.view p r) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ (T.view p)
    ((T.contMDiff_view.comp (contMDiff_timeSlice p)).congr fun _ => rfl)
    (Diffeomorph.ext fun x => T.view_of_nonpos p le_rfl x) r

theorem preserves_gamma (p : P) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (T.gamma p) :=
  T.preserves_view p 1

theorem preserves_toDiffeo (p : P) (r : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (T.toDiffeo p r) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ (T.toDiffeo p)
    ((T.contMDiff_toDiffeo.comp (contMDiff_timeSlice p)).congr fun _ => rfl)
    (Diffeomorph.ext fun x => T.toDiffeo_of_nonpos p le_rfl x) r

/-- The twist fits the set: read from the aimed point it lies in the open southern hemisphere. -/
def Fits (p : P) (C : Set S3) : Prop := ∀ x ∈ C, (T.gamma p x : E4) 3 < 0

/-- Below the equator, stereographic coordinates lie in the open unit ball. -/
theorem exists_stereoInv_eq_of_neg {x : S3} (hx : (x : E4) 3 < 0) :
    ∃ y : R3, ‖y‖ < 1 ∧ Knot.stereoInv y = x := by
  have hne : x ≠ Knot.spherePole := fun h => by
    rw [h, spherePole_eq_pole] at hx
    simp [Pole.pole] at hx
    linarith
  refine ⟨_, ?_, Knot.stereoInv_stereoProj_of_ne_spherePole hne⟩
  have e := congrArg (fun z : S3 => (z : E4) 3) (Knot.stereoInv_stereoProj_of_ne_spherePole hne)
  rw [← e] at hx
  simp [Knot.stereoInv_apply] at hx
  have hpos : (0 : ℝ) < ‖Knot.stereoProj x‖ ^ 2 + 1 := by positivity
  have h2 : ‖Knot.stereoProj x‖ ^ 2 - 1 < 0 := by
    by_contra h
    exact absurd hx (not_lt.2 (div_nonneg (not_lt.1 h) hpos.le))
  nlinarith [norm_nonneg (Knot.stereoProj (x : E4))]

theorem stereoInv_apply_three_neg {y : R3} (hy : ‖y‖ < 1) : (Knot.stereoInv y : E4) 3 < 0 := by
  rw [Knot.stereoInv_apply]
  simp
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg y]) (by positivity)

/-- **The last stage on the cap**: on every direction of the cap, whether in the set or not. -/
theorem toDiffeo_symm_upPoint (p : P) {y : R3} (hy : ‖y‖ ≤ 1) :
    (T.toDiffeo p 1).symm (upPoint y) = (T.gamma p).symm (Knot.stereoInv y) := by
  show (T.view p 1).symm ((squeeze 1).symm (upPoint y)) = _
  rw [← squeeze_stereoInv hy, Diffeomorph.symm_apply_apply]
  rfl

variable {T}

/-- **A fitting twist makes a set point upwards**, exactly as it is read from the aimed point. -/
theorem Fits.toDiffeo_apply {p : P} {C : Set S3} (h : T.Fits p C) {x : S3} (hx : x ∈ C) :
    ∃ y : R3, ‖y‖ < 1 ∧ Knot.stereoInv y = T.gamma p x ∧ T.toDiffeo p 1 x = upPoint y := by
  obtain ⟨y, hy, e⟩ := exists_stereoInv_eq_of_neg (h x hx)
  refine ⟨y, hy, e, ?_⟩
  show squeeze 1 (T.gamma p x) = _
  rw [← e, squeeze_stereoInv hy.le]

/-- A fitting twist does not aim at a point of the set. -/
theorem Fits.ne_turnedPole {p : P} {C : Set S3} (h : T.Fits p C) {x : S3} (hx : x ∈ C) :
    x ≠ turnedPole (T.aim p) := fun e => by
  have h3 := h x hx
  rw [T.gamma_apply, e, Pole.sphereTurn_self, similarity_pole] at h3
  simp [Pole.pole] at h3
  linarith

variable {n : ℕ}

/-- **The moving link of space** that a twist fitting a moving link gives: inside the unit ball,
and seen in the sphere as the image under `gamma`. -/
theorem exists_link {L : P → Knot.Link (𝓡 3) S3 n} (hL : Knot.Link.IsLinkFamily L) {U : Set P}
    (hfit : ∀ p ∈ U, T.Fits p (L p).carrier) :
    ∃ Y : ∀ p ∈ U, Knot.Link (𝓡 3) R3 n,
      (∀ i (p : P) (hp : p ∈ U) (t : ℝ), ‖Y p hp i t‖ < 1 ∧
        Knot.stereoInv (Y p hp i t) = T.gamma p (L p i t)) ∧
      ∀ i, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R3) ∞
        (fun q : P × ℝ => Knot.stereoProj (T.gamma q.1 (L q.1 i q.2) : E4)) (U ×ˢ univ) := by
  have hne : ∀ p ∈ U, ∀ i t, T.gamma p (L p i t) ≠ Knot.spherePole := fun p hp i t e => by
    have h3 := hfit p hp _ (Knot.Link.apply_mem_carrier (L p) i t)
    rw [e, spherePole_eq_pole] at h3
    simp [Pole.pole] at h3
    linarith
  choose Y hY using fun p (hp : p ∈ U) =>
    exists_toSphere_eq ((L p).mapDiffeo (T.gamma p)) fun i t => by
      rw [Knot.Link.mapDiffeo_apply]; exact hne p hp i t
  refine ⟨Y, fun i p hp t => ?_, fun i => ?_⟩
  · have e : Knot.stereoInv (Y p hp i t) = T.gamma p (L p i t) := by
      rw [← Knot.Link.mapDiffeo_apply, ← hY p hp, Knot.Link.toSphere_apply]
    refine ⟨?_, e⟩
    obtain ⟨y, hy, e'⟩ := exists_stereoInv_eq_of_neg
      (hfit p hp _ (Knot.Link.apply_mem_carrier (L p) i t))
    rwa [Knot.stereoInv_injective (e.trans e'.symm)]
  · exact (Knot.contMDiffOn_stereoProj_coe.comp
      ((T.contMDiff_gamma.comp (contMDiff_fst.prodMk (hL i))).contMDiffOn)
        fun q hq => hne q.1 hq.1 i q.2)

end Twist

end Lasagna.GlTwo

end
