/-
Readings of setups joined to the reading of the frame without twists.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Agree
import Canon.Lemmas.Lasagna.GlTwo.Reading.Spun
import Canon.Lemmas.Lasagna.GlTwo.Twist.Lift
import Canon.Lemmas.Lasagna.GlTwo.Twist.Untwist

/-!
# Untwisted readings

If the twists of a setup can be untwisted while the links stay upward, the reading of the setup is
joined by spun readings to one that, from the parameter `1` on, sees the inner balls through the
straightened view alone.

## Main definitions and results

* `Lasagna.GlTwo.Untwisting T C`: an untwisting of a twist over sets of directions, and
  `Lasagna.GlTwo.exists_untwisting`.
* `ConeSetup.untwisted`: the joining reading, with `ConeSetup.sphereValue_untwisted`.
* `ConeSetup.plainMap`, `ConeSetup.untwisted_toFun`: its map from the parameter `1` on.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- An untwisting of a twist over moving sets of directions. -/
structure Untwisting (T : Twist ℝ) (C : ℝ → Set S3) where
  /-- The moving paths. -/
  path : ℝ → ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- They move smoothly. -/
  path_contMDiff' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : (ℝ × ℝ) × S3 => path q.1.1 q.1.2 q.2
  /-- So do their inverses. -/
  path_symm_contMDiff' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : (ℝ × ℝ) × S3 => (path q.1.1 q.1.2).symm q.2
  /-- Up to the parameter `0` they are the twist. -/
  path_of_le' : ∀ u τ x, u ≤ 0 → path u τ x = T.toDiffeo u τ x
  /-- They start at the identity. -/
  path_zero' : ∀ u x, path u 0 x = x
  /-- From the parameter `1` on they are constant. -/
  path_of_one_le' : ∀ u τ x, 1 ≤ u → path u τ x = x
  /-- The bound on the slopes. -/
  bound : ℝ → ℝ
  /-- It is smooth. -/
  bound_contDiff' : ContDiff ℝ ∞ bound
  /-- It is at least `1`. -/
  one_le_bound' : ∀ u, 1 ≤ bound u
  /-- Up to the parameter `0` it is `1`. -/
  bound_of_le' : ∀ u ≤ 0, bound u = 1
  /-- The last stages carry the sets upwards within the bound. -/
  upward' : ∀ u, ∀ x ∈ C u, ∃ y : R3, ‖y‖ < bound u ∧ path u 1 x = upPoint y

/-- **Caps can be untwisted**: some twist fits the sets in a cap about the pole and untwists. -/
theorem exists_untwisting {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {C : ℝ → Set S3}
    (hC : ∀ u, ∀ x ∈ C u, δ ≤ (x : E4) 3) :
    ∃ T : Twist ℝ, (∀ u, T.Fits u (C u)) ∧ Nonempty (Untwisting T C) := by
  obtain ⟨T, hT⟩ := Twist.exists_fits_cap hδ
  obtain ⟨Q, R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := T.exists_untwist hδ hδ1 hT
  exact ⟨T, fun u x hx => hT u x (hC u x hx), ⟨⟨Q, h1, h2, fun u τ x hu => h3 u τ x (by linarith),
    h4, h5, R, h6, h7, h8, fun u x hx => h9 u x (hC u x hx)⟩⟩⟩

namespace Untwisting

variable {T : Twist ℝ} {C : ℝ → Set S3} (U : Untwisting T C)

theorem bound_pos (u : ℝ) : 0 < U.bound u := zero_lt_one.trans_le (U.one_le_bound' u)

/-- Upward directions in the sets are seen through the lift. -/
theorem symm_upLift {u : ℝ} {y : R3} (hy : ‖y‖ ≤ U.bound u) :
    (U.path u 1).symm (upLift (U.bound u) (U.bound_pos u) (Knot.stereoInv y)) =
      (U.path u 1).symm (upPoint y) := by
  rw [upLift_stereoInv _ hy]

/-- The lift sees only upward directions in the sets. -/
theorem upward_of_mem {u : ℝ} {y : R3}
    (h : (U.path u 1).symm (upLift (U.bound u) (U.bound_pos u) (Knot.stereoInv y)) ∈ C u) :
    ‖y‖ < U.bound u := by
  obtain ⟨y', hy', e⟩ := U.upward' u _ h
  rw [Diffeomorph.apply_symm_apply, ← upLift_stereoInv (U.bound_pos u) hy'.le] at e
  rwa [Knot.stereoInv_injective ((upLift _ _).injective e)]

theorem preserves_path (u r : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (U.path u r) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × S3 => ((u, q.1), q.2) :=
    (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
  exact Manifold.Orientation.preserves_of_diffeomorph_family (Manifold.sphereOrientation 3)
    (U.path u) ((U.path_contMDiff'.comp hp).congr fun _ => rfl)
    (Diffeomorph.ext fun x => U.path_zero' u x) r

end Untwisting

namespace ConeSetup

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {F : BallFrame ℝ D} {Tw : ι → Twist ℝ} (X : ConeSetup F Tw)
  (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
  (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)
  (U : ∀ i, Untwisting (Tw i) fun u => F.coneDir i u ⁻¹' (L i).carrier)

/-- The stage that trades the twist for the untwisting. -/
private def tradeStage (i : ι) (u r : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  ((U i).path u (spinTime (X.radius i) (u, r))).symm.trans
    ((Tw i).toDiffeo u (spinTime (X.radius i) (u, r)))

private theorem contMDiff_spinArg (i : ι) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : (ℝ × ℝ) × S3 => (q.1.1, spinTime (X.radius i) q.1) :=
  ((contDiff_fst.prodMk (contDiff_spinTime (X.isRadius' i).contDiff
    (X.isRadius' i).pos)).contMDiff).comp contMDiff_fst

private theorem contMDiff_tradeStage (i : ι) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => X.tradeStage U i q.1.1 q.1.2 q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : (ℝ × ℝ) × S3 =>
      ((U i).path q.1.1 (spinTime (X.radius i) q.1)).symm q.2 :=
    ContMDiff.comp (g := fun q : (ℝ × ℝ) × S3 => ((U i).path q.1.1 q.1.2).symm q.2)
      (f := fun q : (ℝ × ℝ) × S3 => ((q.1.1, spinTime (X.radius i) q.1), q.2))
      (U i).path_symm_contMDiff' ((X.contMDiff_spinArg i).prodMk contMDiff_snd)
  exact ContMDiff.comp (g := fun q : (ℝ × ℝ) × S3 => (Tw i).toDiffeo q.1.1 q.1.2 q.2)
    (f := fun q : (ℝ × ℝ) × S3 => ((q.1.1, spinTime (X.radius i) q.1),
      ((U i).path q.1.1 (spinTime (X.radius i) q.1)).symm q.2))
    (Tw i).contMDiff_toDiffeo ((X.contMDiff_spinArg i).prodMk h1)

private theorem contMDiff_tradeStage_symm (i : ι) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => (X.tradeStage U i q.1.1 q.1.2).symm q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : (ℝ × ℝ) × S3 =>
      ((Tw i).toDiffeo q.1.1 (spinTime (X.radius i) q.1)).symm q.2 :=
    ContMDiff.comp (g := fun q : (ℝ × ℝ) × S3 => ((Tw i).toDiffeo q.1.1 q.1.2).symm q.2)
      (f := fun q : (ℝ × ℝ) × S3 => ((q.1.1, spinTime (X.radius i) q.1), q.2))
      (Tw i).contMDiff_toDiffeo_symm ((X.contMDiff_spinArg i).prodMk contMDiff_snd)
  exact ContMDiff.comp (g := fun q : (ℝ × ℝ) × S3 => (U i).path q.1.1 q.1.2 q.2)
    (f := fun q : (ℝ × ℝ) × S3 => ((q.1.1, spinTime (X.radius i) q.1),
      ((Tw i).toDiffeo q.1.1 (spinTime (X.radius i) q.1)).symm q.2))
    (U i).path_contMDiff' ((X.contMDiff_spinArg i).prodMk h1)

private theorem tradeStage_of_ge (i : ι) (u r : ℝ) (ξ : S3) (h : 3 * X.radius i u ≤ 4 * r) :
    X.tradeStage U i u r ξ = ξ := by
  have e : spinTime (X.radius i) (u, r) = 0 := by
    rw [spinTime, Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_sub_iff_add_le, le_div_iff₀ ((X.isRadius' i).pos u)]
    linarith
  show (Tw i).toDiffeo u (spinTime (X.radius i) (u, r))
    (((U i).path u (spinTime (X.radius i) (u, r))).symm ξ) = ξ
  rw [e, (Tw i).toDiffeo_of_nonpos u le_rfl]
  conv_lhs => rw [← (U i).path_zero' u ξ]
  exact Diffeomorph.symm_apply_apply _ _

/-- The vectors from the cone points of the reading of a setup are the offsets. -/
theorem fromCentre_eq_offset (i : ι) (q : ℝ × (R3 × ℝ)) :
    (X.toReading hfit hpole).fromCentre i q = offset F i q := rfl

private theorem eq_of_near {i j : ι} {q : ℝ × (R3 × ℝ)}
    (h : ‖(X.toReading hfit hpole).fromCentre i q‖ < X.radius i q.1)
    (h' : ‖(X.toReading hfit hpole).fromCentre j q‖ < X.radius j q.1) : i = j := by
  rw [fromCentre_eq_offset] at h h'
  exact X.eq_of_isNear (q := q) h h'

private theorem height_neg_of_near {i : ι} {q : ℝ × (R3 × ℝ)}
    (h : ‖(X.toReading hfit hpole).fromCentre i q‖ < X.radius i q.1) : q.2.2 < 0 := by
  rw [fromCentre_eq_offset] at h
  obtain ⟨p, z⟩ := q
  have hn : X.IsNear i (p, z) := h
  have h2 := X.isWidth'.norm_lt (X.view_of_near hn).1
  exact (F.view.norm_lt_one_iff p z).1 h2

/-- The stages of the untwisting. -/
def untwistStages : (X.toReading hfit hpole).Stages where
  stage := X.tradeStage U
  stage_contMDiff' := X.contMDiff_tradeStage U
  stage_symm_contMDiff' := X.contMDiff_tradeStage_symm U
  radius := X.radius
  radius_continuous' i := (X.isRadius' i).contDiff.continuous
  radius_pos' i := (X.isRadius' i).pos
  apart' _ _ _ h h' := X.eq_of_near hfit hpole h h'
  below' _ _ h := X.height_neg_of_near hfit hpole h
  stage_of_ge' := X.tradeStage_of_ge U

/-- The map that sees the balls through the straightened view alone. -/
def plainMap (q : ℝ × (R3 × ℝ)) : E4 :=
  open Classical in
  collapse F X.width (q.1, if h : ∃ i, X.IsNear i q then
    F.coord h.choose (q.1, straight (F.chartMap h.choose) (X.radius h.choose)
      (q.1, offset F h.choose q)) else F.view.toFun q)

/-- How an inner sphere is seen while untwisting. -/
def untwistInput (i : ι) (u : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  ((upLift ((U i).bound u) ((U i).bound_pos u)).trans ((U i).path u 1).symm).trans (F.coneDir i u)

variable {X hfit hpole U}

theorem isOff_move (q : ℝ × (R3 × ℝ)) :
    IsOff F ((X.untwistStages hfit hpole U).move q) ↔ IsOff F q :=
  forall_congr' fun _ => not_congr (X.untwistStages hfit hpole U).move_eq_centre_iff

/-- Round a place the spun map is the inner sphere after the last untwisted stage. -/
theorem coneMap_move_of_le {i : ι} {q : ℝ × (R3 × ℝ)}
    (h : 2 * ‖offset F i q‖ ≤ X.radius i q.1) (hq : IsOff F q) {ξ : S3}
    (hξ : ‖offset F i q‖⁻¹ • offset F i q = ξ) :
    X.coneMap ((X.untwistStages hfit hpole U).move q) = (D.ball i).sphereMap
      (F.coneDir i q.1 (((U i).path q.1 1).symm ξ)) := by
  set S := X.untwistStages hfit hpole U
  have hr : 0 < ‖offset F i q‖ := norm_pos_iff.2 (offset_ne_zero (hq i))
  have hn : S.IsNear i q := by
    show ‖offset F i q‖ < X.radius i q.1
    linarith
  have et : spinTime (X.radius i) (q.1, ‖offset F i q‖) = 1 := by
    rw [spinTime, Real.smoothTransition.zero_of_nonpos, sub_zero]
    rw [sub_nonpos, div_le_iff₀ ((X.isRadius' i).pos q.1)]
    linarith
  set η : S3 := (Tw i).toDiffeo q.1 1 (((U i).path q.1 1).symm ξ)
  have ht : offset F i (S.move q) = ‖offset F i q‖ • (η : E4) := by
    rw [← X.fromCentre_eq_offset hfit hpole, S.fromCentre_move hn]
    show sphereWise (X.tradeStage U i q.1) (offset F i q) = _
    conv_lhs => rw [show offset F i q = ‖offset F i q‖ • (ξ : E4) by rw [← hξ, smul_inv_smul₀ hr.ne']]
    rw [sphereWise_smul _ hr, tradeStage, et]
    rfl
  have hnorm : ‖offset F i (S.move q)‖ = ‖offset F i q‖ := by
    rw [ht, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 η.2, mul_one]
  rw [X.coneMap_of_le (q := S.move q) (by rw [hnorm]; exact h) ((isOff_move q).2 hq i) (ξ := η)
    (by rw [hnorm, ht, inv_smul_smul₀ hr.ne']), Reading.Stages.fst_move,
    Diffeomorph.symm_apply_apply]

theorem mem_pre_iff {q : ℝ × (R3 × ℝ)} :
    q ∈ (X.untwistStages hfit hpole U).pre ↔
      IsOff F q ∧ X.coneMap ((X.untwistStages hfit hpole U).move q) ∈ D.surface.carrier :=
  and_congr_left' (isOff_move q)

/-- Round a place the spun surface is the cone on the link, within the bound. -/
theorem mem_untwisted_cone {i : ι} {q : ℝ × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1) :
    (q ∈ (X.untwistStages hfit hpole U).pre ↔ (F.place i q.1).2 < q.2.2 ∧
      untwistInput U i q.1 (skyPoint (slopeFrom (F.place i q.1) q.2)) ∈ (L i).carrier) ∧
    (q ∈ (X.untwistStages hfit hpole U).pre →
      ‖Knot.mirrorMap (slopeFrom (F.place i q.1) q.2)‖ < (U i).bound q.1) := by
  set c := F.place i q.1
  have key : q ∈ (X.untwistStages hfit hpole U).pre → c.2 < q.2.2 ∧
      ‖Knot.mirrorMap (slopeFrom c q.2)‖ < (U i).bound q.1 ∧
      untwistInput U i q.1 (skyPoint (slopeFrom c q.2)) ∈ (L i).carrier := fun hm => by
    obtain ⟨hq, hS⟩ := mem_pre_iff.1 hm
    have hr : 0 < ‖offset F i q‖ := norm_pos_iff.2 (offset_ne_zero (hq i))
    set ξ : S3 := ⟨‖offset F i q‖⁻¹ • offset F i q, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])⟩
    rw [coneMap_move_of_le (X.two_mul_offset_le h) hq (ξ := ξ) rfl,
      sphereMap_mem_carrier_iff] at hS
    obtain ⟨y, hy, e'⟩ := (U i).upward' q.1 _ hS
    rw [Diffeomorph.apply_symm_apply] at e'
    have ht : 0 < q.2.2 - c.2 := by
      have h3 := upPoint_apply_three_pos y
      rw [← e'] at h3
      simp only [ξ, offset, spaceTime_symm_apply] at h3
      simp at h3
      exact pos_of_mul_pos_right h3 (inv_nonneg.2 (norm_nonneg _))
    have e2 : y = Knot.mirrorMap (slopeFrom c q.2) :=
      upPoint_injective (e'.symm.trans (Subtype.ext (inv_norm_smul_offset (sub_pos.1 ht))))
    refine ⟨sub_pos.1 ht, e2 ▸ hy, ?_⟩
    show F.coneDir i q.1 (((U i).path q.1 1).symm
      (upLift _ ((U i).bound_pos q.1) (Knot.stereoInv (Knot.mirrorMap (slopeFrom c q.2))))) ∈ _
    rw [← e2, (U i).symm_upLift hy.le, ← e']
    exact hS
  refine ⟨⟨fun hm => ⟨(key hm).1, (key hm).2.2⟩, fun ⟨ht, hL⟩ => ?_⟩, fun hm => (key hm).2.1⟩
  have hne : q.2 ≠ c := fun e => by rw [e] at ht; exact lt_irrefl _ ht
  have hq := X.isOff_of_dist_lt h hne
  have hy : ‖Knot.mirrorMap (slopeFrom c q.2)‖ < (U i).bound q.1 := (U i).upward_of_mem hL
  refine mem_pre_iff.2 ⟨hq, ?_⟩
  rw [coneMap_move_of_le (X.two_mul_offset_le h) hq (ξ := upPoint (Knot.mirrorMap (slopeFrom c q.2)))
    (inv_norm_smul_offset ht), sphereMap_mem_carrier_iff, ← (U i).symm_upLift hy.le]
  exact hL

theorem dist_le_bound_mul {i : ι} {q : ℝ × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1)
    (hm : q ∈ (X.untwistStages hfit hpole U).pre) :
    dist q.2 (F.place i q.1) ≤ (U i).bound q.1 * (q.2.2 - (F.place i q.1).2) := by
  obtain ⟨hiff, hlt⟩ := X.mem_untwisted_cone (hfit := hfit) (hpole := hpole) (U := U) h
  have ht : 0 < q.2.2 - (F.place i q.1).2 := sub_pos.2 (hiff.1 hm).1
  have hs := hlt hm
  rw [norm_mirrorMap, slopeFrom, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
    inv_mul_lt_iff₀ ht] at hs
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, Real.norm_of_nonneg ht.le]
  exact max_le (by linarith) (le_mul_of_one_le_left ht.le ((U i).one_le_bound' q.1))

variable (X hfit hpole U)

/-- **The reading that joins the reading of the setup to the untwisted one.** -/
def untwisted : Reading ℝ D :=
  Reading.spun (X.untwistStages hfit hpole U) X.ballRadius X.continuous_ballRadius
    (fun p => (X.ballRadius_spec p).1) (fun _ => le_rfl) (fun u => (∏ i, (U i).bound u)⁻¹)
    ((contDiff_prod fun i _ => (U i).bound_contDiff').inv fun u =>
      (Finset.prod_pos fun i _ => (U i).bound_pos u).ne')
    (fun u => inv_pos.2 (Finset.prod_pos fun i _ => (U i).bound_pos u)) (untwistInput U)
    (fun i u => ((preserves_upLift _ ((U i).bound_pos u)).diffeomorph_trans
      ((U i).preserves_path u 1).diffeomorph_symm).diffeomorph_trans (F.preserves_coneDir i u))
    (fun i => by
      have h1 := contMDiff_upLift (U i).bound_contDiff' (U i).bound_pos
      have h2 := (U i).path_symm_contMDiff'.comp
        (((contDiff_id.prodMk (contDiff_const (c := (1 : ℝ)))).contMDiff.comp contMDiff_fst).prodMk
          h1)
      exact ((F.contMDiff_coneDir i).comp (contMDiff_fst.prodMk h2)).congr fun _ => rfl)
    (fun i => by
      have h1 := (U i).path_contMDiff'.comp
        (((contDiff_id.prodMk (contDiff_const (c := (1 : ℝ)))).contMDiff.comp contMDiff_fst).prodMk
          (F.contMDiff_coneDir_symm i))
      exact ((contMDiff_upLift_symm (U i).bound_contDiff' (U i).bound_pos).comp
        (contMDiff_fst.prodMk h1)).congr fun _ => rfl)
    (fun p i z hm hz => by
      have h := dist_le_bound_mul (q := (p, z)) hz hm
      classical
      have hle : (U i).bound p ≤ ∏ j, (U j).bound p :=
        le_of_le_of_eq (le_mul_of_one_le_right ((U i).bound_pos p).le
          (Finset.one_le_prod (s := (Finset.univ : Finset ι).erase i) fun j _ =>
            (U j).one_le_bound' p)) (Finset.mul_prod_erase _ (fun j => (U j).bound p)
              (Finset.mem_univ i))
      have ht := ((X.mem_untwisted_cone (q := (p, z)) hz).1.1 hm).1
      rw [inv_mul_le_iff₀ (Finset.prod_pos fun j _ => (U j).bound_pos p)]
      exact h.trans (mul_le_mul_of_nonneg_right hle (sub_nonneg.2 ht.le)))
    (fun p i z hz => (X.mem_untwisted_cone (q := (p, z)) hz).1)
    fun p i z hz hm => by
      set S := X.untwistStages hfit hpole U
      have ht := ((X.mem_untwisted_cone (q := (p, z)) hz).1.1 hm).1
      have hlt := (X.mem_untwisted_cone (q := (p, z)) hz).2 hm
      have hc : Continuous fun q : ℝ × (R3 × ℝ) => F.place i q.1 :=
        (F.contDiff_placeOf i).continuous.comp continuous_fst
      have h1 : ∀ᶠ q in 𝓝 (p, z), dist q.2 (F.place i q.1) < X.ballRadius q.1 :=
        (continuous_snd.dist hc).continuousAt.eventually_lt
          (X.continuous_ballRadius.comp continuous_fst).continuousAt hz
      have h2 : ∀ᶠ q in 𝓝 (p, z), (F.place i q.1).2 < q.2.2 :=
        hc.snd.continuousAt.eventually_lt continuous_snd.snd.continuousAt ht
      have hsl : ContinuousAt (fun q : ℝ × (R3 × ℝ) => slopeFrom (F.place i q.1) q.2) (p, z) :=
        ((continuous_snd.snd.sub hc.snd).continuousAt.inv₀ (sub_pos.2 ht).ne').smul
          (continuous_snd.fst.sub hc.fst).continuousAt
      have h3 : ∀ᶠ q in 𝓝 (p, z),
          ‖Knot.mirrorMap (slopeFrom (F.place i q.1) q.2)‖ < (U i).bound q.1 :=
        (Knot.mirrorMap.continuous.continuousAt.comp hsl).norm.eventually_lt
          ((U i).bound_contDiff'.continuous.comp continuous_fst).continuousAt hlt
      filter_upwards [h1, h2, h3] with q h1 h2 h3
      have hne : q.2 ≠ F.place i q.1 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
      show X.coneMap (S.move q) = _
      rw [coneMap_move_of_le (X.two_mul_offset_le h1) (X.isOff_of_dist_lt h1 hne)
        (inv_norm_smul_offset h2), ← (U i).symm_upLift h3.le]
      rfl

theorem centre_untwisted : (X.untwisted hfit hpole U).centre = F.place := rfl

theorem mem_untwisted_iff (q : ℝ × (R3 × ℝ)) :
    q ∈ (X.untwisted hfit hpole U).dom ↔ IsOff F q := by
  show IsOff F ((X.untwistStages hfit hpole U).move q) ∧ IsOff F q ↔ _
  rw [isOff_move, and_self_iff]

/-- **From the parameter `1` on the map is the plain one.** -/
theorem untwisted_toFun {q : ℝ × (R3 × ℝ)} (hq : 1 ≤ q.1) (hoff : IsOff F q) :
    (X.untwisted hfit hpole U).toFun q = X.plainMap q := by
  set S := X.untwistStages hfit hpole U
  show X.coneMap (S.move q) = _
  by_cases h : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h
    have hr : 0 < ‖offset F i q‖ := norm_pos_iff.2 (offset_ne_zero (hoff i))
    have hn : S.IsNear i q := hi
    have hv : offset F i (S.move q) = sphereWise (X.tradeStage U i q.1) (offset F i q) := by
      rw [← X.fromCentre_eq_offset hfit hpole, S.fromCentre_move hn]
      rfl
    have hnear : X.IsNear i (S.move q) := by
      show ‖offset F i (S.move q)‖ < _
      rw [hv, norm_sphereWise]
      exact hi
    have hs : spin (Tw i) (X.radius i) (q.1, offset F i (S.move q)) = offset F i q := by
      obtain ⟨ξ, hξ⟩ : ∃ ξ : S3, offset F i q = ‖offset F i q‖ • (ξ : E4) :=
        ⟨Manifold.SphereCone.radial Pole.pole (offset F i q),
          (Manifold.SphereCone.norm_smul_radial Pole.pole (offset_ne_zero (hoff i))).symm⟩
      rw [hv, hξ, sphereWise_smul _ hr, spin, sphereWise_smul _ hr]
      congr 2
      set τ := spinTime (X.radius i) (q.1, ‖offset F i q‖)
      show ((Tw i).toDiffeo q.1 τ).symm ((Tw i).toDiffeo q.1 τ (((U i).path q.1 τ).symm ξ)) = ξ
      rw [Diffeomorph.symm_apply_apply]
      conv_lhs => rw [← (U i).path_of_one_le' q.1 τ ξ hq]
      exact Diffeomorph.symm_apply_apply _ _
    have e : X.bent (S.move q) = F.coord i (q.1, straight (F.chartMap i) (X.radius i)
        (q.1, offset F i q)) := by
      rw [X.bent_of_near hnear, straightMap, Reading.Stages.fst_move, hs]
    have h' : ∃ j, X.IsNear j q := ⟨i, hi⟩
    rw [coneMap, Reading.Stages.fst_move, e, plainMap, dif_pos h']
    obtain rfl := X.eq_of_isNear h'.choose_spec hi
    rfl
  · rw [S.move_of_not_near (not_exists.1 h), coneMap, bent, plainMap, dif_neg h, dif_neg h]

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ}

/-- **The joining reading has the value of the reading of the setup.** -/
theorem sphereValue_untwisted (e : ∑ i, d i = m) :
    (X.untwisted hfit hpole U).sphereValue B Bp 0 e =
      (X.toReading hfit hpole).sphereValue B Bp 0 e := by
  set S := X.untwistStages hfit hpole U
  have hfix : ∀ z, S.move ((0 : ℝ), z) = (0, z) := fun z => by
    by_cases h : ∃ i, S.IsNear i ((0 : ℝ), z)
    · obtain ⟨i, hi⟩ := h
      rw [S.move_of_near hi, Reading.Stages.turned, sphereWise_of_eq_id _ fun ξ => ?_,
        Reading.centre_add_fromCentre]
      set τ := spinTime (X.radius i) ((0 : ℝ), ‖(X.toReading hfit hpole).fromCentre i (0, z)‖)
      show (Tw i).toDiffeo 0 τ (((U i).path 0 τ).symm ξ) = ξ
      rw [← (U i).path_of_le' 0 τ _ le_rfl, Diffeomorph.apply_symm_apply]
    · exact S.move_of_not_near (not_exists.1 h)
  refine Reading.sphereValue_congr (Ψ := X.toReading hfit hpole)
    (Ψ' := X.untwisted hfit hpole U) B Bp (fun _ => rfl) (fun z => ?_) (fun z hz _ => ?_)
    (fun i => ?_) (.refl_preimage_carrier ((X.toReading hfit hpole).output 0) T) e
  · show IsOff F _ ∧ X.coneMap _ ∈ _ ↔
      (IsOff F (S.move _) ∧ IsOff F _) ∧ X.coneMap (S.move _) ∈ _
    rw [hfix, and_self_iff]
  · exact Eventually.of_forall fun w => congrArg X.coneMap (hfix w)
  · have e' : (X.untwisted hfit hpole U).input i 0 = (X.toReading hfit hpole).input i 0 := by
      refine Diffeomorph.ext fun x => ?_
      show F.coneDir i 0 (((U i).path 0 1).symm (upLift _ ((U i).bound_pos 0) x)) =
        F.coneDir i 0 (((Tw i).gamma 0).symm x)
      congr 1
      refine ((U i).path 0 1).injective ?_
      show (U i).path 0 1 (((U i).path 0 1).symm (upLift ((U i).bound 0) ((U i).bound_pos 0) x)) =
        (U i).path 0 1 (((Tw i).gamma 0).symm x)
      rw [Diffeomorph.apply_symm_apply, (U i).path_of_le' 0 1 _ le_rfl,
        upLift_of_eq_one ((U i).bound_pos 0) ((U i).bound_of_le' 0 le_rfl)]
      show _ = squeeze 1 ((Tw i).view 0 1 (((Tw i).gamma 0).symm x))
      rw [← Twist.gamma, Diffeomorph.apply_symm_apply]
    rw [e']
    exact .refl_preimage_carrier ((X.toReading hfit hpole).input i 0) (L i)

end ConeSetup

end Lasagna.GlTwo

end
