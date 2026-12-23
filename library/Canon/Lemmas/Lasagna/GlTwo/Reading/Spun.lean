/-
Readings after maps of space-time that keep the spheres round the cone points.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic

/-!
# Spun readings

Stages round the cone points of a reading are moving diffeomorphisms of the sphere over the radii,
the identity from three quarters of moving radii on, whose balls are apart and below height `0`.
They give a map of space-time that keeps the spheres round the cone points.  A reading preceded by
it is a reading with the same cone points and the same output, once the directions of its cones
are described.

## Main definitions and results

* `Reading.Stages`, `Stages.move`: stages and their map of space-time.
* `Reading.spun`: the reading preceded by the map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinates of space-time are bounded by the norm of the vector. -/
theorem norm_spaceTime_le (v : E4) : ‖spaceTime v‖ ≤ ‖v‖ := by
  rw [spaceTime_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Knot.norm_sq_eq_sum_three, Knot.norm_sq_eq_sum_four]
    simp
    nlinarith [sq_nonneg (v 3)]
  · exact PiLp.norm_apply_le v 3

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

/-- The vector from a cone point. -/
def fromCentre (i : ι) (q : P × (R3 × ℝ)) : E4 := spaceTime.symm (q.2 - Ψ.centre i q.1)

theorem contDiff_fromCentre (i : ι) : ContDiff ℝ ∞ (Ψ.fromCentre i) :=
  spaceTime.symm.contDiff.comp (contDiff_snd.sub ((Ψ.centre_contDiff' i).comp contDiff_fst))

theorem centre_add_fromCentre (i : ι) (q : P × (R3 × ℝ)) :
    Ψ.centre i q.1 + spaceTime (Ψ.fromCentre i q) = q.2 := by
  simp [fromCentre]

theorem fromCentre_eq_zero {i : ι} {q : P × (R3 × ℝ)} :
    Ψ.fromCentre i q = 0 ↔ q.2 = Ψ.centre i q.1 := by
  simp [fromCentre, sub_eq_zero]

/-- Stages round the cone points. -/
structure Stages where
  /-- The stages over the radii. -/
  stage : ι → P → ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- They move smoothly. -/
  stage_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : (P × ℝ) × S3 => stage i q.1.1 q.1.2 q.2
  /-- So do their inverses. -/
  stage_symm_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : (P × ℝ) × S3 => (stage i q.1.1 q.1.2).symm q.2
  /-- The radii. -/
  radius : ι → P → ℝ
  /-- They vary continuously. -/
  radius_continuous' : ∀ i, Continuous (radius i)
  /-- They are positive. -/
  radius_pos' : ∀ i p, 0 < radius i p
  /-- The balls are apart. -/
  apart' : ∀ i j q, ‖Ψ.fromCentre i q‖ < radius i q.1 → ‖Ψ.fromCentre j q‖ < radius j q.1 → i = j
  /-- They are below height `0`. -/
  below' : ∀ i q, ‖Ψ.fromCentre i q‖ < radius i q.1 → q.2.2 < 0
  /-- From three quarters of the radius on the stages are the identity. -/
  stage_of_ge' : ∀ i p r ξ, 3 * radius i p ≤ 4 * r → stage i p r ξ = ξ

namespace Stages

variable {Ψ} (S : Ψ.Stages)

/-- The moved vector from a cone point. -/
def turned (i : ι) (q : P × (R3 × ℝ)) : E4 := sphereWise (S.stage i q.1) (Ψ.fromCentre i q)

@[simp] theorem norm_turned (i : ι) (q : P × (R3 × ℝ)) :
    ‖S.turned i q‖ = ‖Ψ.fromCentre i q‖ := norm_sphereWise _ _

/-- The point is in a ball of the stages. -/
def IsNear (i : ι) (q : P × (R3 × ℝ)) : Prop := ‖Ψ.fromCentre i q‖ < S.radius i q.1

theorem isOpen_isNear (i : ι) : IsOpen {q | S.IsNear i q} :=
  isOpen_lt (Ψ.contDiff_fromCentre i).continuous.norm
    ((S.radius_continuous' i).comp continuous_fst)

open Classical in
/-- The map of space-time of the stages, over the parameters. -/
def move (q : P × (R3 × ℝ)) : P × (R3 × ℝ) :=
  (q.1, if h : ∃ i, S.IsNear i q then Ψ.centre h.choose q.1 + spaceTime (S.turned h.choose q)
    else q.2)

@[simp] theorem fst_move (q : P × (R3 × ℝ)) : (S.move q).1 = q.1 := rfl

theorem move_of_near {i : ι} {q : P × (R3 × ℝ)} (h : S.IsNear i q) :
    S.move q = (q.1, Ψ.centre i q.1 + spaceTime (S.turned i q)) := by
  have h' : ∃ j, S.IsNear j q := ⟨i, h⟩
  rw [move, dif_pos h']
  obtain rfl := S.apart' _ _ q h'.choose_spec h
  rfl

/-- Where the stages are the identity the map moves nothing. -/
theorem move_of_far {q : P × (R3 × ℝ)}
    (h : ∀ i, 3 * S.radius i q.1 ≤ 4 * ‖Ψ.fromCentre i q‖) : S.move q = q := by
  by_cases h' : ∃ i, S.IsNear i q
  · obtain ⟨i, hi⟩ := h'
    rw [S.move_of_near hi, turned, sphereWise_of_eq_id _ fun ξ => S.stage_of_ge' i _ _ ξ (h i),
      Ψ.centre_add_fromCentre]
  · rw [move, dif_neg h']

theorem move_of_not_near {q : P × (R3 × ℝ)} (h : ∀ i, ¬ S.IsNear i q) : S.move q = q := by
  rw [move, dif_neg (not_exists.2 h)]

theorem move_of_nonneg {q : P × (R3 × ℝ)} (hq : 0 ≤ q.2.2) : S.move q = q :=
  S.move_of_not_near fun i hi => (S.below' i q hi).not_ge hq

theorem fromCentre_move {i : ι} {q : P × (R3 × ℝ)} (h : S.IsNear i q) :
    Ψ.fromCentre i (S.move q) = S.turned i q := by
  rw [S.move_of_near h]
  simp [fromCentre]

/-- Cone points and only they go to cone points. -/
theorem move_eq_centre_iff {i : ι} {q : P × (R3 × ℝ)} :
    (S.move q).2 = Ψ.centre i q.1 ↔ q.2 = Ψ.centre i q.1 := by
  by_cases h : ∃ j, S.IsNear j q
  · obtain ⟨j, hj⟩ := h
    have key : ∀ x : P × (R3 × ℝ), x.1 = q.1 → ‖Ψ.fromCentre j x‖ = ‖Ψ.fromCentre j q‖ →
        x.2 = Ψ.centre i q.1 → i = j := fun x h1 h2 h3 => by
      refine S.apart' i j x ?_ ?_
      · rw [Ψ.fromCentre_eq_zero.2 (h3.trans (by rw [h1])), norm_zero]
        exact S.radius_pos' i _
      · rw [h2, h1]
        exact hj
    have hn : ‖Ψ.fromCentre j (S.move q)‖ = ‖Ψ.fromCentre j q‖ := by
      rw [S.fromCentre_move hj, norm_turned]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain rfl := key (S.move q) rfl hn e
      exact Ψ.fromCentre_eq_zero.1 (norm_eq_zero.1
        (hn ▸ norm_eq_zero.2 (Ψ.fromCentre_eq_zero.2 e)))
    · obtain rfl := key q rfl rfl e
      exact Ψ.fromCentre_eq_zero.1 (norm_eq_zero.1
        (hn.symm ▸ norm_eq_zero.2 (Ψ.fromCentre_eq_zero.2 e)))
  · rw [S.move_of_not_near (not_exists.1 h)]

theorem eventually_far {q : P × (R3 × ℝ)} (h : ∀ i, ¬ S.IsNear i q) :
    ∀ᶠ x in 𝓝 q, S.move x = x := by
  refine (eventually_all.2 fun i => ?_).mono fun x hx => S.move_of_far fun i => le_of_lt (hx i)
  refine (continuous_const.mul ((S.radius_continuous' i).comp continuous_fst)).continuousAt
    |>.eventually_lt (continuous_const.mul
      (Ψ.contDiff_fromCentre i).continuous.norm).continuousAt ?_
  show 3 * S.radius i q.1 < 4 * ‖Ψ.fromCentre i q‖
  linarith [not_lt.1 (h i), S.radius_pos' i q.1]

theorem contDiffAt_move {q : P × (R3 × ℝ)} (hq : ∀ i, q.2 ≠ Ψ.centre i q.1) :
    ContDiffAt ℝ ∞ S.move q := by
  by_cases h : ∃ i, S.IsNear i q
  · obtain ⟨i, hi⟩ := h
    refine (contDiffAt_fst.prodMk (((Ψ.centre_contDiff' i).contDiffAt.comp q contDiffAt_fst).add
      (spaceTime.contDiff.contDiffAt.comp q ?_))).congr_of_eventuallyEq
      (eventually_of_mem ((S.isOpen_isNear i).mem_nhds hi) fun x hx => S.move_of_near hx)
    exact (contDiffAt_sphereWise (S.stage_contMDiff' i) (p := q.1)
      (fun e => hq i (Ψ.fromCentre_eq_zero.1 e))).comp q
        (f := fun x => (x.1, Ψ.fromCentre i x))
        (contDiffAt_fst.prodMk (Ψ.contDiff_fromCentre i).contDiffAt)
  · exact contDiffAt_id.congr_of_eventuallyEq (S.eventually_far (not_exists.1 h))

theorem continuous_move : Continuous S.move := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : ∀ i, q.2 ≠ Ψ.centre i q.1
  · exact (S.contDiffAt_move hq).continuousAt
  push Not at hq
  obtain ⟨i, hi⟩ := hq
  have hn : S.IsNear i q := by
    rw [IsNear, Ψ.fromCentre_eq_zero.2 hi, norm_zero]
    exact S.radius_pos' i _
  have ht : ContinuousAt (S.turned i) q := by
    have h0 : S.turned i q = 0 := norm_eq_zero.1 (by
      rw [norm_turned, Ψ.fromCentre_eq_zero.2 hi, norm_zero])
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun x => (S.norm_turned i x).le) ?_
    have := (Ψ.contDiff_fromCentre i).continuous.norm.tendsto q
    rwa [Ψ.fromCentre_eq_zero.2 hi, norm_zero] at this
  exact (continuousAt_fst.prodMk (((Ψ.centre_contDiff' i).continuous.continuousAt.comp
    continuousAt_fst).add (spaceTime.continuous.continuousAt.comp ht))).congr
      (eventually_of_mem ((S.isOpen_isNear i).mem_nhds hn) fun x hx => (S.move_of_near hx).symm)

/-- Off the cone points the map of each slice is a local diffeomorphism. -/
theorem exists_fderiv_move {q : P × (R3 × ℝ)} (hq : ∀ i, q.2 ≠ Ψ.centre i q.1) (w : R3 × ℝ) :
    ∃ v, fderiv ℝ S.move q (0, v) = (0, w) := by
  have hm := ((S.contDiffAt_move hq).differentiableAt (by simp)).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  by_cases h : ∃ i, S.IsNear i q
  · obtain ⟨i, hi⟩ := h
    set v₀ := Ψ.fromCentre i q
    have hv : v₀ ≠ 0 := fun e => hq i (Ψ.fromCentre_eq_zero.1 e)
    have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
        fun x : ℝ × S3 => ((q.1, x.1), x.2) :=
      (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
    obtain ⟨u, hu⟩ := (bijective_fderiv_sphereWise (S.stage i q.1)
      ((S.stage_contMDiff' i).comp hg) ((S.stage_symm_contMDiff' i).comp hg) hv).2
      (spaceTime.symm w)
    refine ⟨spaceTime u, ?_⟩
    have hd : DifferentiableAt ℝ (sphereWise (S.stage i q.1)) v₀ :=
      ((contDiffAt_sphereWise (S.stage_contMDiff' i) (p := q.1) hv).differentiableAt
        (by simp)).comp (f := fun v => (q.1, v)) v₀
          ((differentiableAt_const q.1).prodMk differentiableAt_id)
    have he : (fun z => S.move (q.1, z)) =ᶠ[𝓝 q.2] fun z => (q.1, Ψ.centre i q.1 +
        spaceTime (sphereWise (S.stage i q.1) (spaceTime.symm (z - Ψ.centre i q.1)))) :=
      eventually_of_mem (((S.isOpen_isNear i).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hi) fun z hz => S.move_of_near hz
    have h1 := (hasFDerivAt_const q.1 q.2).prodMk ((spaceTime.hasFDerivAt.comp q.2
      (hd.hasFDerivAt.comp q.2 (f := fun z => spaceTime.symm (z - Ψ.centre i q.1))
        (spaceTime.symm.hasFDerivAt.comp q.2
          ((hasFDerivAt_id q.2).sub_const (Ψ.centre i q.1))))).const_add (Ψ.centre i q.1))
    have e := DFunLike.congr_fun (hm.unique (h1.congr_of_eventuallyEq he)) (spaceTime u)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e
    rw [e]
    simp [hu]
  · refine ⟨w, ?_⟩
    have he : (fun z => S.move (q.1, z)) =ᶠ[𝓝 q.2] fun z => (q.1, z) :=
      ((continuous_const.prodMk continuous_id).tendsto q.2).eventually
        (S.eventually_far (not_exists.1 h))
    have e := DFunLike.congr_fun
      (hm.unique ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).congr_of_eventuallyEq he)) w
    simpa using e

/-- The preimage of the surface after the map. -/
def pre : Set (P × (R3 × ℝ)) :=
  {q | S.move q ∈ Ψ.dom ∧ Ψ.toFun (S.move q) ∈ D.surface.carrier}

theorem off_of_mem_pre {q : P × (R3 × ℝ)} (h : q ∈ S.pre) (i : ι) : q.2 ≠ Ψ.centre i q.1 :=
  fun e => Ψ.ne_centre' _ h.1 h.2 i (S.move_eq_centre_iff.2 e)

theorem isClosed_pre : IsClosed (S.pre ∪ {q | ∃ i, q.2 = Ψ.centre i q.1}) := by
  convert Ψ.isClosed'.preimage S.continuous_move using 1
  ext q
  simp only [pre, mem_union, mem_ofPred_eq, mem_preimage, fst_move, S.move_eq_centre_iff]

theorem bounded_pre (p₀ : P) : ∃ U ∈ 𝓝 p₀,
    (∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ x, (p, (x, t)) ∉ S.pre) ∧
    ∀ R', ∃ R, ∀ p ∈ U, ∀ t ≤ R', ∀ x, (p, (x, t)) ∈ S.pre → ‖x‖ ≤ R := by
  obtain ⟨U, hU, ⟨t₀, ht₀⟩, hR⟩ := Ψ.bounded' p₀
  set C : ι → P → ℝ := fun i p => ‖Ψ.centre i p‖ + S.radius i p
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ i, C i p < C i p₀ + 1 := eventually_all.2 fun i =>
    (((Ψ.centre_contDiff' i).continuous.norm.add (S.radius_continuous' i)).continuousAt
      ).eventually_lt_const (lt_add_one _)
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => C i p₀ + 1).bddAbove
  have hfix : ∀ p, (∀ i, C i p < C i p₀ + 1) → ∀ z : R3 × ℝ, B < ‖z‖ → S.move (p, z) = (p, z) :=
    fun p hp z hz => S.move_of_not_near fun i hi => by
      have h1 := norm_spaceTime_le (Ψ.fromCentre i (p, z))
      have h2 : ‖z‖ ≤ ‖Ψ.centre i p‖ + ‖spaceTime (Ψ.fromCentre i (p, z))‖ := by
        conv_lhs => rw [show z = _ from (Ψ.centre_add_fromCentre i (p, z)).symm]
        exact norm_add_le _ _
      have h3 := hB ⟨i, rfl⟩
      have h4 := hp i
      simp only [C, IsNear] at h3 h4 hi
      linarith
  refine ⟨U ∩ {p | ∀ i, C i p < C i p₀ + 1}, inter_mem hU hev,
    ⟨min t₀ (-B - 1), fun p hp t ht x hx => ?_⟩, fun R' => ?_⟩
  · have hn : B < ‖((x, t) : R3 × ℝ)‖ := lt_of_lt_of_le
      (by rw [Real.norm_eq_abs]; linarith [ht.trans (min_le_right _ _), neg_le_abs t] : B < ‖t‖)
      (norm_snd_le ((x, t) : R3 × ℝ))
    obtain ⟨h1, h2⟩ := hx
    rw [hfix p hp.2 _ hn] at h1 h2
    exact ht₀ p hp.1 t (ht.trans (min_le_left _ _)) x h1 h2
  · obtain ⟨R, hR⟩ := hR R'
    refine ⟨max R B, fun p hp t ht x hx => le_of_not_gt fun hlt => ?_⟩
    have hn : B < ‖((x, t) : R3 × ℝ)‖ :=
      lt_of_lt_of_le ((le_max_right R B).trans_lt hlt) (norm_fst_le ((x, t) : R3 × ℝ))
    obtain ⟨h1, h2⟩ := hx
    rw [hfix p hp.2 _ hn] at h1 h2
    exact absurd (hR p hp.1 t ht x h1 h2) (not_le.2 ((le_max_left R B).trans_lt hlt))

end Stages

variable {Ψ}

/-- **The spun reading**: preceded by the map of the stages, with the directions of its cones. -/
def spun (S : Ψ.Stages) (eta : P → ℝ) (heta : Continuous eta) (hpos : ∀ p, 0 < eta p)
    (hle : ∀ p, eta p ≤ Ψ.eta p) (tilt : P → ℝ) (htilt : ContDiff ℝ ∞ tilt)
    (htilt' : ∀ p, 0 < tilt p) (input : ι → P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hpres : ∀ i p, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (input i p))
    (hsm : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => input i q.1 q.2)
    (hsm' : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
      fun q : P × S3 => (input i q.1).symm q.2)
    (habove : ∀ p i z, (p, z) ∈ S.pre → dist z (Ψ.centre i p) < eta p →
      tilt p * dist z (Ψ.centre i p) ≤ z.2 - (Ψ.centre i p).2)
    (hgerm : ∀ p i z, dist z (Ψ.centre i p) < eta p → ((p, z) ∈ S.pre ↔
      (Ψ.centre i p).2 < z.2 ∧ input i p (skyPoint (slopeFrom (Ψ.centre i p) z)) ∈ (L i).carrier))
    (hgermEq : ∀ p i z, dist z (Ψ.centre i p) < eta p → (p, z) ∈ S.pre → ∀ᶠ q in 𝓝 (p, z),
      Ψ.toFun (S.move q) =
        (D.ball i).sphereMap (input i q.1 (skyPoint (slopeFrom (Ψ.centre i q.1) q.2)))) :
    Reading P D where
  dom := S.move ⁻¹' Ψ.dom ∩ {q | ∀ i, q.2 ≠ Ψ.centre i q.1}
  isOpen_dom' := by
    refine (Ψ.isOpen_dom'.preimage S.continuous_move).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isClosed_eq continuous_snd
      ((Ψ.centre_contDiff' i).continuous.comp continuous_fst)).isOpen_compl
  toFun := Ψ.toFun ∘ S.move
  contDiffOn' q hq := ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq.1)).comp q
    (S.contDiffAt_move hq.2)).contDiffWithinAt
  mem_region' q hq := Ψ.mem_region' _ hq.1
  transversal' q hq hS U g hg hU y := by
    obtain ⟨w, hw⟩ := Ψ.transversal' _ hq.1 hS U g hg hU y
    obtain ⟨v, hv⟩ := S.exists_fderiv_move hq.2 w
    refine ⟨v, ?_⟩
    show fderiv ℝ g _ (fderiv ℝ (Ψ.toFun ∘ S.move) q (0, v)) = y
    rw [fderiv_comp q ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq.1)).differentiableAt
      (by simp)) ((S.contDiffAt_move hq.2).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hv]
    exact hw
  centre := Ψ.centre
  centre_contDiff' := Ψ.centre_contDiff'
  eta := eta
  eta_continuous' := heta
  eta_pos' := hpos
  separated' p i j h := (hle p).trans (Ψ.separated' p i j h)
  centre_add_neg' p i := by linarith [Ψ.centre_add_neg' p i, hle p]
  tilt := tilt
  tilt_contDiff' := htilt
  tilt_pos' := htilt'
  ne_centre' q hq _ i := hq.2 i
  isClosed' := by
    convert S.isClosed_pre using 1
    ext q
    simp only [Stages.pre, mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_apply]
    by_cases hc : ∃ i, q.2 = Ψ.centre i q.1
    · simp [hc]
    · simp [not_exists.1 hc]
  bounded' p₀ := by
    obtain ⟨U, hU, ⟨t₀, h1⟩, h2⟩ := S.bounded_pre p₀
    exact ⟨U, hU, ⟨t₀, fun p hp t ht x hd hS => h1 p hp t ht x ⟨hd.1, hS⟩⟩,
      fun R' => (h2 R').imp fun R hR p hp t ht x hd hS => hR p hp t ht x ⟨hd.1, hS⟩⟩
  above' p i z hd hS hz := habove p i z ⟨hd.1, hS⟩ hz
  input := input
  input_preserves' := hpres
  input_contMDiff' := hsm
  input_symm_contMDiff' := hsm'
  mem_germ' p i z hz := by
    rw [← hgerm p i z hz]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun j => S.off_of_mem_pre h j⟩, h.2⟩⟩
  germ' p i z hz hd hS := hgermEq p i z hz ⟨hd.1, hS⟩
  output := Ψ.output
  output_preserves' := Ψ.output_preserves'
  output_contMDiff' := Ψ.output_contMDiff'
  output_symm_contMDiff' := Ψ.output_symm_contMDiff'
  mem_top' p z hz := by
    have e : S.move (p, z) = (p, z) := S.move_of_nonneg hz
    rw [← Ψ.mem_top' p z hz]
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, comp_apply, e]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Ψ.ne_centre' _ h.1 h.2⟩, h.2⟩⟩
  top' p z hz hd hS := by
    have e : S.move (p, z) = (p, z) := S.move_of_nonneg hz.le
    simp only [mem_inter_iff, mem_preimage, comp_apply, e] at hd hS
    filter_upwards [Ψ.top' p z hz hd.1 hS, (isOpen_lt continuous_const continuous_snd.snd).mem_nhds
      (show (p, z) ∈ {q : P × (R3 × ℝ) | (0 : ℝ) < q.2.2} from hz)] with x h1 h2
    show Ψ.toFun (S.move x) = _
    rw [S.move_of_nonneg (le_of_lt h2)]
    exact h1

end Reading

end Lasagna.GlTwo

end
