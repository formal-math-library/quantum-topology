/-
Recurrence on the coset space of a group of finite covolume of isometries of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.IsometryLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Groups of isometries of finite covolume: no fixed boundary point, conical points

Let a subgroup of the isometries of hyperbolic space have a non-zero finite invariant measure on
its space of cosets, the isometries carrying a topology in which the evaluations are continuous.
The group may have torsion. By Poincaré recurrence of a horizontal translation the group fixes no
boundary point, and by Poincaré recurrence of a dilation almost every boundary point is conical.

## Main results

* `Hyperbolic.HalfSpaceModel.continuous_boundaryMap_apply`: the boundary action depends
  continuously on the isometry.
* `Hyperbolic.HalfSpaceModel.exists_boundaryMap_ne_of_finiteInvariant`: every boundary point is
  moved by some element of the group.
* `Hyperbolic.HalfSpaceModel.ae_conical_of_finiteInvariant`: almost every boundary point is
  conical.
-/

open Real Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} [TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]

/-- When the evaluations are continuous, the image of a boundary point depends continuously on
the isometry. -/
theorem continuous_boundaryMap_apply
    (hev : ∀ x, Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => g x)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => boundaryMap g ξ := by
  refine continuous_iff_continuousAt.2 fun g =>
    (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨η, -, hη⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => boundaryMap h ξ) (by simp)
  have hη' : Tendsto (fun h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => boundaryMap h ξ) U (𝓝 η) := hη
  suffices η = boundaryMap g ξ by
    change Tendsto _ _ (𝓝 (boundaryMap g ξ))
    rw [← this]
    exact hη'
  set e : HalfSpaceModel n := mk' 0 1 one_pos with he
  have hG : ∀ x, Tendsto (fun h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => h x) U (𝓝 (g x)) :=
    fun x => ((hev x).tendsto g).mono_left hU
  have hB : ∀ x, boundaryRatio η (g x) / boundaryRatio η (g e) = boundaryRatio ξ x := fun x =>
    tendsto_nhds_unique
      (((continuous_boundaryRatio.tendsto (η, g x)).comp (hη'.prodMk_nhds (hG x))).div
        ((continuous_boundaryRatio.tendsto (η, g e)).comp (hη'.prodMk_nhds (hG e)))
        (boundaryRatio_pos _ _).ne')
      (tendsto_const_nhds.congr fun h => (boundaryRatio_boundaryMap h ξ x).symm)
  refine eq_of_boundaryRatio_eq fun y => ?_
  have h : ∀ y, boundaryRatio η y / boundaryRatio η (g e) =
      boundaryRatio (boundaryMap g ξ) y / boundaryRatio (boundaryMap g ξ) (g e) := fun y => by
    obtain ⟨x, rfl⟩ := g.surjective y
    rw [hB, boundaryRatio_boundaryMap]
  have h0 := h e
  simp only [he, boundaryRatio_base, one_div, inv_inj] at h0
  have h1 := h y
  rwa [h0, div_left_inj' (boundaryRatio_pos _ _).ne'] at h1

variable [IsTopologicalGroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]
  [SecondCountableTopology (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]
  {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  [MeasurableSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)]
  [BorelSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)]
  (m : Measure ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)) [IsFiniteMeasure m]
  [SMulInvariantMeasure (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) m]

/-- Almost every coset is recurrent for an isometry: a neighbourhood of a representative is met by
infinitely many of its iterates. -/
theorem ae_frequently_pow_mul_mem (T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    ∀ᵐ x ∂m, ∀ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, (g : _ ⧸ Γ) = x → ∀ V ∈ 𝓝 g,
      ∃ᶠ k : ℕ in atTop, ∃ γ ∈ Γ, T ^ k * g * γ ∈ V := by
  have hT : MeasurePreserving (T • ·) m m := measurePreserving_smul T m
  filter_upwards [hT.conservative.ae_frequently_mem_of_mem_nhds] with x hx g hg V hV
  subst hg
  refine (hx _ (QuotientGroup.isOpenMap_coe.image_mem_nhds hV)).mono fun k hk => ?_
  rw [smul_iterate] at hk
  obtain ⟨h, hh, hk⟩ := hk
  refine ⟨(T ^ k * g)⁻¹ * h, QuotientGroup.eq.1 hk.symm, ?_⟩
  rwa [mul_inv_cancel_left]

/-- A group of isometries with a non-zero finite invariant measure on its cosets moves every
boundary point. -/
theorem exists_boundaryMap_ne_of_finiteInvariant (hn : n ≠ 0)
    (hev : ∀ x, Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => g x) (hm : m ≠ 0)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : ∃ γ ∈ Γ, boundaryMap γ ξ ≠ ξ := by
  by_contra hfix
  push Not at hfix
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpow : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin n)),
      boundaryMap (horizTranslation w ^ k) (v : OnePoint (EuclideanSpace ℝ (Fin n))) =
        ((v + (k : ℝ) • w : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', boundaryMap_mul, ih, boundaryMap_horizTranslation_coe, Nat.cast_succ,
        add_smul, one_smul, add_assoc]
  -- almost every coset takes the point to infinity
  have hae : ∀ᵐ x ∂m, ∀ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, (g : _ ⧸ Γ) = x →
      boundaryMap g ξ = OnePoint.infty := by
    filter_upwards [ae_frequently_pow_mul_mem m (horizTranslation w)] with x hx g hg
    by_contra hne
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hΩ : (↑) '' Metric.ball v 1 ∈ 𝓝 (boundaryMap g ξ) := by
      rw [← hv]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds v one_pos)
    have hev' := (continuous_boundaryMap_apply hev ξ).continuousAt.preimage_mem_nhds hΩ
    obtain ⟨K, hK⟩ := exists_nat_gt ‖w‖⁻¹
    obtain ⟨k, ⟨γ, hγ, hk⟩, hKk⟩ :=
      ((hx g hg _ hev').and_eventually (eventually_ge_atTop K)).exists
    obtain ⟨u, hu, huk⟩ := hk
    simp only at huk
    rw [boundaryMap_mul, hfix γ hγ, boundaryMap_mul, ← hv, hpow, OnePoint.coe_eq_coe] at huk
    rw [huk, Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_natCast] at hu
    have h1 : ‖w‖⁻¹ < k := hK.trans_le (by exact_mod_cast hKk)
    rw [inv_eq_one_div, div_lt_iff₀ (norm_pos_iff.2 hw)] at h1
    linarith
  -- the inversion preserves the measure
  have : NeZero m := ⟨hm⟩
  obtain ⟨x, hx, hx'⟩ := (hae.and
    ((measurePreserving_smul (inversion (n := n)) m).quasiMeasurePreserving.tendsto_ae hae)).exists
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h := hx' (inversion * g) rfl
  rw [boundaryMap_mul, hx g rfl, boundaryMap_inversion_infty] at h
  exact OnePoint.coe_ne_infty _ h

omit [TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)] in
/-- An isometry carries the lower end of the vertical line over a point close to the vertical line
over the image of the point, when that image is finite and the point is not the pole. -/
theorem exists_dist_mk'_le (h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (P : Set (EuclideanSpace ℝ (Fin n))), P.Subsingleton ∧ DifferentiableOn ℝ F Pᶜ ∧
      (∀ v ∉ P, boundaryMap h (v : OnePoint (EuclideanSpace ℝ (Fin n))) = (F v : OnePoint _)) ∧
      (∀ v ∈ P, boundaryMap h (v : OnePoint (EuclideanSpace ℝ (Fin n))) = OnePoint.infty) ∧
      ∀ v ∉ P, ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∃ s, ∃ hs : 0 < s,
        s < ε ∧ dist (h (mk' v r hr)) (mk' (F v) s hs) ≤ 2 := by
  rcases exists_eq_similarity_or_inversion h with ⟨c, hc, L, b, rfl⟩ | ⟨q, c, hc, L, b, rfl⟩
  · refine ⟨fun v => c • L v + b, ∅, subsingleton_empty, ?_,
      fun v _ => boundaryMap_similarity_coe c hc L b v, fun v hv => hv.elim, fun v _ ε hε => ?_⟩
    · exact ((L.toContinuousLinearEquiv.differentiable.const_smul c).add_const b).differentiableOn
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (div_pos hε hc))] with r hr hr0
    refine ⟨c * r, mul_pos hc hr0, (lt_div_iff₀' hc).1 hr, ?_⟩
    rw [show similarity c hc L b (mk' v r hr0) = mk' (c • L v + b) (c * r) (mul_pos hc hr0) from
      ext_horiz (by simp) (by simp), dist_self]
    exact zero_le_two
  · refine ⟨fun v => c • L ((‖v - q‖ ^ 2)⁻¹ • (v - q)) + b, {q}, subsingleton_singleton, ?_,
      fun v hv => ?_, fun v hv => ?_, fun v hv ε hε => ?_⟩
    · intro v hv
      have h0 : ‖v - q‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hv))
      have hi : DifferentiableAt ℝ (fun v => (‖v - q‖ ^ 2)⁻¹ • (v - q)) v :=
        (((differentiableAt_id.sub_const q).norm_sq ℝ).inv h0).smul
          (differentiableAt_id.sub_const q)
      exact (((L.toContinuousLinearEquiv.differentiableAt.comp v hi).const_smul c).add_const
        b).differentiableWithinAt
    · have h0 : v + -q ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hv
      rw [boundaryMap_trans, boundaryMap_trans, boundaryMap_horizTranslation_coe,
        boundaryMap_inversion_coe h0, boundaryMap_similarity_coe, ← sub_eq_add_neg]
    · rw [mem_singleton_iff.1 hv, boundaryMap_trans, boundaryMap_trans,
        boundaryMap_horizTranslation_coe, add_neg_cancel, boundaryMap_inversion_zero,
        boundaryMap_similarity_infty]
    set a := v - q with ha
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * (r / ‖a‖ ^ 2) < ε := by
      refine nhdsWithin_le_nhds (((continuous_id.div_const _).const_mul c).tendsto' _ _ ?_
        |>.eventually (gt_mem_nhds hε))
      simp
    filter_upwards [hev, nhdsWithin_le_nhds (gt_mem_nhds ha0)] with r hr hra hr0
    have hp : ‖(horizTranslation (-q) (mk' v r hr0)).1‖ ^ 2 = ‖a‖ ^ 2 + r ^ 2 := by
      rw [← rad_zero, rad_sq, sub_zero, horiz_horizTranslation, height_horizTranslation,
        horiz_mk', height_mk', ← sub_eq_add_neg]
    set d := ‖a‖ ^ 2 + r ^ 2 with hd
    have hd0 : 0 < d := by positivity
    have hs0 : 0 < c * (r / d) := by positivity
    refine ⟨c * (r / d), hs0, lt_of_le_of_lt ?_ hr, ?_⟩
    · gcongr
      rw [hd]
      nlinarith
    set p := similarity c hc L b (inversion (horizTranslation (-q) (mk' v r hr0))) with hp'
    have hh : p.height = c * (r / d) := by
      rw [hp', height_similarity, height_inversion, hp, height_horizTranslation, height_mk']
    have hz : horiz p = c • L (d⁻¹ • a) + b := by
      rw [hp', horiz_similarity, horiz_inversion, hp, horiz_horizTranslation, horiz_mk',
        ← sub_eq_add_neg]
    have h1 : ‖horiz p - horiz (mk' (c • L ((‖a‖ ^ 2)⁻¹ • a) + b) _ hs0)‖ =
        c * (r / d) * (r / ‖a‖) := by
      rw [hz, horiz_mk', add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, ← sub_smul, norm_smul,
        L.norm_map, norm_smul, Real.norm_of_nonneg hc.le, norm_sub_rev,
        Real.norm_of_nonneg (sub_nonneg.2 (inv_anti₀ (by positivity) (by rw [hd]; nlinarith)))]
      field_simp
      rw [hd]
      ring
    have h2 : cosh (dist p (mk' (c • L ((‖a‖ ^ 2)⁻¹ • a) + b) _ hs0)) ≤ cosh 2 := by
      rw [cosh_dist_horiz, h1, height_mk', hh, sub_self]
      have h3 : r / ‖a‖ ≤ 1 := (div_le_one ha0).2 hra.le
      have h4 : 0 ≤ r / ‖a‖ := by positivity
      have h5 : ((c * (r / d) * (r / ‖a‖)) ^ 2 + 0 ^ 2) / (2 * (c * (r / d)) * (c * (r / d))) =
          (r / ‖a‖) ^ 2 / 2 := by
        field_simp
        ring
      rw [h5]
      have h6 : (3 : ℝ) / 2 ≤ cosh 2 := by
        rw [Real.cosh_eq]
        linarith [add_one_le_exp (2 : ℝ), exp_pos (-2 : ℝ)]
      nlinarith
    rwa [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_two] at h2

omit [SecondCountableTopology (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)] in
omit [IsTopologicalGroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)] in
/-- The point over a boundary point at a fixed height depends continuously on the boundary point. -/
theorem continuous_mk' (r : ℝ) (hr : 0 < r) :
    Continuous fun v : EuclideanSpace ℝ (Fin n) => mk' v r hr := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun v : EuclideanSpace ℝ (Fin n) => joinCoord v r
  exact (PiLp.continuous_toLp 2 _).comp
    (Continuous.finSnoc (A := fun _ : Fin (n + 1) => ℝ)
      (PiLp.continuous_ofLp 2 fun _ : Fin n => ℝ) continuous_const)

/-- **Conical points.** For a group of isometries with a non-zero finite invariant measure on its
cosets almost every boundary point is conical: the vertical line over it comes arbitrarily low
within bounded distance of the orbit of a point. -/
theorem ae_conical_of_finiteInvariant (hn : n ≠ 0)
    (hev : ∀ x, Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => g x) (hm : m ≠ 0)
    (p₀ : HalfSpaceModel n) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, ∀ ε, 0 < ε →
      ∃ s, ∃ hs : 0 < s, s < ε ∧ ∃ g ∈ Γ, dist (mk' u s hs) (g p₀) ≤ R := by
  -- the cosets with a representative that takes `p₀` near the low point over `v`
  let W : ℕ → ℕ → Set (((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) ×
      EuclideanSpace ℝ (Fin n)) := fun N k =>
    Prod.map (QuotientGroup.mk (s := Γ)) id ''
      {p : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) × EuclideanSpace ℝ (Fin n) |
        dist (p.1 p₀) (mk' p.2 _ (exp_pos (-(k : ℝ)))) < N}
  have hWo : ∀ N k, IsOpen (W N k) := fun N k =>
    (QuotientGroup.isOpenMap_coe.prodMap IsOpenMap.id) _
    (isOpen_lt (((hev p₀).comp continuous_fst).dist
      ((continuous_mk' _ (exp_pos (-(k : ℝ)))).comp continuous_snd))
      continuous_const)
  let good : ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) → EuclideanSpace ℝ (Fin n) → Prop :=
    fun x v =>
    ∃ N, ∃ᶠ k in atTop, (x, v) ∈ W N k
  have hgood : MeasurableSet {p : ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) ×
      EuclideanSpace ℝ (Fin n) | good p.1 p.2} := by
    simp only [good, frequently_atTop, ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun K => ?_
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : K ≤ k
    · simp only [hk, true_and, Prod.mk.eta, ofPred_mem_eq]
      exact (hWo N k).measurableSet
    · simp [hk]
  -- recurrence of the dilation at each point
  have hv : ∀ v, ∀ᵐ x ∂m, good x v := fun v => by
    set D : HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
      similarity (exp 1) (exp_pos 1) (.refl ℝ _) ((1 - exp 1) • v) with hD
    have hDk : ∀ k : ℕ, (D ^ k) (mk' v (exp (-(k : ℝ))) (exp_pos _)) = mk' v 1 one_pos := by
      have step : ∀ r (hr : 0 < r), D (mk' v r hr) = mk' v (exp 1 * r) (by positivity) := by
        intro r hr
        refine ext_horiz ?_ (by simp [hD])
        simp only [hD, horiz_similarity, horiz_mk', LinearIsometryEquiv.coe_refl, id_eq]
        module
      intro k
      induction k with
      | zero => exact ext_horiz (by simp) (by simp)
      | succ k ih =>
        rw [pow_succ, IsometryEquiv.mul_apply, step, ← ih]
        congr 1
        refine ext_horiz (by simp) ?_
        simp only [height_mk', ← exp_add, Nat.cast_succ]
        ring_nf
    filter_upwards [ae_frequently_pow_mul_mem m D] with x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨N, hN⟩ := exists_nat_gt (1 + dist (g p₀) (mk' v 1 one_pos))
    refine ⟨N, (hx g rfl {h | dist (h p₀) (g p₀) < 1}
      ((isOpen_lt ((hev p₀).dist continuous_const) continuous_const).mem_nhds (by simp))).mono
      fun k hk => ?_⟩
    obtain ⟨γ, hγ, hk⟩ := hk
    refine ⟨(g * γ, v), ?_, Prod.ext (QuotientGroup.eq.2 (by simpa using Γ.inv_mem hγ)) rfl⟩
    change dist ((g * γ) p₀) (mk' v _ (exp_pos (-(k : ℝ)))) < N
    have hk' : dist ((D ^ k) ((g * γ) p₀)) (g p₀) < 1 := by
      rw [← IsometryEquiv.mul_apply, ← mul_assoc]
      exact hk
    rw [← (D ^ k).dist_eq, hDk k]
    calc dist ((D ^ k) ((g * γ) p₀)) (mk' v 1 one_pos)
        ≤ dist ((D ^ k) ((g * γ) p₀)) (g p₀) + dist (g p₀) (mk' v 1 one_pos) := dist_triangle _ _ _
      _ < N := by linarith
  have : NeZero m := ⟨hm⟩
  obtain ⟨x, hx⟩ := ((Measure.ae_ae_comm (μ := m)
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hgood).2 (.of_forall hv)).exists
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨F, P, hP, hF, hFb, hPb, hFd⟩ := exists_dist_mk'_le g.symm
  rw [ae_iff] at hx ⊢
  have hbad : volume (({v | ¬ good g v} ∩ Pᶜ : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    measure_mono_null inter_subset_left hx
  have hsub : {u : EuclideanSpace ℝ (Fin n) | ¬ ∃ R : ℝ, ∀ ε, 0 < ε →
      ∃ s, ∃ hs : 0 < s, s < ε ∧ ∃ g ∈ Γ, dist (mk' u s hs) (g p₀) ≤ R} ⊆
      F '' ({v | ¬ good g v} ∩ Pᶜ) ∪
        ((↑) : _ → OnePoint (EuclideanSpace ℝ (Fin n))) ⁻¹'
          {boundaryMap g.symm OnePoint.infty} := by
    intro u hu
    obtain ⟨ζ, hζ⟩ := (boundaryMap_bijective g.symm).2 (u : OnePoint (EuclideanSpace ℝ (Fin n)))
    induction ζ using OnePoint.rec with
    | infty => exact .inr hζ.symm
    | coe v =>
      have hvP : v ∉ P := fun hvP => OnePoint.coe_ne_infty u (hζ.symm.trans (hPb v hvP))
      rw [hFb v hvP, OnePoint.coe_eq_coe] at hζ
      refine .inl ⟨v, ⟨fun hgood' => hu ?_, hvP⟩, hζ⟩
      obtain ⟨N, hN⟩ := hgood'
      refine ⟨2 + N, fun ε hε => ?_⟩
      have hlow : Tendsto (fun k : ℕ => exp (-(k : ℝ))) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
          .of_forall fun k => exp_pos _⟩
      obtain ⟨k, ⟨⟨h, w⟩, hd, hk⟩, hs⟩ :=
        (hN.and_eventually (hlow.eventually (hFd v hvP ε hε))).exists
      simp only [Prod.map, id_eq, Prod.mk.injEq] at hk
      obtain ⟨hhg, rfl⟩ := hk
      obtain ⟨s, hs0, hsε, hsd⟩ := hs (exp_pos _)
      refine ⟨s, hs0, hsε, g⁻¹ * h, QuotientGroup.eq.1 hhg.symm, ?_⟩
      subst hζ
      refine (dist_triangle_left _ _ (g.symm (mk' w _ (exp_pos (-(k : ℝ)))))).trans
        (add_le_add hsd ?_)
      rw [IsometryEquiv.mul_apply]
      change dist (g.symm _) (g.symm (h p₀)) ≤ _
      rw [g.symm.dist_eq, dist_comm]
      exact hd.le
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hF.mono inter_subset_right) hbad
  · have : NeZero n := ⟨hn⟩
    refine Set.Subsingleton.measure_zero ?_ volume
    exact (subsingleton_singleton).preimage OnePoint.coe_injective

end Hyperbolic.HalfSpaceModel

end
