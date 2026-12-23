/-
Discs of the suspension that leave the region where nothing moves.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confining
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear

/-!
# Discs that leave the region of rest

Along a translate of the bigon the position depends on the time alone and increases with it.  A disc
of the suspension that leaves the region of rest lies somewhere over the region of the shears, as it
is confined where the structures are not sheared.

## Main results

* `SeidelSmith.exists_position_eq`: the position along a translate of the bigon.
* `SeidelSmith.isOpen_shearRegion`: the region of the shears is open.
* `SeidelSmith.IsSuspension.exists_isOpen_injective`: discs that leave the region of rest.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.GLUB (flatDeriv)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The position along the bigon -/

/-- The position of a quotient. -/
theorem position_quotient {E : ℂ} (hE : 1 + E ≠ 0) :
    ((1 - E) / (1 + E)).re / (1 + ‖(1 - E) / (1 + E)‖ ^ 2) =
      (1 - ‖E‖ ^ 2) / (1 + ‖E‖ ^ 2) / 2 := by
  have h : Complex.normSq (1 + E) ≠ 0 := (Complex.normSq_pos.2 hE).ne'
  have h' : (1 : ℝ) + ‖E‖ ^ 2 ≠ 0 := by positivity
  rw [Complex.sq_norm, Complex.normSq_div, Complex.div_re]
  rw [Complex.sq_norm] at h' ⊢
  have h2 : 1 + Complex.normSq (1 - E) / Complex.normSq (1 + E) ≠ 0 := by
    have := Complex.normSq_nonneg (1 - E)
    have := Complex.normSq_nonneg (1 + E)
    positivity
  rw [div_div, div_eq_div_iff h2 (by positivity)]
  field_simp
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- The hyperbolic tangent as a quotient. -/
theorem tanh_eq_quotient (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) := by
  have h := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

/-- **The position along a translate of the bigon** depends on the time alone. -/
theorem exists_position_eq {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (hv : IsTranslate planeBigon v) : ∃ c : ℝ, ∀ q ∈ HeegaardFloer.strip,
      position (stripForm v q) = Real.tanh (Real.pi / 2 * (q.2 + c)) / 2 := by
  obtain ⟨c, hc⟩ := Orientation.exists_time_of_isTranslate hv
  refine ⟨c, fun q hq => ?_⟩
  have hp : (q.1, q.2 + c) ∈ HeegaardFloer.strip := ⟨hq.1, trivial⟩
  have h1 : (stripForm v q).1 0 = Orientation.bigonStrip (q.1, q.2 + c) := by
    have h2 := congrFun (Orientation.bigonMap_stripPoint hp) 0
    rw [show stripForm v q = _ from (congrArg (diskExtension v)
      (Orientation.stripPoint_eq_stripMap q).symm).trans (hc q hq)]
    exact (congrFun (MaslovTransport.diskExtension_comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(puncturedPlane, Fin 1 → ℂ)) planeBigon _) 0).symm.trans h2
  have h3 : ‖Orientation.halfExp (Orientation.endCoord (q.1, q.2 + c))‖ =
      Real.exp (-(Real.pi / 2 * (q.2 + c))) := by
    simp [Orientation.halfExp, Orientation.endCoord, Complex.norm_exp]
  rw [position, h1, tanh_eq_quotient, ← h3]
  exact position_quotient (Orientation.one_add_halfExp_ne_zero hp)

/-- The position along a disc of a plane between corners depends on the time alone. -/
theorem exists_position_eq_time {b b' : Bool} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
      (corner b) (corner b') v) :
    ∃ g : ℝ → ℝ, ∀ q ∈ HeegaardFloer.strip, position (stripForm v q) = g q.2 := by
  obtain ⟨-, rfl⟩ | ⟨-, -, hv⟩ := disc_corner h
  · refine ⟨fun _ => position (corner b), fun q _ => congrArg position ?_⟩
    unfold stripForm diskExtension
    split <;> rfl
  · obtain ⟨c, hc⟩ := exists_position_eq hv
    exact ⟨fun t => Real.tanh (Real.pi / 2 * (t + c)) / 2, hc⟩

/-! ### Discs of the suspension -/

/-- The region of the shears is open. -/
theorem isOpen_shearRegion {M : Type*} [TopologicalSpace M] {U : Set M} (hU : IsOpen U) :
    IsOpen (shearRegion U) := by
  have h1 : Continuous fun ζ : PlanePair => position ζ.1 :=
    contMDiff_position.continuous.comp continuous_fst
  have h2 : Continuous fun ζ : PlanePair => position ζ.2 :=
    contMDiff_position.continuous.comp continuous_snd
  have h3 : IsClosed restRegion := (isClosed_le h1 continuous_const).union
    ((isClosed_le continuous_const h2).union
      ((isClosed_le continuous_const h1).inter (isClosed_le h2 continuous_const)))
  exact hU.prod h3.isOpen_compl

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ W W' : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {x y : M × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

namespace IsSuspension

/-- Whether a disc of the suspension is in the region of rest depends on the time alone. -/
theorem mem_restRegion_iff (hA : IsSuspension J O A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) {s s' t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    (stripForm u (s, t)).2 ∈ restRegion ↔ (stripForm u (s', t)).2 ∈ restRegion := by
  obtain ⟨x, ζ⟩ := x
  obtain ⟨y, ζ'⟩ := y
  obtain ⟨b, rfl, -⟩ := restingSet_inter_movingSet.subset hu.left_mem
  obtain ⟨b', rfl, -⟩ := restingSet_inter_movingSet.subset hu.right_mem
  obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
  obtain ⟨g₀, hg₀⟩ := exists_position_eq_time h₀
  obtain ⟨g₁, hg₁⟩ := exists_position_eq_time h₁
  have key : ∀ s ∈ Icc (0 : ℝ) 1, (stripForm (w.prodMk (v₀.prodMk v₁)) (s, t)).2 ∈ restRegion ↔
      g₀ t ≤ -1 / 4 ∨ 1 / 4 ≤ g₁ t ∨ 1 / 4 ≤ g₀ t ∧ g₁ t ≤ -1 / 4 := fun s hs => by
    have h1 := hg₀ (s, t) ⟨hs, trivial⟩
    have h2 := hg₁ (s, t) ⟨hs, trivial⟩
    have h3 : (stripForm (w.prodMk (v₀.prodMk v₁)) (s, t)).2 =
        (stripForm v₀ (s, t), stripForm v₁ (s, t)) := by
      unfold stripForm diskExtension
      split <;> rfl
    rw [h3, ← h1, ← h2]
    rfl
  rw [key s hs, key s' hs']

/-- Along a disc that leaves the region of rest a smooth function of the planes increases with the
time. -/
theorem exists_increasing (hA : IsSuspension J O A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hne : ∃ z, (u z).2 ∉ restRegion) :
    ∃ g : PlanePair → ℝ, ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ g ∧
      ∃ c : ℝ, ∀ q ∈ HeegaardFloer.strip,
        g (stripForm u q).2 = Real.tanh (Real.pi / 2 * (q.2 + c)) / 2 := by
  obtain ⟨x, ζ⟩ := x
  obtain ⟨y, ζ'⟩ := y
  obtain ⟨b, rfl, -⟩ := restingSet_inter_movingSet.subset hu.left_mem
  obtain ⟨b', rfl, -⟩ := restingSet_inter_movingSet.subset hu.right_mem
  obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
  have key : ∀ q, (stripForm (w.prodMk (v₀.prodMk v₁)) q).2 =
      (stripForm v₀ q, stripForm v₁ q) := fun q => by
    unfold stripForm diskExtension
    split <;> rfl
  obtain ⟨-, rfl⟩ | ⟨-, -, hv⟩ := disc_corner h₀
  · obtain ⟨-, rfl⟩ | ⟨-, -, hv⟩ := disc_corner h₁
    · obtain ⟨z, hz⟩ := hne
      exact (hz (corners_mem_restRegion b)).elim
    · obtain ⟨c, hc⟩ := exists_position_eq hv
      have h : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
          fun ζ : PlanePair => position ζ.2 := contMDiff_position.comp contMDiff_snd
      exact ⟨fun ζ => position ζ.2, h.comp contMDiff_ofJoined, c, fun q hq => by
        rw [key]
        exact hc q hq⟩
  · obtain ⟨c, hc⟩ := exists_position_eq hv
    have h : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
        fun ζ : PlanePair => position ζ.1 := contMDiff_position.comp contMDiff_fst
    exact ⟨fun ζ => position ζ.1, h.comp contMDiff_ofJoined, c, fun q hq => by
      rw [key]
      exact hc q hq⟩

/-- **Discs that leave the region of rest** have an open set of points over the region of the
shears where their part in the planes is injective in time and moves. -/
theorem exists_isOpen_injective (hA : IsSuspension J (shearRegion (interior W')) A)
    (hW : IsConfinedMotion J F L₀ L₁ W W')
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hne : ∃ z, (u z).2 ∉ restRegion) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ q ∈ U,
      stripForm u q ∈ shearRegion (interior W') ∧ (stripForm u q).2 ≠ x.2 ∧
      (stripForm u q).2 ≠ y.2 ∧ (∀ t, (stripForm u (q.1, t)).2 = (stripForm u q).2 → t = q.2) ∧
      ((joinEquiv d (1 + 1)).symm (flatDeriv (stripForm u) q (0, 1))).2 ≠ 0 := by
  obtain ⟨g, hg, c, hc⟩ := hA.exists_increasing hu hne
  have hcorner : x.2 ∈ restRegion ∧ y.2 ∈ restRegion := by
    obtain ⟨b, hb, -⟩ := restingSet_inter_movingSet.subset hu.left_mem
    obtain ⟨b', hb', -⟩ := restingSet_inter_movingSet.subset hu.right_mem
    rw [hb, hb']
    exact ⟨corners_mem_restRegion b, corners_mem_restRegion b'⟩
  refine ⟨openStrip ∩ stripForm u ⁻¹' shearRegion (interior W'),
    ((StripDisc.continuousOn_stripForm u).mono
      (prod_mono_left Ioo_subset_Icc_self)).isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
        (isOpen_shearRegion isOpen_interior), ?_, inter_subset_left, fun q hq => ⟨hq.2,
          fun h => hq.2.2 (h ▸ hcorner.1), fun h => hq.2.2 (h ▸ hcorner.2), fun t ht => ?_,
            fun h => ?_⟩⟩
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨⟨τ, s⟩, rfl⟩ := GLUB.surjective_squarePoint z
    obtain ⟨t, ht⟩ : ∃ t, (stripForm u (s, t)).2 ∉ restRegion := by
      rw [GLUB.apply_squarePoint hu.isWhitneyDisk, GLUB.squareExtend] at hz
      split_ifs at hz
      exacts [(hz hcorner.1).elim, (hz hcorner.2).elim, ⟨_, hz⟩]
    have hs : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rw [hA.mem_restRegion_iff hu s.2 (Ioo_subset_Icc_self hs)] at ht
    by_contra h0
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h0
    -- off the region of the shears the part in the fibre is confined
    have h1 := hA.fibre_mem hW.isConfining hW.inter_subset hu fun z hz h => by
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      refine (h0 ((stripInv z).re, (stripInv z).im)
        ⟨⟨⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩, trivial⟩, ?_⟩).elim
      rwa [mem_preimage, stripForm, Complex.re_add_im, stripMap_stripInv hz']
    refine h0 (2⁻¹, t) ⟨⟨hs, trivial⟩, hW.subset_interior ?_, ht⟩
    unfold stripForm diskExtension
    split_ifs
    exacts [h1 _, h1 _]
  · have hq' : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1.1, trivial⟩
    have h1 := congrArg g ht
    rw [hc q hq', hc (q.1, t) ⟨hq'.1, trivial⟩] at h1
    have h2 := Real.tanh_injective ((div_left_inj' two_ne_zero).1 h1)
    have h3 := mul_left_cancel₀ (div_pos Real.pi_pos two_pos).ne' h2
    exact add_right_cancel h3
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (stripForm u) q :=
      ((StripDisc.contMDiffOn_stripForm hu.isHolomorphicDisk.1).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq.1)).mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (1 + 1) → ℂ)
        (fun p => (stripForm u p).2) q :=
      (hasMFDerivAt_joinSnd (stripForm u q)).mdifferentiableAt.comp q hd
    have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (fun p => (stripForm u p).2) q
        ((0, 1) : ℝ × ℝ) : Fin (1 + 1) → ℂ) = 0 :=
      (congrArg Prod.snd (mfderiv_joined hd ((0, 1) : ℝ × ℝ))).symm.trans h
    have h2 := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hd'.hasMFDerivAt).hasFDerivAt
    have h3 := h2.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have hq' : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq.1.1
    have h4 : HasDerivAt (fun t => Real.tanh (Real.pi / 2 * (t + c)) / 2) 0 q.2 := by
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t => (hc (q.1, t) ⟨hq', trivial⟩).symm)
      refine (congrArg (mfderiv 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) g (stripForm u q).2) h1).trans ?_
      exact map_zero _
    have h5 := (((hasDerivAt_id q.2).add_const c).const_mul (Real.pi / 2))
    have h6 := (h5.sinh.div h5.cosh (Real.cosh_pos _).ne').div_const 2
    have h7 := h6.unique (h4.congr_of_eventuallyEq (.of_forall fun t =>
      (congrArg (· / 2) (Real.tanh_eq_sinh_div_cosh _)).symm))
    have h8 := Real.cosh_sq (Real.pi / 2 * (id q.2 + c))
    have h9 := Real.cosh_pos (Real.pi / 2 * (id q.2 + c))
    rw [div_div, div_eq_zero_iff, or_iff_left (by positivity)] at h7
    have h10 : Real.pi = 0 := by linear_combination 2 * h7 - Real.pi * h8
    exact Real.pi_ne_zero h10

end IsSuspension

end SeidelSmith
