/-
Discs of the suspension over pairs of points where nothing moves are cut out transversally.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCounts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCongr
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.PlaneLift

/-!
# Discs that stay in the region of rest

A disc of the suspension whose part in the planes stays in the region of rest is the product of a
disc of the fibre, at the time zero or one, and a disc of the planes.  When the fibre is regular at
these times, the product is cut out.  On the border of the region the moving subset is a product to
the first order only: the time of the motion is extremal there.

## Main results

* `SeidelSmith.tangentVectors_movingSet`: the tangent vectors of the moving subset where the time of
  the motion is extremal.
* `SeidelSmith.IsSuspension.exists_isCutOutWithIndex_of_rest`: discs in the region are cut out.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The region of rest -/

/-- The distance to a point of the axis. -/
theorem dist_const (z : Fin 1 → ℂ) (a : ℝ) :
    dist z (fun _ => (a : ℂ)) = √(((z 0).re - a) ^ 2 + (z 0).im ^ 2) := by
  have h1 : z = fun _ => z 0 := funext fun i => congrArg z (Subsingleton.elim i 0)
  rw [h1, dist_pi_const, Complex.dist_eq_re_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]

/-- The points of a plane beyond a quarter of a corner form a disc. -/
theorem quarter_le_position_iff {ε : ℝ} (hε : ε * ε = 1) (ζ : puncturedPlane) :
    (1 / 4 ≤ ε * position ζ ↔ ζ.1 ∈ closedBall (fun _ => ((2 * ε : ℝ) : ℂ)) √3) ∧
      (1 / 4 < ε * position ζ ↔ ζ.1 ∈ ball (fun _ => ((2 * ε : ℝ) : ℂ)) √3) := by
  have h1 : 0 < 1 + ‖ζ.1 0‖ ^ 2 := by positivity
  have h2 : ‖ζ.1 0‖ ^ 2 = (ζ.1 0).re * (ζ.1 0).re + (ζ.1 0).im * (ζ.1 0).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [mem_closedBall, mem_ball, dist_const, position, ← mul_div_assoc, le_div_iff₀ h1,
    lt_div_iff₀ h1, Real.sqrt_le_sqrt_iff (by norm_num), Real.sqrt_lt_sqrt_iff_of_pos (by norm_num),
    h2]
  constructor <;> constructor <;> intro h <;> nlinarith

/-- The points beyond a quarter of a corner are limits of points strictly beyond it. -/
theorem mem_closure_of_quarter_le {ε : ℝ} (hε : ε * ε = 1) {ζ : puncturedPlane}
    (h : 1 / 4 ≤ ε * position ζ) : ζ ∈ closure {ζ | 1 / 4 < ε * position ζ} := by
  rw [closure_subtype]
  have h1 : ζ.1 ∈ closure (ball (fun _ => ((2 * ε : ℝ) : ℂ)) √3) := by
    rw [closure_ball _ (by positivity)]
    exact (quarter_le_position_iff hε ζ).1.1 h
  refine closure_mono (fun z hz => ?_) h1
  have hz' : z ∈ puncturedPlane := by
    intro h0
    rw [mem_ball, dist_const, h0, Real.sqrt_lt_sqrt_iff_of_pos (by norm_num)] at hz
    norm_num at hz
    nlinarith
  exact ⟨⟨z, hz'⟩, (quarter_le_position_iff hε _).2.2 hz, rfl⟩

/-- The time of the motion is zero or one in the region of rest. -/
theorem bend_of_mem_restRegion {ζ : PlanePair} (h : ζ ∈ restRegion) : bend ζ = 0 ∨ bend ζ = 1 := by
  obtain h | h | ⟨h, h'⟩ := h
  exacts [.inl (bend_eq_zero (.inl h)), .inl (bend_eq_zero (.inr h)), .inr (bend_eq_one h h')]

/-- The region of rest is the closure of its interior, at either time. -/
theorem mem_closure_interior_rest {ζ : PlanePair} (h : ζ ∈ restRegion) :
    ζ ∈ closure (interior {ζ' | ζ' ∈ restRegion ∧ bend ζ' = bend ζ}) := by
  have hc : Continuous position := contMDiff_position.continuous
  have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
  have h2 : (1 : ℝ) * 1 = 1 := by norm_num
  obtain h | h | ⟨h, h'⟩ := h
  · rw [bend_eq_zero (.inl h)]
    have h3 := mem_closure_of_quarter_le h1 (ζ := ζ.1) (by linarith)
    rw [← mem_preimage, isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst] at h3
    refine closure_mono (interior_maximal (fun ζ' hζ' => ?_) ?_) h3
    · have h4 : position ζ'.1 ≤ -1 / 4 := by
        have : 1 / 4 < -1 * position ζ'.1 := hζ'
        linarith
      exact ⟨.inl h4, bend_eq_zero (.inl h4)⟩
    · exact (isOpen_lt continuous_const (continuous_const.mul hc)).preimage continuous_fst
  · rw [bend_eq_zero (.inr h)]
    have h3 := mem_closure_of_quarter_le h2 (ζ := ζ.2) (by linarith)
    rw [← mem_preimage, isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd] at h3
    refine closure_mono (interior_maximal (fun ζ' hζ' => ?_) ?_) h3
    · have h4 : 1 / 4 ≤ position ζ'.2 := by
        have : 1 / 4 < 1 * position ζ'.2 := hζ'
        linarith
      exact ⟨.inr (.inl h4), bend_eq_zero (.inr h4)⟩
    · exact (isOpen_lt continuous_const (continuous_const.mul hc)).preimage continuous_snd
  · rw [bend_eq_one h h']
    have h3 := mk_mem_prod (mem_closure_of_quarter_le h2 (ζ := ζ.1) (by linarith))
      (mem_closure_of_quarter_le h1 (ζ := ζ.2) (by linarith))
    rw [← closure_prod_eq] at h3
    refine closure_mono (interior_maximal (fun ζ' hζ' => ?_) ?_) h3
    · have h4 : 1 / 4 < 1 * position ζ'.1 := hζ'.1
      have h5 : 1 / 4 < -1 * position ζ'.2 := hζ'.2
      have h6 : 1 / 4 ≤ position ζ'.1 := by linarith
      have h7 : position ζ'.2 ≤ -1 / 4 := by linarith
      exact ⟨.inr (.inr ⟨h6, h7⟩), bend_eq_one h6 h7⟩
    · exact (isOpen_lt continuous_const (continuous_const.mul hc)).prod
        (isOpen_lt continuous_const (continuous_const.mul hc))

/-- Along a disc in the region of rest the time of the motion is constant. -/
theorem bend_eq_of_rest {v : C(closedBall (0 : ℂ) 1, PlanePair)} (h : ∀ z, v z ∈ restRegion)
    (z z' : closedBall (0 : ℂ) 1) : bend (v z) = bend (v z') := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact isPreconnected_univ.constant_of_mapsTo (T := ({0, 1} : Set ℝ)) (toFinite _).isDiscrete
    (contMDiff_bend.continuous.comp v.continuous).continuousOn
    (fun z _ => bend_of_mem_restRegion (h z)) (mem_univ z) (mem_univ z')

/-! ### The edges -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ : Set M}

/-- The velocity of a point that moves with the motion, when the time stands still. -/
theorem velocity_motion
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    {ρ : ℝ → ℝ} {q : ℝ → M} (hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ q) (hρ : HasDerivAt ρ 0 0) :
    velocity (d := d) (fun τ => F (ρ τ) (q τ)) = velocity (d := d) fun τ => F (ρ 0) (q τ) := by
  have h1 := (hF.mdifferentiableAt (by simp)).hasMFDerivAt (x := (ρ 0, q 0))
  have h2 := (hq.mdifferentiableAt (by simp)).hasMFDerivAt (x := (0 : ℝ))
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ρ 0 (0 : ℝ →L[ℝ] ℝ) := by
    have := hρ.hasFDerivAt.hasMFDerivAt
    simpa using this
  have h4 := (h1.comp (0 : ℝ) (h3.prodMk h2)).mfderiv
  have h5 := (h1.comp (0 : ℝ) ((hasMFDerivAt_const (ρ 0) (0 : ℝ)).prodMk h2)).mfderiv
  exact congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) (h4.trans h5.symm)

/-- **The tangent vectors of the moving subset** where the time of the motion is extremal. -/
theorem tangentVectors_movingSet (hF : IsExactMotion (d := d) ι F F' L₁) {p : M × PlanePair}
    (hp : bend p.2 = 0 ∨ bend p.2 = 1) : tangentVectors (d := d + (1 + 1)) (movingSet F L₁) p =
      tangentVectors ((F (bend p.2) '' L₁) ×ˢ (unitCircle ×ˢ unitCircle)) p := by
  have h0 : ∀ b : ℝ → PlanePair, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ b → b 0 = p.2 →
      HasDerivAt (fun τ => bend (b τ)) 0 0 := by
    rintro b hb h0
    have h1 : IsLocalExtr (fun τ => bend (b τ)) 0 := by
      refine hp.imp (fun h => .of_forall fun τ => ?_) fun h => .of_forall fun τ => ?_
      · show bend (b 0) ≤ bend (b τ)
        rw [h0, h]
        exact (bend_mem _).1
      · show bend (b τ) ≤ bend (b 0)
        rw [h0, h]
        exact (bend_mem _).2
    have h2 := ((contMDiff_bend.comp hb).contDiff.differentiable (by simp) 0).hasDerivAt
    rwa [show deriv (bend ∘ b) 0 = 0 from h1.deriv_eq_zero] at h2
  ext V
  rw [mem_tangentVectors_iff, mem_tangentVectors_iff]
  constructor
  · rintro ⟨c, b, hc, hb, hS, rfl, rfl⟩
    have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun τ => F' (bend (b τ)) (c τ) :=
      hF.contMDiff_inv.comp ((contMDiff_bend.comp hb).prodMk hc)
    have hc' : (fun τ => F (bend (b τ)) (F' (bend (b τ)) (c τ))) = c := funext fun τ =>
      hF.rightInverse _ _
    refine ⟨fun τ => F (bend (b 0)) (F' (bend (b τ)) (c τ)), b,
      hF.contMDiff.comp (contMDiff_const.prodMk hq), hb, fun τ => ⟨mem_image_of_mem _ ?_,
        (hS τ).1, (hS τ).2.1⟩, Prod.ext (hF.rightInverse _ _) rfl, ?_⟩
    · obtain ⟨l, hl, hlc : F (bend (b τ)) l = c τ⟩ := (hS τ).2.2
      rwa [← hlc, hF.leftInverse]
    · rw [← velocity_motion hF.contMDiff hq (h0 b hb rfl), hc']
  · rintro ⟨c, b, hc, hb, hS, rfl, rfl⟩
    have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun τ => F' (bend (b 0)) (c τ) :=
      hF.contMDiff_inv.comp (contMDiff_const.prodMk hc)
    have hc' : (fun τ => F (bend (b 0)) (F' (bend (b 0)) (c τ))) = c := funext fun τ =>
      hF.rightInverse _ _
    refine ⟨fun τ => F (bend (b τ)) (F' (bend (b 0)) (c τ)), b,
      hF.contMDiff.comp ((contMDiff_bend.comp hb).prodMk hq), hb, fun τ => ⟨(hS τ).2.1, (hS τ).2.2,
        mem_image_of_mem _ ?_⟩, Prod.ext (hF.rightInverse _ _) rfl, ?_⟩
    · obtain ⟨l, hl, hlc : F (bend (b 0)) l = c τ⟩ := (hS τ).1
      rwa [← hlc, hF.leftInverse]
    · rw [velocity_motion hF.contMDiff hq (h0 b hb rfl), hc']

/-- Being cut out depends on the tangent vectors of the subsets along the edges only. -/
theorem _root_.EmbeddedKahler.IsCutOutWithIndex.congr_edges {N : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin N → ℂ) X] [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, Fin N → ℂ) X} {Tα Tβ Tα' Tβ' : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {k : ℕ}
    (h : IsCutOutWithIndex J φ u k)
    (hα : ∀ z, tangentVectors (d := N) Tα (u z) = tangentVectors Tα' (u z))
    (hβ : ∀ z, tangentVectors (d := N) Tβ (u z) = tangentVectors Tβ' (u z))
    (hw : IsWhitneyDisk Tα' Tβ' x y u) :
    IsCutOutWithIndex J (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα' Tβ' x y) u k := by
  obtain ⟨r, b, ⟨-, hinv, hsm, hpot, hedge, hx, hy⟩, hr, h⟩ := h
  have hu : ∀ p ∈ HeegaardFloer.strip, ∃ z, r.map p = u z := fun p hp => by
    rw [hr p hp]
    unfold diskExtension
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  refine ⟨r, b, ⟨⟨u, hw, rfl, hr⟩, hinv, hsm, hpot, fun t => ⟨(hedge t).1.trans ?_,
    (hedge t).2.trans ?_⟩, hx, hy⟩, hr, h⟩
  · obtain ⟨z, hz⟩ := hu (1, t) ⟨by simp, mem_univ _⟩
    rw [hz, hα]
  · obtain ⟨z, hz⟩ := hu (0, t) ⟨by simp, mem_univ _⟩
    rw [hz, hβ]

/-! ### Discs in the region of rest -/

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  {x y : M × PlanePair} {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

/-- **Discs that stay in the region of rest are cut out.** -/
theorem IsSuspension.exists_isCutOutWithIndex_of_rest (hA : IsSuspension J O A)
    (hF : IsExactMotion (d := d) ι F F' L₁)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion) (h₀ : IsRegularFor (J 0) L₀ (F 0 '' L₁))
    (h₁ : IsRegularFor (J 1) L₀ (F 1 '' L₁))
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hrest : ∀ z, (u z).2 ∈ restRegion) :
    ∃ n : ℕ, IsCutOutWithIndex A (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ :
      WhitneyClass (restingSet L₀) (movingSet F L₁) x y) u n := by
  obtain ⟨x, ζ⟩ := x
  obtain ⟨y, ζ'⟩ := y
  obtain ⟨w, v₀, v₁, rfl, hv₀, hv₁⟩ := hA.exists_prodMk hu
  set v := v₀.prodMk v₁
  obtain ⟨r, hr⟩ : ∃ r, ∀ z, bend (v z) = r := ⟨_, fun z => bend_eq_of_rest hrest z
    ⟨0, by simp⟩⟩
  have hr' : r = 0 ∨ r = 1 := hr ⟨0, by simp⟩ ▸ bend_of_mem_restRegion (hrest _)
  obtain ⟨hw, hvI⟩ := (hA.isDiscBetween_iff hO fun z => ⟨hrest z, hr z⟩).1 hu
  have hreg : IsRegularFor (J r) L₀ (F r '' L₁) := by
    obtain rfl | rfl := hr'
    exacts [h₀, h₁]
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J r) :=
    hr ⟨0, by simp⟩ ▸ hA.isAlmostComplexPath_fibre (v ⟨0, by simp⟩)
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) puncturedPlane) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hI' := isAlmostComplexPath_prodPath hI hI
  obtain ⟨k, hk⟩ := hreg x hw.left_mem y hw.right_mem _ w
    ⟨hJ, hw.isWhitneyDisk, rfl, hw.isHolomorphicDisk⟩
  obtain ⟨k₀, hk₀⟩ := exists_isCutOutWithIndex_plane hv₀
  obtain ⟨k₁, hk₁⟩ := exists_isCutOutWithIndex_plane hv₁
  have h := isCutOutWithIndex_prodMk hJ hI' hk
    (isCutOutWithIndex_prodMk hI hI hk₀ hk₁ hvI.isWhitneyDisk)
    (isWhitneyDisk_prodMk_iff.2 ⟨hw.isWhitneyDisk, hvI.isWhitneyDisk⟩)
  refine ⟨_, (h.congr (isAlmostComplexPath_prodPath hJ hI') hA.isAlmostComplexPath
    (A := {p | p.2 ∈ restRegion ∧ bend p.2 = r}) (fun s hs p hp => ?_) (fun z => ?_)
    (fun _ _ _ => .of_forall fun _ => Iff.rfl) (fun _ _ _ => .of_forall fun _ => Iff.rfl)
    (isWhitneyDisk_prodMk_iff.2 ⟨hw.isWhitneyDisk, hvI.isWhitneyDisk⟩)).congr_edges
      (fun _ => rfl) (fun z => ?_) hu.isWhitneyDisk⟩
  · rw [hA.eq_product s hs p fun h => hO p h hp.1, hp.2, ← complexStructurePath_prod]
    refine ContinuousLinearMap.ext fun V => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective V
    refine Eq.trans ?_ (shearedMap_joinEquiv _ _ a t).symm
    rw [zero_apply, add_zero]
    exact congrArg (joinEquiv d (1 + 1)) (congrArg (fun V : (Fin d → ℂ) × (Fin (1 + 1) → ℂ) =>
      (J r s p.1 V.1, Complex.I • V.2)) ((joinEquiv d (1 + 1)).symm_apply_apply (a, t)))
  · have h1 := mem_closure_interior_rest (hrest z)
    rw [← mem_preimage, isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd] at h1
    refine closure_mono (interior_maximal (fun p hp => ?_) (isOpen_interior.preimage
      continuous_snd)) h1
    have h2 := interior_subset (mem_preimage.1 hp)
    exact ⟨h2.1, h2.2.trans (hr z)⟩
  · refine (Eq.trans (tangentVectors_movingSet hF (bend_of_mem_restRegion (hrest z))) ?_).symm
    rw [show bend ((w.prodMk v) z).2 = r from hr z]

end SeidelSmith
