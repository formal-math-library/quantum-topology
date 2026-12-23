/-
The move that pushes the strand with its ball into the half ball and straightens the band.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.Profiles
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.InverseFunction

/-!
# The move at the ends of the cut

A radial diffeomorphism of the ball, the last stage of an isotopy, halves the radius on the
strand up to `19/20` and on the ball about it, and moves the other strands and the band by the
profile of the band, the parallel fields to parallel fields.

## Main definitions and results

* `Lasagna.TwistModel.MovesBy T F μ j z`: `F` moves a parallel of the component by `μ`.
* `Lasagna.TwistModel.exists_endMove`: the move.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- `F` moves the cone over the parallel `z` of the `j`-th component by the profile `μ`, parallel
fields to parallel fields. -/
def MovesBy (T : Knot.Tube L) (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (μ : ℝ → ℝ) (j : Fin m) (z : ℂ) : Prop :=
  ∀ (t : ℝ) (v : ℂ) (ρ : ℝ), 0 < ρ →
    F (ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))) = μ ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)) ∧
      tangentMap (𝓡 4) (𝓡 4) F (radialField ρ (T.parallelField z v j t)) =
        radialField (μ ρ) (T.parallelField z v j t)

/-- The scaled parallel field as the derivative along a line of the disc. -/
theorem hasDerivAt_smul_tube (j : Fin m) (ρ t : ℝ) (z v : ℂ) :
    HasDerivAt (fun s : ℝ => ρ • (T j (t, z + s • v) : EuclideanSpace ℝ (Fin 4)))
      (radialField ρ (T.parallelField z v j t)).2 0 := by
  have hT : HasFDerivAt (fun p : ℝ × ℂ => (T j p : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun p : ℝ × ℂ => (T j p : EuclideanSpace ℝ (Fin 4))) (t, z)) (t, z) :=
    ((T.contDiff_coe j).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((t, z + s • v) : ℝ × ℂ)) (0, v) 0 := by
    refine (hasDerivAt_const (0 : ℝ) _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  refine ((hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_smul ρ).congr_deriv ?_
  rw [radialField, tangentMap_smul_apply, fderiv_coe_tube]
  rfl

/-- A map that is a profile on the cones near a parallel moves the parallel by it. -/
theorem movesBy_of_eventually {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : Differentiable ℝ F) {μ : ℝ → ℝ} {j : Fin m} {z : ℂ}
    (h : ∀ᶠ z' in 𝓝 z, ∀ (t ρ : ℝ), 0 < ρ →
      F (ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) =
        μ ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) : MovesBy T F μ j z := by
  intro t v ρ hρ
  have h0 := h.self_of_nhds t ρ hρ
  refine ⟨h0, Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)⟩
  · exact h0
  · show mfderiv (𝓡 4) (𝓡 4) F (ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))) _ = _
    rw [mfderiv_eq_fderiv]
    refine ((hF _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_smul_tube j ρ t z v) (by simp)).unique
        ((hasDerivAt_smul_tube j (μ ρ) t z v).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
      have : Continuous fun s : ℝ => z + s • v := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually h] with s hs using hs t ρ hρ

/-- The disc coordinate of a point of the cone over the `i`-th solid torus. -/
def coneDisc (T : Knot.Tube L) (i : Fin m) (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (invFunOn (radialTube T i) radialDomain y).2

theorem coneDisc_radialTube (i : Fin m) {q : ℂ × ℂ} (hq : q ∈ radialDomain) :
    coneDisc T i (radialTube T i q) = q.2 := by
  have hinj : InjOn (radialTube T i) radialDomain := fun p hp p' hp' e =>
    ((radialTube_eq_iff T i hp hp').1 e).2
  rw [coneDisc, hinj.leftInvOn_invFunOn hq]

theorem continuousOn_coneDisc (i : Fin m) :
    ContinuousOn (coneDisc T i) (radialTube T i '' radialDomain) := by
  rintro _ ⟨q, hq, rfl⟩
  exact (continuous_snd.continuousAt.comp (Manifold.isLocalDiffeomorphAt_invFunOn
    isOpen_radialDomain (fun p hp p' hp' e => ((radialTube_eq_iff T i hp hp').1 e).2) hq
      (IsHandleMaps.isLocalDiffeomorphAt_radialTube i hq)).contMDiffAt.continuousAt).continuousWithinAt

variable {a : Strand k} {Φ : ℂ → ℂ} (hΦ : IsPairChart a Φ)
  {b : Bool → Ball (Manifold.Orientation.euclidean 4)} (hb : IsCutBalls T a Φ b)

include hb

/-- The points of the two balls. -/
theorem IsCutBalls.exists_coord (β : Bool) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ (b β).image) :
    ∃ p : ℂ × ℂ, y = radialTube T a.1 (spin a.direction p.1, Φ p.2) ∧
      (spin a.direction p.1, Φ p.2) ∈ radialDomain ∧ ‖y‖ ∈ Ico (3 / 4 : ℝ) (19 / 20) ∧
      coneDisc T a.1 y = Φ p.2 ∧ y = ‖y‖ • (T a.1 (Complex.arg (spin a.direction p.1), Φ p.2) :
        EuclideanSpace ℝ (Fin 4)) ∧
      if β then -(1 / 2) < p.2.re else p.2.re < -(1 / 2) := by
  obtain ⟨p, ⟨h1, h2, hbump, -, -, hside⟩, rfl⟩ := (hb β).1 hy
  have hd : ‖spin a.direction p.1‖ = ‖p.1‖ := norm_spin a.direction_eq _
  have hdom : (spin a.direction p.1, Φ p.2) ∈ radialDomain :=
    spin_mem_radialDomain a.direction_eq (p := p)
      ⟨fun e => by rw [e, norm_zero] at h1; linarith, show ‖p.1‖ < 2 by linarith⟩ _
  have hn : ‖sheetMap T a.1 a.direction Φ p‖ = 2 - ‖p.1‖ :=
    norm_sheetMap a.direction_eq (by linarith)
  obtain ⟨u1, -⟩ := mem_band_of_bump_ne_zero (show bump p.1 ≠ 0 by linarith)
  have u2 := norm_sq_le_of_bump (w := p.1) (by linarith)
  refine ⟨p, rfl, hdom, ?_, coneDisc_radialTube _ hdom, ?_, hside⟩
  · rw [hn]
    constructor <;> nlinarith
  · rw [hn, ← hd]
    rfl

include hΦ

/-- **The move at the ends of the cut.** -/
theorem exists_endMove :
    ∃ F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (∃ Ψ, IsBallIsotopy Ψ ∧ Ψ 1 = ⇑F) ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F ∧
      (∀ x, ‖x‖ ≤ 1 / 2 → F x = (1 / 2 : ℝ) • x) ∧ F '' closedBall 0 1 = closedBall 0 1 ∧
      (∀ x, ‖x‖ = 1 → F x = x) ∧
      (∀ x ∈ (b false).image, F x = (1 / 2 : ℝ) • x) ∧
      (∀ x ∈ (b true).image, 31 / 32 ≤ ‖F x‖) ∧
      MovesBy T F strandProfile a.1 a.point ∧
      (∀ c : Strand k, c ≠ a → MovesBy T F bandProfile c.1 c.point) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, MovesBy T F bandProfile a.1 (Φ x) := by
  classical
  set Z := coneDisc T a.1
  have hZc : ∀ β, IsCompact (Z '' (b β).image) := fun β =>
    (b β).isCompact_image.image_of_continuousOn ((continuousOn_coneDisc a.1).mono fun y hy => by
      obtain ⟨p, rfl, hdom, -⟩ := hb.exists_coord β hy
      exact mem_image_of_mem _ hdom)
  set others : Set ℂ := Strand.point '' {c : Strand k | c.1 = a.1 ∧ c ≠ a}
  set seg : Set ℂ := (fun x : ℝ => Φ x) '' Icc 0 1
  set K₁ : Set ℂ := Z '' (b true).image ∪ seg ∪ others
  have hopen : IsOpenMap Φ := Manifold.isOpenMap_of_bijective_mfderiv
    (hΦ.contDiff.of_le (by simp)).contMDiff fun z => by
      rw [mfderiv_eq_fderiv]
      exact ((fderiv ℝ Φ z).toContinuousLinearEquivOfDetNeZero (hΦ.det_ne z)).bijective
  set U : Set ℂ := Φ '' {z | z.re < -(1 / 2)} ∩ K₁ᶜ
  have hK₁ : IsCompact K₁ := ((hZc true).union (isCompact_Icc.image
    (hΦ.contDiff.continuous.comp Complex.continuous_ofReal))).union
      ((toFinite _).image _).isCompact
  have hU : IsOpen U :=
    (hopen _ (isOpen_lt Complex.continuous_re continuous_const)).inter hK₁.isClosed.isOpen_compl
  set A : Set ℂ := Z '' (b false).image ∪ {a.point}
  have hleft : ∀ z : ℂ, z.re < -(1 / 2) → Φ z ∉ K₁ := fun z hz h => by
    rcases h with (⟨y, hy, e⟩ | ⟨x, hx, e⟩) | ⟨c, ⟨hc, hne⟩, e⟩
    · obtain ⟨p, -, -, -, hp, -, hside⟩ := hb.exists_coord true hy
      rw [show Z y = Φ p.2 from hp] at e
      rw [if_pos rfl, hΦ.injective e] at hside
      linarith
    · have hxz := congrArg Complex.re (hΦ.injective e)
      simp at hxz
      linarith [hx.1]
    · exact hΦ.ne_point z c hc hne e.symm
  have hAU : A ⊆ U := by
    rintro _ (⟨y, hy, rfl⟩ | rfl)
    · obtain ⟨p, -, -, -, hp, -, hside⟩ := hb.exists_coord false hy
      rw [show Z y = Φ p.2 from hp]
      exact ⟨mem_image_of_mem _ (by simpa using hside), hleft _ (by simpa using hside)⟩
    · rw [← hΦ.apply_neg_one]
      exact ⟨mem_image_of_mem _ (by norm_num), hleft _ (by norm_num)⟩
  obtain ⟨χ, hχ, hχI, hχA, C, hC, hCU, hχC⟩ :=
    Manifold.exists_contDiff_eq_one_near ((hZc false).union isCompact_singleton) hU hAU
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hC fun z hz => by_contra fun h => hz (hχC z h)
  have hχ0 : ∀ z ∈ K₁, ∀ᶠ z' in 𝓝 z, χ z' = 0 := fun z hz => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => (hCU h).2 hz] with y hy
    exact hχC y hy
  obtain ⟨w, hws, hhom, hwI, hw⟩ := exists_coneWeight T a.1 hχ hχc hχI
  obtain ⟨Ψ, F, hΨ, hΨ1, hFo, hsmall, hball, hfix, hF⟩ :=
    exists_radialBlend isBallProfile_bandProfile isBallProfile_strandProfile hws hhom hwI
  have hFd : Differentiable ℝ F := F.contMDiff.contDiff.differentiable (by simp)
  have hnT : ∀ (j : Fin m) {ρ : ℝ}, 0 < ρ → ∀ q,
      ‖ρ • (T j q : EuclideanSpace ℝ (Fin 4))‖ = ρ := fun j ρ hρ q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le]
  have hone : ∀ j z' t ρ, 0 < ρ → w (ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) = 1 →
      F (ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) =
        strandProfile ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4)) := fun j z' t ρ hρ h => by
    rw [hF, h, hnT j hρ, sub_self, zero_mul, zero_add, one_mul, smul_smul,
      div_mul_cancel₀ _ hρ.ne']
  have hzero : ∀ j z' t ρ, 0 < ρ → w (ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) = 0 →
      F (ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4))) =
        bandProfile ρ • (T j (t, z') : EuclideanSpace ℝ (Fin 4)) := fun j z' t ρ hρ h => by
    rw [hF, h, hnT j hρ, sub_zero, one_mul, zero_mul, add_zero, smul_smul,
      div_mul_cancel₀ _ hρ.ne']
  have hK : ∀ j z, (j = a.1 → z ∈ K₁) → MovesBy T F bandProfile j z := fun j z hz => by
    refine movesBy_of_eventually hFd ?_
    rcases eq_or_ne j a.1 with hj | hj
    · filter_upwards [hχ0 z (hz hj)] with z' hz' t ρ hρ
      exact hzero j z' t ρ hρ (by rw [hw j ρ t z' hρ, if_pos hj, hz'])
    · exact Eventually.of_forall fun z' t ρ hρ =>
        hzero j z' t ρ hρ (by rw [hw j ρ t z' hρ, if_neg hj])
  have ha : ∀ᶠ z' in 𝓝 a.point, χ z' = 1 :=
    hχA.filter_mono (nhds_le_nhdsSet (show a.point ∈ A from Or.inr rfl))
  refine ⟨F, ⟨Ψ, hΨ, hΨ1⟩, hFo, hsmall, hball, hfix, fun x hx => ?_, fun x hx => ?_, ?_, fun c hc => hK _ _ fun h => Or.inr ⟨c, ⟨h, hc⟩, rfl⟩,
    fun x hx => hK _ _ fun _ => Or.inl (Or.inr ⟨x, hx, rfl⟩)⟩
  · obtain ⟨p, -, -, hn, hp, he, -⟩ := hb.exists_coord false hx
    have h1 : χ (Φ p.2) = 1 := hχA.self_of_nhdsSet _ (Or.inl ⟨x, hx, hp⟩)
    generalize hρ : ‖x‖ = ρ at hn he
    rw [he, hone a.1 _ _ ρ (by linarith [hn.1]) (by rw [hw _ _ _ _ (by linarith [hn.1]),
      if_pos rfl, h1]), strandProfile_eq_half hn.2.le, smul_smul]
    congr 1
    ring
  · obtain ⟨p, -, -, hn, hp, he, -⟩ := hb.exists_coord true hx
    have h0 : χ (Φ p.2) = 0 := (hχ0 _ (Or.inl (Or.inl ⟨x, hx, hp⟩))).self_of_nhds
    generalize hρ : ‖x‖ = ρ at hn he
    have h31 := le_bandProfile hn.1 (by linarith [hn.2] : ρ ≤ 1)
    rw [he, hzero a.1 _ _ ρ (by linarith [hn.1]) (by rw [hw _ _ _ _ (by linarith [hn.1]),
      if_pos rfl, h0]), hnT a.1 (show 0 < bandProfile ρ by linarith)]
    exact h31
  · refine movesBy_of_eventually hFd ?_
    filter_upwards [ha] with z' hz' t ρ hρ
    exact hone a.1 z' t ρ hρ (by rw [hw _ ρ t z' hρ, if_pos rfl, hz'])

end Lasagna.TwistModel

end
