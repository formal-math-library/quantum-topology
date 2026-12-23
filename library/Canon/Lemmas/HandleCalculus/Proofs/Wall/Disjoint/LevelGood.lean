/-
The good level of two disjoint spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.DualTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelComponent
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelFrames
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelSpin
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Levelled
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SlabTube

/-!
# Pairs of disjoint spheres

The level of the angle on the doubled manifold joins the two circles.  The spin class of that
manifold restricts to a spin structure of the level, so the level is surgery on a link with dual
tubes of value one; thickened in the collar these are good tubes in both surgeries.  Thus the two
surgeries of a pair of spheres with disjoint cores are stably diffeomorphic.

## Main results

* `HandleCalculus.Wall.IsSpherePair.isStablyDiffeomorphic_of_disjoint`: the stable diffeomorphism.
-/

open Set Function Filter Topology Metric Module Canon
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {Z Z' M W : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {k : Z.carrier → M.carrier} {k' : Z'.carrier → M.carrier}
  {V V' : CircleModel → W.carrier} {g : W.carrier → Z.carrier} {g' : W.carrier → Z'.carrier}
  {N : BordismB.ClosedOrientedManifold 3} {b : ℝ × N.carrier → W.carrier}

/-- The value of a pulled class on the frames of a tube. -/
theorem apply_pull_frameLoop {u : singularHomology 1 ↥(framesOn Z.orientation univ) →+ ZMod 2}
    {A : Set W.carrier} (hA : IsOpen A) (hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g A)
    (hp : ∀ x ∈ A, W.orientation.PreservesAt Z.orientation g x)
    {U : CircleModel → W.carrier} (hU : IsCircleTube W U) (hUA : ∀ θ, U (0, θ) ∈ A)
    (hgU : IsCircleTube Z (g ∘ U)) :
    (u.comp (singularHomologyMap 1 (pushOn g hA hd hp (mapsTo_univ g A))))
      (closedCurveClass (hU.frameLoop hUA)) =
      u (closedCurveClass (hgU.frameLoop (B := univ) fun _ => mem_univ _)) := by
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  congr 2
  refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
  have hp : ((coreLoop θ).1.1 i).proj = ((0, θ) : CircleModel) := rfl
  exact (tangentMap_comp_at ((coreLoop θ).1.1 i)
    (by rw [hp]; exact (hd.contMDiffAt (hA.mem_nhds (hUA θ))).mdifferentiableAt (by simp))
    (hU.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).symm

/-- The frames over a subset, among all frames. -/
theorem frameLoop_inclusion {U : CircleModel → W.carrier} (hU : IsCircleTube W U)
    {A : Set W.carrier} (hUA : ∀ θ, U (0, θ) ∈ A) :
    (ContinuousMap.inclusion (preimage_mono (subset_univ A))).comp (hU.frameLoop hUA) =
      hU.frameLoop (B := univ) fun _ => mem_univ _ :=
  ContinuousMap.ext fun _ => rfl

namespace IsDoubling

/-- A tube off both circles goes to tubes in the three manifolds. -/
theorem exists_tubes (D : IsDoubling T T' F F' k k' V V' g g') {U : CircleModel → W.carrier}
    (hU : IsCircleTube W U) (h : ∀ p, U p ∉ circleCore V ∧ U p ∉ circleCore V') :
    IsCircleTube Z (g ∘ U) ∧ IsCircleTube Z' (g' ∘ U) ∧ IsCircleTube M ((k ∘ g) ∘ U) := by
  obtain ⟨G, e⟩ := D.exchange_first
  obtain ⟨G', e'⟩ := D.exchange_second
  refine ⟨hU.comp (fun p => e.isLocalDiffeomorphAt _ (h p).2) (fun p => e.preservesAt _ (h p).2)
      (e.injOn.mono (range_subset_iff.2 fun p => (h p).2)),
    hU.comp (fun p => e'.isLocalDiffeomorphAt _ (h p).1) (fun p => e'.preservesAt _ (h p).1)
      (e'.injOn.mono (range_subset_iff.2 fun p => (h p).1)),
    hU.comp (fun p => D.isLocalDiffeomorphAt (h p).1 (h p).2)
      (fun p => D.preservesAt (h p).1 (h p).2)
      (D.injOn.mono (range_subset_iff.2 fun p => fun hc => hc.elim (h p).1 (h p).2))⟩

/-- A circle of the doubled manifold whose image misses a thinner sphere tube misses the thinner
circle tube in the surgery. -/
theorem disjoint_range_thin (D : IsDoubling T T' F F' k k' V V' g g') {c : ℝ} (hc : 0 < c)
    {U : CircleModel → W.carrier} (h : ∀ p, U p ∉ circleCore V ∧ U p ∉ circleCore V')
    {T₁ : CircleModel → Z.carrier} {F₁ : SphereModel → M.carrier} (e₁ : IsExchange Z M T₁ F₁ k)
    (hT₁ : circleCore T₁ = circleCore T)
    (hF₁ : ∀ p q, thinSphere c F₁ q ≠ k (g (U p))) :
    Disjoint (range (thinCircle c T₁)) (range (g ∘ U)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a, θ⟩, rfl⟩ ⟨p, hp⟩
  have e₂ := e₁.thin hc
  rcases eq_or_ne a 0 with ha | ha
  · refine D.map_notMem_core (h p).1 (h p).2 ?_
    rw [← hT₁, ← circleCore_thinCircle T₁ hc]
    show g (U p) ∈ _
    rw [show g (U p) = thinCircle c T₁ (a, θ) from hp]
    exact ⟨(a, θ), ha, rfl⟩
  · exact hF₁ p _ ((e₂.map_tube a ha θ).symm.trans (congrArg k hp.symm))

end IsDoubling

/-- **Disjoint spheres give stably diffeomorphic surgeries.** -/
theorem IsSpherePair.isStablyDiffeomorphic_of_disjoint (h : IsSpherePair Z Z' M F F')
    (hdis : Disjoint (sphereCore F) (sphereCore F')) : Z.IsStablyDiffeomorphic Z' := by
  have := h.left.1
  have := h.right.1
  have := h.simplyConnected
  obtain ⟨r, T, T', k, k', W, V, V', g, g', f, ε, hr, D, hf, hfV, hfV'⟩ := h.exists_levelMap hdis
  have h₁ := h.thin hr
  obtain ⟨G, e⟩ := id D.exchange_first
  obtain ⟨G', e'⟩ := id D.exchange_second
  obtain ⟨θ₀, φ₀, δ, N, b, i, i', hδ, hNc, hb, hbi, hi, hi', ji, ji', hii, hbI, hbI', hφ⟩ :=
    e.exists_connectedLevel D.circleTube D.disjoint_circles hf (r := 1 / 2) (by norm_num) hfV hfV'
  have hδ0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  -- the level meets each circle once
  have hoff : ∀ y, y ≠ i 0 → b (0, y) ∉ circleCore V := fun y hy ⟨p, hp, hpe⟩ => hy <| by
    have hf0 := congrArg f hpe
    rw [(hb (0, y) hδ0).2.2, hfV p (by rw [show p.1 = 0 from hp, norm_zero]; norm_num),
      Circle.exp_zero, mul_one] at hf0
    refine congrArg Prod.snd (hbi (show |((0 : ℝ), y).1| < δ from hδ0)
      (show |((0 : ℝ), i 0).1| < δ from hδ0) ?_)
    rw [← hpe, hbI, squash_zero]
    exact congrArg V (Prod.ext hp hf0)
  have hoff' : ∀ y, y ≠ i' 0 → b (0, y) ∉ circleCore V' := fun y hy ⟨p, hp, hpe⟩ => hy <| by
    have hf0 := congrArg f hpe
    rw [(hb (0, y) hδ0).2.2, hfV' p (by rw [show p.1 = 0 from hp, norm_zero]; norm_num),
      Circle.exp_zero, mul_one, ← hφ] at hf0
    refine congrArg Prod.snd (hbi (show |((0 : ℝ), y).1| < δ from hδ0)
      (show |((0 : ℝ), i' 0).1| < δ from hδ0) ?_)
    rw [← hpe, hbI', squash_zero]
    refine congrArg V' (Prod.ext hp ?_)
    rcases Int.units_eq_one_or ε with h | h <;> simpa [h] using hf0
  -- the spin class and the spin structure of the level
  obtain ⟨uZ, huZ⟩ := isSpinOn_univ_of_hasEvenForm h.left.2
  obtain ⟨uZ', huZ'⟩ := isSpinOn_univ_of_hasEvenForm h.right.2
  have hA : IsOpen (circleCore V')ᶜ := e.circleTube.isClosed_core.isOpen_compl
  have hB : IsOpen (circleCore V)ᶜ := e'.circleTube.isClosed_core.isOpen_compl
  have hdA : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g (circleCore V')ᶜ := fun x hx =>
    ((e.isLocalDiffeomorphAt x hx).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hdB : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 g' (circleCore V)ᶜ := fun x hx =>
    ((e'.isLocalDiffeomorphAt x hx).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  obtain ⟨w, hw, hwA, hwB⟩ := D.exists_spinClass h₁ hf.continuous hfV
    (huZ.pull hA hdA e.preservesAt (mapsTo_univ g _))
    (huZ'.pull hB hdB e'.preservesAt (mapsTo_univ g' _))
  obtain ⟨Φ, hΦ, hΦ3, -, hΦt⟩ :=
    exists_levelFrames hδ (fun p hp => (hb p hp).1) fun p hp => (hb p hp).2.1
  let s : ManifoldSpinStructure N.orientation.toOther 3 :=
    ⟨finrank_euclideanSpace_fin, w.comp (singularHomologyMap 1 Φ), fun γ hγ => by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact hw _ (hΦt γ hγ)⟩
  -- the dual tubes, and a radius
  have : ConnectedSpace N.toOther.carrier := hNc
  obtain ⟨E, τ, ψ, σ, ρ₀, hρ₀, gl, hσP, hframes⟩ := exists_evenGluing (L := N.toOther) s
    ((finite_singleton (i' 0)).insert (i 0))
  have hsys := gl.isSurgeryExchange.target_tubes
  have hσc : ∀ j, Continuous (σ j) := fun j => (hsys.isLocalDiffeomorph j).contMDiff.continuous
  let K : Set N.carrier := ⋃ j, σ j '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ₀)
  have hK : IsCompact K :=
    isCompact_iUnion fun j => (isCompact_closedTube (hσc j) (hsys.periodic j) ρ₀).1
  have hKmem : ∀ j t z, ‖z‖ ≤ ρ₀ → σ j (t, z) ∈ K := fun j t z hz =>
    mem_iUnion.2 ⟨j, (isCompact_closedTube (hσc j) (hsys.periodic j) ρ₀).2 t z hz⟩
  have hKP : ∀ y ∈ K, y ≠ i 0 ∧ y ≠ i' 0 := fun y hy => by
    obtain ⟨j, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hy
    have := hσP j t z (mem_closedBall_zero_iff.1 hz)
    exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  obtain ⟨ρ, hρ, hρ₀', hρδ, hρW⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ < δ ∧ ∀ s y, |s| ≤ ρ → y ∈ K →
      b (s, y) ∉ circleCore V ∧ b (s, y) ∉ circleCore V' := by
    let O : Set (ℝ × N.carrier) :=
      {p | |p.1| < δ ∧ b p ∈ (circleCore V)ᶜ ∩ (circleCore V')ᶜ}
    have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp =>
      inter_mem ((isOpen_lt (f := fun p : ℝ × N.carrier => |p.1|) (by fun_prop)
        continuous_const).mem_nhds hp.1)
        ((hb p hp.1).1.contMDiffAt.continuousAt.preimage_mem_nhds
          ((hB.inter hA).mem_nhds hp.2))
    obtain ⟨I, Y, hI, -, hI0, hY, hIY⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) hK hO (by
        rintro ⟨t, y⟩ ⟨rfl, hy⟩
        exact ⟨hδ0, hoff y (hKP y hy).1, hoff' y (hKP y hy).2⟩)
    obtain ⟨d, hd0, hdI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds (hI0 rfl))
    have hm : 0 < min (min ρ₀ d) δ := lt_min (lt_min hρ₀ hd0) hδ
    refine ⟨min (min ρ₀ d) δ / 2, by linarith,
      by linarith [min_le_left (min ρ₀ d) δ, min_le_left ρ₀ d],
      by linarith [min_le_right (min ρ₀ d) δ],
      fun s y hs hy => (hIY (mk_mem_prod (hdI ?_) (hY hy))).2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [min_le_left (min ρ₀ d) δ, min_le_right ρ₀ d]
  let C : Set M.carrier := (fun p => k (g (b p))) '' (Icc (-ρ) ρ ×ˢ K)
  have hC : IsCompact C := (isCompact_Icc.prod hK).image_of_continuousOn fun p hp => by
    have hab := abs_le.2 hp.1
    obtain ⟨h1, h2⟩ := hρW p.1 p.2 hab hp.2
    exact ((D.isLocalDiffeomorphAt h1 h2).contMDiffAt.continuousAt.comp
      (f := b) (hb p (hab.trans_lt hρδ)).1.contMDiffAt.continuousAt).continuousWithinAt
  have hCd : ∀ p, p ∈ C → p ∉ sphereCore (thinSphere r F) ∧ p ∉ sphereCore (thinSphere r F') := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hρW s y (abs_le.2 hs) hy
    exact ⟨fun h => D.comp_notMem h1 h2 (Or.inl h), fun h => D.comp_notMem h1 h2 (Or.inr h)⟩
  -- thinner sphere tubes miss them
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have e₁ := D.exchange.thin hhalf
  have e₁' := D.exchange'.thin hhalf
  obtain ⟨c₁, hc₁, hcF⟩ := exists_thin_disjoint e₁.sphereTube.isOpenEmbedding.continuous hC
    (disjoint_left.2 fun p hp => by rw [sphereCore_thinSphere _ hhalf]; exact (hCd p hp).1)
  obtain ⟨c₂, hc₂, hcF'⟩ := exists_thin_disjoint e₁'.sphereTube.isOpenEmbedding.continuous hC
    (disjoint_left.2 fun p hp => by rw [sphereCore_thinSphere _ hhalf]; exact (hCd p hp).2)
  obtain ⟨c, hc, hcc₁, hcc₂⟩ : ∃ c > 0, c ≤ c₁ ∧ c ≤ c₂ :=
    ⟨min c₁ c₂, lt_min hc₁ hc₂, min_le_left _ _, min_le_right _ _⟩
  have hF₂ : ∀ y ∈ C, ∀ q, thinSphere c (thinSphere (1 / 2) (thinSphere r F)) q ≠ y :=
    fun y hy q hq => hcF (q.1, squash c q.2) ((norm_squash_lt hc _).trans_le hcc₁) (by
      rw [show thinSphere (1 / 2) (thinSphere r F) (q.1, squash c q.2) = y from hq]; exact hy)
  have hF₂' : ∀ y ∈ C, ∀ q, thinSphere c (thinSphere (1 / 2) (thinSphere r F')) q ≠ y :=
    fun y hy q hq => hcF' (q.1, squash c q.2) ((norm_squash_lt hc _).trans_le hcc₂) (by
      rw [show thinSphere (1 / 2) (thinSphere r F') (q.1, squash c q.2) = y from hq]; exact hy)
  -- the tubes
  have main : ∀ j, ∃ U : CircleModel → W.carrier, IsCircleTube W U ∧
      (∀ a t, ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ U (a, Circle.exp (2 * π * t)) = b (η * squash ρ a 2,
        σ j (t, ((squash ρ a 0 : ℝ) : ℂ) + ((squash ρ a 1 : ℝ) : ℂ) * Complex.I))) ∧
      (∀ p, U p ∉ circleCore V ∧ U p ∉ circleCore V' ∧ k (g (U p)) ∈ C) ∧
      IsGoodOver (thinCircle c (thinCircle (1 / 2) T)) k ((k ∘ g) ∘ U) ∧
      IsGoodOver (thinCircle c (thinCircle (1 / 2) T')) k' ((k ∘ g) ∘ U) := by
    intro j
    obtain ⟨η, γ, hη, hγ, hval⟩ := hframes j
    have hσd := hsys.isLocalDiffeomorph j
    have hbd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡∂ 4) (fun x => b (0, x)) y := fun y =>
      ((hb (0, y) hδ0).1.contMDiffAt.comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hcomp : ∀ v : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) (fun p => b (0, σ j p)) v =
          tangentMap (𝓡 3) (𝓡∂ 4) (fun x => b (0, x))
            (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) v) := fun v =>
      tangentMap_comp_at v (hbd _) (hσd.contMDiff.mdifferentiableAt (by simp))
    let Λ : C(Circle, ↥(framesOn W.orientation univ)) := Φ.comp γ
    obtain ⟨U, hU, _, hUf, hUc⟩ := exists_slabTube (X := univ) (fun p hp _ => (hb p hp).1)
      (hbi.mono fun _ hp => hp.1) hσd (fun _ _ _ => trivial) (hsys.periodic j)
      (fun p q hpq => (hsys.eq_imp j j p q hpq).2) hρ hρδ.le hη Λ fun t => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hcomp, ← (hγ t).1]
          exact hΦ _ 0
        · rw [hcomp, ← (hγ t).2.1]
          exact hΦ _ 1
        · rw [hcomp, ← (hγ t).2.2]
          exact hΦ _ 2
        · refine (hΦ3 _).trans ?_
          rw [show PositiveFrames.foot N.orientation.toOther 3 (γ (Circle.exp (2 * π * t))) =
            σ j (t, 0) from congrArg Bundle.TotalSpace.proj (hγ t).1]
    have hpt : ∀ (a : R3) (t : ℝ), ∃ (s : ℝ) (y : N.carrier), |s| ≤ ρ ∧ y ∈ K ∧
        U (a, Circle.exp (2 * π * t)) = b (s, y) := fun a t => by
      obtain ⟨hz, h2⟩ := norm_coords_le (squash ρ a)
      refine ⟨_, _, ?_, hKmem j t _ (hz.trans ((norm_squash_lt hρ a).le.trans hρ₀')), hUf a t⟩
      rcases hη with rfl | rfl <;> simpa using h2.trans (norm_squash_lt hρ a).le
    have hall : ∀ p, U p ∉ circleCore V ∧ U p ∉ circleCore V' ∧ k (g (U p)) ∈ C := by
      rintro ⟨a, φ⟩
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq φ
      obtain ⟨s, y, hs, hy, e⟩ := hpt a t
      rw [e]
      exact ⟨(hρW s y hs hy).1, (hρW s y hs hy).2, ⟨(s, y), ⟨abs_le.1 hs, hy⟩, rfl⟩⟩
    have hUVV : ∀ p, U p ∉ circleCore V ∧ U p ∉ circleCore V' := fun p =>
      ⟨(hall p).1, (hall p).2.1⟩
    obtain ⟨hgU, hgU', -⟩ := D.exists_tubes hU hUVV
    have hone : w (closedCurveClass (hU.frameLoop (B := univ) fun _ => mem_univ _)) = 1 := by
      refine Eq.trans ?_ hval
      rw [hUc]
      show _ = (w.comp (singularHomologyMap 1 Φ)) (closedCurveClass γ)
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    refine ⟨U, hU, fun a t => ⟨η, hη, hUf a t⟩, hall,
      ⟨g ∘ U, hgU, D.disjoint_range_thin hc hUVV e₁ (circleCore_thinCircle T hhalf)
        (fun p q => hF₂ _ (hall p).2.2 q), rfl, uZ, huZ, ?_⟩,
      ⟨g' ∘ U, hgU', D.symm.disjoint_range_thin hc (fun p => ⟨(hall p).2.1, (hall p).1⟩) e₁'
        (circleCore_thinCircle T' hhalf) (fun p q => ?_),
        funext fun p => (D.agree _ (hall p).1 (hall p).2.1).symm, uZ', huZ', ?_⟩⟩
    · rw [← apply_pull_frameLoop hA hdA e.preservesAt hU (fun θ => (hall (0, θ)).2.1) hgU,
        ← hwA, frameLoop_inclusion]
      exact hone
    · rw [← D.agree _ (hall p).1 (hall p).2.1]
      exact hF₂' _ (hall p).2.2 q
    · rw [← apply_pull_frameLoop hB hdB e'.preservesAt hU (fun θ => (hall (0, θ)).1) hgU',
        ← hwB _ ?_, frameLoop_inclusion]
      · exact hone
      · refine (congrArg Circle.degree (ContinuousMap.ext fun θ => ?_)).trans
          (Circle.degree_const θ₀)
        obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
        show f (U (0, Circle.exp (2 * π * t))) = θ₀
        rw [hUf, squash_zero]
        refine ((hb _ ?_).2.2).trans ?_
        · simpa using hδ
        · simp
  choose U hU hUf hUall hgood hgood' using main
  let UM : Fin E.numComponents → CircleModel → M.carrier := fun j => (k ∘ g) ∘ U j
  have hUM : ∀ j, IsCircleTube M (UM j) := fun j =>
    (D.exists_tubes (hU j) fun p => ⟨(hUall j p).1, (hUall j p).2.1⟩).2.2
  have hdisj : Pairwise fun j l => Disjoint (range (UM j)) (range (UM l)) := fun j l hjl => by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨a, φ⟩, rfl⟩ ⟨⟨a', φ'⟩, hq⟩
    have hm : ∀ m p, U m p ∈ (circleCore V ∪ circleCore V')ᶜ := fun m p hc =>
      hc.elim (hUall m p).1 (hUall m p).2.1
    have := D.injOn (hm l _) (hm j _) hq
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq φ
    obtain ⟨t', rfl⟩ := exists_exp_two_pi_eq φ'
    obtain ⟨η, hη, h1⟩ := hUf j a t
    obtain ⟨η', hη', h2⟩ := hUf l a' t'
    rw [h1, h2] at this
    have hs : ∀ (η : ℝ) (a : R3), (η = 1 ∨ η = -1) → |η * squash ρ a 2| < δ := fun η a hη => by
      have := ((norm_coords_le (squash ρ a)).2.trans (norm_squash_lt hρ a).le).trans_lt hρδ
      rcases hη with rfl | rfl <;> simpa using this
    exact hjl (hsys.eq_imp l j _ _ (congrArg Prod.snd (hbi (hs η' a' hη') (hs η a hη) this))).1.symm
  -- the ends
  have hc' := isLocalDiffeomorph_squash (E := R3) hc
  refine isStablyDiffeomorphic_of_goodLevel (o := N.toOther.orientation) (L := E.toLink)
    (θ₀ := θ₀) (φ₀ := φ₀) h.left.2 h.right.2 (e₁.thin hc) (e₁'.thin hc)
    (i := i ∘ squash c) (i' := i' ∘ squash c)
    (fun a => IsLocalDiffeomorphAt.comp _ _ (hc' a) (hi _))
    (fun a => IsLocalDiffeomorphAt.comp _ _ (hc' a) (hi' _))
    (ji.comp (injective_squash hc)) (ji'.comp (injective_squash hc))
    (hii.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    (ι := fun y => k (g (b (0, y)))) (fun y hy hy' => ?_) (fun y hy hy' => ?_) ?_ (fun a ha => ?_)
    (fun a ha => ?_) gl hρ (fun j t z hz => ?_) hUM hdisj (fun j => ?_) (fun j => ?_)
    (fun j a t ha => ?_) hgood hgood'
  · simp only [comp_apply, squash_zero] at hy hy'
    exact ((D.isLocalDiffeomorphAt (hoff y hy) (hoff' y hy')).contMDiffAt.comp
      (f := b) _ (hb (0, y) hδ0).1.contMDiffAt).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
  · simp only [comp_apply, squash_zero] at hy hy'
    exact injective_mfderiv_slice (f := (k ∘ g) ∘ b) (IsLocalDiffeomorphAt.comp _ _
      (hb (0, y) hδ0).1 (D.isLocalDiffeomorphAt (hoff y hy) (hoff' y hy')))
  · intro y hy z hz hyz
    simp only [comp_apply, squash_zero, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
      not_or] at hy hz
    have hm : ∀ x, x ≠ i 0 → x ≠ i' 0 → b (0, x) ∈ (circleCore V ∪ circleCore V')ᶜ :=
      fun x h1 h2 hc => hc.elim (hoff x h1) (hoff' x h2)
    exact congrArg Prod.snd (hbi (show |((0 : ℝ), y).1| < δ from hδ0)
      (show |((0 : ℝ), z).1| < δ from hδ0) (D.injOn (hm y hy.1 hy.2) (hm z hz.1 hz.2) hyz))
  · show k (g (b (0, i (squash c a)))) = _
    rw [hbI, D.map_first]
    exact (e₁.thin hc).map_tube a ha θ₀
  · show k (g (b (0, i' (squash c a)))) = _
    have hne : b (0, i' (squash c a)) ∉ circleCore V' := fun hm => by
      rw [hbI'] at hm
      have := D.symm.circleTube.mem_core_iff.1 hm
      exact ha ((squash_eq_zero_iff hc).1 ((squash_eq_zero_iff hhalf).1 this))
    have hne' : b (0, i' (squash c a)) ∉ circleCore V := by
      rw [hbI']
      exact D.symm.notMem_core _
    rw [D.agree _ hne' hne, hbI', D.map_second]
    exact (e₁'.thin hc).map_tube a ha φ₀
  · simp only [comp_apply, squash_zero]
    exact hσP j t z (hz.trans hρ₀')
  · exact disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => hF₂ _ (hUall j p).2.2 q (hq.trans hp.symm)
  · exact disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => hF₂' _ (hUall j p).2.2 q (hq.trans hp.symm)
  · obtain ⟨η, -, hη⟩ := hUf j a t
    show k (g (U j _)) = k (g (b (0, _)))
    rw [hη, show squash ρ a 2 = 0 by simp [squash, ha], mul_zero]

end HandleCalculus.Wall

end
