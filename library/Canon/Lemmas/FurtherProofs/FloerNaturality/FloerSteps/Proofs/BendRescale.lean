/-
Bends in a chart onto space, rescaled so that a given compact set lies in the ball of the bend.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.BendBall
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Rescaling a bend

The two sides of a bend agree outside a ball of its chart. When the chart is onto space, it is
composed with a diffeomorphism of space that keeps this ball and the old side and pulls a given
compact set next to the ball.  Any chart of a bend is stretched to one onto space.

## Main results

* `FurtherProofs.FloerNaturality.exists_radialPull`: the pull of space along the rays.
* `FurtherProofs.FloerNaturality.exists_isBendIn_rescaled`: the rescaled bend.
* `FurtherProofs.FloerNaturality.exists_isBendIn_univ`: a chart onto space.
-/

open Canon Canon.BirthModel Metric Set FurtherTheory.FloerNaturality
  FurtherTheory.FloerNaturality.Placement
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **A radial pull.** For `0 ≤ c < b` a diffeomorphism of a Euclidean space that keeps the rays and
fixes the ball of radius `c` carries the ball of a given radius into that of radius `b`. -/
theorem exists_radialPull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) (ρ : ℝ) :
    ∃ R : E ≃ₜ E, ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ R.symm ∧ (∀ y, ‖y‖ ≤ c → R y = y) ∧
      (∀ y, ‖y‖ ≤ ρ → ‖R y‖ ≤ b) ∧ ∀ y, ∃ r : ℝ, 0 < r ∧ R y = r • y := by
  obtain ⟨φ, σ, hφ, hσ, hφb, hσφ, hφσ, hφc, hφr⟩ := Manifold.exists_radialSqueeze (E := E) hc hcb
  -- the image of the ball lies in a smaller one
  obtain ⟨c', hcc', hc'b, hρ⟩ : ∃ c', c ≤ c' ∧ c' < b ∧ ∀ y, ‖y‖ ≤ ρ → ‖φ y‖ ≤ c' := by
    rcases (closedBall (0 : E) ρ).eq_empty_or_nonempty with h | h
    · exact ⟨c, le_rfl, hcb, fun y hy => absurd (h.le (mem_closedBall_zero_iff.2 hy)) (by simp)⟩
    · obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMaxOn h
        hφ.continuous.norm.continuousOn
      exact ⟨max c ‖φ z‖, le_max_left _ _, max_lt hcb (hφb z), fun y hy =>
        (hz (mem_closedBall_zero_iff.2 hy)).trans (le_max_right _ _)⟩
  obtain ⟨φ', σ', hφ', hσ', hφb', hσφ', hφσ', hφc', hφr'⟩ :=
    Manifold.exists_radialSqueeze (E := E) (hc.trans hcc') hc'b
  have hfix : ∀ y, ‖y‖ ≤ c' → σ' y = y := fun y hy => by
    conv_lhs => rw [← hφc' y hy]
    exact hσφ' y
  have hR : ContDiff ℝ ∞ fun y => σ' (φ y) := contDiffOn_univ.1
    (hσ'.comp hφ.contDiffOn fun y _ => mem_ball_zero_iff.2 (hφb y))
  have hR' : ContDiff ℝ ∞ fun y => σ (φ' y) := contDiffOn_univ.1
    (hσ.comp hφ'.contDiffOn fun y _ => mem_ball_zero_iff.2 (hφb' y))
  refine ⟨⟨⟨fun y => σ' (φ y), fun y => σ (φ' y), fun y => ?_, fun y => ?_⟩, hR.continuous,
    hR'.continuous⟩, hR, hR', fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
  · show σ (φ' (σ' (φ y))) = y
    rw [hφσ' _ (hφb y), hσφ]
  · show σ' (φ (σ (φ' y))) = y
    rw [hφσ _ (hφb' y), hσφ']
  · show σ' (φ y) = y
    rw [hφc y hy, hfix y (hy.trans hcc')]
  · show ‖σ' (φ y)‖ ≤ b
    rw [hfix _ (hρ y hy)]
    exact (hφb y).le
  · obtain ⟨r, hr, e⟩ := hφr y
    obtain ⟨r', hr', e'⟩ := hφr' (σ' (φ y))
    rw [hφσ' _ (hφb y)] at e'
    refine ⟨r'⁻¹ * r, by positivity, ?_⟩
    show σ' (φ y) = _
    rw [mul_smul, ← e]
    exact (eq_inv_smul_iff₀ hr'.ne').2 e'.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

/-- **Rescaling.** A bend in a chart onto space is one in a chart with the same domain whose ball
contains a given compact set. -/
theorem exists_isBendIn_rescaled {ψ : OpenPartialHomeomorph M Space} {U V : Set M}
    (h : IsBendIn ψ U V) (ht : ψ.target = univ) {C : Set M} (hC : IsCompact C)
    (hCψ : C ⊆ ψ.source) :
    ∃ ψ' : OpenPartialHomeomorph M Space, ψ'.source = ψ.source ∧ IsBendIn ψ' U V ∧
      C ⊆ ψ'.symm '' closedBall 0 128 := by
  obtain ⟨ρ, hρ⟩ := ((hC.image_of_continuousOn (ψ.continuousOn.mono hCψ)).image
    bendShear.continuous).isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR', hfix, hpull, hray⟩ := exists_radialPull (E := Space) (b := 90) (c := 80)
    (by norm_num) (by norm_num) ρ
  set Θ : Space ≃ₜ Space := (bendShear.trans R).trans bendShear.symm
  have hΘ : ∀ y, bendShear (Θ y) = R (bendShear y) := fun y => bendShear.apply_symm_apply _
  have hflat : ∀ y, flat 1 (-1) (Θ y) < 0 ↔ flat 1 (-1) y < 0 := fun y => by
    obtain ⟨r, hr, e⟩ := hray (bendShear y)
    rw [(flat_iff_bendShear _).1, (flat_iff_bendShear _).1, hΘ, e, PiLp.smul_apply, smul_eq_mul,
      mul_neg_iff]
    exact ⟨fun h => h.elim And.right fun h => absurd h.1 hr.not_gt, fun h => .inl ⟨hr, h⟩⟩
  have hnear : ∀ y : Space, ‖y‖ ≤ 46 → Θ y = y := fun y hy => by
    refine bendShear.injective ?_
    rw [hΘ, hfix _ (norm_bendShear_le hy)]
  have hheight : ∀ y, height 1 (-1) 0 (Θ y) < 0 ↔ height 1 (-1) 0 y < 0 := fun y => by
    by_cases hy : ‖y‖ ≤ 46
    · rw [hnear y hy]
    · have hy' : ¬‖Θ y‖ ≤ 46 := fun h => hy (by rwa [Θ.injective (hnear _ h)] at h)
      rw [not_le] at hy hy'
      rw [height_zero_eq_flat _ _ (by nlinarith), height_zero_eq_flat _ _ (by nlinarith), hflat]
  refine ⟨ψ.transHomeomorph Θ, rfl, ⟨transHomeomorph_mem_maximalAtlas_of_contDiff
    h.mem_maximalAtlas Θ (contDiff_bendShear_symm.comp (hR.comp contDiff_bendShear))
    (contDiff_bendShear_symm.comp (hR'.comp contDiff_bendShear)), ?_, fun x hx => ?_,
    h.mem_iff_of_notMem⟩, fun x hx => ⟨Θ (ψ x), ?_, ?_⟩⟩
  · rw [show (ψ.transHomeomorph Θ).target = Θ.symm ⁻¹' ψ.target from rfl, ht, preimage_univ]
    exact subset_univ _
  · show (x ∈ U ↔ flat 1 (-1) (Θ (ψ x)) < 0) ∧ (x ∈ V ↔ height 1 (-1) 0 (Θ (ψ x)) < 0)
    rw [hflat, hheight]
    exact h.mem_iff x hx
  · rw [mem_closedBall_zero_iff]
    exact norm_bendShear_symm_le (hpull _ (mem_closedBall_zero_iff.1
      (hρ (mem_image_of_mem _ (mem_image_of_mem ψ hx)))))
  · show ψ.symm (Θ.symm (Θ (ψ x))) = x
    rw [Θ.symm_apply_apply, ψ.left_inv (hCψ hx)]

/-- **A chart onto space.** A bend is one in a chart onto space, whose domain lies in the ball of
the given chart. -/
theorem exists_isBendIn_univ {ψ : OpenPartialHomeomorph M Space} {U V : Set M}
    (h : IsBendIn ψ U V) :
    ∃ ψ' : OpenPartialHomeomorph M Space, ψ'.target = univ ∧
      ψ'.source ⊆ ψ.symm '' closedBall 0 128 ∧ IsBendIn ψ' U V := by
  obtain ⟨φ, σ, hφ, hσ, hφb, hσφ, hφσ, hφc, hφr⟩ :=
    Manifold.exists_radialSqueeze (E := Space) (b := 90) (c := 80) (by norm_num) (by norm_num)
  let e : OpenPartialHomeomorph Space Space :=
    { toFun := σ
      invFun := φ
      source := ball 0 90
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun y _ => mem_ball_zero_iff.2 (hφb y)
      left_inv' := fun y hy => hφσ y (mem_ball_zero_iff.1 hy)
      right_inv' := fun y _ => hσφ y
      open_source := isOpen_ball
      open_target := isOpen_univ
      continuousOn_toFun := hσ.continuousOn
      continuousOn_invFun := hφ.continuous.continuousOn }
  let ψ' := ((ψ.transHomeomorph bendShear).trans e).transHomeomorph bendShear.symm
  have hsrc : ∀ x, x ∈ ψ'.source ↔ x ∈ ψ.source ∧ ‖bendShear (ψ x)‖ < 90 := fun x =>
    and_congr_right fun _ => mem_ball_zero_iff
  have happ : ∀ x, bendShear (ψ' x) = σ (bendShear (ψ x)) := fun x => bendShear.apply_symm_apply _
  have ht : ∀ y, bendShear.symm (φ (bendShear y)) ∈ ψ.target := fun y =>
    h.closedBall_subset (mem_closedBall_zero_iff.2 (norm_bendShear_symm_le (hφb _).le))
  -- near the centre the chart is not changed
  have hnear : ∀ x, ‖ψ x‖ ≤ 46 → ψ' x = ψ x := fun x hx => bendShear.injective <| by
    conv_lhs => rw [happ, ← hφc _ (norm_bendShear_le hx), hσφ]
  have hfar : ∀ x ∈ ψ'.source, 46 < ‖ψ x‖ → 46 < ‖ψ' x‖ := fun x hx hlt => by
    by_contra! hle
    have h1 := hφc _ (norm_bendShear_le hle)
    rw [happ, hφσ _ ((hsrc x).1 hx).2, ← happ] at h1
    exact (bendShear.injective h1 ▸ hlt).not_ge hle
  have hflat : ∀ x ∈ ψ'.source, flat 1 (-1) (ψ' x) < 0 ↔ flat 1 (-1) (ψ x) < 0 := fun x hx => by
    obtain ⟨r, hr, he⟩ := hφr (bendShear (ψ' x))
    rw [happ, hφσ _ ((hsrc x).1 hx).2, ← happ] at he
    rw [(flat_iff_bendShear _).1, (flat_iff_bendShear _).1, he, PiLp.smul_apply, smul_eq_mul,
      mul_neg_iff]
    exact ⟨fun h => .inl ⟨hr, h⟩, fun h => h.elim And.right fun h => absurd h.1 hr.not_gt⟩
  have htgt : ψ'.target = univ := eq_univ_of_forall fun y => ⟨mem_univ _, ht y⟩
  have hs := contDiff_bendShear.contMDiff
  have hs' := contDiff_bendShear_symm.contMDiff
  have hψ := contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas
  refine ⟨ψ', htgt, fun x hx => ⟨ψ x, mem_closedBall_zero_iff.2 ?_, ψ.left_inv ((hsrc x).1 hx).1⟩,
    ψ'.mem_maximalAtlas_of_contMDiffOn
      (hs'.comp_contMDiffOn (hσ.contMDiffOn.comp (hs.comp_contMDiffOn (hψ.mono fun x hx => hx.1))
        fun x hx => hx.2))
      ((contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).comp
        (hs'.comp (hφ.contMDiff.comp hs)).contMDiffOn fun y _ => ht y),
    htgt ▸ subset_univ _, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [← bendShear.symm_apply_apply (ψ x)]
    exact norm_bendShear_symm_le ((hsrc x).1 hx).2.le
  · rw [hflat x hx]
    exact (h.mem_iff x ((hsrc x).1 hx).1).1
  · rw [(h.mem_iff x ((hsrc x).1 hx).1).2]
    by_cases hle : ‖ψ x‖ ≤ 46
    · rw [hnear x hle]
    · rw [not_le] at hle
      have := hfar x hx hle
      rw [height_zero_eq_flat _ _ (by nlinarith), height_zero_eq_flat _ _ (by nlinarith),
        hflat x hx]
  · refine Bridge.Stable.mem_iff_of_notMem_core h.mem_iff h.mem_iff_of_notMem fun hxs => ?_
    by_contra! hlt
    exact hx ((hsrc x).2 ⟨hxs, (norm_bendShear_le hlt.le).trans_lt (by norm_num)⟩)

end FurtherProofs.FloerNaturality

end
