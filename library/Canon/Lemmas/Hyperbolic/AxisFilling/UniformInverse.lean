/-
Local inverses of the developing map on balls of one radius.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.AxisLimit
import Canon.Lemmas.Hyperbolic.CuspDeformation

/-!
# Uniform local inverses

Near a point of the locus the points that the developing map keeps away from the axis form a
compact set up to turns.  So over them it has local inverses on balls of one radius.

## Main results

* `Hyperbolic.AxisDevelopment.isLocalHomeomorph_dev`
* `Hyperbolic.AxisDevelopment.exists_uniform_inverse`
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic.AxisDevelopment

open ConeModel InfiniteCone

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} (D : AxisDevelopment Y Sing)

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph D.proj :=
  D.isOpenEmbedding.isLocalHomeomorph.comp isLocalHomeomorph_prodMap_cexp

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_dev (hs : ∀ x ∉ Sing, HasSmoothChart Y x) : IsLocalHomeomorph D.dev :=
  IsLocalHomeomorph.mk D.dev fun p => by
    obtain ⟨_, _, ψ, h1, _, h2, _⟩ := exists_openPartialHomeomorph_of_dist_eq
      D.isLocalHomeomorph_proj (D.exists_dist_eq p) (D.rad_pos p) (hs _ (D.proj_notMem p))
    exact ⟨ψ, h1, h2⟩

/-- Inverses turn with the points. -/
theorem hasInverse_turn {η : ℝ} {p : ℂ × ℝ} (h : HasInverse D.proj D.dev η p) (k : ℤ) :
    HasInverse D.proj D.dev η (turn k p) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  have hmem : ∀ v ∈ ball (D.dev (turn k p)) η,
      (shift (k * D.angle)).symm v ∈ ball (D.dev p) η := fun v hv => by
    rwa [mem_ball, ← (shift (k * D.angle)).dist_eq, IsometryEquiv.apply_symm_apply,
      ← D.dev_turn_int]
  have hproj : ∀ q, D.proj (turn k q) = D.proj q := fun q => D.proj_eq_iff.2 ⟨k, rfl⟩
  refine ⟨fun v => turn k (φ ((shift (k * D.angle)).symm v)), ?_, ?_, fun v hv => ?_,
    fun v hv w hw => ?_⟩
  · refine Continuous.comp_continuousOn (g := turn k) (by unfold turn; fun_prop)
      (h1.comp (shift (k * D.angle)).symm.continuous.continuousOn hmem)
  · beta_reduce
    rw [D.dev_turn_int, IsometryEquiv.symm_apply_apply, h2]
  · rw [D.dev_turn_int, h3 _ (hmem v hv), IsometryEquiv.apply_symm_apply]
  · rw [hproj, hproj, h4 _ (hmem v hv) _ (hmem w hw), IsometryEquiv.dist_eq]

/-- **Inverses on balls of one radius.** -/
theorem exists_uniform_inverse (hlen : IsLengthOff Sing) (hs : ∀ x ∉ Sing, HasSmoothChart Y x)
    (s : ℝ) {r : ℝ} (hr : 0 < r) : ∃ η > 0, ∀ p, D.proj p ∈ D.chart '' closedBall (0, s) 1 →
      r ≤ (D.dev p).rad → HasInverse D.proj D.dev η p := by
  suffices h : ∃ η > 0, ∀ p : ℂ × ℝ, (Complex.exp p.1, p.2) ∈ closedBall ((0 : ℂ), s) 1 →
      r ≤ (D.dev p).rad → HasInverse D.proj D.dev η p by
    obtain ⟨η, hη, h⟩ := h
    exact ⟨η, hη, fun p hp => h p (D.isOpenEmbedding.injective.mem_set_image.1 hp)⟩
  refine (isCompact_closedBall ((0 : ℂ), s) 1).induction_on (p := fun T : Set (ℂ × ℝ) =>
    ∃ η > 0, ∀ p : ℂ × ℝ, (Complex.exp p.1, p.2) ∈ T → r ≤ (D.dev p).rad →
      HasInverse D.proj D.dev η p) ⟨1, one_pos, fun p hp => hp.elim⟩ ?_ ?_ fun v _ => ?_
  · rintro T T' hT ⟨η, hη, h⟩
    exact ⟨η, hη, fun p hp => h p (hT hp)⟩
  · have hmono : ∀ {η η' : ℝ} {p : ℂ × ℝ}, η' ≤ η → HasInverse D.proj D.dev η p →
        HasInverse D.proj D.dev η' p := fun hle ⟨φ, h1, h2, h3, h4⟩ =>
      have hsub := ball_subset_ball hle
      ⟨φ, h1.mono hsub, h2, fun v hv => h3 v (hsub hv), fun v hv w hw => h4 v (hsub hv) w (hsub hw)⟩
    rintro T T' ⟨η, hη, h⟩ ⟨η', hη', h'⟩
    refine ⟨min η η', lt_min hη hη', fun p hp hr => ?_⟩
    rcases hp with hp | hp
    · exact hmono (min_le_left _ _) (h p hp hr)
    · exact hmono (min_le_right _ _) (h' p hp hr)
  · obtain ⟨z, s'⟩ := v
    rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨c, hc, h⟩ := D.exists_near hlen s' hr
      refine ⟨ball (0, s') c, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hc), 1, one_pos,
        fun p hp h' => ?_⟩
      rw [mem_ball, Prod.dist_eq, dist_zero_right, Complex.norm_exp, Real.dist_eq,
        max_lt_iff] at hp
      exact absurd (h p hp.1 hp.2).2 h'.not_gt
    · obtain ⟨η, hη, U, hU, h⟩ := exists_hasInverse D.isLocalHomeomorph_proj
        (D.exists_dist_eq (Complex.log z, s')) (D.rad_pos _) (hs _ (D.proj_notMem _))
      refine ⟨(fun p : ℂ × ℝ => (Complex.exp p.1, p.2)) '' U, mem_nhdsWithin_of_mem_nhds ?_, η, hη,
        fun p hp _ => ?_⟩
      · have := isLocalHomeomorph_prodMap_cexp.isOpenMap.image_mem_nhds hU
        rwa [Complex.exp_log hz] at this
      · obtain ⟨q, hq, hqp⟩ := hp
        obtain ⟨k, rfl⟩ := D.proj_eq_iff.1 (congrArg D.chart hqp.symm)
        exact D.hasInverse_turn (h q hq) k

end Hyperbolic.AxisDevelopment
