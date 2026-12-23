/-
The three-sphere less two balls as a cylinder over the two-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Row
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Profile
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Turns
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection

/-!
# The shell between two balls

The cylinder over the two-sphere is the three-sphere less two balls, the height giving an angle
in a full turn.  Near the ends the radii of the balls follow the angles of a thin collar.  A
diffeomorphism of the sphere carries one parametrised ball to any other.

## Main definitions

* `HandleCalculus.Calculus.wallWidth`: the width in angle of the collars of the walls.
* `HandleCalculus.Calculus.shellPoint`: the cylinder in the sphere.

## Main results

* `HandleCalculus.Calculus.exists_endBalls`: the two balls at the ends.
* `HandleCalculus.Calculus.exists_diffeomorph_ball`: balls are carried to one another.
* `HandleCalculus.Calculus.isPreconnected_compl_closedBalls`: balls do not separate.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (SphereThree toSphereThree)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k : ℕ}

/-- The width in angle of the collars of the walls. -/
def wallWidth (k : ℕ) : ℝ := rowGap k / 8

/-- The width is positive and at most `1/32`. -/
theorem wallWidth_mem (k : ℕ) : wallWidth k ∈ Ioc (0 : ℝ) (1 / 32) := by
  obtain ⟨h0, h1⟩ := rowGap_mem k
  exact ⟨by rw [wallWidth]; linarith, by rw [wallWidth]; linarith⟩

/-- The angles of the collars stay near the middle of the strip. -/
theorem mul_arctan_mem_rowAngles {c : ℝ} (hc : |c| ≤ wallWidth k) (t : ℝ) :
    c * Real.arctan t ∈ rowAngles k := by
  have h := abs_mul_arctan_le c t
  have h2 : |c| * (Real.pi / 2) ≤ wallWidth k * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have := Real.pi_lt_four
  have hg := (rowGap_mem k).1
  rw [wallWidth] at h2
  have : |c * Real.arctan t| < rowGap k / 4 := by nlinarith
  exact abs_lt.1 this

/-- The cylinder in the sphere: the height gives an angle, and this the logarithm of the
radius. -/
def shellPoint (z : S2 × ℝ) : SphereThree :=
  toSphereThree (Real.exp (2 * Real.arctan z.2) • (z.1 : E3))

/-- The cylinder is a collared sphere. -/
theorem isSphereChart_shellPoint : IsSphereChart shellPoint := by
  refine ⟨fun z => IsLocalDiffeomorphAt.comp _ _ ?_ (Canon.isLocalDiffeomorphAt_toSphereThree _),
    fun z z' h => ?_⟩
  · have hd : HasDerivAt (fun t => Real.exp (2 * Real.arctan t))
        (Real.exp (2 * Real.arctan z.2) * (2 * (1 / (1 + z.2 ^ 2)))) z.2 :=
      ((Real.hasDerivAt_arctan z.2).const_mul 2).exp
    exact isLocalDiffeomorphAt_radial z.1
      (Real.contDiff_exp.comp (contDiff_const.mul Real.contDiff_arctan)) (Real.exp_pos _)
      (by rw [comp_def, hd.deriv]; positivity)
  · have h1 := Canon.toSphereThree_injective h
    have hn := congrArg norm h1
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp] at hn
    have ht : z.2 = z'.2 :=
      Real.arctan_injective (mul_left_cancel₀ two_ne_zero (Real.exp_injective hn))
    refine Prod.ext (Subtype.ext ?_) ht
    rw [ht] at h1
    exact smul_right_injective E3 (Real.exp_pos _).ne' h1

/-- The radius of a ball at an end, by the height in the thin collar. -/
def endRadius (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp (wallWidth k * Real.arctan (r - 1 / 2) - Real.pi)

/-- The projection from the other pole inverts the projection of space. -/
theorem antiStereo_smul {v : S2} {g : ℝ} (hg : 0 < g) :
    Canon.antiStereo (g • (v : E3)) = toSphereThree (g⁻¹ • (v : E3)) := by
  have hs : Canon.sqLength (g • (v : E3)) = g ^ 2 := by
    have h1 : Canon.sqLength (g • (v : E3)) = ‖g • (v : E3)‖ ^ 2 := by
      simp [Canon.sqLength, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [h1, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hg.le]
  rw [← Canon.toSphereThree_eq_antiStereo
    (smul_ne_zero hg.ne' (ne_zero_of_mem_unit_sphere v)), hs, smul_smul]
  congr 2
  field_simp

/-- **The balls at the two ends** of the cylinder; their radial parameters follow a thin collar
of angles. -/
theorem exists_endBalls (k : ℕ) :
    ∃ e : Bool → E3 → SphereThree, (∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e b)) ∧
      (∀ b, Injective (e b)) ∧ Disjoint (range (e true)) (range (e false)) ∧
      range shellPoint = (⋃ b, e b '' closedBall 0 (1 / 2))ᶜ ∧
      ∀ b (v : S2) r t, 1 / 2 < r →
        2 * Real.arctan t = faceSign b * (Real.pi - wallWidth k * Real.arctan (r - 1 / 2)) →
        shellPoint (v, t) = e b (r • (v : E3)) := by
  obtain ⟨ha, ha'⟩ := wallWidth_mem k
  have hb : ∀ r, |wallWidth k * Real.arctan (r - 1 / 2)| ≤ wallWidth k * (Real.pi / 2) :=
    fun r => by
    simpa [abs_of_pos ha] using abs_mul_arctan_le (wallWidth k) (r - 1 / 2)
  set M := Real.exp (wallWidth k * (Real.pi / 2) - Real.pi)
  have hM : M < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hd : ∀ r, 0 < deriv (endRadius k) r := fun r => by
    have h : HasDerivAt (endRadius k) (Real.exp (wallWidth k * Real.arctan (r - 1 / 2) - Real.pi) *
        (wallWidth k * (1 / (1 + (r - 1 / 2) ^ 2)))) r := by
      have h1 := (((Real.hasDerivAt_arctan (r - 1 / 2)).comp r
        ((hasDerivAt_id r).sub_const (1 / 2))).const_mul (wallWidth k)).sub_const Real.pi
      unfold endRadius
      simpa [comp_def] using h1.exp
    rw [h.deriv]
    positivity
  obtain ⟨F, hF, hFi, hFr, hFv, hFb⟩ := exists_radialMap (h := endRadius k)
    (Real.contDiff_exp.comp ((contDiff_const.mul (Real.contDiff_arctan.comp
      (contDiff_id.sub contDiff_const))).sub contDiff_const)) hd
    (m := Real.exp (-(wallWidth k * (Real.pi / 2)) - Real.pi)) (M := M) (Real.exp_pos _)
    (fun r => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb r)).1]))
    (fun r => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb r)).2]))
  have hhalf : F '' closedBall 0 (1 / 2) = closedBall 0 (Real.exp (-Real.pi)) := by
    rw [hFb _ (by norm_num)]
    simp [endRadius]
  have hA : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Canon.antiStereo := fun w =>
    ⟨{ toPartialEquiv := Canon.antiStereoChart.symm.toPartialEquiv
       open_source := Canon.antiStereoChart.open_target
       open_target := Canon.antiStereoChart.open_source
       contMDiffOn_toFun := Canon.contMDiff_antiStereo.contMDiffOn
       contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas
         Canon.antiStereoChart_mem_maximalAtlas },
      mem_univ w, fun _ _ => rfl⟩
  have hAi : Injective Canon.antiStereo := fun a b h =>
    neg_injective (Canon.toSphereThree_injective (neg_injective h))
  have hA0 : Canon.antiStereo 0 = SphereThree.northPole := by
    refine (Canon.SphereThree.eq_northPole_iff _).2 ?_
    simp [Canon.antiStereo, toSphereThree, SphereThree.mk', Canon.sqLength]
  -- a non-zero point read from the other pole
  have hA1 : ∀ w : E3, w ≠ 0 → ∃ v : S2, w = ‖w‖ • (v : E3) ∧
      Canon.antiStereo w = toSphereThree (‖w‖⁻¹ • (v : E3)) := fun w hw => by
    have hv : ‖w‖⁻¹ • w ∈ S2 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    have he : w = ‖w‖ • (‖w‖⁻¹ • w) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
    refine ⟨⟨_, hv⟩, he, ?_⟩
    conv_lhs => rw [he]
    exact antiStereo_smul (v := ⟨_, hv⟩) (norm_pos_iff.2 hw)
  set e : Bool → E3 → SphereThree := fun b =>
    bif b then Canon.antiStereo ∘ F else toSphereThree ∘ F
  refine ⟨e, fun b u => ?_, fun b => ?_, disjoint_left.2 ?_, ?_, fun b v r t hr ht => ?_⟩
  · cases b
    exacts [IsLocalDiffeomorphAt.comp _ _ (hF u) (Canon.isLocalDiffeomorphAt_toSphereThree _),
      IsLocalDiffeomorphAt.comp _ _ (hF u) (hA _)]
  · cases b
    exacts [Canon.toSphereThree_injective.comp hFi, hAi.comp hFi]
  · rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
    simp only [e, cond_true, cond_false, comp_apply] at hu'
    rcases eq_or_ne (F u) 0 with h0 | h0
    · exact Canon.toSphereThree_ne_northPole _ (by rw [hu', h0, hA0])
    · obtain ⟨v, -, hv⟩ := hA1 _ h0
      rw [hv] at hu'
      have hn := congrArg norm (Canon.toSphereThree_injective hu')
      rw [norm_smul, norm_inv, norm_norm, norm_eq_of_mem_sphere, mul_one] at hn
      have h1 : ‖F u'‖ ≤ M := mem_closedBall_zero_iff.1 (hFr (mem_range_self u'))
      have h2 : ‖F u‖ ≤ M := mem_closedBall_zero_iff.1 (hFr (mem_range_self u))
      rw [hn] at h1
      have h3 : 1 ≤ ‖F u‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 h0)).2 (by linarith)
      linarith
  · -- the complement of the balls
    have hin : ∀ (b : Bool) (q : SphereThree), q ∈ e b '' closedBall 0 (1 / 2) ↔
        q ∈ (bif b then Canon.antiStereo else toSphereThree) ''
          closedBall 0 (Real.exp (-Real.pi)) := fun b q => by
      rw [← hhalf, ← image_comp]
      cases b <;> rfl
    ext q
    simp only [mem_compl_iff, mem_iUnion, not_exists, Bool.forall_bool, hin, cond_true, cond_false]
    constructor
    · rintro ⟨⟨v, t⟩, rfl⟩
      have hp := Real.pi_pos
      obtain ⟨hlo, hhi⟩ := Real.arctan_mem_Ioo t
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, hwe⟩
        have h1 := mem_closedBall_zero_iff.1 hw
        rw [Canon.toSphereThree_injective hwe, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp] at h1
        linarith
      · rintro ⟨w, hw, hwe⟩
        beta_reduce at hwe
        rcases eq_or_ne w 0 with rfl | hw0
        · exact Canon.toSphereThree_ne_northPole _ (by rw [← hA0, hwe]; rfl)
        obtain ⟨v', -, hv'⟩ := hA1 w hw0
        rw [hv'] at hwe
        have hn := congrArg norm (Canon.toSphereThree_injective hwe)
        simp only [norm_smul, norm_inv, norm_eq_of_mem_sphere, mul_one,
          Real.norm_eq_abs, Real.abs_exp, abs_norm] at hn
        have h1 := inv_anti₀ (norm_pos_iff.2 hw0) (mem_closedBall_zero_iff.1 hw)
        rw [hn, ← Real.exp_neg, neg_neg, Real.exp_le_exp] at h1
        linarith
    · rintro ⟨hq0, hq1⟩
      have hN : q ≠ SphereThree.northPole := fun h =>
        hq1 ⟨0, mem_closedBall_self (Real.exp_pos _).le, hA0.trans h.symm⟩
      obtain ⟨x, rfl⟩ : ∃ x, toSphereThree x = q := ⟨_, Canon.toSphereThree_ofSphereThree hN⟩
      have hlo : Real.exp (-Real.pi) < ‖x‖ := not_le.1 fun h =>
        hq0 ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
      have hx : 0 < ‖x‖ := (Real.exp_pos _).trans hlo
      have hv : ‖x‖⁻¹ • x ∈ S2 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
      have hxe : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
      have hhi : ‖x‖ < Real.exp Real.pi := not_le.1 fun h => hq1 ⟨‖x‖⁻¹ • (‖x‖⁻¹ • x), by
        rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one,
          norm_inv, norm_norm, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) h, by
        have hs := antiStereo_smul (v := ⟨_, hv⟩) (inv_pos.2 hx)
        rw [inv_inv] at hs
        beta_reduce
        rw [hs, ← hxe]⟩
      have hl1 := (Real.lt_log_iff_exp_lt hx).2 hlo
      have hl2 := (Real.log_lt_iff_lt_exp hx).2 hhi
      refine ⟨(⟨_, hv⟩, Real.tan (Real.log ‖x‖ / 2)), ?_⟩
      rw [shellPoint, Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log hx, ← hxe]
  · have hg : 0 < endRadius k r := Real.exp_pos _
    have hFu : F (r • (v : E3)) = endRadius k r • (v : E3) :=
      hFv _ r (norm_eq_of_mem_sphere v) (by linarith)
    cases b
    · show _ = toSphereThree (F _)
      rw [hFu, shellPoint, ht]
      simp [faceSign, endRadius]
    · show _ = Canon.antiStereo (F _)
      rw [hFu, antiStereo_smul hg, shellPoint, ht, endRadius, ← Real.exp_neg]
      simp [faceSign]

/-- **A diffeomorphism of the sphere carries one parametrised ball to another.** -/
theorem exists_diffeomorph_ball {f e : E3 → SphereThree} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hfi : Injective f) (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e) (R : ℝ) :
    ∃ g : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, ∀ u ∈ closedBall 0 R, g (f u) = e u := by
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  set p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  set P := Canon.ManifoldOrientation.ofVectorSpace p
  set o := Canon.ManifoldOrientation.sphere 3
  suffices key : ∀ {f : E3 → SphereThree}, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f → Injective f →
      (Canon.PreservesOrientationAt P o f 0 ↔ Canon.PreservesOrientationAt P o e 0) →
      ∃ g : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, ∀ u ∈ closedBall 0 R, g (f u) = e u by
    by_cases hiff : Canon.PreservesOrientationAt P o f 0 ↔ Canon.PreservesOrientationAt P o e 0
    · exact key hf hfi hiff
    -- a reflection turns the ball round
    let T : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection
    let τ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree := ⟨(Canon.sphereIsometryMap T).toEquiv,
      Canon.contMDiff_sphereIsometryMap T, Canon.contMDiff_sphereIsometryMap T.symm⟩
    have hdet : LinearMap.det T.toLinearEquiv.toLinearMap < 0 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp)]
      norm_num
    have hrev : Canon.PreservesOrientationAt o (-o) τ (f 0) :=
      Canon.isOrientationReversing_sphereIsometryMap T hdet (f 0)
    have hτf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (τ ∘ f) := fun u =>
      IsLocalDiffeomorphAt.comp _ _ (hf u) (τ.isLocalDiffeomorph _)
    have hτd := (τ.isLocalDiffeomorph (f 0)).mdifferentiableAt (n := ∞) (by simp)
    have hfd := (hf 0).mdifferentiableAt (n := ∞) (by simp)
    obtain ⟨g, hg⟩ := key hτf (τ.injective.comp hfi) (by
      refine Iff.trans ⟨fun h hf0 => ?_, fun h => ?_⟩ (not_iff.1 hiff)
      · exact Canon.PreservesOrientationAt.not_neg h (hrev.comp hf0 hτd hfd)
      · have hf1 := (Canon.preservesOrientationAt_or_neg (o := P) (o' := o)
          (Canon.bijective_differential (hf 0) (by simp))).resolve_left h
        have hrev' : Canon.PreservesOrientationAt (-o) (- -o) τ (f 0) :=
          Canon.preservesOrientationAt_neg_neg_iff.2 hrev
        simpa using hrev'.comp hf1 hτd hfd)
    exact ⟨τ.trans g, fun u hu => hg u hu⟩
  intro f hf hfi hiff
  obtain ⟨o', -, h1, h2⟩ := exists_orientation_of_iff o (hf 0) (he 0) hiff
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_ball isOpen_univ isPreconnected_univ hf hfi
    (subset_univ _) he hei (subset_univ _) h1 h2 R
  obtain ⟨G, rfl⟩ := hg.exists_diffeomorph
  exact ⟨G, hge⟩

/-- Finitely many disjoint balls do not separate the sphere. -/
theorem isPreconnected_compl_closedBalls {κ : Type*} [Finite κ] {e : κ → E3 → SphereThree}
    (he : ∀ p, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e p)) (hei : ∀ p, Injective (e p))
    (hd : Pairwise fun p q => Disjoint (range (e p)) (range (e q))) :
    IsPreconnected (⋃ p, e p '' closedBall 0 (1 / 2))ᶜ := by
  classical
  cases nonempty_fintype κ
  suffices key : ∀ s : Finset κ, IsPreconnected (⋃ p ∈ s, e p '' closedBall 0 (1 / 2))ᶜ by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    simpa using isPreconnected_univ
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, compl_union, inter_comm, ← sdiff_eq]
    refine KneserMilnor.isPreconnected_diff_image_closedBall (R' := 1)
      (.of_continuous_injective_isOpenMap (he a).contMDiff.continuous (hei a)
        (he a).isLocalHomeomorph.isOpenMap) ih (by norm_num) (by norm_num) ?_
    rintro _ ⟨u, -, rfl⟩ hm
    obtain ⟨q, hq, w, -, hw⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hd fun h : a = q => has (h ▸ hq)) (mem_range_self u) ⟨w, hw⟩

end HandleCalculus.Calculus

end
