/-
Two charts of the three-sphere made radial.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.Clasper.PreservesOrReverses
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# The three-sphere between two balls

By the disc theorem two disjoint balls of the three-sphere are, near their centres, the two ends
of one chart of the sphere less a point: inside a small ball the chart is the first one, outside a
large ball the second one read through an inversion, up to a sign.

## Main results

* `HandleCalculus.Wall.exists_radialChart`: the chart.
-/

open Set Function Metric Topology Filter Module
open Canon (SphereThree toSphereThree inversionDisc)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The pole chart of the three-sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toSphereThree :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree := fun v =>
  Canon.isLocalDiffeomorphAt_of_injOn isOpen_univ Canon.contMDiff_toSphereThree.contMDiffOn
    Canon.toSphereThree_injective.injOn
    (fun y _ => (Canon.preservesOrientationAt_toSphereThree y).bijective) (mem_univ v)

/-- A ball of space in an oriented three-manifold becomes positive after a sign. -/
theorem exists_sign_preserves {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {i : R3 → M} (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun v => i (σ • v)) ∧
      (Manifold.Orientation.euclidean 3).Preserves o fun v => i (σ • v) := by
  have hb : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) i x) := fun x =>
    ((hi x).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Clasper.Link.preserves_or_preserves_neg_of_bijective o hi.contMDiff hb with h | h
  · exact ⟨1, Or.inl rfl, by simpa using hi, by simpa using h⟩
  set N : R3 ≃L[ℝ] R3 := ContinuousLinearEquiv.neg ℝ
  have hN : (fun v : R3 => i ((-1 : ℝ) • v)) = i ∘ N := funext fun v => by simp [N]
  refine ⟨-1, Or.inr rfl, ?_, ?_⟩
  · rw [hN]
    exact fun v => IsLocalDiffeomorphAt.comp (𝓡 3) M (N.toDiffeomorph.isLocalDiffeomorph v) (hi _)
  · rw [hN]
    have hdet : LinearMap.det (N.toLinearEquiv : R3 →ₗ[ℝ] R3) < 0 := by
      rw [show (N.toLinearEquiv : R3 →ₗ[ℝ] R3) = (-1 : ℝ) • LinearMap.id by ext v; simp [N],
        LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      norm_num
    have hR := (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff N).2 hdet
    have hi' := Manifold.Orientation.neg_preserves_iff.2 h
    exact fun v => (hi' (N v)).comp (hR v) (hi.contMDiff.mdifferentiableAt (by simp))
      ((N.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The small vectors are images of the unit ball under the radial map. -/
theorem exists_squash_eq_of_norm_le_half {v : R3} (hv : ‖v‖ ≤ 1 / 2) :
    ∃ w ∈ closedBall (0 : R3) 1, squash 1 w = v := by
  have h1 : (0 : ℝ) < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  refine ⟨(1 / √(1 - ‖v‖ ^ 2)) • v, mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_one (Real.sqrt_pos.2 h1)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v])
  · have hsq : √(1 + ‖(1 / √(1 - ‖v‖ ^ 2)) • v‖ ^ 2) = 1 / √(1 - ‖v‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.sqrt_eq_iff_mul_self_eq
        (by positivity) (by positivity)]
      have h2 := Real.sq_sqrt h1.le
      field_simp
      nlinarith
    rw [squash, hsq, smul_smul]
    have h3 := Real.sqrt_pos.2 h1
    field_simp
    exact one_smul ℝ v

/-- **Two balls of the three-sphere are the ends of one chart.** -/
theorem exists_radialChart {i₀ i₁ : R3 → S3} (h₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₀)
    (h₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁) (j₀ : Injective i₀) (j₁ : Injective i₁)
    (hd : Disjoint (range i₀) (range i₁)) :
    ∃ (G : R3 → S3) (σ r : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < r ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G ∧ Injective G ∧ range G = {i₁ 0}ᶜ ∧
      (∀ x, ‖x‖ ≤ r → G x = i₀ x) ∧ ∀ x, 1 ≤ ‖x‖ → G x = i₁ ((σ * r / ‖x‖ ^ 2) • x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S3 := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  set o : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3
  -- positive balls with the squashed coordinates
  have hball : ∀ i : R3 → S3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i → Injective i →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun v => i (σ • squash 1 v)) ∧
        Injective (fun v => i (σ • squash 1 v)) ∧
        (Manifold.Orientation.euclidean 3).Preserves o (fun v => i (σ • squash 1 v)) := by
    intro i hi hij
    obtain ⟨σ, hσ, hd', ho⟩ := exists_sign_preserves o hi
    have hs := isLocalDiffeomorph_squash (E := R3) one_pos
    refine ⟨σ, hσ, fun v => IsLocalDiffeomorphAt.comp (𝓡 3) S3 (hs v) (hd' _),
      fun a b h => injective_squash one_pos
        (smul_right_injective R3 (by rcases hσ with rfl | rfl <;> norm_num : σ ≠ 0) (hij h)),
      fun v => (ho _).comp (preserves_squash one_pos v) (hd'.contMDiff.mdifferentiableAt (by simp))
        (hs.contMDiff.mdifferentiableAt (by simp))⟩
  -- the first ball
  obtain ⟨a, ha, had, haj, hao⟩ := hball i₀ h₀ j₀
  obtain ⟨b, hb, hbd, hbj, hbo⟩ :=
    hball _ isLocalDiffeomorph_toSphereThree Canon.toSphereThree_injective
  obtain ⟨g₁, hg₁o, -, hg₁⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) had haj hao
    (fun _ => mem_univ _) hbd hbj hbo (fun _ => mem_univ _)
  have hsq : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → s * s = 1 := fun {s} hs => by
    rcases hs with rfl | rfl <;> norm_num
  have hfirst : ∀ v : R3, ‖v‖ ≤ 1 / 2 → g₁ (i₀ v) = toSphereThree ((a * b) • v) := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := exists_squash_eq_of_norm_le_half (v := a • v)
      (by rcases ha with rfl | rfl <;> simpa using hv)
    have h := hg₁ w hw
    simp only [hwv, smul_smul, hsq ha, one_smul, mul_comm b a] at h
    exact h
  -- the second ball off the first
  set U : Set S3 := (toSphereThree '' closedBall 0 (1 / 2))ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall 0 (1 / 2)).image
      Canon.contMDiff_toSphereThree.continuous).isClosed.isOpen_compl
  have hinv := KneserMilnor.image_inversionDisc_ball (a := (1 / 2 : ℝ)) (by norm_num)
  have hUc : IsPreconnected U := by
    show IsPreconnected (toSphereThree '' closedBall (0 : R3) (1 / 2))ᶜ
    rw [← hinv]
    exact (convex_ball 0 1).isPreconnected.image _
      (Canon.isOpenEmbedding_inversionDisc (by norm_num)).continuous.continuousOn
  have h₁' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (g₁ ∘ i₁) := fun v =>
    IsLocalDiffeomorphAt.comp (𝓡 3) S3 (h₁ v) (g₁.isLocalDiffeomorph _)
  obtain ⟨c, hc, hcd, hcj, hco⟩ := hball _ h₁' (g₁.injective.comp j₁)
  obtain ⟨d, hd', hdd, hdj, hdo⟩ := hball _
    (Canon.isLocalDiffeomorph_inversionDisc (c := 1 / 2) (by norm_num))
    (Canon.inversionDisc_injective (by norm_num))
  have hs1 : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ v : R3, ‖s • v‖ = ‖v‖ := fun {s} hs v => by
    rcases hs with rfl | rfl <;> simp
  have hcU : ∀ v, g₁ (i₁ (c • squash 1 v)) ∈ U := by
    rintro v ⟨w, hw, hwv⟩
    rw [mem_closedBall_zero_iff] at hw
    have h := hfirst ((a * b) • w) (by
      rwa [mul_smul, hs1 ha, hs1 hb])
    rw [smul_smul, show a * b * (a * b) = (a * a) * (b * b) by ring, hsq ha, hsq hb, one_mul,
      one_smul, hwv] at h
    exact disjoint_left.1 hd ⟨_, g₁.injective h⟩ (mem_range_self _)
  have hdU : ∀ v, inversionDisc (1 / 2) (d • squash 1 v) ∈ U := fun v =>
    hinv.subset ⟨_, mem_ball_zero_iff.2 (by rw [hs1 hd']; exact norm_squash_lt one_pos v), rfl⟩
  obtain ⟨g₂, -, ⟨K, -, hKU, hg₂K⟩, hg₂⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    o hU hUc (fun _ _ => BoundarylessManifold.isInteriorPoint) hcd hcj hco hcU hdd hdj hdo hdU
  have hsecond : ∀ v : R3, ‖v‖ ≤ 1 / 2 →
      g₂ (g₁ (i₁ v)) = inversionDisc (1 / 2) ((c * d) • v) := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := exists_squash_eq_of_norm_le_half (v := c • v) (by rwa [hs1 hc])
    have h := hg₂ w hw
    simp only [comp_apply, hwv, smul_smul, hsq hc, one_smul, mul_comm d c] at h
    exact h
  -- the chart
  set g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := g₁.trans g₂
  have hσ₀ : (a * b = 1 ∨ a * b = -1) ∧ (c * d = 1 ∨ c * d = -1) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd' with rfl | rfl <;> norm_num
  set p := a * b
  set q := c * d
  have hsmul : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : R3 => p • v := by
    have hp : p ≠ 0 := by rcases hσ₀.1 with h | h <;> simp [h]
    exact (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R3)
      (Units.mk0 p hp)).toDiffeomorph.isLocalDiffeomorph
  refine ⟨fun x => g.symm (toSphereThree (p • x)), p * q, 1 / 2, ?_, by norm_num, fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) S3 (hsmul x)
      (IsLocalDiffeomorphAt.comp (𝓡 3) S3 (isLocalDiffeomorph_toSphereThree _)
        (g.symm.isLocalDiffeomorph _)), ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hσ₀.1 with h | h <;> rcases hσ₀.2 with h' | h' <;> simp [h, h']
  · exact fun x y h => smul_right_injective R3
      (by rcases hσ₀.1 with h' | h' <;> simp [h'] : p ≠ 0)
      (Canon.toSphereThree_injective (g.symm.injective h))
  · have hnorth : g (i₁ 0) = Canon.SphereThree.northPole := by
      show g₂ (g₁ (i₁ 0)) = _
      rw [hsecond 0 (by norm_num), smul_zero, Canon.inversionDisc_zero]
    have hr : range (fun x : R3 => g.symm (toSphereThree (p • x))) =
        g.symm '' range toSphereThree := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨p • x, by
          show g.symm (toSphereThree (p • p • x)) = _
          rw [smul_smul, hsq hσ₀.1, one_smul]⟩
    rw [hr, Canon.range_toSphereThree, image_compl_eq (f := ⇑g.symm) g.symm.bijective,
      image_singleton, ← hnorth, g.symm_apply_apply]
  · refine g.injective ?_
    show g (g.symm _) = g₂ (g₁ (i₀ x))
    rw [g.apply_symm_apply, hfirst x hx, hg₂K _ fun hK => hKU hK
      ⟨p • x, mem_closedBall_zero_iff.2 (by rwa [hs1 hσ₀.1]), rfl⟩]
  · refine g.injective ?_
    show g (g.symm _) = g₂ (g₁ (i₁ _))
    have hx0 : x ≠ 0 := fun h => by
      rw [h, norm_zero] at hx
      linarith
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hu : ‖(p * q * (1 / 2) / ‖x‖ ^ 2) • x‖ ≤ 1 / 2 := by
      have habs : |p * q| = 1 := by
        rcases hσ₀.1 with h | h <;> rcases hσ₀.2 with h' | h' <;> simp [h, h']
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, habs, abs_of_pos (by positivity :
        (0 : ℝ) < ‖x‖ ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      field_simp
      nlinarith
    have hp : q * (p * q * (1 / 2) / ‖x‖ ^ 2) = p * (1 / 2) / ‖x‖ ^ 2 := by
      rcases hσ₀.2 with h' | h' <;> rw [h'] <;> ring
    have hpx : (p * (1 / 2) / ‖x‖ ^ 2) • x ≠ 0 :=
      smul_ne_zero (div_ne_zero (mul_ne_zero (by rcases hσ₀.1 with h' | h' <;> simp [h'])
        (by norm_num)) (by positivity)) hx0
    rw [g.apply_symm_apply, hsecond _ hu, smul_smul, hp,
      Canon.inversionDisc_apply (by norm_num) hpx, smul_smul]
    congr 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rcases hσ₀.1 with h' | h' <;> rw [h'] <;> field_simp

end HandleCalculus.Wall

end
