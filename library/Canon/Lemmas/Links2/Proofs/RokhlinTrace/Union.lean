import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Handle

/-!
# The trace of integral surgery as a union of the ball and the handles

The images of the closed ball and of the handles cover the trace of the proofs, and a point of the
ball meets a point of a handle exactly when the handle is attached there.

## Main results

* `Published2.Links.RokhlinTrace.ballMap_sphereTube`,
  `Published2.Links.RokhlinTrace.norm_eq_one_of_ballMap_eq`: where the ball meets the handles.
* `Published2.Links.RokhlinTrace.exists_eq`: the ball and the handles cover the trace.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree OpenGluing ClosedOrientedManifold circleDir circleDir_mul circleDir_coe
  norm_mul_circleDir)
open Canon.Manifold Canon.RokhlinTrace
open Canon.SpinBall (V)
open Canon.SpinBall.Ball (direction)
open Canon.Link (onSolidTorus)
open Canon.Link.IsOpenTubeFamily (sphereTube)

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  [NeZero L.numComponents] {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier} (g : L.IsSurgeryGluing M.orientation τ ψ σ)

/-- The tube point and the height of a point of a handle. -/
theorem handleTube_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) (h0 : q.1 ≠ 0) :
    handleTube (handlePlace q) = ((circleDir q.1, (‖q.1‖ : ℂ) * q.2),
      (1 - ‖q.2‖ ^ 2)⁻¹ - 1 - (1 - ‖q.2‖ ^ 2) * ‖q.1‖ ^ 2) := by
  have h := Real.sqrt_pos.2 (one_sub_sq_pos hq)
  have h1 : (‖(handlePlace q).1‖ : ℂ) * (handlePlace q).2 = (‖q.1‖ : ℂ) * q.2 := by
    have h2 : (√(1 - ‖q.2‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    show (‖√(1 - ‖q.2‖ ^ 2) • q.1‖ : ℂ) * ((√(1 - ‖q.2‖ ^ 2))⁻¹ • q.2) = _
    rw [norm_smul, Real.norm_of_nonneg h.le, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_mul_mul_comm, mul_inv_cancel₀ h2, one_mul]
  rw [handleTube, h1, (sq_norm_handlePlace hq).1, (sq_norm_handlePlace hq).2, handlePlace,
    circleDir_smul h h0]

/-- Off the cocore the points of a handle lie over the tube of its component. -/
theorem handleMap_eq_spaceMap (i : Fin L.numComponents) {q : ℂ × ℂ} (hq : ‖q.2‖ < 1)
    (h0 : q.1 ≠ 0) :
    polarChart (sphereTube τ i (circleDir q.1, (‖q.1‖ : ℂ) * q.2),
        (1 - ‖q.2‖ ^ 2)⁻¹ - 1 - (1 - ‖q.2‖ ^ 2) * ‖q.1‖ ^ 2) ∈ ballPart L ∧
      handleMap g i q = spaceMap g (polarChart (sphereTube τ i (circleDir q.1, (‖q.1‖ : ℂ) * q.2),
        (1 - ‖q.2‖ ^ 2)⁻¹ - 1 - (1 - ‖q.2‖ ^ 2) * ‖q.1‖ ^ 2)) := by
  have h : (handlePlace q).1 ≠ 0 := smul_ne_zero (Real.sqrt_pos.2 (one_sub_sq_pos hq)).ne' h0
  rw [handleMap_eq g i hq]
  simpa only [handleTube_handlePlace hq h0] using coordMap_eq_spaceMap g i h

/-- A point off the origin in polar coordinates. -/
theorem polarChart_direction {x : V} (hx : x ≠ 0) : polarChart (direction x, Real.log ‖x‖) = x :=
  polarChart.right_inv hx

/-- The maps of the ball and of a handle agree where the handle is attached. -/
theorem ballMap_sphereTube (i : Fin L.numComponents) (a : Circle) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ballMap g (sphereTube τ i (a, z)) = handleMap g i (a, z) := by
  have hc := cap_sphereTube g.tubes (i := i) (p := (a, z)) hz
  have hn := norm_coe_sphere (sphereTube τ i (a, z))
  have hd := direction_coe (sphereTube τ i (a, z))
  have ha : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a
  have ha' : circleDir (a : ℂ) = a := by
    simpa using circleDir_mul one_pos a
  rcases hz.lt_or_eq with h | h
  · have h1 : 0 < cap τ (direction (sphereTube τ i (a, z) : V)) := by
      rw [hd, hc]
      exact one_sub_sq_pos (q := ((a : ℂ), z)) h
    have h0 : (sphereTube τ i (a, z) : V) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    rw [ballMap_eq g (.inr h1), (handleMap_eq_spaceMap g i (q := ((a : ℂ), z)) h ha).2,
      ← polarChart_direction (push_ne_zero (c := cap τ) h0), direction_push h0,
      log_norm_push_of_norm_eq hn h1, hd, hc]
    simp [ha', Circle.norm_coe]
  · have h1 : cap τ (direction (sphereTube τ i (a, z) : V)) ≤ 0 := by
      rw [hd, hc, h]
      norm_num
    rw [ballMap_eq_inCollar g hn h1, handleMap_eq_inCollar g i (q := ((a : ℂ), z)) h, hd, beltPoint]
    have h2 := g.onSolidTorus_eq i (circleDir z) a one_pos
    have h3 : (circleDir z : ℂ) = z := by
      have := norm_mul_circleDir z
      rwa [h, Complex.ofReal_one, one_mul] at this
    rw [Complex.ofReal_one, one_mul, one_mul, h3] at h2
    simp only [h, Complex.ofReal_one, one_mul, h2]

theorem norm_eq_one_of_ballMap_eq {i : Fin L.numComponents} {p : V} {q : ℂ × ℂ} (hp : ‖p‖ ≤ 1)
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (h : ballMap g p = handleMap g i q) :
    ‖q.1‖ = 1 := by
  have hq1 := mem_closedBall_zero_iff.1 hq.1
  have hp1 : ¬(‖p‖ < 1 ∨ 0 < cap τ (direction p)) → ‖p‖ = 1 ∧ cap τ (direction p) ≤ 0 := fun h =>
    ⟨hp.antisymm (not_lt.1 (not_or.1 h).1), not_lt.1 (not_or.1 h).2⟩
  rcases (mem_closedBall_zero_iff.1 hq.2).lt_or_eq with h1 | h1 <;>
    by_cases h2 : ‖p‖ < 1 ∨ 0 < cap τ (direction p)
  · rw [ballMap_eq g h2] at h
    have h4 : q.1 ≠ 0 := fun h4 => by
      rw [handleMap_eq g i h1] at h
      obtain ⟨h3, -⟩ := OpenGluing.left_eq_right_iff.1 ((isOpenEmbedding_intoTrace g).injective h)
      exact mem_source_gluingMap.1 h3 (by rw [handleCoord_handlePoint, handlePlace, h4, smul_zero])
    obtain ⟨h5, h6⟩ := handleMap_eq_spaceMap g i h1 h4
    have h7 := spaceMap_inj g (push_mem_ballPart g.tubes hp) h5 (h.trans h6)
    have h8 : p ≠ 0 := fun h8 => polarChart_ne_zero _ (h7.symm.trans (by rw [h8, push_zero]))
    have h9 : direction p = sphereTube τ i (circleDir q.1, (‖q.1‖ : ℂ) * q.2) := by
      rw [← direction_push (c := cap τ) h8, h7, direction_polarChart]
    have h10 : ‖(‖q.1‖ : ℂ) * q.2‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, norm_norm]
      exact mul_le_one₀ hq1 (norm_nonneg _) h1.le
    have h11 := cap_sphereTube g.tubes (i := i) (p := (circleDir q.1, (‖q.1‖ : ℂ) * q.2)) h10
    rw [← h9, norm_mul, Complex.norm_real, norm_norm] at h11
    have h12 := one_sub_sq_pos h1
    have h13 : 1 - ‖q.2‖ ^ 2 ≤ cap τ (direction p) := by
      rw [h11, mul_pow]
      linarith [mul_le_of_le_one_left (sq_nonneg ‖q.2‖)
        (pow_le_one₀ (n := 2) (norm_nonneg q.1) hq1)]
    have h14 := log_norm_push_le (cap_le_one g.tubes) h8 hp (h12.trans_le h13)
    rw [h7, norm_polarChart, Real.log_exp] at h14
    have h15 := inv_anti₀ h12 h13
    nlinarith [norm_nonneg q.1]
  · rw [ballMap_eq_inCollar g (hp1 h2).1 (hp1 h2).2, handleMap_eq g i h1] at h
    exact absurd h.symm (intoTrace_ne g _ _)
  · rw [ballMap_eq g h2, handleMap_eq_inCollar g i h1] at h
    exact absurd h (intoTrace_ne g _ _)
  · obtain ⟨h3, h4⟩ := hp1 h2
    rw [ballMap_eq_inCollar g h3 h4, handleMap_eq_inCollar g i h1] at h
    have h5 := congrArg Prod.fst ((traceBordism g).isOpenEmbedding_inCollar.injective h)
    rw [beltPoint, h1, Complex.ofReal_one, one_mul] at h5
    have h6 := notMem_sphereImage g.tubes h4
    by_cases h7 : q.1 = 0
    · rw [h7] at h5
      exact absurd ⟨_, h6, h5⟩ (g.core_notMem i _)
    · rw [← norm_mul_circleDir q.1, g.onSolidTorus_eq i _ _ (norm_pos_iff.2 h7)] at h5
      have h8 : ((‖q.1‖ : ℂ) * circleDir q.2) ≠ 0 :=
        mul_ne_zero (by simpa using h7) (Circle.coe_ne_zero _)
      have h9 : ‖(‖q.1‖ : ℂ) * circleDir q.2‖ = ‖q.1‖ := by
        rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
      rw [g.exterior_injective h6 (g.tubes.sphereTube_notMem h8) h5,
        cap_sphereTube g.tubes (by exact h9.trans_le hq1)] at h4
      simp only [h9] at h4
      nlinarith [norm_nonneg q.1]

/-- The points of the boundary over the unit circle of the second factor of a handle. -/
theorem handleMap_circle (i : Fin L.numComponents) (u : Circle) (z : ℂ) :
    handleMap g i (z, u) = (traceBordism g).inCollar (onSolidTorus (σ i) (u, z), 0) := by
  have h : circleDir (u : ℂ) = u := by simpa using circleDir_mul one_pos u
  rw [handleMap_eq_inCollar g i (Circle.norm_coe u), beltPoint]
  simp only [h, Circle.norm_coe, Complex.ofReal_one, one_mul]

/-- The ball and the handles cover the boundary of the trace. -/
theorem exists_eq_inCollar (m : M.carrier) :
    (∃ p ∈ closedBall (0 : V) 1, ballMap g p = (traceBordism g).inCollar (m, 0)) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        handleMap g i q = (traceBordism g).inCollar (m, 0) := by
  rcases g.cover m with ⟨y, hy, rfl⟩ | ⟨i, s, rfl⟩
  · rcases le_or_gt (cap τ y) 0 with h | h
    · refine .inl ⟨y, mem_closedBall_zero_iff.2 (norm_coe_sphere y).le, ?_⟩
      rw [ballMap_eq_inCollar g (norm_coe_sphere y) (by rwa [direction_coe]), direction_coe]
    · obtain ⟨i, ⟨a, z⟩, rfl, hz⟩ := exists_sphereTube_eq g.tubes h.le
      have hz0 : z ≠ 0 := fun h0 => hy (g.tubes.mem_sphereImage_iff.2 ⟨i, a, by rw [h0]⟩)
      refine .inr ⟨i, ((‖z‖ : ℂ) * a, circleDir z), ⟨mem_closedBall_zero_iff.2 ?_,
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, ?_⟩
      · rwa [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
      · rw [handleMap_circle, g.onSolidTorus_eq i _ _ (norm_pos_iff.2 hz0), norm_mul_circleDir]
  · refine .inr ⟨i, (0, (Canon.Link.tubeCover (s, 0)).1), ⟨by simp,
      mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, ?_⟩
    rw [handleMap_circle, ← Canon.Link.onSolidTorus_tubeCover (g.solid_periodic i) (s, 0)]
    rfl

/-- The ball and the handles cover the trace. -/
theorem exists_eq (x : (traceBordism g).carrier) :
    (∃ p ∈ closedBall (0 : V) 1, ballMap g p = x) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, handleMap g i q = x := by
  by_cases hx : x ∈ (traceBordism g).inBoundary
  · obtain ⟨m, rfl⟩ := hx
    exact exists_eq_inCollar g m
  obtain ⟨x, rfl⟩ := (range_intoTrace g).ge hx
  have hb (i : Fin L.numComponents) {p : ℂ × ℂ} (hp : (1 + ‖p.2‖ ^ 2) * ‖p.1‖ ^ 2 ≤ 1) :
      ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, handleMap g i q = coordMap g i p := by
    have h1 := norm_handleBack_lt p
    refine ⟨handleBack p, ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 h1.le⟩, ?_⟩
    · rw [← (sq_norm_handleBack p).1] at hp
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 hp
    · rw [handleMap_eq g i h1, handlePlace_handleBack]
  obtain ⟨a, rfl⟩ | ⟨b, hb', rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases ha : (a : V) = 0
    · refine .inl ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      rw [ballMap_eq g (.inl (by simp)), push_zero, spaceMap, ← ha, toPiece_coe]
    have h1 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h : s < 1 ∨ 0 < cap τ (direction (a : V)))
        (ht : Real.log ‖push (cap τ) (s • (direction (a : V) : V))‖ = Real.log ‖(a : V)‖) :
        ∃ p ∈ closedBall (0 : V) 1, ballMap g p = intoTrace g (OpenGluing.left _ a) := by
      have h2 := norm_coe_sphere (direction (a : V))
      have h3 : (direction (a : V) : V) ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero)
      have h4 : ‖s • (direction (a : V) : V)‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs.le, h2, mul_one]
      have h5 : direction (s • (direction (a : V) : V)) = direction (a : V) := by
        rw [direction_smul hs h3, direction_coe]
      refine ⟨_, mem_closedBall_zero_iff.2 (h4.trans_le hs1), ?_⟩
      rw [ballMap_eq g (by rwa [h4, h5]), ← polarChart_direction (push_ne_zero (c := cap τ)
        (smul_ne_zero hs.ne' h3)), direction_push (smul_ne_zero hs.ne' h3), h5, ht,
        polarChart_direction ha, spaceMap, toPiece_coe]
    rcases le_or_gt (cap τ (direction (a : V))) 0 with h | h
    · obtain ⟨s, hs, hs1, ht⟩ := exists_push_eq_of_nonpos (contMDiff_cap g.tubes) h _
      exact .inl (h1 hs hs1.le (.inl hs1) ht)
    rcases le_or_gt (Real.log ‖(a : V)‖) ((cap τ (direction (a : V)))⁻¹ - 1 -
      cap τ (direction (a : V))) with h' | h'
    · obtain ⟨s, hs, hs1, ht⟩ := exists_push_eq (contMDiff_cap g.tubes) h h'
      exact .inl (h1 hs hs1 (.inr h) ht)
    obtain ⟨i, p, hp, hp1⟩ := exists_sphereTube_eq g.tubes h.le
    have h2 := mem_target_gluingMap g.tubes i p ha hp
    set b := (gluingMap g.tubes).symm a
    have h3 : b ∈ (gluingMap g.tubes).source := (gluingMap g.tubes).map_target h2
    have h4 : gluingMap g.tubes b = a := (gluingMap g.tubes).right_inv h2
    have h5 : attach τ b = (a : V) := by rw [← coe_gluingMap g.tubes h3, h4]
    have h6 : Real.log ‖(a : V)‖ = ‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2 := by
      rw [← h5, attach, norm_polarChart, Real.log_exp]
      rfl
    obtain ⟨rfl, h7⟩ := g.tubes.sphereTube_eq (show sphereTube τ i p = sphereTube τ (slot b)
      (handleTube (handleCoord b)).1 by rw [hp, ← h5, attach, direction_polarChart])
    have h8 : ‖p.2‖ ^ 2 = ‖(handleCoord b).1‖ ^ 2 * ‖(handleCoord b).2‖ ^ 2 := by
      rw [h7]
      show ‖(‖(handleCoord b).1‖ : ℂ) * (handleCoord b).2‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, norm_norm, mul_pow]
    rw [← hp, cap_sphereTube g.tubes hp1, h8] at h h'
    rw [h6] at h'
    obtain ⟨q, hq, h9⟩ := hb (slot b) (p := handleCoord b) (not_lt.1 fun h9 => by
      have h10 : ‖(handleCoord b).2‖ ^ 2 + 1 ≤
          (1 - ‖(handleCoord b).1‖ ^ 2 * ‖(handleCoord b).2‖ ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ h]
        nlinarith [sq_nonneg ‖(handleCoord b).2‖]
      nlinarith)
    refine .inr ⟨slot b, q, hq, ?_⟩
    rw [h9, coordMap, handlePoint_handleCoord, OpenGluing.right_of_mem h3, h4]
  · refine .inr ⟨slot b, ?_⟩
    have h1 : (handleCoord b).1 = 0 := not_not.1 hb'
    obtain ⟨q, hq, h2⟩ := hb (slot b) (p := handleCoord b) (by rw [h1]; simp)
    exact ⟨q, hq, by rw [h2, coordMap, handlePoint_handleCoord]⟩

end Published2.Links.RokhlinTrace
