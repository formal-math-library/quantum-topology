/-
Lemmas only: side heights of the new and the old binding of an open book with one more twist.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.TubeBends

/-!
# Side heights and one more twist

An open book and the one with one more twist along the boundary have the same exterior of the
binding.  A side height for the tube of the new binding is a Morse function on the exterior with a
given germ along the tube, so it is one for the tube of the old binding too.

## Main results

* `FurtherProofs.OpenBook.exists_isSideHeight_backTurn`: the statement above.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer Knot.Tube Canon HandleCalculus
open GaugeAnalysis.KnotExterior FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OpenBook

variable {N X : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}

/-- Points at one radius of a tube have one level. -/
theorem levelFn_eq_of_norm_eq {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {L : Knot.Link (𝓡 3) M 1} {R : Knot.Tube L}
    {L' : Knot.Link (𝓡 3) M' 1} {R' : Knot.Tube L'} {x : M} {y : M'}
    (h : ∀ r, (∃ p, ‖p.2‖ = r ∧ R' 0 p = y) ↔ ∃ p, ‖p.2‖ = r ∧ R 0 p = x) :
    levelFn R x = levelFn R' y := by
  by_cases hx : x ∈ range (R 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx
    obtain ⟨⟨t', w'⟩, hw, rfl⟩ := (h ‖w‖).2 ⟨(t, w), rfl, rfl⟩
    rw [levelFn_apply, levelFn_apply, hw]
  · rw [levelFn_of_notMem R hx, levelFn_of_notMem R' fun hy => ?_]
    obtain ⟨p, hp⟩ := hy
    obtain ⟨q, -, hq⟩ := (h _).1 ⟨p, rfl, hp⟩
    exact hx ⟨q, hq⟩

/-- The tube run backwards and turned once has the circles of the tube. -/
theorem exists_norm_eq_backTurn_iff (x : N.carrier) (r : ℝ) :
    (∃ p : ℝ × ℂ, ‖p.2‖ = r ∧ T 0 p = x) ↔ ∃ p : ℝ × ℂ, ‖p.2‖ = r ∧ backTurn T 0 p = x := by
  have h : ∀ (t : ℝ) (w : ℂ), backTurn T 0 (t, w) =
      T 0 (-t, starRingEnd ℂ (Complex.exp (((-1 : ℤ) : ℂ) * t * Complex.I) * w)) := fun t w =>
    (Knot.Tube.twist_apply _ _ _ _ _).trans (Knot.Tube.rev_apply _ _ _ _)
  constructor
  · rintro ⟨⟨t, w⟩, rfl, rfl⟩
    refine ⟨(-t, Complex.exp (-(t * Complex.I)) * starRingEnd ℂ w), by simp [Complex.norm_exp], ?_⟩
    rw [h, ← mul_assoc, ← Complex.exp_add]
    simp
  · rintro ⟨⟨t, w⟩, rfl, rfl⟩
    exact ⟨_, by simp [Complex.norm_exp], (h t w).symm⟩

/-- **The identification keeps the level** of the tubes. -/
theorem levelFn_toBase (D : DualTube N X (backTurn T)) (y : X.carrier) :
    levelFn T (D.toBase y) = levelFn D.tube y :=
  levelFn_eq_of_norm_eq fun r => (D.exists_norm_eq_iff y r).trans
    (exists_norm_eq_backTurn_iff _ r).symm

/-- **Critical points** of functions that correspond under a local diffeomorphism. -/
theorem isCriticalPoint_of_eventuallyEq {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {φ : M' → M} {y : M'}
    (hφ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ y) {F : M' → ℝ} {G : M → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (h : G ∘ φ =ᶠ[𝓝 y] F) :
    (IsCriticalPoint (𝓡 3) G (φ y) ↔ IsCriticalPoint (𝓡 3) F y) ∧
      (IsNondegenerateCriticalPoint (𝓡 3) F y → IsNondegenerateCriticalPoint (𝓡 3) G (φ y)) ∧
      (IsLowCritical G (φ y) ↔ IsLowCritical F y) := by
  have hΨ := hφ.localInverse_isLocalDiffeomorphAt
  have hy : hφ.localInverse (φ y) = y := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hG : G =ᶠ[𝓝 (φ y)] F ∘ hφ.localInverse := by
    have h1 : Tendsto hφ.localInverse (𝓝 (φ y)) (𝓝 y) := by
      have := hφ.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, hy] at this
    filter_upwards [hφ.localInverse_eventuallyEq_right, h1.eventually h] with x hx hx'
    rw [comp_apply, ← hx', comp_apply]
    exact congrArg G hx.symm
  have h1 : IsCriticalPoint (𝓡 3) G (φ y) ↔ IsCriticalPoint (𝓡 3) (F ∘ hφ.localInverse) (φ y) :=
    and_congr hG.mdifferentiableAt_iff (by rw [hG.mfderiv_eq]; exact Iff.rfl)
  have h2 := isLowCritical_comp_iff hΨ hF
  rw [hy] at h2
  refine ⟨h1.trans ?_, fun h => ?_, ?_⟩
  · rw [isCriticalPoint_comp_isLocalDiffeomorphAt_iff hΨ (hF.mdifferentiableAt (by simp)), hy]
  · obtain ⟨h3, h4, h5, h6⟩ := IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt hΨ
      (g := F) (by rwa [hy])
    exact ⟨h3, h4.congr_of_eventuallyEq hG, h1.2 h5, by rwa [Canon.chartHessian_congr hG]⟩
  · rw [← h2, IsLowCritical, IsLowCritical, h1, Canon.chartHessian_congr hG]

/-- **Side heights of the two bindings.**  The exterior of the new binding is that of the old one,
and so are the side heights. -/
theorem exists_isSideHeight_backTurn (D : DualTube N X (backTurn T)) {F : X.carrier → ℝ}
    (hF : IsSideHeight (levelFn D.tube) (fun x => levelFn D.tube x - 1) F) :
    ∃ G, IsSideHeight (levelFn T) (fun x => levelFn T x - 1) G ∧
      ∀ y, 0 < levelFn D.tube y → G (D.toBase y) = F y := by
  classical
  let G : N.carrier → ℝ := fun x => if levelFn T x ≤ 0 then levelFn T x - 1 else F (D.toBase.symm x)
  have hGF : ∀ y, 0 < levelFn D.tube y → G (D.toBase y) = F y := fun y hy => by
    simp [G, levelFn_toBase, hy]
  have hl := contMDiff_levelFn T
  have hcore : ∀ y, 0 ≤ levelFn D.tube y → y ∉ range (D.knot 0) := by
    rintro _ h ⟨t, rfl⟩
    rw [← D.tube.core 0 t, levelFn_apply, profile_of_le (by simp)] at h
    norm_num at h
  have hsymm : ∀ x, 0 ≤ levelFn T x → ContMDiffAt (𝓡 3) (𝓡 3) ∞ D.toBase.symm x := fun x hx =>
    DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_toBase (hcore _ (by
      rwa [← levelFn_toBase, D.toBase.apply_symm_apply])))
  have hloc : ∀ y, 0 < levelFn D.tube y → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.toBase y ∧
      G ∘ D.toBase =ᶠ[𝓝 y] F := fun y hy =>
    ⟨D.isLocalDiffeomorphAt_toBase (hcore y hy.le), by
      filter_upwards [(contMDiff_levelFn D.tube).continuous.continuousAt.eventually
        (lt_mem_nhds hy)] with z hz using hGF z hz⟩
  -- near the edge
  have hedge : G =ᶠ[𝓝ˢ {x | levelFn T x = 0}] fun x => levelFn T x - 1 := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h1 : levelFn D.tube (D.toBase.symm x) = 0 := by
      rwa [← levelFn_toBase, D.toBase.apply_symm_apply]
    filter_upwards [(hsymm x (le_of_eq hx.symm)).continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hF.eventuallyEq _ h1)] with z hz
    simp only [G]
    split_ifs
    · rfl
    · rw [hz, ← levelFn_toBase, D.toBase.apply_symm_apply]
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun x => by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => levelFn T x - 1 := hl.sub contMDiff_const
    rcases lt_trichotomy (levelFn T x) 0 with hx | hx | hx
    · refine (h1 x).congr_of_eventuallyEq ?_
      filter_upwards [hl.continuous.continuousAt.eventually (gt_mem_nhds hx)] with z hz
      exact if_pos hz.le
    · exact (h1 x).congr_of_eventuallyEq (eventually_nhdsSet_iff_forall.1 hedge x hx)
    · refine ((hF.contMDiff _).comp x (hsymm x hx.le)).congr_of_eventuallyEq ?_
      filter_upwards [hl.continuous.continuousAt.eventually (lt_mem_nhds hx)] with z hz
      exact if_neg hz.not_ge
  refine ⟨G, ⟨hG, hedge, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hGF⟩
  all_goals
    obtain ⟨y, rfl⟩ := D.toBase.surjective x
    rw [levelFn_toBase] at hx
    obtain ⟨h1, h2⟩ := hloc y hx
    obtain ⟨h3, h4, h5⟩ := isCriticalPoint_of_eventuallyEq h1 hF.contMDiff h2
  · rw [hGF y hx]
    exact hF.abs_lt y hx
  · exact fun h => h4 (hF.nondegenerate y hx (h3.1 h))
  · rw [hGF y hx]
    exact fun h => hF.ne_zero y hx (h3.1 h)
  · rw [hGF y hx, h5]
    exact fun h => hF.neg_iff y hx (h3.1 h)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
