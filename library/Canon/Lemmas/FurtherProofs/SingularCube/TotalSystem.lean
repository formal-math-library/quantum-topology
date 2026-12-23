/-
Local equations of the surface of all changes of a cube.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.SingularCube.TotalSurface

/-!
# Local equations of the surface of all changes

The equations of the links of a cube, where and when the balls show pictures, and the equations of
the changes in the balls are a system of local equations of the surface of all changes.

## Main result

* `FurtherProofs.SingularCube.CubeEquations.isEquationSystem`
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Manifold Topology

namespace FurtherProofs.SingularCube

variable {N m : ℕ} {T : SaddleEquations}

/-- The closure of the times at which a ball shows a picture. -/
theorem le_of_mem_closure_restTimes {i : Fin N} {a : Fin (m + 1)} {s : ℝ}
    (h : s ∈ closure (restTimes i a)) (j : Fin m) :
    (a ≤ j.castSucc → eventTime i j + 1 ≤ s) ∧ (j.succ ≤ a → s ≤ eventTime i j) :=
  ⟨fun hj => closure_minimal (fun _ h => ((h j).1 hj).le) isClosed_Ici h,
    fun hj => closure_minimal (fun _ h => ((h j).2 hj).le) isClosed_Iic h⟩

/-- Before and after a change its equation is that of the picture. -/
private theorem SaddleEquations.isConformalAt_moving (T : SaddleEquations) {i : Fin N} {s : ℝ}
    {a : Fin (m + 1)} {j : Fin m} (ha : s ∈ closure (restTimes i a))
    (hs : s ∈ ball (eventTime i j + 1 / 2) (period m i / 2)) (q : EuclideanSpace ℝ (Fin 3)) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (T.still (a : ℕ) ∘ Prod.snd)
      (T.moving (j + 1 : ℕ)) (s - eventTime i j, q) := by
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := eq_or_eq_of_mem_ball (le_of_mem_closure_restTimes ha) hs
  · have h1 := (T.isConformalAt_late (j + 1 : ℕ) (x := (s - eventTime i j, q))
      (.inl (by simp only; linarith))).symm
    rw [Nat.cast_succ, add_sub_cancel_right] at h1
    rwa [Nat.cast_succ]
  · exact (T.isConformalAt_early (j + 1 : ℕ) (x := (s - eventTime i j, q))
      (.inl (by simp only; linarith))).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

namespace IsSaddleCube

variable (h : IsSaddleCube L φ) {i : Fin N} {c : ℝ} {p : ℝ × Y}
include h

theorem isOpen_image_ball (i : Fin N) : IsOpen (φ i '' ball 0 (3 / 2)) :=
  (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball

theorem leftInvOn (i : Fin N) :
    LeftInvOn (invFunOn (φ i) (ball 0 (3 / 2))) (φ i) (ball 0 (3 / 2)) :=
  ((h.injOn i).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by norm_num)))).leftInvOn_invFunOn

/-- The coordinates of a ball are smooth. -/
theorem contMDiffAt_invFunOn (hp : p.2 ∈ φ i '' ball 0 (3 / 2)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × Y => (p.1 - c, invFunOn (φ i) (ball 0 (3 / 2)) p.2)) p := by
  obtain ⟨s, y⟩ := p
  obtain ⟨q, hq, rfl⟩ := hp
  have : Nonempty Y := ⟨φ i q⟩
  have hi := (isLocalDiffeomorphAt_invFunOn isOpen_ball ((h.injOn i).mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))) hq
      (h.isLocalDiffeomorph i q)).contMDiffAt
  exact ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp (s, φ i q)
    contMDiffAt_fst).prodMk_space (hi.comp (s, φ i q) contMDiffAt_snd)

/-- Functions on the cylinder agree up to factors and conjugation when they do so in the coordinates
of a ball. -/
theorem isConformalAt_of_ball {f : Y → ℂ} {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2)
    (hf : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((f ∘ φ i) ∘ Prod.snd) g (s - c, q)) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => f p.2)
      (fun p => g (p.1 - c, invFunOn (φ i) (ball 0 (3 / 2)) p.2)) (s, φ i q) := by
  have hq' : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) := mem_ball_zero_iff.2 hq
  have ho : ∀ᶠ p : ℝ × Y in 𝓝 (s, φ i q), p.2 ∈ φ i '' ball 0 (3 / 2) :=
    continuous_snd.continuousAt.eventually_mem
      ((h.isOpen_image_ball i).mem_nhds (mem_image_of_mem _ hq'))
  rw [← h.leftInvOn i hq'] at hf
  have key := hf.comp_of_eventually (x := (s, φ i q))
    (φ := fun p : ℝ × Y => (p.1 - c, invFunOn (φ i) (ball 0 (3 / 2)) p.2))
    (ho.mono fun p hp => h.contMDiffAt_invFunOn hp)
  exact key.congr (ho.mono fun p hp => congrArg f (invFunOn_eq hp).symm) .rfl

/-- Where a change does not happen, its equation is that of a link. -/
theorem isConformalAt_changeEquation (Z : CubeEquations T L φ) {v : Fin N → Fin (m + 1)}
    {x : Fin N × Fin m} (hp : p.2 ∈ φ x.1 '' ball 0 1 → p.1 ∈ closure (restTimes x.1 (v x.1)))
    (hx : p ∈ changeBox φ x) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => Z.equation (pictures v) p.2)
      (changeEquation T φ x) p := by
  obtain ⟨i, j⟩ := x
  obtain ⟨s, y⟩ := p
  obtain ⟨hs, q, hq, rfl⟩ := hx
  have hq := mem_ball_zero_iff.1 hq
  refine h.isConformalAt_of_ball hq (((Z.isConformalAt_ball _ i hq.le).comp
    (x := (s - eventTime i j, q)) contDiff_snd.contMDiff).trans ?_)
  rcases lt_or_ge ‖q‖ 1 with h₁ | h₁
  · exact T.isConformalAt_moving (hp (mem_image_of_mem _ (mem_ball_zero_iff.2 h₁))) hs q
  · exact ((T.isConformalAt_still _ (j + 1 : ℕ) h₁).comp (x := (s - eventTime i j, q))
      contDiff_snd.contMDiff).trans
        (T.isConformalAt_early _ (x := (s - eventTime i j, q)) (Or.inr h₁)).symm

/-- The equations of two links agree where and when the balls show the pictures of both. -/
theorem isConformalAt_equation (Z : CubeEquations T L φ) {v w : Fin N → Fin (m + 1)}
    (hv : p ∈ stillRegion φ v) (hw : p ∈ stillRegion φ w) :
    IsConformalAt (𝓡 3) (Z.equation (pictures v)) (Z.equation (pictures w)) p.2 := by
  by_cases hb : p.2 ∈ ⋃ i, φ i '' ball 0 1
  · obtain ⟨s, y⟩ := p
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
    have hi := mem_image_of_mem (φ i) (ball_subset_closedBall hq)
    have hq : ‖q‖ ≤ 3 / 2 := (mem_ball_zero_iff.1 hq).le.trans (by norm_num)
    have hvw := Z.isConformalAt_ball (pictures v) i hq
    rw [pictures, eq_of_mem_restTimes (hv i hi) (hw i hi)] at hvw
    exact (hvw.trans (Z.isConformalAt_ball (pictures w) i hq).symm).of_comp
      (h.isLocalDiffeomorph i q)
  · exact Z.isConformalAt _ _ hb

/-- The zeros of the equation of a change are the points of the surface. -/
theorem changeEquation_eq_zero_iff {x : Fin N × Fin m} (hx : p ∈ changeBox φ x) :
    changeEquation T φ x p = 0 ↔ p ∈ totalSurface m L φ := by
  obtain ⟨i, j⟩ := x
  obtain ⟨s, y⟩ := p
  obtain ⟨q, hq, rfl⟩ := hx.2
  refine Iff.trans ?_ (h.apply_mem_totalSurface_iff hx (mem_ball_zero_iff.1 hq)).symm
  refine Iff.trans ?_ ((T.isEquation_moving (j + 1 : ℕ)).eq_zero_iff (s - eventTime i j, q))
  simp only [changeEquation, h.leftInvOn i hq]

/-- The equation of a change has simple zeros. -/
theorem surjective_mfderiv_changeEquation {x : Fin N × Fin m} (hx : p ∈ changeBox φ x)
    (h0 : changeEquation T φ x p = 0) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (changeEquation T φ x) p) := by
  obtain ⟨i, j⟩ := x
  obtain ⟨s, y⟩ := p
  obtain ⟨-, q, hq, rfl⟩ := hx
  obtain ⟨t, rfl⟩ : ∃ t, s = t + eventTime i j := ⟨s - eventTime i j, by ring⟩
  let G (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × Y := (x.1 + eventTime i j, φ i x.2)
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (t, q) :=
    ((contDiff_fst.add contDiff_const).contMDiff.prodMk
      ((h.isLocalDiffeomorph i).contMDiff.comp contDiff_snd.contMDiff)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (changeEquation T φ (i, j)) (G (t, q)) :=
    ((T.isEquation_moving _).contMDiff.contMDiffAt.comp (G (t, q))
      (h.contMDiffAt_invFunOn (mem_image_of_mem _ hq))).mdifferentiableAt (by simp)
  have he (x : ℝ × EuclideanSpace ℝ (Fin 3)) (hx : x.2 ∈ ball 0 (3 / 2)) :
      changeEquation T φ (i, j) (G x) = T.moving (j + 1 : ℕ) x := by
    simp only [changeEquation, G, h.leftInvOn i hx, add_sub_cancel_right]
  have hs := (T.isEquation_moving (j + 1 : ℕ)).surjective (t, q)
    (((T.isEquation_moving (j + 1 : ℕ)).eq_zero_iff (t, q)).1 ((he (t, q) hq).symm.trans h0))
  have hn : T.moving (j + 1 : ℕ) =ᶠ[𝓝 (t, q)] changeEquation T φ (i, j) ∘ G :=
    (continuous_snd.continuousAt.eventually_mem (isOpen_ball.mem_nhds hq)).mono
      fun x hx => (he x hx).symm
  rw [hn.mfderiv_eq, mfderiv_comp (t, q) hc hG] at hs
  exact Surjective.of_comp hs

end IsSaddleCube

variable [T2Space Y]

theorem isOpen_stillRegion (h : IsSaddleCube L φ) (v : Fin N → Fin (m + 1)) :
    IsOpen (stillRegion φ v) := by
  have hr (i : Fin N) (a : Fin (m + 1)) : IsOpen (restTimes i a) := by
    have h1 : restTimes i a = ⋂ j : Fin m, {s | (a ≤ j.castSucc → eventTime i j + 1 < s) ∧
        (j.succ ≤ a → s < eventTime i j)} := Set.ofPred_forall _
    rw [h1]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases h2 : a ≤ j.castSucc <;> by_cases h3 : j.succ ≤ a <;> simp only [h2, h3, true_implies,
      false_implies, true_and, and_true, ofPred_true, isOpen_univ]
    exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio]
  have hc (i : Fin N) : IsClosed (φ i '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  have e : stillRegion φ v = ⋂ i, ((Prod.snd ⁻¹' (φ i '' closedBall 0 1))ᶜ ∪
      Prod.fst ⁻¹' restTimes i (v i)) := by
    ext p
    simp [stillRegion, imp_iff_not_or]
  rw [e]
  exact isOpen_iInter_of_finite fun i => ((hc i).preimage continuous_snd).isOpen_compl.union
    ((hr i (v i)).preimage continuous_fst)

/-- **Local equations of the surface of all changes.** -/
theorem CubeEquations.isEquationSystem (Z : CubeEquations T L φ) (h : IsSaddleCube L φ) :
    IsEquationSystem (𝓘(ℝ, ℝ).prod (𝓡 3)) (totalSurface m L φ)
      (Sum.elim (stillRegion (m := m) φ) (changeBox (m := m) φ))
      (Sum.elim (fun v p => Z.equation (pictures v) p.2) (changeEquation T φ)) where
  isOpen := Sum.rec (isOpen_stillRegion h) fun x => by
    exact isOpen_ball.prod (h.isOpen_image_ball x.1)
  contMDiffOn := Sum.rec
    (fun v => ((Z.isEquation (pictures v)).contMDiff.comp contMDiff_snd).contMDiffOn)
    fun x p hp => ((T.isEquation_moving _).contMDiff.contMDiffAt.comp p
      (h.contMDiffAt_invFunOn hp.2)).contMDiffWithinAt
  eq_zero_iff := by
    rintro (v | x) p hp
    · exact ((Z.isEquation (pictures v)).eq_zero_iff p.2).trans (h.mem_totalSurface_iff hp).symm
    · exact h.changeEquation_eq_zero_iff hp
  surjective := by
    rintro (v | x) p hp h0
    · intro c
      obtain ⟨w, hw⟩ := (Z.isEquation (pictures v)).surjective p.2
        ((h.mem_totalSurface_iff hp).1 h0) c
      have e := mfderiv_comp p ((Z.isEquation (pictures v)).contMDiff.mdifferentiableAt (by simp))
        (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
      refine ⟨(0, w), (congrArg (fun D => D (0, w)) e).trans ?_⟩
      rw [mfderiv_snd]
      exact hw
    · exact h.surjective_mfderiv_changeEquation hp ((h.changeEquation_eq_zero_iff hp).2 h0)
  isConformalAt := by
    have hc {v : Fin N → Fin (m + 1)} {i : Fin N} {p : ℝ × Y} (hp : p ∈ stillRegion φ v)
        (hi : p.2 ∈ φ i '' ball 0 1) : p.1 ∈ closure (restTimes i (v i)) :=
      subset_closure (hp i (image_mono ball_subset_closedBall hi))
    rintro (v | x) (w | x') p hp hp'
    · exact (h.isConformalAt_equation Z hp hp').comp contMDiff_snd
    · exact h.isConformalAt_changeEquation Z (hc hp) hp'
    · exact (h.isConformalAt_changeEquation Z (hc hp') hp).symm
    · rw [h.eq_of_mem_changeBox hp hp']
      exact .refl _ _

end FurtherProofs.SingularCube
