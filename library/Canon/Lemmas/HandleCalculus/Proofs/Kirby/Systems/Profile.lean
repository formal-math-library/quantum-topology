/-
Squeezing collars and balls.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bound
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Radial
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere

/-!
# Squeezed collars and balls

Collars are squeezed by `t ↦ ε arctan t` and balls by the radial map with the same profile about
the radius one half, so that both are as thin as wished and stay radial to one another.

## Main results

* `HandleCalculus.Calculus.squeezeHeight ε`: the profile.
* `HandleCalculus.Calculus.exists_squeezeMap`: the radial map.
* `HandleCalculus.Calculus.squeezeCollar`: the squeezed collar.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The squeezed height. -/
def squeezeHeight (ε t : ℝ) : ℝ :=
  ε * Real.arctan t

/-- The squeezed height is odd. -/
theorem squeezeHeight_neg (ε t : ℝ) : squeezeHeight ε (-t) = -squeezeHeight ε t := by
  simp [squeezeHeight, Real.arctan_neg]

/-- It commutes with the signs of the faces. -/
theorem squeezeHeight_faceSign (ε : ℝ) (b : Bool) (t : ℝ) :
    squeezeHeight ε (faceSign b * t) = faceSign b * squeezeHeight ε t := by
  cases b <;> simp [faceSign, squeezeHeight_neg]

/-- It is small. -/
theorem abs_squeezeHeight_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |squeezeHeight ε t| ≤ 2 * ε := by
  rw [squeezeHeight, abs_mul, abs_of_nonneg hε, mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) hε
  constructor <;> linarith [Real.pi_lt_d2, Real.neg_pi_div_two_lt_arctan t,
    Real.arctan_lt_pi_div_two t]

/-- It is positive for positive heights. -/
theorem squeezeHeight_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : 0 < squeezeHeight ε t :=
  mul_pos hε (Real.arctan_pos.2 ht)

/-- It is smooth. -/
theorem contDiff_squeezeHeight (ε : ℝ) : ContDiff ℝ ∞ (squeezeHeight ε) :=
  contDiff_const.mul Real.contDiff_arctan

/-- It increases. -/
theorem deriv_squeezeHeight_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < deriv (squeezeHeight ε) t := by
  rw [show deriv (squeezeHeight ε) t = ε * (1 / (1 + t ^ 2)) from
    ((Real.hasDerivAt_arctan t).const_mul ε).deriv]
  positivity

/-- It is injective. -/
theorem injective_squeezeHeight {ε : ℝ} (hε : 0 < ε) : Injective (squeezeHeight ε) :=
  (strictMono_of_deriv_pos (deriv_squeezeHeight_pos hε)).injective

/-- A change of the height with non-zero derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_height {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ f x) (hd : deriv f t ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f t := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun x hx => hx.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
  have hb : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (deriv f t) : ℝ →L[ℝ] ℝ) :=
    ⟨fun x y hxy => mul_right_cancel₀ hd (show x * deriv f t = y * deriv f t from hxy),
      fun y => ⟨y / deriv f t, show y / deriv f t * deriv f t = y from div_mul_cancel₀ y hd⟩⟩
  exact hb

/-- A radial map of the cylinder with a positive profile and non-zero derivative is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_radial {f : ℝ → ℝ} (v : S2) {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : 0 < f t) (hd : deriv f t ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : S2 × ℝ => f q.2 • (q.1 : E3)) (v, t) := by
  have hev : ∀ᶠ x in 𝓝 t, 0 < f x := hf.continuous.continuousAt.eventually_mem (Ioi_mem_nhds hpos)
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (f x)) t :=
    isLocalDiffeomorphAt_height (hev.mono fun x hx => hf.contDiffAt.log hx.ne') (by
      rw [((hf.differentiable (by simp) t).hasDerivAt.log hpos.ne').deriv]
      exact div_ne_zero hd hpos.ne')
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph v) hl)
      (KneserMilnor.isLocalDiffeomorph_radial _)) ?_
  filter_upwards [(continuous_snd.tendsto (v, t)).eventually hev] with q hq
  simp [Real.exp_log hq]

/-- **The squeezing map of space.** It is radial with the squeezed height about the radius one
half, where it keeps the ball, and lands close to that ball. -/
theorem exists_squeezeMap {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16) :
    ∃ F : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F ∧ Injective F ∧
      range F ⊆ closedBall 0 (1 / 2 + 2 * ε) ∧ F '' closedBall 0 (1 / 2) = closedBall 0 (1 / 2) ∧
      ∀ (v : S2) (r : ℝ), 3 / 8 ≤ r →
        F (r • (v : E3)) = (1 / 2 + squeezeHeight ε (r - 1 / 2)) • (v : E3) := by
  have hd : ∀ r, 0 < deriv (fun r => 1 / 2 + squeezeHeight ε (r - 1 / 2)) r := fun r => by
    rw [deriv_const_add, deriv_comp_sub_const (f := squeezeHeight ε)]
    exact deriv_squeezeHeight_pos hε _
  obtain ⟨F, hF, hFi, hFr, hFv, hFb⟩ := exists_radialMap
    (h := fun r => 1 / 2 + squeezeHeight ε (r - 1 / 2))
    (contDiff_const.add ((contDiff_squeezeHeight ε).comp (contDiff_id.sub contDiff_const))) hd
    (m := 1 / 2 - 2 * ε) (M := 1 / 2 + 2 * ε) (by linarith)
    (fun r => by linarith [(abs_le.1 (abs_squeezeHeight_le hε.le (r - 1 / 2))).1])
    (fun r => by linarith [(abs_le.1 (abs_squeezeHeight_le hε.le (r - 1 / 2))).2])
  refine ⟨F, hF, hFi, hFr, ?_, fun v r hr => hFv _ r (mem_sphere_zero_iff_norm.1 v.2) hr⟩
  rw [hFb _ (by norm_num)]
  simp [squeezeHeight]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The collar with squeezed height. -/
def squeezeCollar (ε : ℝ) (c : S2 × ℝ → N) (q : S2 × ℝ) : N :=
  c (q.1, squeezeHeight ε q.2)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The squeezed collar has the same middle. -/
theorem core_squeezeCollar (ε : ℝ) (c : S2 × ℝ → N) : core (squeezeCollar ε c) = core c := by
  simp [core, squeezeCollar, squeezeHeight]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The squeezed collar lies in the collar. -/
theorem range_squeezeCollar (ε : ℝ) (c : S2 × ℝ → N) : range (squeezeCollar ε c) ⊆ range c :=
  fun _ ⟨_, hq⟩ => hq ▸ mem_range_self _

/-- The squeezed collar is a collared sphere. -/
theorem isSphereChart_squeezeCollar {c : S2 × ℝ → N} (hc : IsSphereChart c) {ε : ℝ} (hε : 0 < ε) :
    IsSphereChart (squeezeCollar ε c) where
  isLocalDiffeomorph q := IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph q.1)
      (isLocalDiffeomorphAt_height
        (Eventually.of_forall fun _ => (contDiff_squeezeHeight ε).contDiffAt)
        (deriv_squeezeHeight_pos hε q.2).ne'))
    (hc.isLocalDiffeomorph _)
  injective p q h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective h)
    exact Prod.ext h1 (injective_squeezeHeight hε h2)

end HandleCalculus.Calculus

end
