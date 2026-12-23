/-
Loops of one-parameter subgroups, with the circle as example.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicHolonomy
import Canon.Lemmas.Analysis.SobolevCircle.ValuedRegularity
import Canon.Lemmas.Analysis.SobolevCircle.ValuedBounds
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# One-parameter subgroups as loops

A periodic one-parameter subgroup `c` of velocity `v` is a loop whose right logarithmic
derivative is the constant `v`, and it is the parallel transport of the constant connection `v`.
In the circle such a subgroup exists with `v ≠ 0`, and the inner product is invariant.

## Main results

* `LieGroup.SobolevLoop.isRightLogDeriv_oneParameter`: the logarithmic derivative.
* `LieGroup.IsHolonomy.apply_const`: the holonomy of a constant connection.
* `LieGroup.exists_circle_winding`: a nonconstant periodic subgroup of the circle.
-/

open Set Function SobolevCircle Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

omit [FiniteDimensional ℝ E] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] hs in
/-- The loop of a smooth periodic path. -/
theorem SobolevLoop.exists_apply_eq {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (hp : Periodic c 1) :
    ∃ γ : SobolevLoop E G s, ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t :=
  ⟨⟨⟨hp.lift, continuous_quot_lift _ hc.continuous⟩, fun _ hf =>
    energy_ne_top_of_contDiff s ⟨_, Complex.continuous_ofReal.comp
      (hf.continuous.comp (continuous_quot_lift _ hc.continuous))⟩
      (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (hf.comp hc)))⟩, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- The velocity of a one-parameter subgroup at `t` is the translate of that at `0`. -/
theorem hasMFDerivAt_oneParameter {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h : ∀ t u, c (t + u) = c t * c u) {v : E} (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v)
    (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => c t * g) 1 v)) := by
  have hd := ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt
  refine hd.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  have h0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← h, add_zero, mul_one])
  have hfac : (fun u => c t * c u) = c ∘ fun u : ℝ => t + u := funext fun u => (h t u).symm
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => c t * g) (c 0) :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := c t)) _).mdifferentiableAt (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => c t * c u) 0 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => c t * g) (c 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0) :=
    mfderiv_comp 0 hL ((hc 0).mdifferentiableAt (by simp))
  have hsh : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => t + u) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ fun u : ℝ => t + u) 0
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t).comp (ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp 0 (by rw [add_zero]; exact hd) hsh
  rw [← hfac] at h2
  have h3 := DFunLike.congr_fun (h2.mfderiv.symm.trans h1) (1 : ℝ)
  rw [h0] at h3
  refine h3.trans ?_
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => c t * g) 1) hv).trans
    (one_smul ℝ _).symm

/-- The loop of a one-parameter subgroup has constant logarithmic derivative its velocity. -/
theorem SobolevLoop.isRightLogDeriv_oneParameter {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (h : ∀ t u, c (t + u) = c t * c u)
    (hp : Periodic c 1) {v : E} (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v)
    {γ : SobolevLoop E G s} (hγ : ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t) :
    γ.IsRightLogDeriv (Vec.const (1 : ℝ) v) := by
  intro V _ _ _ f hf
  set h1 := LoopGauge.abs_sub_one_le hs.out
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨r, hr, hsr, hr1⟩ : ∃ r, 1 / 2 < r ∧ s ≤ r ∧ s ≤ r - 1 :=
    ⟨s + 1, by linarith [hs.out], by linarith, by linarith⟩
  have hfc : ContDiff ℝ ∞ fun t => f (c t) := contMDiff_iff_contDiff.1 (hf.comp hc)
  obtain ⟨w, hw⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := r) hfc (fun t => by simp [hp t]) hr
  have hcomp : γ.comp f hf = Vec.incl hsr w :=
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => QuotientAddGroup.induction_on x fun t => by
      rw [Vec.vals_incl hs.out hr, hw, SobolevLoop.vals_comp, hγ]
  rw [← Vec.incl_const (1 : ℝ) hts, ← Vec.incl_bilin _ hs.out h1 (LoopGauge.abs_self_le hs.out) hts,
      hcomp,
    Vec.deriv_incl, ← Vec.incl_incl hts hr1]
  refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x =>
    QuotientAddGroup.induction_on x fun t => ?_)
  have hr1' : 1 / 2 < r - 1 := lt_of_lt_of_le hs.out hr1
  have hd : HasDerivAt (fun z : ℝ => Vec.vals hr w (z : AddCircle (1 : ℝ)))
      (Vec.vals hr1' (Vec.deriv (1 : ℝ) w) (t : AddCircle (1 : ℝ))) t :=
    Vec.hasDerivAt_vals (T := (1 : ℝ)) hr1' hr w t
  rw [Vec.vals_incl hs.out hr1', ← hd.deriv, show
      (fun u : ℝ => Vec.vals hr w (u : AddCircle (1 : ℝ)))
    = fun u => f (c u) from funext hw, Vec.vals_bilin _ _ _ hs.out, SobolevLoop.vals_comp,
    Vec.vals_const, ContinuousLinearMap.id_apply, hγ]
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => g * c t) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := c t)) _).mdifferentiableAt (by simp)
  have hf1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) f (1 * c t) :=
    (hf _).mdifferentiableAt (by simp)
  have hc0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← h, add_zero, mul_one])
  have key : deriv (fun u => f (c u)) t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun u => f (c u * c t)) 0 1 := by
    rw [show (fun u => f (c u * c t)) = fun u => (fun u => f (c u)) (t + u) from
      funext fun u => by rw [← h, add_comm], mfderiv_eq_fderiv]
    show _ = fderiv ℝ (fun u => (fun u => f (c u)) (t + u)) (0 : ℝ) (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv]
    exact ((deriv_comp_const_add (f := fun u => f (c u)) (a := t) (x := 0)).trans
      (by rw [add_zero])).symm
  rw [key, rightDifferential]
  have hfac : (fun u => f (c u * c t)) = (fun g : G => f (g * c t)) ∘ c := rfl
  have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) (fun g : G => f (g * c t)) (c 0) := by
    rw [hc0]
    exact hf1.comp 1 hR
  rw [hfac, mfderiv_comp 0 hG ((hc 0).mdifferentiableAt (by simp))]
  refine Eq.trans ?_ (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun g : G => f (g * c t)) (c 0)) hv).symm
  rw [hc0]
  rfl

/-- The holonomy of the constant connection `v` is the one-parameter subgroup of velocity `v`. -/
theorem IsHolonomy.apply_const {F : LoopConnection E s → ℝ → G} (hF : IsHolonomy F) {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (h : ∀ t u, c (t + u) = c t * c u) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) (t : ℝ) :
    F (Vec.const (1 : ℝ) v) t = c t := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨-, hsol⟩ := hF
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have h0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← h, add_zero, mul_one])
  have hC : IsLoopTransport (Vec.const (1 : ℝ) v : LoopAlgebra E s) c :=
    isLoopTransport_iff.2 ⟨h0, fun u => by simpa using hasMFDerivAt_oneParameter hc h hv u⟩
  have hy := hsol (Vec.const (1 : ℝ) v)
  rw [Vec.incl_const] at hy
  set y := F (Vec.const (1 : ℝ) v)
  have hd₁ := hasDerivAt_rep_of_isLoopTransport hι he hy
  have hd₂ := hasDerivAt_rep_of_isLoopTransport hι he hC
  have hz : ∀ u : ℝ, HasDerivAt (fun u => ι (y u) * star (ι (c u))) 0 u := fun u => by
    refine ((hd₁ u).mul (hd₂ u).star).congr_deriv ?_
    rw [star_mul, LoopGauge.star_eq_neg_of_mem hu h𝔤 (e _).2]
    noncomm_ring
  have hk := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv)
      t 0
  rw [hy.1, h0, map_one, star_one, mul_one] at hk
  refine hinj ?_
  have hm := congrArg (· * ι (c t)) hk
  simp only [one_mul, mul_assoc] at hm
  rwa [(Unitary.mem_iff.1 (hu (c t))).1, mul_one] at hm

/-- A periodic one-parameter subgroup of the circle with nonzero velocity. -/
theorem exists_circle_winding : ∃ (c : ℝ → Circle) (v : EuclideanSpace ℝ (Fin 1)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c ∧ (∀ t u, c (t + u) = c t * c u) ∧ Periodic c 1 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c 0 (1 : ℝ) = v ∧ v ≠ 0 ∧ c (1 / 2) ≠ 1 := by
  let c : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hh : ∀ t u, c (t + u) = c t * c u := fun t u => by simp [c, mul_add, Circle.exp_add]
  have hhalf : c (1 / 2) ≠ 1 := fun h => by
    have : c (1 / 2) = Circle.exp Real.pi := congrArg Circle.exp (by ring)
    rw [this] at h
    have h' := congrArg Complex.re (congrArg Subtype.val h)
    simp at h'
    norm_num at h'
  have : Fact ((1 : ℝ) / 2 < 1) := ⟨by norm_num⟩
  refine ⟨c, _, hc, hh, fun t => by simp [c, mul_add, Circle.exp_add, Circle.exp_two_pi], rfl,
    fun hv => hhalf ?_, hhalf⟩
  obtain ⟨F, hF, -⟩ := existsUnique_isHolonomy (E := EuclideanSpace ℝ (Fin 1)) (G := Circle)
    (s := 1)
  rw [← hF.apply_const hc hh hv (1 / 2)]
  exact hF.apply_const contMDiff_const (fun _ _ => (mul_one 1).symm)
    (DFunLike.congr_fun (mfderiv_const (c := (1 : Circle)) (x := (0 : ℝ))) (1 : ℝ)) _

/-- The standard inner product on the Lie algebra of the circle. -/
def circleInner : OrthogonalStructure (𝓡 1) Circle where
  form := innerₗ (EuclideanSpace ℝ (Fin 1))
  nondegenerate := ⟨fun X h => (inner_self_eq_zero (E := EuclideanSpace ℝ (Fin 1))).1 (h X),
    fun X h => (inner_self_eq_zero (E := EuclideanSpace ℝ (Fin 1))).1 (h X)⟩
  isSymm := ⟨fun X Y => real_inner_comm (F := EuclideanSpace ℝ (Fin 1)) Y X⟩
  adjoint_invariant p X Y := by
    show innerₗ (EuclideanSpace ℝ (Fin 1)) (adjointRepresentation (𝓡 1) Circle p X)
      (adjointRepresentation (𝓡 1) Circle p Y) = _
    have hid : (fun a : Circle => p * a * p⁻¹) = id := funext fun a => by
      rw [mul_comm p a, mul_inv_cancel_right]; rfl
    have h1 : adjointRepresentation (𝓡 1) Circle p = 1 := by
      change (adjointRep (𝓡 1) p).toLinearMap = 1
      unfold adjointRep
      rw [hid, mfderiv_id]
      rfl
    rw [h1]
    rfl

end LieGroup
