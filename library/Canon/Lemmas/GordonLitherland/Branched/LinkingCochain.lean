/-
The linking cochain of a loop on the complement of the cone over it in four-space.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Knot.Stereographic

/-!
# The linking cochain

The solid angle of a closed curve `z` of `ℝ³`, extended by `0` to the point at infinity of the
3-sphere, is a continuous circle-valued function on the sphere without the curve, so on the
complement in `ℝ⁴` of the cone over it through the radial projection.  Its winding cochain takes
on a loop over a curve `x` the linking number of `z` and `x`.

## Main definitions

* `Knot.GordonLitherland.loopCone z`: the cone over the curve.
* `Knot.GordonLitherland.loopChain ρ x`: the singular chain of the loop `t ↦ ρ σ(x t)`.

## Main results

* `Knot.GordonLitherland.exists_linkingCochain`: the cochain.
-/

open CategoryTheory Simplicial Opposite SingularSimplex AlgebraicTopology Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The cone with the vertex `0` over the image of the curve `z` in the 3-sphere. -/
def loopCone (z : ℝ → E3) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ∃ ρ t : ℝ, 0 ≤ ρ ∧ y = ρ • (stereoInv (z t) : EuclideanSpace ℝ (Fin 4))}

/-- The vertex lies in the cone. -/
theorem zero_mem_loopCone (z : ℝ → E3) : (0 : EuclideanSpace ℝ (Fin 4)) ∈ loopCone z :=
  ⟨0, 0, le_rfl, (zero_smul _ _).symm⟩

/-- A point lies in the cone exactly if it is `0` or its direction lies on the curve. -/
theorem mem_loopCone_iff {z : ℝ → E3} {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ loopCone z ↔
      y = 0 ∨ ∃ t, ‖y‖⁻¹ • y = (stereoInv (z t) : EuclideanSpace ℝ (Fin 4)) := by
  constructor
  · rintro ⟨ρ, t, hρ, rfl⟩
    rcases hρ.eq_or_lt with h | h
    · exact Or.inl (by rw [← h, zero_smul])
    · refine Or.inr ⟨t, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hρ, norm_eq_of_mem_sphere, mul_one, smul_smul,
        inv_mul_cancel₀ h.ne', one_smul]
  · rintro (rfl | ⟨t, ht⟩)
    · exact zero_mem_loopCone z
    · rcases eq_or_ne y 0 with rfl | hy
      · exact zero_mem_loopCone z
      · exact ⟨‖y‖, t, norm_nonneg y,
          by rw [← ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]⟩

/-- The point `ρ σ(p)` lies in the cone over `z` only if `ρ = 0` or `p` is on the curve. -/
theorem smul_stereoInv_mem_loopCone_iff {z : ℝ → E3} {ρ : ℝ} (hρ : 0 < ρ) {p : E3} :
    ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4)) ∈ loopCone z ↔ p ∈ range z := by
  have h1 : ‖ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4))‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one]
  rw [mem_loopCone_iff, h1, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  constructor
  · rintro (h | ⟨t, ht⟩)
    · rw [h, norm_zero] at h1
      exact absurd h1 hρ.ne
    · exact ⟨t, (stereoInv_injective (Subtype.ext ht)).symm⟩
  · rintro ⟨t, rfl⟩
    exact Or.inr ⟨t, rfl⟩

/-- The cone over a closed curve is closed. -/
theorem isClosed_loopCone {z : ℝ → E3} (hz : Continuous z)
    (hp : Function.Periodic z (2 * Real.pi)) : IsClosed (loopCone z) := by
  have hC : IsClosed (range fun t => (stereoInv (z t) : EuclideanSpace ℝ (Fin 4))) := by
    have hper : Function.Periodic (fun t => (stereoInv (z t) : EuclideanSpace ℝ (Fin 4)))
        (2 * Real.pi) := fun t => by
      change (stereoInv (z (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hp t]
    rw [← hper.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image
      ((continuous_subtype_val.comp continuous_stereoInv).comp hz)).isClosed
  have h : (loopCone z)ᶜ = {0}ᶜ ∩ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) ⁻¹'
      (range fun t => (stereoInv (z t) : EuclideanSpace ℝ (Fin 4)))ᶜ := by
    ext y
    simp [mem_loopCone_iff, eq_comm (a := ‖y‖⁻¹ • y)]
  rw [← isOpen_compl_iff, h]
  exact ContinuousOn.isOpen_inter_preimage
    (fun y hy => ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hy)).smul
      continuousAt_id).continuousWithinAt) isClosed_singleton.isOpen_compl hC.isOpen_compl

/-- The singular chain of the loop `t ↦ ρ σ(x t)`, one period in one simplex. -/
def loopChain (ρ : ℝ) (x : C(ℝ, E3)) : singularChain (EuclideanSpace ℝ (Fin 4)) 1 :=
  Finsupp.single (SingularSimplex.seg
    ((⟨fun p => ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4)),
      ((continuous_subtype_val.comp continuous_stereoInv).const_smul ρ)⟩ :
        C(E3, EuclideanSpace ℝ (Fin 4))).comp
      (x.comp ⟨fun s => 2 * Real.pi * s, by fun_prop⟩)) (0 : ℝ) 1) 1

/-- The loop `t ↦ ρ σ(x t)` as a path. -/
def loopPath (ρ : ℝ) {x : C(ℝ, E3)} (hx : Function.Periodic x (2 * Real.pi)) :
    Path (ρ • (stereoInv (x 0) : EuclideanSpace ℝ (Fin 4)))
      (ρ • (stereoInv (x 0) : EuclideanSpace ℝ (Fin 4))) where
  toFun s := ρ • (stereoInv (x (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 4))
  continuous_toFun := ((continuous_subtype_val.comp continuous_stereoInv).comp
    (x.continuous.comp (by fun_prop))).const_smul ρ
  source' := by simp
  target' := by
    have h := hx 0
    rw [zero_add] at h
    simp [h]

/-- The points of the loop. -/
theorem loopPath_apply (ρ : ℝ) {x : C(ℝ, E3)} (hx : Function.Periodic x (2 * Real.pi))
    (s : unitInterval) :
    loopPath ρ hx s = ρ • (stereoInv (x (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The chain of a closed curve is the simplex of its loop. -/
theorem loopChain_eq_single_ofPath (ρ : ℝ) {x : C(ℝ, E3)}
    (hx : Function.Periodic x (2 * Real.pi)) :
    loopChain ρ x = Finsupp.single (ofPath (loopPath ρ hx)) 1 := by
  rw [loopChain]
  congr 1
  exact seg_eq_ofPath _ _ _ _ fun t => by simp [loopPath_apply]

/-- The solid angle of `z` seen from the direction of a point of `ℝ⁴`, `0` from the pole. -/
def coneAngle (z : ℝ → E3) (y : EuclideanSpace ℝ (Fin 4)) : AddCircle (4 * Real.pi) :=
  if (‖y‖⁻¹ • y) 3 = 1 then 0 else solidAngleAt z (stereoProj (‖y‖⁻¹ • y))

/-- The solid angle from a point `ρ σ(p)`. -/
theorem coneAngle_smul_stereoInv (z : ℝ → E3) {ρ : ℝ} (hρ : 0 < ρ) (p : E3) :
    coneAngle z (ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4))) = solidAngleAt z p := by
  have h1 : ‖ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      (ρ • (stereoInv p : EuclideanSpace ℝ (Fin 4))) = stereoInv p := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]
  rw [coneAngle, h1, if_neg (stereoInv_apply_three_ne_one p), stereoProj_stereoInv]

/-- The solid angle is continuous off the cone. -/
theorem continuousOn_coneAngle {z : ℝ → E3} (hz : ContDiff ℝ 1 z)
    (hp : Function.Periodic z (2 * Real.pi)) :
    ContinuousOn (coneAngle z) (loopCone z)ᶜ := by
  classical
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  have hy0 : y ≠ 0 := fun h => hy (h ▸ zero_mem_loopCone z)
  have hw : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) y :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hy0)).smul continuousAt_id
  have h3 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => (‖y‖⁻¹ • y) 3) y :=
    (PiLp.continuous_apply 2 _ 3).continuousAt.comp
      (f := fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) hw
  by_cases h : (‖y‖⁻¹ • y) 3 = 1
  · rw [ContinuousAt, coneAngle, if_pos h]
    intro O hO
    have hO' := tendsto_solidAngleAt_cocompact hz hp hO
    rw [Filter.mem_map, ← Metric.cobounded_eq_cocompact] at hO'
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.1 hO'
    have hev : ∀ᶠ u in 𝓝 y,
        max 0 (1 - 1 / (R ^ 2 + 1)) < (‖u‖⁻¹ • u) 3 ∧ u ≠ 0 := by
      refine (h3.eventually (lt_mem_nhds ?_)).and (isOpen_ne.mem_nhds hy0)
      simp only [h]
      exact max_lt one_pos (by linarith [show 0 < 1 / (R ^ 2 + 1) by positivity])
    refine hev.mono fun u ⟨hu, hu0⟩ => ?_
    rw [coneAngle]
    by_cases hu1 : (‖u‖⁻¹ • u) 3 = 1
    · rw [if_pos hu1]
      exact mem_of_mem_nhds hO
    rw [if_neg hu1]
    refine hR ?_
    change R ≤ ‖stereoProj (‖u‖⁻¹ • u)‖
    set w := ‖u‖⁻¹ • u with hwdef
    have hwn : ‖w‖ = 1 := by
      rw [hwdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have hw2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_four, hwn, one_pow]
    have hlt : 0 < 1 - w 3 := by
      rcases lt_or_gt_of_ne hu1 with h' | h'
      · linarith
      · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hpos : 0 < w 3 := lt_of_le_of_lt (le_max_left _ _) hu
    have hsmall : (R ^ 2 + 1) * (1 - w 3) < 1 := by
      have h' := lt_of_le_of_lt (le_max_right _ _) hu
      rw [sub_lt_comm, lt_div_iff₀ (by positivity)] at h'
      linarith
    have hsq : R ^ 2 ≤ ‖stereoProj w‖ ^ 2 := by
      have he : ‖stereoProj w‖ ^ 2 * (1 - w 3) = 1 + w 3 := by
        rw [norm_sq_eq_sum_three]
        simp only [stereoProj, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        linear_combination hw2
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · have hopen : IsOpen (range z)ᶜ := by
      rw [← hp.image_Icc Real.two_pi_pos 0]
      exact (isCompact_Icc.image hz.continuous).isClosed.isOpen_compl
    have hmem : stereoProj (‖y‖⁻¹ • y) ∈ (range z)ᶜ := by
      rintro ⟨t, ht⟩
      exact hy (mem_loopCone_iff.2 (Or.inr ⟨t, by
        rw [ht, stereoInv_stereoProj (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]) h]⟩))
    have hg : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 4) =>
        solidAngleAt z (stereoProj (‖u‖⁻¹ • u))) y :=
      ((continuousOn_solidAngleAt hz hp).continuousAt (hopen.mem_nhds hmem)).comp
        (f := fun u : EuclideanSpace ℝ (Fin 4) => stereoProj (‖u‖⁻¹ • u))
        ((differentiableAt_stereoProj h).continuousAt.comp
          (f := fun u : EuclideanSpace ℝ (Fin 4) => ‖u‖⁻¹ • u) hw)
    exact hg.congr ((h3.eventually_ne h).mono fun u hu => (if_neg hu).symm)

/-- **The linking cochain.**  A smooth closed curve `z` has an integral `1`-cochain of `ℝ⁴` which
is a cocycle off the cone over `z` and whose value on the loop over a closed curve `x` missing
`z`, at any positive radius, is the linking number of `z` and `x`. -/
theorem exists_linkingCochain {z : ℝ → E3} (hz : ContDiff ℝ ∞ z)
    (hp : Function.Periodic z (2 * Real.pi)) :
    ∃ e : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1,
      IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e) (loopCone z)ᶜ ∧
      ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
        (∀ u t, z u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
          Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber z x := by
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by norm_num)
  have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : AddCircle (4 * Real.pi) → ℝ, ∀ c, (s c : AddCircle (4 * Real.pi)) = c :=
    ⟨Function.surjInv QuotientAddGroup.mk_surjective, Function.surjInv_eq _⟩
  refine ⟨AddCircle.windingCochain (coneAngle z) s,
    AddCircle.isVanishingOn_coboundary_windingCochain hne hs (continuousOn_coneAngle hz1 hp), ?_⟩
  intro x hx hxp hxz ρ hρ
  rw [loopChain_eq_single_ofPath ρ hxp, Finsupp.linearCombination_single, one_smul]
  have h := AddCircle.mul_windingCochain_ofPath_loop hne hs (continuousOn_coneAngle hz1 hp)
    (loopPath ρ hxp) fun t => by
      rw [loopPath_apply, mem_compl_iff, smul_stereoInv_mem_loopCone_iff hρ]
      rintro ⟨u, hu⟩
      exact hxz u _ hu
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hz1 hp hx hxz
  rw [AddCircle.liftIncrease_eq (c := -solidAngleAt z (x 0)) (θ := fun t => F (2 * Real.pi * t))
    (by fun_prop) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [hFΩ, Path.extend_apply _ ht, loopPath_apply, coneAngle_smul_stereoInv z hρ],
    mul_zero, mul_one, hF2] at h
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral hz1 hx hp hxp hxz
  rw [hk] at h
  have h' := mul_left_cancel₀ hne h
  rw [curveLinkingNumber, hk, mul_div_cancel_left₀ _ hne, round_intCast]
  exact_mod_cast h'

end Knot.GordonLitherland
