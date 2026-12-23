/-
The end of the cover of a collar with its handle over the cover surface.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverSurface
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.HandleAction

/-!
# The end over the cover surface

The part of the filled cover where the level is positive is the cylinder over the cover surface,
with the level `e ^ t` at the time `t`: over the exterior by the collar, shifted by the logarithm
of the profile, and over the solid torus by `(z, b, t) ↦ (z / e ^ t, hyperbolicRadius (e ^ t) b)`
in the handle.

## Main definitions and results

* `Knot.CassonGordon.Collar.coverEnd`: the cylinder.
* `Knot.CassonGordon.Collar.level_coverEnd`, `Knot.CassonGordon.Collar.isCylinderEnd_coverEnd`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface (pairEquiv cornerRot)

/-- The pair in the handle of a point of the cylinder over the solid torus. -/
def tubePair (x : (ℂ × Circle) × ℝ) : ℂ × ℂ :=
  ((Real.exp (-x.2) : ℂ) * x.1.1, (hyperbolicRadius (Real.exp x.2) : ℂ) * (x.1.2 : ℂ))

/-- The radius of the second entry. -/
theorem norm_tubePair_snd (x : (ℂ × Circle) × ℝ) :
    ‖(tubePair x).2‖ = hyperbolicRadius (Real.exp x.2) := by
  rw [tubePair, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hyperbolicRadius_pos _).le]

/-- The second entry is outside the unit disc. -/
theorem one_lt_norm_tubePair_snd (x : (ℂ × Circle) × ℝ) : 1 < ‖(tubePair x).2‖ := by
  rw [norm_tubePair_snd]
  exact one_lt_hyperbolicRadius (Real.exp_pos _)

/-- The excess of the second entry. -/
theorem excess_norm_tubePair_snd (x : (ℂ × Circle) × ℝ) :
    excess ‖(tubePair x).2‖ = Real.exp x.2 := by
  rw [excess_of_one_le (one_lt_norm_tubePair_snd x).le, norm_tubePair_snd,
    hyperbolicRadius_sub_inv]

/-- The level of the pair. -/
theorem handleLevel_tubePair (x : (ℂ × Circle) × ℝ) (hx : ‖x.1.1‖ ≤ 1) :
    handleLevel (tubePair x) = Real.exp x.2 := by
  rw [handleLevel, excess_norm_tubePair_snd, tubePair, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, levelFactor_of_le_one, mul_one]
  rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact hx

/-- The point of the cylinder of a pair with second entry outside the unit disc. -/
def tubePairBack (z : ℂ × ℂ) : (ℂ × Circle) × ℝ :=
  ((((‖z.2‖ - ‖z.2‖⁻¹ : ℝ) : ℂ) * z.1, Complex.circleArg z.2),
    Real.log (‖z.2‖ - ‖z.2‖⁻¹))

/-- The pairs as coordinates of the cylinder. -/
def tubePairChart :
    PartialDiffeomorph ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ)
      ((ℂ × Circle) × ℝ) (ℂ × ℂ) ∞ where
  toFun := tubePair
  invFun := tubePairBack
  source := univ
  target := {z | 1 < ‖z.2‖}
  map_source' x _ := one_lt_norm_tubePair_snd x
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    have h := (hyperbolicRadius_sub_inv (Real.exp x.2))
    rw [tubePairBack, norm_tubePair_snd, h, Real.log_exp]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show (Real.exp x.2 : ℂ) * ((Real.exp (-x.2) : ℂ) * x.1.1) = x.1.1
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    · exact Complex.circleArg_ofReal_mul_coe (hyperbolicRadius_pos _) x.1.2
  right_inv' z hz := by
    have hp := sub_inv_pos_of_one_lt (R := ‖z.2‖) hz
    rw [tubePair, tubePairBack]
    refine Prod.ext ?_ ?_
    · show (Real.exp (-Real.log (‖z.2‖ - ‖z.2‖⁻¹)) : ℂ) *
        (((‖z.2‖ - ‖z.2‖⁻¹ : ℝ) : ℂ) * z.1) = z.1
      rw [Real.exp_neg, Real.exp_log hp, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hp.ne', Complex.ofReal_one, one_mul]
    · show (hyperbolicRadius (Real.exp (Real.log (‖z.2‖ - ‖z.2‖⁻¹))) : ℂ) *
        (Complex.circleArg z.2 : ℂ) = z.2
      rw [Real.exp_log hp, hyperbolicRadius_sub_inv_self (zero_lt_one.trans hz),
        Complex.norm_mul_circleArg]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const continuous_snd.norm
  contMDiffOn_toFun := by
    have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℂ × ℂ => x.1 * x.2) :=
      (contDiff_fst.mul contDiff_snd).contMDiff
    refine (ContMDiff.prodMk_space (hmul.comp (ContMDiff.prodMk_space ?_
      (contMDiff_fst.comp contMDiff_fst))) (hmul.comp (ContMDiff.prodMk_space ?_
      (Manifold.contMDiff_circle_coe.comp (contMDiff_snd.comp contMDiff_fst))))).contMDiffOn
    · exact (ContDiff.contMDiff (f := fun t : ℝ => (Real.exp (-t) : ℂ))
        (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg))).comp contMDiff_snd
    · exact (ContDiff.contMDiff (f := fun t : ℝ => (hyperbolicRadius (Real.exp t) : ℂ))
        (Complex.ofRealCLM.contDiff.comp (contDiff_hyperbolicRadius.comp Real.contDiff_exp))).comp
          contMDiff_snd
  contMDiffOn_invFun z hz := by
    have hp := sub_inv_pos_of_one_lt (R := ‖z.2‖) hz
    have hz0 : z.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
    have hr : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ‖z.2‖ - ‖z.2‖⁻¹) z :=
      ((contDiffAt_norm ℝ hz0).comp z contDiffAt_snd).sub
        (((contDiffAt_norm ℝ hz0).comp z contDiffAt_snd).inv (norm_ne_zero_iff.2 hz0))
    refine (ContMDiffAt.prodMk (ContMDiffAt.prodMk ?_ ?_) ?_).contMDiffWithinAt
    · exact (ContDiffAt.contMDiffAt ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).mul
        contDiffAt_fst))
    · exact (Complex.contMDiffAt_circleArg hz0).comp z (f := fun z : ℂ × ℂ => z.2)
        contDiffAt_snd.contMDiffAt
    · exact (hr.log hp.ne').contMDiffAt

/-- The coordinates over the belt of the pair of a point off the core. -/
theorem handlePoint_tubePair (q : ℤ) (x : (ℂ × Circle) × ℝ) (hx : x.1.1 ≠ 0) :
    handlePoint q (tubePair x) = (turnPoint q x.1, x.2 - Real.log ‖x.1.1‖) := by
  obtain ⟨⟨w, b⟩, t⟩ := x
  have he := Real.exp_pos (-t)
  have hp := norm_pos_iff.2 hx
  have hψ := hyperbolicRadius_pos (Real.exp t)
  have ha : Complex.circleArg ((Real.exp (-t) : ℂ) * w) = Complex.circleArg w :=
    Complex.circleArg_ofReal_mul he w
  have hn : ‖(Real.exp (-t) : ℂ) * w‖ = Real.exp (-t) * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
  refine Prod.ext (Prod.ext ?_ ha) ?_
  · show discStretch ‖(Real.exp (-t) : ℂ) * w‖ ((hyperbolicRadius (Real.exp t) : ℂ) * (b : ℂ) *
        ((Complex.circleArg ((Real.exp (-t) : ℂ) * w) ^ q : Circle) : ℂ)) =
      (hyperbolicRadius ‖w‖ : ℂ) * ((b * Complex.circleArg w ^ q : Circle) : ℂ)
    rw [ha, hn, mul_assoc, ← Circle.coe_mul, mul_comm (hyperbolicRadius _ : ℂ),
      discStretch_mul _ (Circle.norm_coe _), discStretch_of_ne_zero (mul_pos he hp)
        (Complex.ofReal_ne_zero.2 hψ.ne'), Complex.norm_real, Real.norm_of_nonneg hψ.le,
      hyperbolicRadius_sub_inv, Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hψ.ne',
      mul_right_comm (Real.exp (-t)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      mul_comm]
  · show -Real.log ‖(Real.exp (-t) : ℂ) * w‖ = t - Real.log ‖w‖
    rw [hn, Real.log_mul he.ne' hp.ne', Real.log_exp]
    ring

namespace Belt

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (β : Belt N)

/-- The profile is positive on the exterior. -/
theorem profile_pos [T2Space N] {y : N} (hy : y ∈ β.exterior) : 0 < β.profile y := by
  by_cases hy' : y ∈ range β.map
  · obtain ⟨x, rfl⟩ := hy'
    rw [profile_map]
    exact levelScale_pos (excess_pos_iff.2 ((β.map_mem_exterior_iff x).1 hy))
  · rw [β.profile_of_notMem hy']
    exact one_pos

/-- The profile is smooth on the exterior. -/
theorem contMDiffAt_profile [T2Space N] [IsManifold (𝓡 3) ∞ N] {y : N} (hy : y ∈ β.exterior) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ β.profile y := by
  by_cases hy' : y ∈ range β.map
  · obtain ⟨x, rfl⟩ := hy'
    have hx : 1 < ‖x.1‖ := (β.map_mem_exterior_iff x).1 hy
    obtain ⟨Φ, hxΦ, hΦ⟩ := β.isLocalDiffeomorph x
    have hg : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun x : ℂ × Circle => levelScale (‖x.1‖ - ‖x.1‖⁻¹)) x := by
      have hx0 : x.1 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx)
      exact (ContDiffAt.contMDiffAt (f := fun w : ℂ => levelScale (‖w‖ - ‖w‖⁻¹))
        (contDiff_levelScale.contDiffAt.comp x.1 ((contDiffAt_norm ℝ hx0).sub
          ((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.2 hx0))))).comp x contMDiffAt_fst
    have he : β.profile ∘ β.map =ᶠ[𝓝 x] fun x => levelScale (‖x.1‖ - ‖x.1‖⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hx] with z hz
      show β.profile (β.map z) = _
      rw [profile_map, beltProfile, excess_of_one_le (le_of_lt hz)]
    have hsymm : β.map x ∈ Φ.target := hΦ hxΦ ▸ Φ.map_source hxΦ
    have hΦx : Φ.symm (β.map x) = x := by
      rw [hΦ hxΦ]
      exact Φ.left_inv hxΦ
    have hc : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ Φ.symm (β.map x) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hsymm)
    refine ContMDiffAt.congr_of_eventuallyEq
      ((show ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (β.profile ∘ β.map) (Φ.symm (β.map x))
        from hΦx.symm ▸ hg.congr_of_eventuallyEq he).comp (β.map x) hc) ?_
    filter_upwards [Φ.open_target.mem_nhds hsymm] with z hz
    show β.profile z = β.profile (β.map (Φ.symm z))
    rw [hΦ (Φ.symm.map_source hz)]
    exact congrArg β.profile (Φ.right_inv hz).symm
  · have hK : IsClosed (β.map '' (closedBall 0 3 ×ˢ univ)) :=
      (((isCompact_closedBall 0 3).prod isCompact_univ).image
        β.isOpenEmbedding.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy' (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range β.map
    · obtain ⟨x, rfl⟩ := hz'
      have hx : 3 < ‖x.1‖ := not_le.1 fun h =>
        hz ⟨x, ⟨mem_closedBall_zero_iff.2 h, mem_univ _⟩, rfl⟩
      rw [profile_map, beltProfile, levelScale_of_two_le]
      exact le_trans (by linarith) (sub_one_le_excess _)
    · rw [β.profile_of_notMem hz']

end Belt

namespace Collar

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W) (q : ℤ)

/-- The logarithm of the profile on the cover of the exterior. -/
def logProfile (y : ↥(β.coverExterior p)) : ℝ := Real.log (β.profile y.1.proj)

/-- The logarithm of the profile is smooth. -/
theorem contMDiff_logProfile :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (logProfile (β := β) p) := fun y =>
  (Real.contDiffAt_log.2 (β.profile_pos y.2).ne').contMDiffAt.comp y
    ((β.contMDiffAt_profile y.2).comp y
      ((RootSpace.isLocalDiffeomorph_proj (p := p) (f := β.angle)).contMDiff.comp
        (Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p)).contMDiff y))

/-- The shift of the times by the logarithm of the profile. -/
def timeShift : (↥(β.coverExterior p) × ℝ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ, ℝ), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯
    (↥(β.coverExterior p) × ℝ) where
  toFun x := (x.1, x.2 - logProfile p x.1)
  invFun x := (x.1, x.2 + logProfile p x.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_fst.sub contDiff_snd).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_logProfile p).comp contMDiff_fst)))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_fst.add contDiff_snd).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_logProfile p).comp contMDiff_fst)))

/-- The cylinder over the cover of the exterior. -/
def exteriorEnd (x : ↥(β.coverExterior p) × ℝ) : col.Filled p q :=
  (col.handle p q).inr (col.lift p (x.1.1, x.2 - logProfile p x.1))

/-- The cylinder over the solid torus. -/
def tubeEnd (x : ↥(β.tubePart p) × ℝ) : col.Filled p q :=
  (col.handle p q).inl (pairEquiv (tubePair (β.tubeCoord p x.1, x.2)))

/-- The two cylinders agree on the gluing. -/
theorem tubeEnd_eq_exteriorEnd {y : ↥(β.tubePart p)} (hy : y ∈ β.puncturedTube p) (t : ℝ) :
    col.tubeEnd p q (y, t) = col.exteriorEnd p q (β.turnMap p q y, t) := by
  set x : (ℂ × Circle) × ℝ := (β.tubeCoord p y, t)
  have hx : x.1.1 ≠ 0 := hy
  refine (col.handle p q).inl_eq_inr_iff.2 ⟨?_, ?_⟩
  · rw [col.handle_U p q]
    show (pairEquiv.symm (pairEquiv (tubePair x))).1 ≠ 0
    rw [pairEquiv.symm_apply_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hx
  · rw [col.handle_σ p q]
    show col.beltLift p (handlePoint q (pairEquiv.symm (pairEquiv (tubePair x)))) = _
    rw [pairEquiv.symm_apply_apply, handlePoint_tubePair q x hx]
    show col.lift p (β.lift p (turnPoint q x.1), _) = col.lift p (β.lift p (β.turnCoord p q y), _)
    rw [β.turnCoord_of_ne p q hy]
    refine congrArg (fun s => col.lift p (β.lift p (turnPoint q x.1), s)) ?_
    show t - Real.log ‖x.1.1‖ = t - Real.log (β.profile (β.lift p (β.turnCoord p q y)).proj)
    rw [β.turnCoord_of_ne p q hy, Belt.proj_lift, Belt.profile_map]
    show _ = t - Real.log (beltProfile (turnPoint q x.1).1)
    rw [beltProfile, norm_turnPoint_fst, excess_of_one_le
        (one_lt_hyperbolicRadius (norm_pos_iff.2 hx)).le, hyperbolicRadius_sub_inv,
      levelScale_of_le (β.tubeCoord_spec p y).1.le]

/-- **The cylinder over the cover surface.** -/
def coverEnd (x : β.Surface p q × ℝ) : col.Filled p q :=
  (β.turning p q).desc (fun y => col.tubeEnd p q (y, x.2))
    (fun y => col.exteriorEnd p q (y, x.2)) x.1

/-- The cylinder on the solid torus. -/
theorem coverEnd_inl (y : ↥(β.tubePart p)) (t : ℝ) :
    col.coverEnd p q ((β.turning p q).inl y, t) = col.tubeEnd p q (y, t) := rfl

/-- The cylinder on the cover of the exterior. -/
theorem coverEnd_inr (y : ↥(β.coverExterior p)) (t : ℝ) :
    col.coverEnd p q ((β.turning p q).inr y, t) = col.exteriorEnd p q (y, t) :=
  (β.turning p q).desc_inr (f := fun y => col.tubeEnd p q (y, t))
    (g := fun y => col.exteriorEnd p q (y, t)) (fun z hz => by
      rw [β.turning_U p q] at hz
      rw [β.turning_σ p q]
      exact col.tubeEnd_eq_exteriorEnd p q hz t) y

/-- The cylinder over the cover of the exterior is a local diffeomorphism. -/
theorem isLocalDiffeomorph_exteriorEnd :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.exteriorEnd p q) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := (col.handle p q).inr)
    (f := fun x : ↥(β.coverExterior p) × ℝ => col.lift p (x.1.1, x.2 - logProfile p x.1))
    (IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := col.lift p)
      (f := fun x : ↥(β.coverExterior p) × ℝ => (x.1.1, x.2 - logProfile p x.1))
      (IsLocalDiffeomorphAt.comp ((𝓡 3).prod 𝓘(ℝ, ℝ)) _
        (g := Prod.map (Subtype.val : ↥(β.coverExterior p) → _) id)
        ((timeShift (β := β) p).isLocalDiffeomorph x)
        ((Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p) _).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)))
      (col.isLocalDiffeomorph_lift p _))
    (OpenGluing.isLocalDiffeomorphAt_inr (col.isSmooth_handle p q) _)

omit [T2Space N] in
/-- The cylinder over the solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeEnd :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.tubeEnd p q) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := (col.handle p q).inl)
    (IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := pairEquiv)
      (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) _ (g := tubePair)
        ((β.isLocalDiffeomorph_tubeCoord p x.1).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.2))
        (⟨tubePairChart, mem_univ _, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt
          ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ tubePair _))
      (pairEquiv.toDiffeomorph.isLocalDiffeomorph _))
    (OpenGluing.isLocalDiffeomorphAt_inl (col.isSmooth_handle p q) _)

/-- The cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coverEnd :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.coverEnd p q) := by
  rintro ⟨s, t⟩
  have hS := β.isSmooth_turning p q
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj s
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map (β.turning p q).inl (id : ℝ → ℝ))
      ((OpenGluing.isLocalDiffeomorphAt_inl hS y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
      (col.isLocalDiffeomorph_tubeEnd p q (y, t))
      (Eventually.of_forall fun z => col.coverEnd_inl p q z.1 z.2)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map (β.turning p q).inr (id : ℝ → ℝ))
      ((OpenGluing.isLocalDiffeomorphAt_inr hS y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
      (col.isLocalDiffeomorph_exteriorEnd p q (y, t))
      (Eventually.of_forall fun z => col.coverEnd_inr p q z.1 z.2)

/-- **The level along the cylinder.** -/
theorem level_coverEnd (x : β.Surface p q × ℝ) :
    col.level p q (col.coverEnd p q x) = Real.exp x.2 := by
  obtain ⟨s, t⟩ := x
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj s
  · show col.level p q (col.coverEnd p q ((β.turning p q).inl y, t)) = _
    rw [coverEnd_inl, tubeEnd, level_inl, pairEquiv.symm_apply_apply,
      handleLevel_tubePair _ (β.tubeCoord_spec p y).1.le]
  · show col.level p q (col.coverEnd p q ((β.turning p q).inr y, t)) = _
    rw [coverEnd_inr, exteriorEnd, level_inr, collarLevel_lift]
    show Real.exp (t - Real.log (β.profile y.1.proj)) * β.profile y.1.proj = Real.exp t
    rw [Real.exp_sub, Real.exp_log (β.profile_pos y.2), div_mul_cancel₀ _ (β.profile_pos y.2).ne']

omit [T2Space N] in
/-- The cylinder over the solid torus is injective. -/
theorem tubeEnd_injective : Injective (col.tubeEnd p q) := fun x y h => by
  have h' := tubePairChart.toPartialEquiv.injOn (mem_univ (β.tubeCoord p x.1, x.2))
    (mem_univ (β.tubeCoord p y.1, y.2))
    (pairEquiv.injective ((col.handle p q).inl_injective h))
  exact Prod.ext (β.tubeCoord_injective p (congrArg Prod.fst h'))
    (congrArg (fun z : (ℂ × Circle) × ℝ => z.2) h')

/-- The cylinder over the cover of the exterior is injective. -/
theorem exteriorEnd_injective : Injective (col.exteriorEnd p q) := fun x y h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (col.lift_injective p ((col.handle p q).inr_injective h))
  exact (timeShift (β := β) p).injective (Prod.ext (Subtype.ext h1) h2)

/-- A point of both cylinders is a glued point. -/
theorem inl_eq_inr_of_tubeEnd_eq {y : ↥(β.tubePart p)} {y' : ↥(β.coverExterior p)} {t t' : ℝ}
    (h : col.tubeEnd p q (y, t) = col.exteriorEnd p q (y', t')) :
    ((β.turning p q).inl y, t) = ((β.turning p q).inr y', t') := by
  have hy : y ∈ β.puncturedTube p := fun h0 => by
    have hU := ((col.handle p q).inl_eq_inr_iff.1 h).1
    rw [col.handle_U p q] at hU
    refine hU ?_
    show (pairEquiv.symm (pairEquiv (tubePair (β.tubeCoord p y, t)))).1 = 0
    rw [pairEquiv.symm_apply_apply]
    exact (congrArg (_ * ·) h0).trans (mul_zero _)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
    (col.exteriorEnd_injective p q ((col.tubeEnd_eq_exteriorEnd p q hy t).symm.trans h))
  refine Prod.ext ?_ rfl
  show (β.turning p q).inl y = (β.turning p q).inr (β.turnMap p q y)
  rw [← β.turning_σ p q, (β.turning p q).inr_σ ((β.turning_U p q).ge hy)]

/-- The cylinder is injective. -/
theorem coverEnd_injective : Injective (col.coverEnd p q) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj s <;>
    obtain ⟨y' | y', rfl⟩ := (β.turning p q).surjective_proj s'
  · change col.tubeEnd p q (y, t) = col.tubeEnd p q (y', t') at h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (col.tubeEnd_injective p q h)
    rfl
  · change col.tubeEnd p q (y, t) = col.coverEnd p q ((β.turning p q).inr y', t') at h
    rw [coverEnd_inr] at h
    exact col.inl_eq_inr_of_tubeEnd_eq p q h
  · change col.coverEnd p q ((β.turning p q).inr y, t) = col.tubeEnd p q (y', t') at h
    rw [coverEnd_inr] at h
    exact (col.inl_eq_inr_of_tubeEnd_eq p q h.symm).symm
  · change col.coverEnd p q ((β.turning p q).inr y, t) =
      col.coverEnd p q ((β.turning p q).inr y', t') at h
    rw [coverEnd_inr, coverEnd_inr] at h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (col.exteriorEnd_injective p q h)
    rfl

/-- A point of positive level lies on the cylinder. -/
theorem exists_coverEnd_eq {z : col.Filled p q} (hz : 0 < col.level p q z) :
    ∃ x, col.coverEnd p q x = z := by
  have key : ∀ w, 0 < col.collarLevel p w →
      ∃ x, col.coverEnd p q x = (col.handle p q).inr w := by
    intro w hw
    obtain ⟨⟨v, t⟩, rfl⟩ : w ∈ range (col.lift p) := by
      by_contra h
      rw [show col.collarLevel p w = 0 from extend_apply' _ _ _ h] at hw
      exact lt_irrefl _ hw
    rw [collarLevel_lift] at hw
    have hv : v ∈ β.coverExterior p := by
      by_contra h
      obtain ⟨x, hx, he⟩ := β.exists_eq_of_notMem h
      rw [← he, Belt.profile_map, beltProfile, excess_of_le_one hx, levelScale_of_le zero_le_one,
        mul_zero] at hw
      exact lt_irrefl _ hw
    refine ⟨((β.turning p q).inr ⟨v, hv⟩, t + logProfile p ⟨v, hv⟩), ?_⟩
    rw [coverEnd_inr, exteriorEnd]
    exact congrArg (fun s => (col.handle p q).inr (col.lift p (v, s))) (add_sub_cancel_right t _)
  obtain ⟨x | w, rfl⟩ := (col.handle p q).surjective_proj z
  swap
  · change 0 < col.level p q ((col.handle p q).inr w) at hz
    rw [level_inr] at hz
    exact key w hz
  by_cases hx : x ∈ (col.handle p q).U
  · change 0 < col.level p q ((col.handle p q).inl x) at hz
    rw [← (col.handle p q).inr_σ hx, level_inr] at hz
    obtain ⟨a, ha⟩ := key _ hz
    exact ⟨a, ha.trans ((col.handle p q).inr_σ hx)⟩
  · rw [col.handle_U p q] at hx
    replace hx : (pairEquiv.symm x).1 = 0 := not_not.1 hx
    change 0 < handleLevel (pairEquiv.symm x) at hz
    have h2 : 1 < ‖(pairEquiv.symm x).2‖ := excess_pos_iff.1 <| by
      rwa [handleLevel, hx, norm_zero, zero_mul, levelFactor_of_le_one zero_le_one, mul_one] at hz
    set v := tubePairBack (pairEquiv.symm x)
    have hv : tubePair v = pairEquiv.symm x := tubePairChart.right_inv' h2
    have hv1 : ‖v.1.1‖ < 1 := by
      have : v.1.1 = 0 := by simp [v, tubePairBack, hx]
      simp [this]
    refine ⟨((β.turning p q).inl (β.tubePoint p v.1 hv1), v.2), ?_⟩
    rw [coverEnd_inl, tubeEnd, Belt.tubeCoord_tubePoint]
    exact congrArg (col.handle p q).inl ((congrArg pairEquiv hv).trans
      (pairEquiv.apply_symm_apply x))

/-- The image of a part of the cylinder is given by the level. -/
theorem image_coverEnd (S : Set ℝ) :
    col.coverEnd p q '' (univ ×ˢ S) =
      {z | 0 < col.level p q z ∧ Real.log (col.level p q z) ∈ S} := by
  ext z
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    refine ⟨by rw [level_coverEnd]; exact Real.exp_pos _, ?_⟩
    rw [level_coverEnd, Real.log_exp]
    exact hx
  · rintro ⟨hz, hS⟩
    obtain ⟨x, rfl⟩ := col.exists_coverEnd_eq p q hz
    rw [level_coverEnd, Real.log_exp] at hS
    exact ⟨x, ⟨mem_univ _, hS⟩, rfl⟩

/-- **The filled cover has the cover surface as end.** -/
theorem isCylinderEnd_coverEnd [T2Space W] :
    CassonGordon.IsCylinderEnd (col.coverEnd p q) := by
  refine ⟨(col.isLocalDiffeomorph_coverEnd p q).isLocalHomeomorph.isOpenEmbedding_of_injective
    (col.coverEnd_injective p q), fun a => ?_, fun a => ?_⟩
  · convert isClosed_le (continuous_const (y := Real.exp a)) (col.continuous_level p q) using 1
    rw [image_coverEnd]
    ext z
    refine ⟨fun h => (Real.le_log_iff_exp_le h.1).1 h.2, fun h => ?_⟩
    have hpos : 0 < col.level p q z := (Real.exp_pos a).trans_le h
    exact ⟨hpos, (Real.le_log_iff_exp_le hpos).2 h⟩
  · convert col.isCompact_level_le p q (Real.exp a) using 1
    rw [image_coverEnd]
    ext z
    refine ⟨fun h => show col.level p q z ≤ Real.exp a from not_lt.1 fun hl => h ?_,
      fun (h : col.level p q z ≤ Real.exp a) hz => ?_⟩
    · have hpos : 0 < col.level p q z := (Real.exp_pos a).trans hl
      exact ⟨hpos, (Real.lt_log_iff_exp_lt hpos).2 hl⟩
    · exact ((Real.lt_log_iff_exp_lt hz.1).1 hz.2).not_ge h

/-- **The cylinder commutes with the roots of unity.** -/
theorem smul_coverEnd (g : Multiplicative (ZMod p)) (x : β.Surface p q × ℝ) :
    g • col.coverEnd p q x = col.coverEnd p q (g • x.1, x.2) := by
  obtain ⟨s, t⟩ := x
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj s
  · show g • col.coverEnd p q ((β.turning p q).inl y, t) =
      col.coverEnd p q (g • (β.turning p q).inl y, t)
    rw [Belt.smul_inl_turning, coverEnd_inl, coverEnd_inl, tubeEnd, smul_inl, cornerRot_pairEquiv]
    refine congrArg (fun v => (col.handle p q).inl (pairEquiv v)) (Prod.ext ?_ ?_)
    · show (ZMod.toCircle g.toAdd : ℂ) * (_ * _) = _ * (β.tubeCoord p (β.tubeRot p q g y)).1
      rw [Belt.tubeCoord_tubeRot, mul_left_comm]
    · show ((ZMod.toCircle g.toAdd ^ (-q) : Circle) : ℂ) * (_ * _) =
        _ * ((β.tubeCoord p (β.tubeRot p q g y)).2 : ℂ)
      rw [Belt.tubeCoord_tubeRot, Circle.coe_mul, mul_left_comm]
  · show g • col.coverEnd p q ((β.turning p q).inr y, t) =
      col.coverEnd p q (g • (β.turning p q).inr y, t)
    rw [Belt.smul_inr_turning, coverEnd_inr, coverEnd_inr, exteriorEnd, smul_inr, smul_lift]
    rfl

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
