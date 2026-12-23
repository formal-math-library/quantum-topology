/-
Motions of loops over the plane without two points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.CoverMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PlaneMotion

/-!
# Motions of loops over the plane without two points

Over a product of the plane without `0` and `1` and a part of a surface, the covering on which `z`
and `1 - z` have square roots contains loops in the second factor.  If `z` is moved from one of the
three ends round two of them, the loops are moved to two translates of one loop, and the values of
the twist at the two translations do not commute.

## Main definitions

* `FurtherProofs.PropertyP.IsPlaneCoordinates I a Ψ S v`: coordinates of a part of the product.

## Main results

* `FurtherProofs.PropertyP.IsPlaneCoordinates.exists_isLoopMotion`: the motions of the loops.
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- A logarithm of the point at the time `l.1` and the angle `l.2.1` in an end of the plane, up to
a constant. -/
def endLog : ℝ × (ℝ × ℂ) →L[ℝ] ℂ :=
  -(2 * π) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).smulRight (1 : ℂ) +
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).smulRight
      Complex.I)

theorem re_endLog (l : ℝ × (ℝ × ℂ)) : (endLog l).re = -(2 * π * l.1) := by
  simp [endLog]

theorem im_endLog (l : ℝ × (ℝ × ℂ)) : (endLog l).im = -(2 * π * l.2.1) := by
  simp [endLog]

/-- The logarithm of a point in an end. -/
theorem exp_endLog_sub (t θ : ℝ) (ζ : ℂ) : Complex.exp (endLog (t, (θ, ζ)) - 4 * π) / 4 =
    endPoint (t + 2) (Circle.exp (2 * π * θ)) := by
  have h1 : endLog (t, (θ, ζ)) - 4 * π =
      ((-(2 * π * (t + 2)) : ℝ) : ℂ) + -((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · rw [Complex.sub_re, re_endLog]
      simp
      ring
    · rw [Complex.sub_im, im_endLog]
      simp
  rw [h1, Complex.exp_add, endPoint, ← Circle.exp_neg, Circle.coe_exp]
  push_cast
  ring

theorem norm_endLog_sub_lt {l : ℝ × (ℝ × ℂ)} (h1 : l.1 ∈ Icc (0 : ℝ) 1)
    (h2 : l.2.1 ∈ Icc (0 : ℝ) 1) : ‖endLog l - 4 * π‖ < 20 := by
  have h4 : ‖endLog l - 4 * π‖ ^ 2 = (2 * π) ^ 2 * ((l.1 + 2) ^ 2 + l.2.1 ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      re_endLog, im_endLog]
    simp
    ring
  have h5 : (l.1 + 2) ^ 2 + l.2.1 ^ 2 ≤ 10 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h6 : (2 * π) ^ 2 ≤ 6.3 ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 2
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [h4]
  calc (2 * π) ^ 2 * ((l.1 + 2) ^ 2 + l.2.1 ^ 2) ≤ 6.3 ^ 2 * 10 := by gcongr
    _ < 20 ^ 2 := by norm_num

theorem re_endLog_sub_mem {l : ℝ × (ℝ × ℂ)} (h1 : l.1 ∈ Icc (0 : ℝ) 1) :
    (endLog l - 4 * π).re ∈ Icc (-(6 * π)) 0 := by
  rw [Complex.sub_re, re_endLog]
  have h2 := mul_nonneg two_pi_pos.le h1.1
  have h3 := mul_le_of_le_one_right two_pi_pos.le h1.2
  have h4 : (4 * π : ℂ).re = 4 * π := by simp
  rw [h4]
  constructor <;> linarith [pi_pos]

/-- The coordinates of the motion. -/
theorem bijective_endLog {d : ℂ} (hd : d ≠ 0) :
    Bijective fun l : ℝ × (ℝ × ℂ) => (endLog l * d, l.2.2) := by
  have hp : 2 * π ≠ 0 := two_pi_pos.ne'
  constructor
  · rintro ⟨t, θ, ζ⟩ ⟨t', θ', ζ'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    have h2 := mul_right_cancel₀ hd h1
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    rw [re_endLog, re_endLog, neg_inj] at h3
    rw [im_endLog, im_endLog, neg_inj] at h4
    obtain rfl : t = t' := mul_left_cancel₀ hp h3
    obtain rfl : θ = θ' := mul_left_cancel₀ hp h4
    rfl
  · rintro ⟨z, ζ⟩
    refine ⟨(-((z / d).re / (2 * π)), (-((z / d).im / (2 * π)), ζ)), Prod.ext ?_ rfl⟩
    refine (congrArg (· * d) (Complex.ext ?_ ?_)).trans (div_mul_cancel₀ z hd)
    · rw [re_endLog]
      field_simp
    · rw [im_endLog]
      field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

variable (I) in
/-- The map `Ψ` gives coordinates `z` and `ζ` of a part of `W` in which the functions of the
covering are `z` and `1 - z`.  The lines in the direction `v` are closed. -/
structure IsPlaneCoordinates (a : RootData (Fin 2) W) (Ψ : ℂ × ℂ → W) (S : Set ℂ) (v : ℂ) :
    Prop where
  isOpen : IsOpen S
  isLocalDiffeomorphAt (z ζ : ℂ) : z ∈ pants → ζ ∈ S →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ Ψ (z, ζ)
  toFun_eq (z ζ : ℂ) (i : Fin 2) : z ∈ pants → ζ ∈ S → a.toFun i (Ψ (z, ζ)) = ![z, 1 - z] i
  add_mem (ζ : ℂ) (s : ℝ) : ζ ∈ S → ζ + s • v ∈ S
  add_period (z ζ : ℂ) : z ∈ pants → ζ ∈ S → Ψ (z, ζ + v) = Ψ (z, ζ)

/-- **Motions of loops over the plane without two points.** -/
theorem IsPlaneCoordinates.exists_isLoopMotion {a : RootData (Fin 2) W} {Ψ : ℂ × ℂ → W}
    {S L : Set ℂ} {K : Set W} {v : ℂ} (hΨ : IsPlaneCoordinates I a Ψ S v) (k : Fin 3)
    (hL : IsCompact L) (hL0 : L.Nonempty) (hLS : L ⊆ S)
    (hK : ∀ z ∈ pants, pantsTime z ≤ 1 → ∀ ζ ∈ S, Ψ (z, ζ) ∈ K) :
    ∃ (O : Set ((ℝ × ℝ) × (ℝ × (ℝ × ℂ)))) (Q : Fin 3 → (ℝ × ℝ) × (ℝ × (ℝ × ℂ)) → a.Cover),
      IsLoopMotion I pairTwist Q O (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ L)) (a.proj ⁻¹' K) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ L, ∀ s : ℝ,
        a.proj (Q 0 ((s, 0), (t, (θ, ζ)))) =
          Ψ (pantsMap k (endPoint (t + 2) (Circle.exp (2 * π * θ))), ζ + s • v) := by
  let y : (ℝ × ℝ) × (ℝ × (ℝ × ℂ)) → ℝ × ℂ := fun x => (x.1.2, endLog x.2 - 4 * π)
  let F : Fin 3 → (ℝ × ℝ) × (ℝ × (ℝ × ℂ)) → ℂ × ℂ := fun j x =>
    ((planeMotion k j (y x)).1, x.2.2.2 + x.1.1 • v)
  let T : Fin 3 → (ℝ × ℝ) × (ℝ × (ℝ × ℂ)) → W × (Fin 2 → ℂ) := fun j x =>
    (Ψ (F j x), (planeMotion k j (y x)).2)
  let O : Set ((ℝ × ℝ) × (ℝ × (ℝ × ℂ))) := {x | y x ∈ motionDomain ∧ x.2.2.2 ∈ S}
  have hy : ContDiff ℝ ∞ y := (contDiff_snd.comp contDiff_fst).prodMk
    ((endLog.contDiff.comp contDiff_snd).sub contDiff_const)
  have hF : ∀ j, ∀ x ∈ O, ContDiffAt ℝ ∞ (F j) x := fun j x hx =>
    (((contDiffAt_planeMotion k j hx.1).comp x hy.contDiffAt).fst).prodMk
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.add
        ((contDiff_fst.comp contDiff_fst).contDiffAt.smul contDiffAt_const))
  have hΨ' : ∀ j, ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ Ψ (F j x) := fun j x hx =>
    hΨ.isLocalDiffeomorphAt _ _ (isRootPoint_planeMotion k j hx.1).mem (hΨ.add_mem _ _ hx.2)
  have hw : ∀ {r : ℝ} {l : ℝ × (ℝ × ℂ)}, r ∈ Icc (0 : ℝ) 1 → l ∈ Icc 0 1 ×ˢ (Icc 0 1 ×ˢ L) →
      (r, endLog l - 4 * π) ∈ motionDomain := fun hr hl =>
    mem_motionDomain hr (norm_endLog_sub_lt hl.1 hl.2.1) (re_endLog_sub_mem hl.1).2
  have hO : Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ L)) ⊆ O := fun x hx =>
    ⟨hw ⟨hx.1.1.2, hx.1.2.2⟩ hx.2, hLS hx.2.2.2⟩
  have h1 := RootData.exists_isLoopMotion (I := I) (a := a) (T := T) (O := O) (K := K)
    (L := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ L)) (g := turnSigns k)
    ((isOpen_motionDomain.preimage hy.continuous).inter
      (hΨ.isOpen.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    (fun j x hx => ((hΨ' j x hx).contMDiffAt.comp x (hF j x hx).contMDiffAt).contMDiffWithinAt)
    (fun j x hx => (((contDiffAt_planeMotion k j hx.1).comp x
      hy.contDiffAt).snd).continuousAt.continuousWithinAt)
    (fun j x hx i => ?_) (isCompact_Icc.prod (isCompact_Icc.prod hL)) ?_ hO (fun j p hp => ?_)
    (fun j p hp => ?_) (fun j l hl r hr => ?_) (fun j hj l hl s hs => ?_) (pairTwist_turnSigns k)
    (fun j hj l hl s hs => ?_)
  · obtain ⟨Q, hQ, hQT⟩ := h1
    refine ⟨O, Q, hQ, fun t ht θ hθ ζ hζ s => ?_⟩
    have h1 := hQT 0 ((s, 0), (t, (θ, ζ)))
      ⟨hw ⟨le_rfl, zero_le_one⟩ ⟨ht, hθ, hζ⟩, hLS hζ⟩
    refine (congrArg Prod.fst h1).trans (congrArg Ψ (Prod.ext ?_ rfl))
    exact (planeMotion_zero k _).trans (congrArg _ (exp_endLog_sub t θ ζ))
  · have h1 := isRootPoint_planeMotion k j hx.1
    refine Eq.trans ?_ (hΨ.toFun_eq _ _ i h1.mem (hΨ.add_mem _ _ hx.2)).symm
    fin_cases i
    exacts [h1.sq_zero, h1.sq_one]
  · exact (nonempty_Icc.2 zero_le_one).prod ((nonempty_Icc.2 zero_le_one).prod hL0)
  · have h1 := hw ⟨hp.1.1.2, hp.1.2.2⟩ hp.2
    exact hK _ (isRootPoint_planeMotion k j h1).mem (pantsTime_planeMotion_le k j
      ⟨hp.1.1.2, hp.1.2.2⟩ h1.1 (re_endLog_sub_mem hp.2.1)) _ (hΨ.add_mem _ _ (hLS hp.2.2.2))
  · obtain ⟨d, hd, h1⟩ := exists_hasDerivAt_planeMotion k j ⟨hp.1.1.2, hp.1.2.2⟩
      (hw ⟨hp.1.1.2, hp.1.2.2⟩ hp.2)
    have h2 : HasFDerivAt (fun l => F j (p.1, l)) _ p.2 :=
      ((h1.hasFDerivAt.restrictScalars ℝ).comp p.2 (endLog.hasFDerivAt.sub_const _)).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasFDerivAt.add_const (p.1.1 • v))
    have h3 := HasFDerivAt.comp (g := F j) (f := fun l => (p.1, l)) p.2
      ((hF j p (hO hp)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
    have h4 : Bijective fun v => fderiv ℝ (F j) p (0, v) := by
      have h4 := bijective_endLog hd
      rwa [show (fun l : ℝ × (ℝ × ℂ) => (endLog l * d, l.2.2)) = fun v => fderiv ℝ (F j) p (0, v)
        from funext fun v => DFunLike.congr_fun (h2.unique h3) v] at h4
    have h5 := mfderiv_comp p ((hΨ' j p (hO hp)).mdifferentiableAt (by simp))
      ((hF j p (hO hp)).contMDiffAt.mdifferentiableAt (by simp))
    have h6 := (((hΨ' j p (hO hp)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp h4)
    refine (congrArg Bijective (funext fun v => ?_)).mpr h6
    refine (DFunLike.congr_fun h5 ((0, v) : (ℝ × ℝ) × (ℝ × (ℝ × ℂ)))).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) I Ψ (F j p))
      (DFunLike.congr_fun mfderiv_eq_fderiv ((0, v) : (ℝ × ℝ) × (ℝ × (ℝ × ℂ))))
  · refine Prod.ext ?_ rfl
    refine (congrArg (fun z => Ψ (_, l.2.2 + z)) (one_smul ℝ v)).trans
      ((hΨ.add_period _ _ (isRootPoint_planeMotion k j (hw (Ioo_subset_Icc_self hr) hl)).mem
        (hLS hl.2.2)).trans (congrArg (fun z => Ψ (_, z)) ?_))
    exact ((congrArg (l.2.2 + ·) (zero_smul ℝ v)).trans (add_zero _)).symm
  · have h1 := Prod.ext_iff.1 (planeMotion_start k hj (norm_endLog_sub_lt hl.1 hl.2.1))
    exact Prod.ext (congrArg Ψ (Prod.ext h1.1 rfl)) h1.2
  · have h1 := Prod.ext_iff.1 ((planeMotion_end k hj (endLog l - 4 * π)).trans
      (congrArg _ (planeMotion_start k hj (norm_endLog_sub_lt hl.1 hl.2.1))))
    exact Prod.ext (congrArg Ψ (Prod.ext h1.1 rfl)) h1.2

end FurtherProofs.PropertyP
