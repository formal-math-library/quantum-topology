/-
Smooth families of paths of pairs are smooth maps to the completions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Extension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth families in the completions

A linear map on the smooth paths of pairs which takes smooth families of paths to continuous
functions of the parameters, for example one that is bounded for an `L²_k` norm, takes them to
smooth functions, and derivatives in the parameters to derivatives.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsContinuousOnFamilies ι`: smooth families are continuous.

## Main results

* `FurtherProofs.MonopoleKnot.hasDerivAt_apply_family`: the derivative.
* `FurtherProofs.MonopoleKnot.contDiff_apply_family`: families with several parameters.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

universe u

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : smoothPaths Y →ₗ[ℝ] H}

/-- The derivative at zero of a function with a continuous difference quotient. -/
private theorem hasDerivAt_of_eq_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} (hg : Continuous g) (h : ∀ s, f s = f 0 + s • g s) : HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [zero_add, h s, add_sub_cancel_left, inv_smul_smul₀ hs]

/-- A function with derivatives along all lines which are linear in the direction and continuous in
the point is differentiable. -/
private theorem hasFDerivAt_of_hasDerivAt_line [FiniteDimensional ℝ P] {f : P → H}
    {L : P → P →L[ℝ] H} (hL : ∀ v, Continuous fun p => L p v)
    (h : ∀ p v, HasDerivAt (fun s : ℝ => f (p + s • v)) (L p v) 0) (p : P) :
    HasFDerivAt f (L p) p := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.1 (continuous_clm_apply.2 hL) p ε hε
  filter_upwards [Metric.ball_mem_nhds p hδ] with y hy
  obtain ⟨v, rfl⟩ : ∃ v, y = p + v := ⟨y - p, (add_sub_cancel _ _).symm⟩
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (p + s • v)) (L (p + t • v) v) t :=
    hasDerivAt_add_smul (φ' := fun p => L p v) fun p => h p v
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => f (p + s • v) - s • L p v) (C := ε * ‖v‖)
    (fun s _ => ((hl s).sub ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt) fun s hs => by
      rw [one_smul, ← sub_apply]
      refine (L (p + s • v) - L p).le_of_opNorm_le ?_ v
      rw [← dist_eq_norm]
      refine (hb _ ?_).le
      rw [mem_ball_iff_norm, add_sub_cancel_left] at hy
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt hy
  simpa [sub_right_comm] using h1

/-- The linear map takes smooth families of paths to continuous functions of the parameters. -/
def IsContinuousOnFamilies (ι : smoothPaths Y →ₗ[ℝ] H) : Prop :=
  ∀ (n : ℕ) (w : (Fin n → ℝ) → smoothPaths Y),
    IsSmoothFamily (fun p : (Fin n → ℝ) × ℝ => (w p.1).1 p.2) → Continuous fun p => ι (w p)

/-- The parameters may run in every space of finite dimension. -/
theorem IsContinuousOnFamilies.continuous [FiniteDimensional ℝ P] (hι : IsContinuousOnFamilies ι)
    {w : P → smoothPaths Y} (hw : IsSmoothFamily fun p : P × ℝ => (w p.1).1 p.2) :
    Continuous fun p => ι (w p) := by
  have L := (Module.finBasis ℝ P).equivFunL
  have h := (hι _ (fun p => w (L.symm p)) (isSmoothFamily_comp hw
    ((L.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))).comp L.continuous
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h

/-- Linear maps which are bounded for a size of paths that is continuous along smooth families. -/
theorem isContinuousOnFamilies_of_le {N : (ℝ → MonopoleFloer.Field Y) → ℝ} (h0 : N 0 = 0)
    (hN : ∀ (n : ℕ) (w : (Fin n → ℝ) → ℝ → MonopoleFloer.Field Y),
      IsSmoothFamily (fun p : (Fin n → ℝ) × ℝ => w p.1 p.2) → Continuous fun p => N (w p))
    (hι : ∀ z, ‖ι z‖ ≤ N z.1) : IsContinuousOnFamilies ι := fun n w hw => by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have h1 : IsSmoothFamily fun p : (Fin n → ℝ) × ℝ => (w p.1 - w p₀).1 p.2 := by
    have h := isSmoothFamily_add hw (isSmoothFamily_smul (isSmoothFamily_comp (w p₀).2 contDiff_snd)
      (contDiff_const (c := (-1 : ℝ)) (n := ∞) (E := (Fin n → ℝ) × ℝ)))
    simpa [sub_eq_add_neg] using h
  have h2 := (hN n (fun p => (w p - w p₀).1) h1).tendsto p₀
  simp only [sub_self, ZeroMemClass.coe_zero, h0] at h2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p => by rw [← map_sub]; exact hι _) h2

variable [IsManifold (𝓡 3) ∞ Y]

/-- **The derivative in the parameter** of a smooth family of paths. -/
theorem hasDerivAt_apply_family (hι : IsContinuousOnFamilies ι) {w : ℝ → smoothPaths Y}
    (hw : IsSmoothFamily fun p : ℝ × ℝ => (w p.1).1 p.2) {w' : smoothPaths Y}
    (hw' : ∀ t, w'.1 t = (fun y => deriv (fun s => ((w s).1 t).1 y) 0,
      fun y => deriv (fun s => ((w s).1 t).2 y) 0)) : HasDerivAt (fun s => ι (w s)) (ι w') 0 := by
  have ha : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × (ℝ × Y) => ((p.1, p.2.1), p.2.2) :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hb : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      fun p : (ℝ × ℝ) × Y => (p.1.1, (p.1.2, p.2)) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨g, hg, hgw⟩ := exists_quotient (hw.1.comp ha)
  obtain ⟨g', hg', hgw'⟩ := exists_quotient (hw.2.comp ha)
  have hc : ∀ s : ℝ, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      fun p : ℝ × Y => (s, p) := fun s => contMDiff_const.prodMk contMDiff_id
  let v : ℝ → smoothPaths Y := fun s => ⟨fun t => (fun y => g (s, (t, y)), fun y => g' (s, (t, y))),
    hg.comp (hc s), hg'.comp (hc s)⟩
  have hv : Continuous fun s => ι (v s) := hι.continuous ⟨hg.comp hb, hg'.comp hb⟩
  have hwv : ∀ s, w s = w 0 + s • v s := fun s => Subtype.ext (funext fun t =>
    Prod.ext (funext fun y => hgw s (t, y)) (funext fun y => hgw' s (t, y)))
  have hl : ∀ p : ℝ × Y, Continuous fun s : ℝ => (s, p) := Continuous.prodMk_left
  have hw0 : w' = v 0 := Subtype.ext (funext fun t => (hw' t).trans (Prod.ext
    (funext fun y => (hasDerivAt_of_eq_add_smul (hg.continuous.comp (hl (t, y)))
      fun s => hgw s (t, y)).deriv)
    (funext fun y => (hasDerivAt_of_eq_add_smul (hg'.continuous.comp (hl (t, y)))
      fun s => hgw' s (t, y)).deriv)))
  rw [hw0]
  exact hasDerivAt_of_eq_add_smul hv fun s => by rw [hwv s, map_add, map_smul]

/-- **Smooth families of paths** with several parameters are smooth functions. -/
theorem contDiff_apply_family [FiniteDimensional ℝ P] (hι : IsContinuousOnFamilies ι)
    {w : P → smoothPaths Y} (hw : IsSmoothFamily fun p : P × ℝ => (w p.1).1 p.2) :
    ContDiff ℝ ∞ fun p => ι (w p) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing w with
  | zero => exact contDiff_zero.2 (hι.continuous hw)
  | succ m ih =>
    -- the derivatives in the parameter
    have hd := fun v : P => isSmoothFamily_lineDeriv hw (v, 0)
    let A : P × ℝ → Y → P × ℝ →L[ℝ] Fin 3 → ℝ := fun p y =>
      fderiv ℝ (fun r : P × ℝ => ((w r.1).1 r.2).1 y) p
    let B : P × ℝ → Y → P × ℝ →L[ℝ] ℍ[ℝ] := fun p y =>
      fderiv ℝ (fun r : P × ℝ => ((w r.1).1 r.2).2 y) p
    let d : P → P → smoothPaths Y := fun p v =>
      ⟨fun t => (fun y => A (p, t) y (v, 0), fun y => B (p, t) y (v, 0)), isSmoothFamily_comp (hd v)
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (p, t))⟩
    let L : P → P →L[ℝ] H := fun p => LinearMap.toContinuousLinearMap
      { toFun := fun v => ι (d p v)
        map_add' := fun v v' => by
          have h : ((v + v', 0) : P × ℝ) = (v, 0) + (v', 0) := by simp
          rw [← map_add]
          exact congrArg ι (Subtype.ext (funext fun t => Prod.ext
            (funext fun y => (congrArg (A (p, t) y) h).trans ((A (p, t) y).map_add _ _))
            (funext fun y => (congrArg (B (p, t) y) h).trans ((B (p, t) y).map_add _ _))))
        map_smul' := fun c v => by
          have h : ((c • v, 0) : P × ℝ) = c • (v, 0) := by simp
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg ι (Subtype.ext (funext fun t => Prod.ext
            (funext fun y => (congrArg (A (p, t) y) h).trans ((A (p, t) y).map_smul _ _))
            (funext fun y => (congrArg (B (p, t) y) h).trans ((B (p, t) y).map_smul _ _)))) }
    have hL : ∀ p, HasFDerivAt (fun p => ι (w p)) (L p) p := by
      refine hasFDerivAt_of_hasDerivAt_line (fun v => hι.continuous (hd v))
        fun p v => hasDerivAt_apply_family hι (isSmoothFamily_comp hw
          ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd))
            fun t => ?_
      have hl : HasDerivAt (fun s : ℝ => (p + s • v, t)) (v, (0 : ℝ)) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk (hasDerivAt_const 0 t)
        rwa [one_smul] at h
      have hl' : (p, t) = (fun s : ℝ => (p + s • v, t)) 0 := by simp
      have hc := fun y => contDiff_of_isSmoothFamily hw y
      exact Prod.ext
        (funext fun y => (HasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hc y).1.differentiable (by simp) (p, t)).hasFDerivAt hl hl').deriv.symm)
        (funext fun y => (HasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hc y).2.differentiable (by simp) (p, t)).hasFDerivAt hl hl').deriv.symm)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun p => (hL p).differentiableAt,
      fun h => absurd h (by simp), fun v => ?_⟩
    simp only [(hL _).fderiv]
    exact ih (hd v)

/-- Linear maps which are bounded for a Sobolev norm on `[0, 1] × Y`. -/
theorem isContinuousOnFamilies_of_pathNormNat_le [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {C : ℝ} {k : ℕ}
    (hι : ∀ z, ‖ι z‖ ≤ C * pathNormNat e k z.1) : IsContinuousOnFamilies ι := by
  refine isContinuousOnFamilies_of_le (N := fun z => C * pathNormNat e k z) ?_
    (fun n w hw => continuous_const.mul (continuous_pathNormNat he hw k)) hι
  have h := pathNormNat_smul he k (w := 0) (smoothPaths Y).zero_mem 0
  simp only [smul_zero, abs_zero, zero_mul] at h
  rw [h, mul_zero]

end FurtherProofs.MonopoleKnot
