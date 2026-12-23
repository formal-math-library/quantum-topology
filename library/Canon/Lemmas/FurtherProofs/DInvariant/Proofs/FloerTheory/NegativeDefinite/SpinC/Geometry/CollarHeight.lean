import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarVelocity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.CollarFrame
import Mathlib.Tactic.Replace

/-!
# The height of the field on the ends

A collar with the bottom of another one leaves it with positive speed, so the field of a trace
model has heights of one sign in the frames of the collars of the ends.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.OrbitCollars.exists_pos_lowVector_eq`:
  the positive speed.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.OrbitCollars.inverse_collarFrame_lowVector`:
  the height. -/

open Set Filter Function Topology Manifold

open scoped Manifold ContDiff

open FurtherProofs.DInvariant.FloerAnalysis (IsPositiveFrame collarFrame collarFrame_apply
  bijective_collarFrame)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace OrbitCollars

variable (D : OrbitCollars X M N) {c : EuclideanHalfSpace 1 × M → X}
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
  (hbot : ∀ y, c (halfLineMk 0, y) = D.low (halfLineMk 0, y))

include hc hbot in
/-- **The lines leave another collar's bottom with positive speed.** -/
theorem exists_pos_lowVector_eq (hci : Injective c) (y : M) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ v : EuclideanSpace ℝ (Fin 3), D.lowVector (halfLineMk 0, y) 1 0 =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (halfLineMk 0, y)
        ((σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := by
  set q : EuclideanHalfSpace 1 × M := (halfLineMk 0, y)
  obtain ⟨⟨w, v⟩, hw⟩ := ((hc q).mfderivToContinuousLinearEquiv (by simp)).bijective.2
    (D.lowVector q 1 0)
  replace hw : mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c q (w, v) = D.lowVector q 1 0 := hw
  have hw' : w = (w 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    fin_cases i
    simp
  refine ⟨w 0, lt_of_le_of_ne ?_ fun h0 => ?_, v, by rw [← hw']; exact hw.symm⟩
  · -- the coordinate of `c` along the line is not negative
    have : Nonempty M := ⟨y⟩
    set r : X → EuclideanHalfSpace 1 × M := invFun c
    have hr : ∀ z, r (c z) = z := leftInverse_invFun hci
    have hrd : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) r (c q) :=
      ((Manifold.contMDiffOn_invFun_of_isOpenEmbedding
        (IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous hci
          hc.isLocalHomeomorph.isOpenMap) hc.contMDiff
        fun p => ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective).contMDiffAt
          (hc.isOpen_range.mem_nhds (mem_range_self q))).mdifferentiableAt (by simp)
    have hC : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q :=
      D.isLocalDiffeomorph_low.contMDiff.mdifferentiableAt (by simp)
    have hcq : c q = D.low q := hbot y
    let L := (Manifold.hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 3) (le_refl (0 : ℝ)) y)
    have hk : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun t => halfLineCoord (r (D.low (halfLineMk t, y))).1) (Ici 0) 0
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
            ((mfderiv (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) r (D.low q)).comp
              ((mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q).comp
                (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod 0)))))) := by
      refine ((Manifold.hasMFDerivAt_halfLineCoord _).comp_hasMFDerivWithinAt 0 ?_)
      exact (hasMFDerivAt_fst _).comp_hasMFDerivWithinAt 0
        ((hcq ▸ hrd).hasMFDerivAt.comp_hasMFDerivWithinAt 0
          (hC.hasMFDerivAt.comp_hasMFDerivWithinAt 0 L))
    have h1 := mfderiv_comp q hrd (hc.contMDiff.mdifferentiableAt (by simp))
    rw [show r ∘ c = id from funext hr, mfderiv_id, hcq] at h1
    have e : mfderiv (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) r (D.low q) (D.lowVector q 1 0) = (w, v) := by
      rw [← hw]
      exact (DFunLike.congr_fun h1 (w, v)).symm
    have hval : HasDerivWithinAt (fun t => halfLineCoord (r (D.low (halfLineMk t, y))).1) (w 0)
        (Ici 0) 0 := by
      refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 ((hk.hasFDerivWithinAt).congr_fderiv
        (ContinuousLinearMap.ext_ring ((Eq.trans ?_ (one_smul ℝ (w 0)).symm).trans rfl)))
      show (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (Prod.fst (mfderiv (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) r (D.low q)
          (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q
            ((((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
                (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))) 1)))) = w 0
      rw [show (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
            (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))) 1 =
          ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) from
        rfl]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => u.1 0) e
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 hval).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from
        fun t ht => ⟨mem_Ici.2 (le_of_lt (mem_Ioi.1 ht)), ne_of_gt (mem_Ioi.1 ht)⟩))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, show halfLineCoord (r (D.low (halfLineMk 0, y))).1 = 0 by
      rw [← hbot, hr]; exact halfLineCoord_mk_of_nonneg le_rfl, sub_zero, sub_zero]
    exact div_nonneg (halfLineCoord_nonneg _) ht.le
  · -- a line along the bottom would be a second line of the collar
    have hb : ∀ {C : EuclideanHalfSpace 1 × M → X}
        (_ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C),
        mfderiv (𝓡 3) (𝓡∂ 4) (fun z => C (halfLineMk 0, z)) y v =
          mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) C q ((0 : EuclideanSpace ℝ (Fin 1)), v) :=
      fun {C} hC => DFunLike.congr_fun ((hC.contMDiff.mdifferentiableAt (x := q)
        (by simp)).hasMFDerivAt.comp y
          ((hasMFDerivAt_const (halfLineMk 0) y).prodMk (hasMFDerivAt_id y))).mfderiv v
    obtain rfl : w = 0 := by rw [hw', ← h0, zero_smul]
    have e : (fun z => c (halfLineMk 0, z)) = fun z => D.low (halfLineMk 0, z) := funext hbot
    have e' := congrArg (fun f : M → X => (mfderiv (𝓡 3) (𝓡∂ 4) f y v : EuclideanSpace ℝ (Fin 4))) e
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => u.1 0)
      ((D.bijective_mfderiv_low q).1
        ((hb D.isLocalDiffeomorph_low).symm.trans (e'.symm.trans ((hb hc).trans hw))))
    simp at h

include hc hbot in
/-- **The height of the field in the frame of another collar.** -/
theorem inverse_collarFrame_lowVector {σ : ℝ} (hσ : σ ≠ 0) (hci : Injective c)
    {oM : Manifold.Orientation (𝓡 3) M}
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame oM e) (y : M) :
    0 < σ * ((collarFrame σ c e (halfLineMk 0, y)).inverse
      (D.lowVector (halfLineMk 0, y) 1 0 : TangentSpace (𝓡∂ 4) (c (halfLineMk 0, y)))).2 := by
  obtain ⟨τ, hτ, v, hv⟩ := D.exists_pos_lowVector_eq hc hbot hci y
  obtain ⟨x, hx⟩ := (he.bijective y).2 v
  have hbij := bijective_collarFrame he hσ hc (halfLineMk 0, y)
  have e1 : collarFrame σ c e (halfLineMk 0, y) (x, τ / σ) =
      (D.lowVector (halfLineMk 0, y) 1 0 : TangentSpace (𝓡∂ 4) (c (halfLineMk 0, y))) := by
    rw [collarFrame_apply, hv, smul_smul, div_mul_cancel₀ τ hσ, hx]
  have : T2Space (TangentSpace (𝓡∂ 4) (c (halfLineMk 0, y))) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  have hinv : (collarFrame σ c e (halfLineMk 0, y)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (collarFrame σ c e (halfLineMk 0, y)).toLinearMap
      hbij).toContinuousLinearEquiv, rfl⟩
  rw [← e1, hinv.inverse_apply_self]
  field_simp
  exact hτ

end OrbitCollars

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
