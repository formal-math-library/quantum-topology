/-
A ring round a banded point, as a skein of the thickened surface.
-/
import Canon.Lemmas.FurtherNotions.MarkedPoints.PointClass
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointMap
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue

/-!
# The operator of a ring round a banded point

The vertical band over a circle round one interval of a surface with banded points acts on the
vector space of this surface by the scalar of the colour.

## Main results

* `FurtherNotions.PointAction.exists_ring`
-/

noncomputable section

open BordismB Function Metric Set
open Skein (FramedLink SkeinModule)
open WRT (BandedPoints PointFilling PointStateSpace)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

section Disc

variable {S : ClosedOrientedManifold 2} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- An ellipse in a plane, wide in the direction of the first axis. -/
def ellipse (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[12 * z.re, -(3 / 2 * z.im)]

/-- The ellipse is smooth. -/
theorem contDiff_ellipse : ContDiff ℝ ∞ ellipse := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const.mul Complex.reCLM.contDiff,
    (contDiff_const.mul Complex.imCLM.contDiff).neg]

/-- The ellipse has no double points. -/
theorem injective_ellipse : Injective ellipse := fun z w h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  simp only [ellipse, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Complex.ext (by linarith) (by linarith)

/-- The closed band round a banded point is the vertical band over the boundary of the ellipse. -/
theorem bandSet_ringBand {g : ℝ → ℝ} (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) :
    Skein.bandSet (ringBand (ringChart e g) (2 / 11)) =
      QuantumAction.squeeze S '' (((e ∘ ellipse) '' sphere 0 1) ×ˢ Icc (-1) 1) := by
  have hb : ∀ (j : Fin 1) (s w : ℝ), |w| ≤ 1 → ringBand (ringChart e g) (2 / 11) j (s, w) =
      QuantumAction.squeeze S (e (ellipse (Skein.CircleBand.curve s)), -w) := by
    intro j s w hw
    have h1 : g (0 + 2 / 11 * w) = 7 / 2 + w := by
      rw [hgl _ (by rw [zero_add, abs_mul, abs_of_pos (by norm_num)]; linarith)]
      ring
    have h2 : Skein.CircleBand.curve s =
        ⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ := by
      rw [Skein.CircleBand.curve]
      exact Complex.ext (by simp [Complex.exp_re]) (by simp [Complex.exp_im])
    show QuantumAction.squeeze S (e !₂[(3 + 24 * (3 / 4 * Real.cos (2 * Real.pi * s)) - 3) /
      (3 / 2), 1 / 2 + 2 * -(3 / 4 * Real.sin (2 * Real.pi * s)) - 1 / 2],
        7 / 2 - g (0 + 2 / 11 * w)) = _
    rw [h1, h2]
    congr 2
    · congr 2
      ext k
      fin_cases k <;> simp <;> ring
    · ring
  ext x
  constructor
  · rintro ⟨j, s, w, hw, rfl⟩
    rw [hb j s w hw]
    refine mem_image_of_mem _ ⟨⟨_, ?_, rfl⟩, abs_le.1 (by rwa [abs_neg])⟩
    rw [mem_sphere_zero_iff_norm, Skein.CircleBand.norm_curve]
  · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Skein.CircleBand.range_curve.ge (mem_sphere_zero_iff_norm.1 hz)
    have hw' : |-w| ≤ 1 := by
      rw [abs_neg]
      exact abs_le.2 hw
    exact ⟨0, s, -w, hw', (hb 0 s (-w) hw').trans (by rw [neg_neg]; rfl)⟩

end Disc

variable {S : ExtendedSurface} {p : ℕ} {A : ℂˣ}

/-- **A ring round a banded point.**  The vertical band over a circle round one interval of a
surface with banded points acts by the scalar of the colour. -/
theorem exists_ring (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (P : BandedPoints S) (i : Fin P.count)
    (hi : P.colour i ≤ 1 ∨ (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0) :
    ∃ (e : ℂ → S.surface.carrier)
      (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)),
      MarkedPoints.IsPointDisc (markedPoints P) (P.interval i 0) e ∧
      QuantumRep.shadow K = (e '' sphere 0 1) ×ˢ Icc (-1) 1 ∧
      pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A K) =
        QuantumRep.peripheralValue (A : ℂ) (P.colour i) • 1 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨E, hEl, hEi, hEd, hEo, hE⟩ := exists_intervalCharts P
  obtain ⟨θ, hθ, hθτ⟩ := exists_spotLevels
  obtain ⟨g, hg, hg', hgl, hgb⟩ := exists_ringHeight
  have hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i) := fun i => (hEl i).contMDiff
  have hmem : ∀ z j, ∀ t ∈ Icc (-1 : ℝ) 1, E i (ellipse z) = P.interval j t →
      i = j ∧ ellipse z = !₂[t, 0] := fun z j t ht h => by
    rw [← hE j t ht] at h
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) (mem_range_self (ellipse z)) (h ▸ mem_range_self _)
    exact ⟨rfl, hEi i h⟩
  have h0 : E i (ellipse 0) = P.interval i 0 := by
    rw [← hE i 0 (by norm_num)]
    simp [ellipse]
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (E i ∘ ellipse ∘ Skein.CircleBand.curve) t ≠ 0 := by
    intro t h
    have hs := (contDiff_ellipse.comp Skein.CircleBand.contDiff_curve).contMDiff
    rw [mfderiv_comp t ((hEs i).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at h
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (ellipse ∘ Skein.CircleBand.curve) t = 0 :=
      ContinuousLinearMap.ext fun v => (hEo i _).bijective_mfderiv.injective
        ((DFunLike.congr_fun h v).trans (map_zero _).symm)
    have hρ : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (⟨x 0 / 12, -(x 1 / (3 / 2))⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        (((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.div_const _).prodMk
          ((EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.div_const _).neg)
    refine Skein.CircleBand.mfderiv_curve_ne_zero t ?_
    have h2 : Skein.CircleBand.curve = (fun x : EuclideanSpace ℝ (Fin 2) =>
        (⟨x 0 / 12, -(x 1 / (3 / 2))⟩ : ℂ)) ∘ ellipse ∘ Skein.CircleBand.curve := by
      funext t
      exact Complex.ext (by simp [ellipse]) (by simp [ellipse]; ring)
    rw [h2, mfderiv_comp t (hρ.contMDiff.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), h1]
    exact ContinuousLinearMap.comp_zero _
  have hoff : ∀ t, (E i ∘ ellipse ∘ Skein.CircleBand.curve) t ∈
      QuantumRep.punctured (intervalSet P) := fun t h => by
    rw [(isClosed_intervalSet P).closure_eq] at h
    obtain ⟨j, s, hs, h⟩ := (mem_intervalSet P).1 h
    obtain ⟨-, h⟩ := hmem _ j s hs h.symm
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [ellipse, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2 := Complex.sq_norm (Skein.CircleBand.curve t)
    rw [Skein.CircleBand.norm_curve, Complex.normSq_apply] at h2
    nlinarith [hs.1, hs.2]
  obtain ⟨K, hK⟩ := QuantumRep.exists_framedLink_shadow_eq_prod_Icc (P := intervalSet P)
    (γ := E i ∘ ellipse ∘ Skein.CircleBand.curve)
    ((hEs i).comp (contDiff_ellipse.comp Skein.CircleBand.contDiff_curve).contMDiff)
    (fun t => congrArg (E i ∘ ellipse) (Skein.CircleBand.periodic_curve t)) himm
    (fun t t' h => Skein.CircleBand.curve_eq_imp (injective_ellipse (hEi i h)))
    (fun t => BoundarylessManifold.isInteriorPoint) hoff (show (-1 : ℝ) < 1 by norm_num)
  have hK' : QuantumRep.shadow K = ((E i ∘ ellipse) '' sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [hK, ← comp_assoc, range_comp, Skein.CircleBand.range_curve]
    congr 2
    ext z
    exact mem_sphere_zero_iff_norm.symm
  refine ⟨E i ∘ ellipse, K, ⟨((hEs i).continuous.comp contDiff_ellipse.continuous).continuousOn,
    ((hEi i).comp injective_ellipse).injOn, h0, ?_⟩, hK', ?_⟩
  · rw [(isClosed_markedPoints P).closure_eq]
    refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, mem_closedBall_self zero_le_one, h0⟩, i, rfl⟩)
    rintro _ ⟨⟨z, -, rfl⟩, j, h⟩
    obtain ⟨rfl, -⟩ := hmem z j 0 (by norm_num) h.symm
    exact h.symm
  · rw [pointMap_mk]
    refine PointStateSpace.hom_ext fun F => ?_
    obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
    have hset := image_union_union j₂ (offSqueeze P '' K) hjT
    rw [pointOperator_mk hp hA hj K (isTangle_collar hj hjc K) hset,
      mk_ring_eq hp hA' hθ hθτ hEs hEi hEo hEd hE hg hg' hgl hgb i hi
        (isTangle_collar hj hjc K) hj (by
          rw [hset, bandSet_ringBand hgl, ← hK', QuantumRep.shadow, image_image]
          rfl)]
    rw [LinearMap.smul_apply, Module.End.one_apply]
    congr 1
    rw [Canon.Skein.Encircling.loopEigen, QuantumRep.peripheralValue, Units.val_inv_eq_inv_val]
    ring

end FurtherNotions.PointAction

end
