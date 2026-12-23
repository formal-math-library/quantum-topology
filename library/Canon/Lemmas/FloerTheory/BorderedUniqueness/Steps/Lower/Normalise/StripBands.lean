/-
Neck bands in the strips of neck bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Bands in the strips of neck bands

Bands with the middle circles of neck bands and inside their strips are neck bands when those of
the arcs still cross the neck at the angles `0` and `π`.  Band coordinates with the angle moved or
either coordinate reversed are band coordinates, positive when both or none of them are reversed.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isNeckBands_of_strips`: the neck bands.
* `FloerTheory.BorderedUniqueness.Lower.isBand_reparam`: moved and reversed coordinates.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {K : Set (GluedSurface L H)}
  {G G' : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- **Bands in the strips** with the same middle circles and crossings are neck bands. -/
theorem isNeckBands_of_strips (hG : IsNeckBands L H K G) (hband : ∀ k, IsBand (G' k))
    (hstrip : ∀ k (p : ℝ × ℝ), |p.2| < 1 → ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G' k p = G k q)
    (hcore : ∀ k, (range fun t => G' k (t, 0)) = range fun t => G k (t, 0))
    (harc : ∀ l, (∃ q, W.reverse.matching q = l ∧
        G' (arcPlace L H l) (0, 0) = neckPoint L H q (1 / 4) ∧
        G' (arcPlace L H l) (π, 0) = neckPoint L H (W.reverse.partner q) (1 / 4)) ∧
      (∀ u ∈ Ioo 0 π, G' (arcPlace L H l) (u, 0) ∈ leftPart L H) ∧
      ∀ u ∈ Ioo π (2 * π), G' (arcPlace L H l) (u, 0) ∈ rightPart L H) :
    IsNeckBands L H K G' := by
  refine ⟨⟨hband, fun i k p q hp hq he => ?_, fun k p hp => ?_⟩,
    fun k => (hcore k).trans (hG.core k), fun l => (harc l).1, fun l => (harc l).2.1,
    fun l => (harc l).2.2⟩
  · obtain ⟨p', hp', hpe⟩ := hstrip i p hp
    obtain ⟨q', hq', hqe⟩ := hstrip k q hq
    exact hG.bands.eq_of_apply_eq i k p' q' hp' hq' (hpe.symm.trans (he.trans hqe))
  · obtain ⟨p', hp', hpe⟩ := hstrip k p hp
    exact hpe ▸ hG.bands.notMem k p' hp'

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {B : ℝ × ℝ → S}
  {e e' : ℝ}

omit [RiemannSurface S] in
/-- **Moved and reversed coordinates** are band coordinates. -/
theorem isBand_reparam (hB : IsBand B) (c : ℝ) (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) :
    IsBand fun p : ℝ × ℝ => B (c + e * p.1, e' * p.2) := by
  have hne : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hne' : e' ≠ 0 := by rcases he' with rfl | rfl <;> norm_num
  have hlt : ∀ {p : ℝ × ℝ}, |p.2| < 1 → |e' * p.2| < 1 := fun {p} hp => by
    rcases he' with rfl | rfl <;> simpa using hp
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (c + e * p.1, e' * p.2)
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨hB.contMDiff.comp hA.contMDiff, fun u t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rcases he with rfl | rfl
    · rw [show c + 1 * (u + 2 * π) = c + 1 * u + 2 * π by ring, hB.periodic]
    · rw [show c + -1 * (u + 2 * π) = c + -1 * u + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      exact hB.periodic_int _ _ _
  · set T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 e hne)).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 e' hne'))
    have hd : HasFDerivAt A (T : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
      refine ((T.hasFDerivAt (x := p)).const_add ((c, 0) : ℝ × ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => ?_)
      simp [A, T, mul_comm]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
        (by rw [mfderiv_eq_fderiv, hd.fderiv]; exact T.bijective))
      (hB.isLocalDiffeomorphAt (A p) (hlt hp))
  · obtain ⟨h2, n, hn⟩ := hB.injective _ _ (hlt hp) (hlt hq) h
    refine ⟨mul_left_cancel₀ hne' h2, ?_⟩
    rcases he with rfl | rfl
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

/-- They are positive when both or none of the coordinates are reversed. -/
theorem isPositiveAt_reparam (hB : IsBand B) (hpos : IsPositiveAt B 0) (c : ℝ) (h : 0 < e * e') :
    IsPositiveAt (fun p : ℝ × ℝ => B (c + e * p.1, e' * p.2)) 0 := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (c + e * p.1, e' * p.2))
      ((e • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    ((hasFDerivAt_fst.const_mul e).const_add c).prodMk (hasFDerivAt_snd.const_mul e')
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (c + e * p.1, e' * p.2)
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (B (φ (0, 0))) (B r)
  have hD : HasFDerivAt Γ (fderiv ℝ Γ (φ (0, 0))) (φ (0, 0)) :=
    ((HS.contDiffAt_chart_band hB (mem_chart_source ℂ _)).differentiableAt one_ne_zero).hasFDerivAt
  show 0 < signedArea (fderiv ℝ (Γ ∘ φ) (0, 0) (1, 0)) (fderiv ℝ (Γ ∘ φ) (0, 0) (0, 1))
  rw [(hD.comp _ hd).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map _ (((e • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0))]
  exact mul_pos (by simpa using h) (hB.bandArea_pos hpos (p := φ (0, 0)) (by simp [φ]))

omit [RiemannSurface S] in
/-- Band coordinates with the angle moved. -/
theorem isBand_angle_add (hB : IsBand B) (c : ℝ) : IsBand fun p : ℝ × ℝ => B (p.1 + c, p.2) := by
  simpa [add_comm] using isBand_reparam hB c (e := 1) (e' := 1) (.inl rfl) (.inl rfl)

end FloerTheory.BorderedUniqueness.Lower

end
