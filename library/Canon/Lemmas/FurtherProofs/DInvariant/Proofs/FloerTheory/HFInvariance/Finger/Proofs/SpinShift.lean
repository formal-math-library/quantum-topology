import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageSteps

/-!
# The class of the generators along a finger

Two opposite waves `±k sin` in a band are the core and the wave of height one quarter in the band
sheared along the first and scaled by `8 k`, with the same top crossings.  So triangles through the
top crossings of opposite small waves keep the `Spinᶜ` class of the generators, as those of a
short step do (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 8.3 and Theorem 7.3).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Finger.mem_spinTuples_iff_of_waves`: triangles between
  opposite waves keep the class.
-/

open Set Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Canon FloerAnalysis
  FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV

open FloerAnalysis.Isotopy (IsBand IsBandFamily IsDiagramFamily IsPositiveAt bandCurve wave waveArg
  topAngle topPoint)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Finger

open FurtherProofs.DInvariant

section Band

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S} {k : ℝ}

/-- The band sheared along a wave and scaled by a negative factor has the other orientation. -/
private theorem isPositiveAt_shear (hG : IsBand G) (hk : k ≠ 0) :
    IsPositiveAt (fun p : ℝ × ℝ => G (p.1, -k * Real.sin p.1 + 8 * k * p.2)) 0 ↔
      (IsPositiveAt G 0 ↔ 0 < k) := by
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G ((0 : ℝ), (0 : ℝ))) (G r)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-k) • ContinuousLinearMap.fst ℝ ℝ ℝ + (8 * k) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : HasFDerivAt (fun p : ℝ × ℝ => (p.1, -k * Real.sin p.1 + 8 * k * p.2)) L (0, 0) := by
    refine hasFDerivAt_fst.prodMk ?_
    have h := ((Real.hasDerivAt_sin ((0 : ℝ), (0 : ℝ)).1).const_mul (-k)).comp_hasFDerivAt
      ((0 : ℝ), (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ))))
    rw [show ((0 : ℝ), (0 : ℝ)).1 = 0 from rfl, Real.cos_zero, mul_one] at h
    exact h.add (hasFDerivAt_snd.const_mul (8 * k))
  have hd : DifferentiableAt ℝ Γ (0, 0) :=
    (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (0, 0)))).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => Γ (r.1, -k * Real.sin r.1 + 8 * k * r.2))
      ((fderiv ℝ Γ (0, 0)).comp L) (0, 0) := by
    refine HasFDerivAt.comp (g := Γ) (0, 0) ?_ he
    simpa using hd.hasFDerivAt
  have hval : HS.bandArea (fun p : ℝ × ℝ => G (p.1, -k * Real.sin p.1 + 8 * k * p.2))
      (G (0, -k * Real.sin 0 + 8 * k * 0)) (0, 0) = 8 * k * HS.bandArea G (G (0, 0)) (0, 0) := by
    rw [show -k * Real.sin 0 + 8 * k * 0 = 0 by simp, HS.bandArea]
    show signedArea (fderiv ℝ (fun r => Γ (r.1, -k * Real.sin r.1 + 8 * k * r.2)) (0, 0) (1, 0))
      (fderiv ℝ (fun r => Γ (r.1, -k * Real.sin r.1 + 8 * k * r.2)) (0, 0) (0, 1)) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      FloerAnalysis.Isotopy.signedArea_map]
    simp [L, HS.bandArea, Γ]
  have hne : HS.bandArea G (G (0, 0)) (0, 0) ≠ 0 := by
    obtain ⟨δ, hδ, hbox⟩ := HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := 0) (by simp)
    exact left_ne_zero_of_mul (hbox (0, 0) (by simp [hδ.1.le]) (by simp [hδ.1.le])).2.2.ne'
  rw [IsPositiveAt, IsPositiveAt, hval, mul_pos_iff]
  rcases hk.lt_or_gt with h | h <;> rcases hne.lt_or_gt with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt, mul_neg_iff]

/-- Both descriptions give one top crossing. -/
private theorem topPoint_shear {n : Type*} {G : n → ℝ × ℝ → S} {K : Set S}
    (hG : IsBandFamily K G) (hk : k ≠ 0) (i : n) :
    topPoint (fun i (p : ℝ × ℝ) => G i (p.1, -k * Real.sin p.1 + 8 * k * p.2)) 0
        ((1 / 4 : ℝ), (0 : ℝ)) i = topPoint G (-k, 0) (k, 0) i := by
  have hq : waveArg 0 ((1 / 4 : ℝ), (0 : ℝ)) = 0 := FloerAnalysis.Isotopy.waveArg_zero_sine
    (by norm_num)
  have hp := isPositiveAt_shear (hG.isBand i) hk
  have hper : ∀ y, G i (π + π, y) = G i (0, y) := fun y => by
    rw [show π + π = 0 + 2 * π by ring, (hG.isBand i).periodic]
  rcases hk.lt_or_gt with h | h
  · have hv : waveArg ((-k, 0) : ℝ × ℝ) (k, 0) = π := by
      rw [waveArg, Complex.arg_eq_pi_iff]
      simpa using (show k + k < 0 by linarith)
    simp only [topPoint, topAngle, hq, hv, wave]
    by_cases hpos : IsPositiveAt (G i) 0
    · rw [if_neg (fun e => h.not_gt ((hp.1 e).1 hpos)), if_pos hpos]
      simp
    · rw [if_pos (hp.2 (iff_of_false hpos h.not_gt)), if_neg hpos]
      simp [hper]
  · have hv : waveArg ((-k, 0) : ℝ × ℝ) (k, 0) = 0 := by
      rw [waveArg, Complex.arg_eq_zero_iff]
      simpa using (show 0 ≤ k + k by linarith)
    simp only [topPoint, topAngle, hq, hv, wave]
    by_cases hpos : IsPositiveAt (G i) 0
    · rw [if_pos (hp.2 (iff_of_true hpos h)), if_pos hpos]
      simp
    · rw [if_neg (fun e => hpos ((hp.1 e).2 h)), if_neg hpos]
      simp

end Band

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a : Fin A.diagram.d → Circle → A.diagram.Surface} {K : Set A.diagram.Surface}
  {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface} {k : ℝ}

/-- **Triangles between opposite waves keep the class.**  In bands off the basepoint whose cores
meet `a` away from the zeros of the sine, a triangle class through the top crossings from a tuple
of `a` and the wave `-k sin` to one of `a` and `k sin` keeps the class; `k` of either sign. -/
theorem mem_spinTuples_iff_of_waves (hA : IsSide A.side) (hG : IsBandFamily K G)
    (hw : range A.diagram.w ⊆ K) (hk : k ≠ 0) (hk1 : 9 * |k| < 1)
    (ha : IsDiagramFamily A.diagram a) (hX : IsDiagramFamily A.diagram (bandCurve G (-k, 0)))
    (hY : IsDiagramFamily A.diagram (bandCurve G (k, 0)))
    (hx : Crosses a (bandCurve G (-k, 0))) (hx' : Crosses a (bandCurve G (k, 0)))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ Manifold3.circleSet a)
    {x y : SymmetricProductSpace A.diagram.Surface A.diagram.d}
    (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G (-k, 0)))
    (hym : y ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G (k, 0)))
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G (-k, 0)))
      (torus (range ∘ bandCurve G (k, 0))) x
      (SymmetricProductSpace.mk (topPoint G (-k, 0) (k, 0))) y)) :
    x ∈ A.spinTuples s a (bandCurve G (-k, 0)) ↔ y ∈ A.spinTuples s a (bandCurve G (k, 0)) := by
  set G' : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface :=
    fun i p => G i (p.1, -k * Real.sin p.1 + 8 * k * p.2) with hG'
  have hbd : ∀ u y : ℝ, |y| < 1 → |-k * Real.sin u + 8 * k * y| < 1 := fun u y hy => by
    refine (abs_add_le _ _).trans_lt ?_
    have h₁ : |-k * Real.sin u| ≤ |k| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one u)
    have h₂ : |8 * k * y| ≤ 8 * |k| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact mul_le_of_le_one_right (by positivity) hy.le
    linarith
  have hG'K : IsBandFamily K G' := FarFloer.Signs.isBandFamily_shear hG
    (f := fun _ u => -k * Real.sin u) (g := fun _ _ => 8 * k)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ u => by simp) (fun _ u => rfl) (fun _ _ => by simpa using hk) fun _ u y => hbd u y
  have hoff' : ∀ i t, Real.sin t = 0 → G' i (t, 0) ∉ Manifold3.circleSet a := fun i t ht => by
    simpa [hG', ht] using hoff i t ht
  refine Stage.respectsSteps_spinTuples hA ha hX hY hx hx' G'
    ⟨hG'K.isBand, hG'K.eq_of_apply_eq, fun i p hp h => hG'K.notMem i p hp (hw h)⟩
    (fun i => ?_) (fun i => ?_) hoff' x y hxm hym ?_
  · rw [hG.range_bandCurve]
    simp [hG', wave]
  · rw [hG.range_bandCurve]
    exact congrArg range (funext fun t => congrArg (G i) (Prod.ext rfl (by simp [wave]; ring)))
  · have e : topPoint G' 0 ((1 / 4 : ℝ), (0 : ℝ)) = topPoint G (-k, 0) (k, 0) :=
      funext fun i => topPoint_shear hG hk i
    show Nonempty (TriangleClass _ _ _ x (SymmetricProductSpace.mk (topPoint G' 0 _)) y)
    rw [e]
    exact hT

end FurtherProofs.DInvariant.FloerTheory.Finger

end
