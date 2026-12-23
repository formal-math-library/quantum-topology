/-
The curve of genus two as a double torus with a conformal frame.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ReflectedTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ConformalFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveLabel

/-!
# The curve as a double torus with a conformal frame

The curve of genus two is a double torus in the orientation of its complex structure.  So the
stable frame which is standard on the upper torus has the orientation of a conformal one.

## Main results

* `FurtherProofs.PropertyP.exists_orientedFrame_of_frameArea_pos`
* `FurtherProofs.PropertyP.exists_conformalNeck`
-/

open FloerAnalysis.Diag.Hyperelliptic InstantonFloer.Closed
open scoped ContDiff Manifold ComplexConjugate
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The determinant of a combination of the vectors. -/
theorem frameArea_sum_mul (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    frameArea (fun i => ∑ j, A i j * n j) (fun i => ∑ j, A i j • u j) =
      A.det * frameArea n u := by
  simp [frameArea, Matrix.det_fin_three, Fin.sum_univ_three]
  ring

section Frame

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {n n' : Fin 3 → R → ℝ} {u u' : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **Frames of one orientation.**  The frames of a covering of the product of the circle and a
curve which belong to two stable frames with positive determinants have the same orientation. -/
theorem exists_orientedFrame_of_frameArea_pos {ι : Type} [Finite ι]
    {a : RootData ι (CircleProduct R)} (hn' : IsStableFrame 𝓘(ℝ, ℂ) n' u')
    (h0 : ∀ r, 0 < frameArea (fun i => n i r) fun i => u i r)
    (h0' : ∀ r, 0 < frameArea (fun i => n' i r) fun i => u' i r)
    {o : Manifold.Orientation (𝓡 3) a.Cover} (f : OrientedFrame o)
    (hf : f.toFun = a.liftFrame (circleProductFrame n u)) :
    ∃ f' : OrientedFrame o, f'.toFun = a.liftFrame (circleProductFrame n' u') := by
  obtain ⟨f, he, h⟩ := f
  obtain rfl : f = _ := hf
  have h1 := RootData.isLocalFrameOn_liftFrame (a := a) (isLocalFrameOn_circleProductFrame hn')
  refine ⟨⟨_, h1, fun p => (orientation_eq_of_det_frameMatrix_pos _ he h1 ?_).trans (h p)⟩, rfl⟩
  set A := frameMatrix he (a.liftFrame (circleProductFrame n' u')) p
  set y : Circle × R := CircleProduct.toProd R (a.proj p)
  have h2 : ∀ (m : Fin 3 → R → ℝ) (v : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) (i : Fin 3),
      mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (CircleProduct.toProd R) (a.proj p)
        (mfderiv (𝓡 3) (𝓡 3) a.proj p (a.liftFrame (circleProductFrame m v) i p)) =
          circleSliceFrame m v i y := fun m v i => by
    rw [RootData.mfderiv_proj_liftFrame]
    exact mfderiv_mpullback (CircleProduct.toProd R).isLocalDiffeomorph _ _
  have h3 : ∀ i, (((∑ j, A i j * n j y.2) • turnField y.1, ∑ j, A i j • u j y.2) :
      EuclideanSpace ℝ (Fin 1) × ℂ) = circleSliceFrame n' u' i y := fun i => by
    refine (sum_smul_circleSliceFrame (A i) y).symm.trans ?_
    rw [← h2 n' u', ← sum_frameMatrix_smul he (a.liftFrame (circleProductFrame n' u')) i p,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, h2]
  have h4 : frameArea (fun i => n' i y.2) (fun i => u' i y.2) =
      A.det * frameArea (fun i => n i y.2) fun i => u i y.2 :=
    (congrArg₂ frameArea (funext fun i => (smul_left_injective ℝ (turnField_ne_zero y.1)
      (congrArg Prod.fst (h3 i))).symm) (funext fun i => (congrArg Prod.snd (h3 i)).symm)).trans
        (frameArea_sum_mul A _ _)
  exact pos_of_mul_pos_left (h4 ▸ h0' y.2) (h0 y.2).le

end Frame

/-- The determinant of the standard frame in reflected coordinates. -/
theorem frameArea_sheetBasis_conj (L : ℂ →L[ℝ] ℂ) :
    frameArea (fun i => (sheetBasis i).1) (fun i => L (conj (sheetBasis i).2)) =
      -frameArea (fun i => (sheetBasis i).1) fun i => L (sheetBasis i).2 := by
  simp [frameArea, sheetBasis, Fin.sum_univ_three, add_comm]

/-- The curve is a double torus in the orientation of its complex structure. -/
theorem exists_isFramedDoubleTorus_frameArea_pos : ∃ (up low : ℂ → Curve 2)
    (α : Fin 2 → C(Curve 2, Circle)) (n : Fin 3 → Curve 2 → ℝ)
    (u : Fin 3 → (x : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) x) (r : Fin 2 → Curve 2 → ℂ),
    IsFramedDoubleTorus up low α n u ∧ (∀ i, Continuous (r i)) ∧
      (∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) ∧
      ∀ x, 0 < frameArea (fun i => n i x) fun i => u i x := by
  obtain ⟨up, low, α, n, u, r, h, hr, hα⟩ := exists_isFramedDoubleTorus_curve
  by_cases hx : ∃ x, 0 < frameArea (fun i => n i x) fun i => u i x
  · exact ⟨up, low, α, n, u, r, h, hr, hα, h.isStableFrame.frameArea_pos hx.choose_spec⟩
  have h' := h.isDoubleTorus.comp_conj
  obtain ⟨n', u', hn, hu⟩ := h'.exists_isStableFrame
  have hα' : IsTorusLabel 𝓘(ℝ, ℂ) (up ∘ conj) (low ∘ conj)
      fun i => (![α 0, (α 1)⁻¹] : Fin 2 → C(Curve 2, Circle)) i := by
    convert h.isTorusLabel.comp_conj using 1
    ext i x
    fin_cases i <;> rfl
  refine ⟨up ∘ conj, low ∘ conj, ![α 0, (α 1)⁻¹], n', u', ![r 0, fun x => r 1 x / α 1 x],
    ⟨h', hα', hn, fun i z hz => (hu z hz i).1, fun i z hz => (hu z hz i).2⟩,
    Fin.forall_fin_two.2 ⟨hr 0, (hr 1).div (continuous_subtype_val.comp (α 1).continuous)
      fun x => (α 1 x).coe_ne_zero⟩, Fin.forall_fin_two.2 ⟨hα 0, fun x => ?_⟩, ?_⟩
  · show (((α 1 x)⁻¹ : Circle) : ℂ) = (r 1 x / α 1 x) ^ 2 * curveRoots.toFun 1 x
    rw [div_pow, div_mul_eq_mul_div, ← hα, Circle.coe_inv, sq, div_mul_cancel_right₀
      (α 1 x).coe_ne_zero]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ widePlane :=
    ⟨⟨1 / 2, 0⟩, fun m _ => Or.inl (lt_abs_sub_intCast_of_lt (by norm_num) (by norm_num) m)⟩
  have hz' := conj_mem_widePlane hz
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) up (conj z)
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (up ∘ conj) z = L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (((h.isDoubleTorus.isHoledTorus_up.isLocalDiffeomorphAt _
      (widePlane_subset hz')).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        Complex.conjCLE.hasFDerivAt.hasMFDerivAt).mfderiv
  have h2 : frameArea (fun i => n i (up (conj z))) (fun i => u i (up (conj z))) =
      frameArea (fun i => (sheetBasis i).1) fun i => L (sheetBasis i).2 :=
    congrArg₂ frameArea (funext fun i => h.normal_up i _ hz') (funext fun i => h.tangent_up i _ hz')
  have h3 : frameArea (fun i => n' i ((up ∘ conj) z)) (fun i => u' i ((up ∘ conj) z)) =
      frameArea (fun i => (sheetBasis i).1) fun i => L (conj (sheetBasis i).2) :=
    congrArg₂ frameArea (funext fun i => (hu z hz i).1) (funext fun i => (hu z hz i).2.trans
      (congrArg (fun T : ℂ →L[ℝ] ℂ => T (sheetBasis i).2) h1))
  refine hn.frameArea_pos (r₀ := (up ∘ conj) z) ?_
  rw [h3, frameArea_sheetBasis_conj, ← h2]
  exact neg_pos.2 ((frameArea_ne_zero (h.isStableFrame.sum_mul_self _) (h.isStableFrame.sum_smul _)
    (h.isStableFrame.exists_eq _)).lt_of_le (not_lt.1 fun h4 => hx ⟨_, h4⟩))

/-- **The neck over the curve** of genus two, with two frames of one orientation: the frame `e` is
standard on the upper sheet, and in the frame `f` the metric of the curve is conformal. -/
theorem exists_conformalNeck : ∃ (up low : ℂ → Curve 2) (α : Fin 2 → C(Curve 2, Circle))
    (n : Fin 3 → Curve 2 → ℝ) (u u' : Fin 3 → (x : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) x)
    (r : Fin 2 → Curve 2 → ℂ) (o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover)
    (e f : OrientedFrame o) (d d' : Fin 3 → Fin 2 → ℤˣ)
    (p q : ℝ × ℂ → (circleProductRoots α 0).Cover),
    IsFramedDoubleTorus up low α n u ∧ (∀ i, Continuous (r i)) ∧
      (∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) ∧
      e.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u) ∧
      IsStableFrame 𝓘(ℝ, ℂ) n u' ∧ (∀ x, IsQuarterTurn (fun i => n i x) fun i => u' i x) ∧
      f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u') ∧
      IsFramedNeck (𝓡 3) e.toFun pairTwist d d' p q ∧
      (∀ x : ℝ × ℂ, x.2 ∈ widePlane →
        (circleProductRoots α 0).proj (p x) = (Circle.exp (2 * Real.pi * x.1), up x.2)) ∧
      ∀ i, endDegree 0 i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α 0).toFun i
        ((circleProductRoots α 0).proj (![p, q] m x)) = Circle.exp (-(2 * Real.pi * x.1)) := by
  obtain ⟨up, low, α, n, u, r, h, hr, hα, h0⟩ := exists_isFramedDoubleTorus_frameArea_pos
  have h1 := h.isStableFrame.conformalPart h0
  have h2 : ∀ x, IsQuarterTurn (fun i => n i x) (conformalPart (fun i => n i x) fun i => u i x) :=
    fun x => isQuarterTurn_conformalPart (h.isStableFrame.sum_mul_self x)
      (h.isStableFrame.sum_smul x)
  obtain ⟨o, e, he⟩ := exists_orientedFrame (RootData.isLocalFrameOn_liftFrame
    (a := circleProductRoots α 0) (isLocalFrameOn_circleProductFrame h.isStableFrame))
  obtain ⟨f, hf⟩ := exists_orientedFrame_of_frameArea_pos h1 h0 (fun x => by
    have h3 := (h2 x).two_mul_frameArea.trans_ge
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    exact (nonneg_of_mul_nonneg_right h3 two_pos).lt_of_ne'
      (frameArea_ne_zero (h1.sum_mul_self x) (h1.sum_smul x) (h1.exists_eq x))) e he
  obtain ⟨d, d', p, q, hN, hp, hpq, -⟩ := h.exists_isFramedNeck 0
  exact ⟨up, low, α, n, u, _, r, o, e, f, d, d', p, q, h, hr, hα, he, h1, h2, hf, he ▸ hN, hp, hpq⟩

end FurtherProofs.PropertyP
