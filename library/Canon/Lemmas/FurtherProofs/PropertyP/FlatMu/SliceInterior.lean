/-
The curvature of the slices of a solution of the linearised equation over a flat connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.ProductAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.HomDeriv

/-!
# Interior bounds on the slices

Let `B` be a flat connection on a closed three-manifold and `v` a solution of the linearised
equation with gauge fixing on the product with an interval.  The covariant exterior derivative of
the slices of `v` is again a solution, and its norm on a slice is at most that of the derivative of
`v` in the direction of time.  So the latter bounds it at all points.

## Main results

* `FurtherProofs.PropertyP.integral_inner_sliceAt`: the operator on the slices is symmetric.
* `FurtherProofs.PropertyP.integral_inner_covExtDeriv_covDeriv`,
  `FurtherProofs.PropertyP.covDivergence_covExtDeriv`: exterior derivatives at a flat connection.
* `FurtherProofs.PropertyP.exists_norm_covExtDeriv_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal Topology
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

section Smooth

variable {f : Fin 3 → (y : N) → TangentSpace J y}

private theorem covDeriv_zero (B : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (y : N) :
    covDeriv f B 0 i y = 0 := by
  have h : frameDeriv f i (0 : N → ℍ[ℝ]) y = 0 := frameDeriv_fun_const f i (0 : ℍ[ℝ]) y
  simp [covDeriv, h, Ring.lie_def]

variable [IsManifold J ∞ N] (hf : IsLocalFrameOn J E ∞ f univ)

/-- The covariant exterior derivative of a difference. -/
private theorem covExtDeriv_sub (B : Fin 3 → N → ℍ[ℝ]) {a b : Fin 3 → N → ℍ[ℝ]} {y : N}
    (ha : ∀ i, MDifferentiableAt J 𝓘(ℝ, ℍ[ℝ]) (a i) y)
    (hb : ∀ i, MDifferentiableAt J 𝓘(ℝ, ℍ[ℝ]) (b i) y) (i k : Fin 3) :
    covExtDeriv hf B (fun i y => a i y - b i y) i k y =
      covExtDeriv hf B a i k y - covExtDeriv hf B b i k y := by
  have h : ∀ i k, frameDeriv f i (fun y => a k y - b k y) y =
      frameDeriv f i (a k) y - frameDeriv f i (b k) y := fun i k =>
    congrArg (fun L : TangentSpace J y →L[ℝ] ℍ[ℝ] => L (f i y))
      ((ha k).hasMFDerivAt.sub (hb k).hasMFDerivAt).mfderiv
  simp only [covExtDeriv, extDeriv, h, Ring.lie_def, smul_sub, Finset.sum_sub_distrib, mul_sub,
    sub_mul]
  abel

end Smooth

variable [IsManifold J ∞ N] [FiniteDimensional ℝ E]

/-- The covariant exterior derivative of a smooth form is smooth. -/
theorem contMDiff_covExtDeriv {ι : Type*} [Fintype ι] {e : ι → (y : N) → TangentSpace J y}
    (he : IsLocalFrameOn J E ∞ e univ) {B a : ι → N → ℍ[ℝ]}
    (hB : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (i k : ι) : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (covExtDeriv he B a i k) := by
  have hm : ∀ {u v : N → ℍ[ℝ]}, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ u → ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => u y * v y := fun hu hv =>
    contDiff_mul.comp_contMDiff (hu.prodMk_space hv)
  refine (((contMDiff_curvature he (fun i => (hB i).add (ha i)) i k).sub
    (contMDiff_curvature he hB i k)).sub ((hm (ha i) (ha k)).sub (hm (ha k) (ha i)))).congr
      fun y => ?_
  have h := curvature_add he (fun i => (hB i).mdifferentiableAt (x := y) (by simp))
    (fun i => (ha i).mdifferentiableAt (x := y) (by simp)) i k
  rw [Ring.lie_def] at h
  show _ = curvature he (B + a) i k y - curvature he B i k y - (a i y * a k y - a k y * a i y)
  rw [h]
  abel

variable [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The covariant exterior derivative of the slices commutes with the derivative in time. -/
private theorem hasDerivAt_covExtDeriv (hf : IsLocalFrameOn J E ∞ f univ) (B : Fin 3 → N → ℍ[ℝ])
    {a a' : Fin 3 → ℝ × N → ℍ[ℝ]} (ha : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (ha' : ∀ i, ∀ p : ℝ × N, HasDerivAt (fun s => a i (s, p.2)) (a' i p) p.1) (i k : Fin 3) (t : ℝ)
    (y : N) : HasDerivAt (fun s => covExtDeriv hf B (fun i z => a i (s, z)) i k y)
      (covExtDeriv hf B (fun i z => a' i (t, z)) i k y) t := by
  have h1 := fun i k => hasDerivAt_frameDeriv_slice hf (ha k) (ha' k) i t y
  have h2 := fun i k => ((ha' k (t, y)).const_mul (B i y)).sub ((ha' k (t, y)).mul_const (B i y))
  exact ((((h1 i k).sub (h1 k i)).sub (HasDerivAt.fun_sum fun l _ =>
    (ha' l (t, y)).const_smul (structureFunction hf i k l y))).add (h2 i k)).sub (h2 k i)

/-- The covariant exterior derivative of the slices of `w`, as a one-form without component in the
direction of time. -/
private def sliceCurl (hf : IsLocalFrameOn J E ∞ f univ) (B : Fin 3 → N → ℍ[ℝ])
    (w : ℝ × N → FormSpace) (p : ℝ × N) : FormSpace :=
  toForm (Fin.cons 0 fun i => covExtDeriv hf B (fun k y => w (p.1, y) k.succ) (i + 1) (i + 2)) p.2

private theorem contMDiff_sliceCurl (hf : IsLocalFrameOn J E ∞ f univ) {B : Fin 3 → N → ℍ[ℝ]}
    (hB : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) {w : ℝ × N → FormSpace}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ (sliceCurl hf B w) := by
  have hk : ∀ k : Fin 4, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => w p k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp_contMDiff hw
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (contMDiff_pi_space.2 fun i => Fin.cases contMDiff_const (fun i => ?_) i)
  refine (contMDiff_covExtDeriv (isLocalFrameOn_cylinderFrame hf)
    (B := Fin.cons 0 fun i p => B i p.2) (a := fun k p => w p k)
      (fun i => Fin.cases contMDiff_const (fun i => (hB i).comp contMDiff_snd) i) hk (i + 1).succ
        (i + 2).succ).congr fun p => ?_
  rw [covExtDeriv, extDeriv_cylinderFrame_succ_succ hf hk]
  rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold J N] [T2Space N] [CompactSpace N] in
/-- The derivative in the direction of time is continuous. -/
private theorem continuous_deriv_time (hf : IsLocalFrameOn J E ∞ f univ) {w : ℝ × N → FormSpace}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ w) :
    Continuous fun p : ℝ × N => deriv (fun s => w (s, p.2)) p.1 := by
  simp only [← frameDeriv_cylinderFrame_zero (f := f) (hw.mdifferentiableAt (by simp))]
  exact (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame hf) 0) hw).continuous

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- **The operator on the slices is symmetric.** -/
theorem integral_inner_sliceAt (hf : IsLocalFrameOn J E ∞ f univ) {v w : N → FormSpace}
    (hv : ContMDiff J 𝓘(ℝ, FormSpace) ∞ v) (hw : ContMDiff J 𝓘(ℝ, FormSpace) ∞ w) :
    ∫ y, (⟪sliceAt hf v y, w y⟫ - ⟪v y, sliceAt hf w y⟫) ∂frameVolume f = 0 := by
  have h1 : ∀ l, ContMDiff J 𝓘(ℝ) 1 fun y => ⟪sliceSymbol l (v y), w y⟫ := fun l =>
    ((contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      (((sliceSymbol l).contDiff.comp_contMDiff hv).prodMk_space hw)).of_le (by simp)
  have hs : ∀ l a b, ⟪a, sliceSymbol l b⟫ = -⟪sliceSymbol l a, b⟫ := fun l a b => by
    rw [isCliffordSystem_sliceSymbol.skew, neg_neg]
  have key : ∀ y, ⟪sliceAt hf v y, w y⟫ - ⟪v y, sliceAt hf w y⟫ =
      ∑ l, (frameDeriv f l (fun y => ⟪sliceSymbol l (v y), w y⟫) y +
        frameDivergence hf l y • ⟪sliceSymbol l (v y), w y⟫) := fun y => by
    have h2 : ∀ l, frameDeriv f l (fun y => ⟪sliceSymbol l (v y), w y⟫) y =
        ⟪sliceSymbol l (frameDeriv f l v y), w y⟫ + ⟪sliceSymbol l (v y), frameDeriv f l w y⟫ :=
      fun l => frameDeriv_fun_bilin f l ((innerSL ℝ).comp (sliceSymbol l))
        (hv.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
    simp only [h2, sliceAt, halfField, add_apply, smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hs, inner_sliceField hf, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  simp only [key]
  rw [integral_finsetSum _ fun l _ => integrable_frameDeriv_add_frameDivergence_smul hf l (h1 l)
    (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_eq_zero fun l _ => integral_frameDeriv_add_frameDivergence_smul hf l (h1 l)
    (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
private theorem contMDiff_toForm_cons {φ : N → ℍ[ℝ]} {a : Fin 3 → N → ℍ[ℝ]}
    (hφ : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    ContMDiff J 𝓘(ℝ, FormSpace) ∞ (toForm (Fin.cons φ a)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (contMDiff_pi_space.2 fun i => Fin.cases hφ ha i)

/-- The symmetry of the operator on the slices at a connection, in words. -/
private theorem integral_inner_slice (hf : IsLocalFrameOn J E ∞ f univ) (B : Fin 3 → N → ℍ[ℝ])
    {φ ψ : N → ℍ[ℝ]} {a b : Fin 3 → N → ℍ[ℝ]} (hφ : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (hψ : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
    (hb : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) :
    ∫ y, (⟪covDivergence hf B a y, ψ y⟫ +
        ∑ i, ⟪covExtDeriv hf B a (i + 1) (i + 2) y - covDeriv f B φ i y, b i y⟫ -
      (⟪φ y, covDivergence hf B b y⟫ +
        ∑ i, ⟪a i y, covExtDeriv hf B b (i + 1) (i + 2) y - covDeriv f B ψ i y⟫)) ∂frameVolume f =
      0 := by
  have hv := contMDiff_toForm_cons hφ ha
  have hw := contMDiff_toForm_cons hψ hb
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_inner_sliceAt hf hv hw)
  have h1 := sliceAt_add_sliceBracket hf B hv y
  have h2 := sliceAt_add_sliceBracket hf B hw y
  have h3 : ⟪sliceAt hf (toForm (Fin.cons φ a)) y, toForm (Fin.cons ψ b) y⟫ -
      ⟪toForm (Fin.cons φ a) y, sliceAt hf (toForm (Fin.cons ψ b)) y⟫ =
      ⟪sliceAt hf (toForm (Fin.cons φ a)) y + sliceBracket B y (toForm (Fin.cons φ a) y),
        toForm (Fin.cons ψ b) y⟫ - ⟪toForm (Fin.cons φ a) y, sliceAt hf (toForm (Fin.cons ψ b)) y +
          sliceBracket B y (toForm (Fin.cons ψ b) y)⟫ := by
    rw [inner_add_left, inner_add_right, inner_sliceBracket]
    ring
  rw [h3, h1, h2]
  simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3)]
  rfl

section Flat

variable {hf : IsLocalFrameOn J E ∞ f univ} {B : Fin 3 → N → ℍ[ℝ]}
  (hB : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i k y, curvature hf B i k y = 0)
include hB hB0

/-- **Covariant derivatives are orthogonal** to covariant exterior derivatives, at a flat
connection. -/
theorem integral_inner_covExtDeriv_covDeriv {φ : N → ℍ[ℝ]} {a : Fin 3 → N → ℍ[ℝ]}
    (hφ : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    ∫ y, ∑ i, ⟪covExtDeriv hf B a (i + 1) (i + 2) y, covDeriv f B φ i y⟫ ∂frameVolume f = 0 := by
  have h := integral_inner_slice hf B (φ := 0) (ψ := 0) contMDiff_const ha contMDiff_const
    fun i => contMDiff_covDeriv hf hB hφ i
  have h1 : ∀ i k y, covExtDeriv hf B (covDeriv f B φ) i k y = 0 := fun i k y => by
    rw [covExtDeriv_covDeriv hf hB hφ, hB0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  simpa [covDeriv_zero, h1] using h

/-- **The exterior derivative is coclosed** at a flat connection. -/
theorem covDivergence_covExtDeriv {a : Fin 3 → N → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    covDivergence hf B (fun i => covExtDeriv hf B a (i + 1) (i + 2)) = 0 := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  set g : Fin 3 → N → ℍ[ℝ] := fun i => covExtDeriv hf B a (i + 1) (i + 2)
  have hg : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (g i) := fun i => contMDiff_covExtDeriv hf hB ha _ _
  have hm : ∀ {u v : N → ℍ[ℝ]}, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ u → ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => u y * v y := fun hu hv =>
    contDiff_mul.comp_contMDiff (hu.prodMk_space hv)
  have hψ : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (covDivergence hf B g) :=
    ContMDiff.sum fun i _ => ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i)
      (hg i)).add ((ContMDiff.sum fun k _ => contMDiff_structureFunction hf _ _ _).smul (hg i))).add
        ((hm (hB i) (hg i)).sub (hm (hg i) (hB i)))
  have h0 : ∀ i k y, covExtDeriv hf B 0 i k y = 0 := fun i k y => by
    have h : ∀ i, frameDeriv f i (0 : N → ℍ[ℝ]) y = 0 := fun i =>
      frameDeriv_fun_const f i (0 : ℍ[ℝ]) y
    simp [covExtDeriv, extDeriv, h, Ring.lie_def]
  have h1 := integral_inner_slice hf B (φ := 0) (b := 0) contMDiff_const hg hψ
    fun i => contMDiff_const
  have h2 := integral_inner_covExtDeriv_covDeriv hB hB0 hψ ha
  have hc : Continuous fun y => ‖covDivergence hf B g y‖ ^ 2 := hψ.continuous.norm.pow 2
  have hc' : Continuous fun y => ∑ i, ⟪g i y, covDeriv f B (covDivergence hf B g) i y⟫ :=
    continuous_finsetSum _ fun i _ =>
      (hg i).continuous.inner (contMDiff_covDeriv hf hB hψ i).continuous
  have h3 := integral_add (μ := frameVolume f)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc'.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h4 : ∫ y, (‖covDivergence hf B g y‖ ^ 2 +
      ∑ i, ⟪g i y, covDeriv f B (covDivergence hf B g) i y⟫) ∂frameVolume f = 0 := by
    simpa [h0, real_inner_self_eq_norm_sq] using h1
  funext y
  by_contra hy
  refine (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := frameVolume f)
    (.of_compactSpace _) (fun y => by positivity) (x := y) (by simpa using hy)).ne' ?_
  linarith

variable {w : ℝ × N → FormSpace} (hw : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ w) {t : ℝ}
  (h : ∀ y, deriv (fun s => w (s, y)) t + sliceAt hf (fun y => w (t, y)) y +
    sliceBracket B y (w (t, y)) = 0)
include hw h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] hB hB0 in
/-- The derivative in the direction of time, by the equation. -/
private theorem deriv_apply_succ (k : Fin 3) (y : N) : deriv (fun s => w (s, y)) t k.succ =
    covDeriv f B (fun y => w (t, y) 0) k y - sliceCurl hf B w (t, y) k.succ := by
  have h2 := h y
  rw [add_assoc, sliceAt_add_sliceBracket hf B (w := fun y => w (t, y))
    (hw.comp (contMDiff_const.prodMk contMDiff_id)) y] at h2
  have h3 := congrArg (fun a : FormSpace => a k.succ) h2
  exact (eq_neg_of_add_eq_zero_left h3).trans (neg_sub _ _)

/-- **The exterior derivative of a solution is a solution.** -/
private theorem deriv_sliceCurl (y : N) :
    deriv (fun s => sliceCurl hf B w (s, y)) t + sliceAt hf (fun y => sliceCurl hf B w (t, y)) y +
      sliceBracket B y (sliceCurl hf B w (t, y)) = 0 := by
  have hk : ∀ k : Fin 4, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => w p k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp_contMDiff hw
  have hs : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ fun y : N => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hd : ∀ (k : Fin 3) (p : ℝ × N), HasDerivAt (fun s => w (s, p.2) k.succ)
      (deriv (fun s => w (s, p.2)) p.1 k.succ) p.1 := fun k p =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k.succ).hasFDerivAt.comp_hasDerivAt p.1
      ((contMDiff_iff_contDiff.1 (hw.comp
        (contMDiff_id.prodMk contMDiff_const))).differentiable (by simp) _).hasDerivAt
  set g : Fin 3 → N → ℍ[ℝ] := fun i =>
    covExtDeriv hf B (fun k y => w (t, y) k.succ) (i + 1) (i + 2)
  have hg : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (g i) := fun i =>
    contMDiff_covExtDeriv hf hB (fun k => (hk k.succ).comp hs) _ _
  have h2 : ∀ i k y, covExtDeriv hf B (fun k z => deriv (fun s => w (s, z)) t k.succ) i k y =
      -covExtDeriv hf B g i k y := fun i k y => by
    rw [funext₂ (deriv_apply_succ hw h)]
    refine (covExtDeriv_sub hf B
      (fun k => (contMDiff_covDeriv hf hB ((hk 0).comp hs) k).mdifferentiableAt (by simp))
      (fun k => (hg k).mdifferentiableAt (by simp)) i k).trans ?_
    rw [covExtDeriv_covDeriv hf hB ((hk 0).comp hs), hB0, Ring.lie_def, zero_mul, mul_zero,
      sub_zero, zero_sub]
  have h3 : HasDerivAt (fun s => sliceCurl hf B w (s, y))
      (toForm (Fin.cons 0 fun i => -covExtDeriv hf B g (i + 1) (i + 2)) y) t := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i => Fin.cases (hasDerivAt_const _ _) (fun i => ?_) i)
    have h4 := hasDerivAt_covExtDeriv hf B (fun k => hk k.succ) hd (i + 1) (i + 2) t y
    rw [h2] at h4
    exact h4
  rw [h3.deriv, add_assoc, sliceAt_add_sliceBracket hf B (w := fun y => sliceCurl hf B w (t, y))
    ((contMDiff_sliceCurl hf hB hw).comp hs) y]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (zero_add _).trans (congrFun (covDivergence_covExtDeriv hB hB0
      fun k => (hk k.succ).comp hs) y)
  · show -covExtDeriv hf B g (i + 1) (i + 2) y +
      (covExtDeriv hf B g (i + 1) (i + 2) y - covDeriv f B 0 i y) = 0
    rw [covDeriv_zero, sub_zero, neg_add_cancel]

/-- The norm of the exterior derivative on a slice is at most that of the derivative in the
direction of time. -/
private theorem integral_norm_sliceCurl_le :
    ∫ y, ‖sliceCurl hf B w (t, y)‖ ^ 2 ∂frameVolume f ≤
      ∫ y, ‖deriv (fun s => w (s, y)) t‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hs : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ fun y : N => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hk : ∀ k : Fin 4, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w (t, y) k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp_contMDiff (hw.comp hs)
  have h0 := integral_inner_covExtDeriv_covDeriv hB hB0 (hk 0) fun k => hk k.succ
  have c1 : Continuous fun y => ‖sliceCurl hf B w (t, y)‖ ^ 2 :=
    ((contMDiff_sliceCurl hf hB hw).comp hs).continuous.norm.pow 2
  have c2 : Continuous fun y => ‖deriv (fun s => w (s, y)) t‖ ^ 2 :=
    ((continuous_deriv_time hf hw).comp (Continuous.prodMk_right t)).norm.pow 2
  have c3 : Continuous fun y => ∑ i, ⟪covExtDeriv hf B (fun k y => w (t, y) k.succ) (i + 1) (i + 2)
      y, covDeriv f B (fun y => w (t, y) 0) i y⟫ := continuous_finsetSum _ fun i _ =>
    (contMDiff_covExtDeriv hf hB (fun k => hk k.succ) _ _).continuous.inner
      (contMDiff_covDeriv hf hB (hk 0) i).continuous
  have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume f) := fun hF =>
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hi c1) ((hi c2).add ((hi c3).const_mul 2)) fun y => ?_).trans_eq ?_
  · rw [Pi.add_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3),
      Fin.sum_univ_succ (n := 3), Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · exact (by simp : ‖(0 : ℍ[ℝ])‖ ^ 2 = 0).trans_le (sq_nonneg _)
    · rw [deriv_apply_succ hw h, norm_sub_sq_real, real_inner_comm]
      have h1 := sq_nonneg ‖covDeriv f B (fun y => w (t, y) 0) i y‖
      have h2 : ⟪sliceCurl hf B w (t, y) i.succ, covDeriv f B (fun y => w (t, y) 0) i y⟫ =
        ⟪covExtDeriv hf B (fun k y => w (t, y) k.succ) (i + 1) (i + 2) y,
          covDeriv f B (fun y => w (t, y) 0) i y⟫ := rfl
      linarith
  · rw [integral_add' (hi c2) ((hi c3).const_mul 2), integral_const_mul, h0, mul_zero, add_zero]

end Flat

variable (hf : IsLocalFrameOn J E ∞ f univ)
include hf

omit [T2Space N] in
/-- The volume of a cylinder is the product measure. -/
private theorem frameVolume_cylinderFrame :
    frameVolume (cylinderFrame f) = volume.prod (frameVolume f) := by
  have h := map_restrict_cylinder (j := OpenPartialHomeomorph.refl (ℝ × N)) hf
    (isLocalFrameOn_cylinderFrame hf) (A := fun _ => 1) (by simp) (fun p _ => mdifferentiableAt_id)
      fun p _ i => (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod J) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod J) p => L (cylinderFrame f i p)) mfderiv_id).trans
          (by simp [Matrix.one_apply]; rfl)
  simpa using h.symm

/-- **The derivative in the direction of time bounds the exterior derivative** of the slices of a
solution of the linearised equation with gauge fixing over a flat connection. -/
theorem exists_norm_covExtDeriv_le {B : Fin 3 → N → ℍ[ℝ]}
    (hB : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i k y, curvature hf B i k y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ v : ℝ × N → FormSpace,
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ v (Ioo (-1 / 2) (1 / 2) ×ˢ univ) →
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ y, deriv (fun s => v (s, y)) t +
        sliceOperatorAt hf (fun y => v (t, y)) y + sliceBracket B y (v (t, y)) = 0) →
      ∀ i k y, ‖covExtDeriv hf B (fun i y => v (0, y) i.succ) i k y‖ ^ 2 ≤
        C * ∫ t in (-1 / 4)..(1 / 4), ∫ y, ‖deriv (fun s => v (s, y)) t‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have he := isLocalFrameOn_cylinderFrame hf
  have hZ : Continuous fun y =>
      halfField hf sliceSymbol y + sliceField hf y + sliceBracket B y := by
    have h1 : (fun y => halfField hf sliceSymbol y + sliceField hf y) =
        fun y => deformationPotential he 0 (0, y) := funext fun y => add_sub_cancel _ _
    refine Continuous.add ?_ (formBracket.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => Fin.cases continuous_const (fun i => (hB i).continuous) i)))
    rw [h1]
    exact (continuous_deformationPotential he fun _ => continuous_const).comp
      (Continuous.prodMk_right 0)
  obtain ⟨K, hK⟩ := (isCompact_univ (X := N)).exists_bound_of_continuousOn hZ.continuousOn
  obtain ⟨C, hC⟩ := isDiracSymbol_deformationSymbol.exists_enorm_le_eLpNorm he
    (K := {0} ×ˢ univ) (O := Ioo (-1 / 4) (1 / 4) ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)
      subset_rfl) (le_max_right K 0) (q := 2) one_le_two ENNReal.ofNat_ne_top
  refine ⟨C ^ 2, by positivity, fun v hv h i k y => ?_⟩
  -- the time is changed far from zero, so that the solution becomes smooth everywhere
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩
  have hχ : ∀ s, χ s * s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := fun s => by
    rw [neg_div, mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge |s| (2 / 5) with hs | hs
    · nlinarith [χ.le_one (x := s), abs_nonneg s]
    · rw [χ.zero_of_le_dist (hs.trans_eq (Real.dist_0_eq_abs s).symm), zero_mul]
      norm_num
  have hχ1 : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), (fun s => χ s * s) =ᶠ[𝓝 t] id := fun t ht => by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(1 / 3) < t)
      (by linarith [ht.2] : t < 1 / 3)] with s hs
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (abs_lt.2 hs).le), one_mul, id]
  set w : ℝ × N → FormSpace := fun p => v (χ p.1 * p.1, p.2)
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ w :=
    hv.comp_contMDiff (((χ.contDiff.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd) fun p => ⟨hχ p.1, mem_univ _⟩
  have hd : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ y, deriv (fun s => w (s, y)) t =
      deriv (fun s => v (s, y)) t := fun t ht y => Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [hχ1 t ht] with s hs
    exact congrArg (fun s => v (s, y)) hs
  have hwt : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ y, w (t, y) = v (t, y) := fun t ht y =>
    congrArg (fun s => v (s, y)) (hχ1 t ht).eq_of_nhds
  have heq : ∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), ∀ y, deriv (fun s => w (s, y)) t +
      sliceAt hf (fun y => w (t, y)) y + sliceBracket B y (w (t, y)) = 0 := fun t ht y => by
    rw [hd t (Ioo_subset_Icc_self ht), funext (hwt t (Ioo_subset_Icc_self ht)),
      hwt t (Ioo_subset_Icc_self ht)]
    exact h t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
  have hG := contMDiff_sliceCurl hf hB hw
  have h1 : ∀ p ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ (univ : Set N),
      ‖∑ i, deformationSymbol i (frameDeriv (cylinderFrame f) i (sliceCurl hf B w) p)‖ ≤
        max K 0 * ‖sliceCurl hf B w p‖ + (0 : NNReal) := fun p hp => by
    have h2 : ∑ i, deformationSymbol i (frameDeriv (cylinderFrame f) i (sliceCurl hf B w) p) =
        -(halfField hf sliceSymbol p.2 + sliceField hf p.2 + sliceBracket B p.2)
          (sliceCurl hf B w p) := by
      rw [Fin.sum_univ_succ, deformationSymbol_zero,
        frameDeriv_cylinderFrame_zero (hG.mdifferentiableAt (by simp))]
      simp only [frameDeriv_cylinderFrame_succ (hG.mdifferentiableAt (by simp))]
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← deriv_sliceCurl hB hB0 hw (heq p.1 hp.1) p.2, sliceAt, add_apply]
      simp only [add_assoc]
      rfl
    rw [h2, norm_neg, NNReal.coe_zero, add_zero]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hK _ (mem_univ _)).trans (le_max_left K 0)) (norm_nonneg _))
  have h2 := hC (sliceCurl hf B w) (hG.of_le (by simp)).contMDiffOn 0 h1 (0, y) ⟨rfl, mem_univ _⟩
  set μ := (volume.restrict (Ioc (-1 / 4 : ℝ) (1 / 4))).prod (frameVolume f)
  have hμ : (frameVolume (cylinderFrame f)).restrict (Ioo (-1 / 4) (1 / 4) ×ˢ univ) = μ := by
    rw [frameVolume_cylinderFrame hf, ← Measure.prod_restrict, Measure.restrict_univ,
      restrict_Ioo_eq_restrict_Ioc]
  have hF : ∀ {u : ℝ × N → FormSpace}, Continuous u → Integrable (fun p => ‖u p‖ ^ 2) μ :=
    fun hu => integrable_restrict_prod hf fun p _ => (hu.norm.pow 2).continuousAt
  have hm : MemLp (sliceCurl hf B w) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hG.continuous.aestronglyMeasurable).2 (hF hG.continuous)
  rw [hμ, hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.coe_zero,
    zero_add, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, inv_eq_one_div, ← Real.sqrt_eq_rpow] at h2
  have h3 : ‖sliceCurl hf B w (0, y)‖ ^ 2 ≤ C ^ 2 * ∫ p, ‖sliceCurl hf B w p‖ ^ 2 ∂μ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h4 : ∀ i k, ‖covExtDeriv hf B (fun i y => v (0, y) i.succ) i k y‖ ≤
      ‖sliceCurl hf B w (0, y)‖ := fun i k => by
    simp only [← hwt 0 ⟨by norm_num, by norm_num⟩]
    have h5 : ∀ l, ‖covExtDeriv hf B (fun i y => w (0, y) i.succ) (l + 1) (l + 2) y‖ ≤
        ‖sliceCurl hf B w (0, y)‖ := fun l => PiLp.norm_apply_le (sliceCurl hf B w (0, y)) l.succ
    have h6 : ∀ i k, covExtDeriv hf B (fun i y => w (0, y) i.succ) i k y =
        -covExtDeriv hf B (fun i y => w (0, y) i.succ) k i y := fun i k => by
      simp only [covExtDeriv, extDeriv, structureFunction_neg hf k i, neg_smul,
        Finset.sum_neg_distrib]
      abel
    have h7 : ∀ i, covExtDeriv hf B (fun i y => w (0, y) i.succ) i i y = 0 := fun i => by
      simpa [← two_smul ℝ] using eq_neg_iff_add_eq_zero.1 (h6 i i)
    fin_cases i <;> fin_cases k
    exacts [(norm_eq_zero.2 (h7 0)).trans_le (norm_nonneg _), h5 2,
      (congrArg norm (h6 0 2)).trans_le ((norm_neg _).trans_le (h5 1)),
      (congrArg norm (h6 1 0)).trans_le ((norm_neg _).trans_le (h5 2)),
      (norm_eq_zero.2 (h7 1)).trans_le (norm_nonneg _), h5 0, h5 1,
      (congrArg norm (h6 2 1)).trans_le ((norm_neg _).trans_le (h5 0)),
      (norm_eq_zero.2 (h7 2)).trans_le (norm_nonneg _)]
  have hab : (-1 / 4 : ℝ) ≤ 1 / 4 := by norm_num
  have hI : ∀ {u : ℝ × N → FormSpace}, Continuous u → IntervalIntegrable
      (fun t => ∫ y, ‖u (t, y)‖ ^ 2 ∂frameVolume f) volume (-1 / 4) (1 / 4) := fun hu =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hF hu).integral_prod_left
  refine (pow_le_pow_left₀ (norm_nonneg _) (h4 i k) 2).trans (h3.trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [integral_prod _ (hF hG.continuous), ← intervalIntegral.integral_of_le hab]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hab (hI hG.continuous)
    (hI (continuous_deriv_time hf hw)) fun t ht =>
      integral_norm_sliceCurl_le hB hB0 hw (heq t ht)).trans_eq
        (intervalIntegral.integral_congr fun t ht => ?_)
  rw [uIcc_of_le hab] at ht
  simp only [hd t ht]

end FurtherProofs.PropertyP

end
