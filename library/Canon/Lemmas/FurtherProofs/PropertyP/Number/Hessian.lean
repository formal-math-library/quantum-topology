/-
Second covariant derivatives of functions on framed manifolds of dimension four.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The second covariant derivatives of functions

The second covariant derivatives of a function with compact support are bounded in `L²` by its
Laplacian, its first derivatives, its supremum, the energy of the connection and a bound for the
structure functions of the frame, and the first ones in `L⁴`.  The constants do not depend on how
the curvature is distributed.

## Main definition

* `FurtherProofs.PropertyP.covLaplacian he A f`: the Laplacian of a function.

## Main results

* `FurtherProofs.PropertyP.integral_inner_covDeriv`: integration by parts.
* `FurtherProofs.PropertyP.integral_sq_norm_covDeriv_covDeriv`: the second derivatives.
* `FurtherProofs.PropertyP.eLpNorm_covForm_four_sq_le`: the estimate in `L⁴`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The covariant derivative of a sum. -/
theorem covDeriv_fun_add (A : ι → M → ℍ[ℝ]) {f g : M → ℍ[ℝ]} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) (i : ι) :
    covDeriv e A (fun y => f y + g y) i x = covDeriv e A f i x + covDeriv e A g i x := by
  rw [covDeriv, frameDeriv_fun_add e i hf hg, covDeriv, covDeriv, Ring.lie_def, Ring.lie_def,
    Ring.lie_def]
  noncomm_ring

/-- The covariant derivative of a product with a real function. -/
theorem covDeriv_fun_smul (A : ι → M → ℍ[ℝ]) {c : M → ℝ} {f : M → ℍ[ℝ]} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ) c x) (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (i : ι) :
    covDeriv e A (fun y => c y • f y) i x =
      c x • covDeriv e A f i x + frameDeriv e i c x • f x := by
  rw [covDeriv, frameDeriv_fun_smul e i hc hf, covDeriv, Ring.lie_def, Ring.lie_def, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub]
  abel

/-- The derivative of an inner product. -/
theorem frameDeriv_fun_inner {A : ι → M → ℍ[ℝ]} {f g : M → ℍ[ℝ]} {x : M} {i : ι}
    (hA0 : (A i x).re = 0) (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) :
    frameDeriv e i (fun y => ⟪f y, g y⟫) x =
      ⟪covDeriv e A f i x, g x⟫ + ⟪f x, covDeriv e A g i x⟫ := by
  refine (frameDeriv_fun_bilin e i (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hf hg).trans ?_
  rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, covDeriv, covDeriv, inner_add_left,
    inner_add_right, inner_lie_left hA0]
  ring

/-- Covariant derivatives do not increase the support. -/
theorem tsupport_covDeriv_subset (A : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (i : ι) :
    tsupport (covDeriv e A f i) ⊆ tsupport f :=
  closure_minimal (fun x hx => by_contra fun h => hx (by
    rw [covDeriv, frameDeriv_eq_zero_of_notMem_tsupport e i h, image_eq_zero_of_notMem_tsupport h,
      Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero])) (isClosed_tsupport f)

/-- The covariant derivative of a function with compact support. -/
theorem hasCompactSupport_covDeriv (A : ι → M → ℍ[ℝ]) {f : M → ℍ[ℝ]} (hf : HasCompactSupport f)
    (i : ι) : HasCompactSupport (covDeriv e A f i) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_covDeriv_subset A f i)

variable [IsManifold I ∞ M]

/-- The Laplacian of a function for a connection. -/
def covLaplacian [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ])
    (x : M) : ℍ[ℝ] :=
  covDivergence he A (covDeriv e A f) x

theorem covLaplacian_apply [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ])
    (f : M → ℍ[ℝ]) (x : M) : covLaplacian he A f x = ∑ i, (covDeriv e A (covDeriv e A f i) i x +
      frameDivergence he i x • covDeriv e A f i x) :=
  Finset.sum_congr rfl fun _ _ => add_right_comm _ _ _

/-- The Laplacian of a function with compact support. -/
theorem hasCompactSupport_covLaplacian [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)
    (A : ι → M → ℍ[ℝ]) {f : M → ℍ[ℝ]} (hf : HasCompactSupport f) :
    HasCompactSupport (covLaplacian he A f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun h => by
    have h1 := fun i h' => h (tsupport_covDeriv_subset (e := e) A f i h')
    refine hx ((covLaplacian_apply he A f x).trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [image_eq_zero_of_notMem_tsupport (h1 i), image_eq_zero_of_notMem_tsupport fun h' =>
      h1 i (tsupport_covDeriv_subset A _ i h'), smul_zero, add_zero]) (isClosed_tsupport f))

/-- The covariant derivative of a smooth function is smooth. -/
theorem contMDiff_covDeriv [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (i : ι) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (covDeriv e A f i) := by
  rw [covDeriv_eq_homDeriv]
  exact contMDiff_homDeriv he hA hA hf i

variable {f g : M → ℍ[ℝ]}

/-- The commutator of covariant derivatives. -/
theorem covDeriv_covDeriv_comm [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Fintype ι]
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i j : ι) (x : M) :
    covDeriv e A (covDeriv e A f j) i x = covDeriv e A (covDeriv e A f i) j x +
      (⁅curvature he A i j x, f x⁆ + ∑ k, structureFunction he i j k x • covDeriv e A f k x) := by
  have h := homDeriv_comm he hA hA hf i j x
  simp only [← covDeriv_eq_homDeriv] at h
  rw [Ring.lie_def, ← h]
  abel

/-- The Laplacian of a smooth function is smooth. -/
theorem contMDiff_covLaplacian [FiniteDimensional ℝ E] [Fintype ι]
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (covLaplacian he A f) := by
  have hp := fun i => contMDiff_covDeriv he hA hf i
  rw [show covLaplacian he A f = _ from funext (covLaplacian_apply he A f)]
  exact ContMDiff.sum fun i _ => (contMDiff_covDeriv he hA (hp i) i).add
    ((contMDiff_frameDivergence he i).smul (hp i))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
  (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)

include he hA hA0

/-- **Integration by parts** for covariant derivatives. -/
theorem integral_inner_covDeriv (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hfc : HasCompactSupport f) (i : ι) :
    ∫ x, ⟪covDeriv e A f i x, g x⟫ ∂frameVolume e =
      -∫ x, ⟪f x, covDeriv e A g i x + frameDivergence he i x • g x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hl : ∀ {u : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → Continuous fun x => ⁅A i x, u x⁆ :=
    fun hu => ((hA i).continuous.mul hu.continuous).sub (hu.continuous.mul (hA i).continuous)
  have h := FrameDiracType.integral_inner_frameDeriv he i hf hg hfc
  have i1 : Integrable (fun x => ⟪frameDeriv e i f x, g x⟫) (frameVolume e) :=
    ((contMDiff_frameDeriv hei hf).continuous.inner hg.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_frameDeriv e i hfc).mono fun x hx h0 => hx (by simp [h0]))
  have i2 : Integrable (fun x => ⟪f x, frameDeriv e i g x + frameDivergence he i x • g x⟫)
      (frameVolume e) :=
    (hf.continuous.inner ((contMDiff_frameDeriv hei hg).continuous.add
      ((continuous_frameDivergence he i).smul hg.continuous))).integrable_of_hasCompactSupport
      (hfc.mono fun x hx h0 => hx (by simp [h0]))
  have i3 : Integrable (fun x => ⟪f x, ⁅A i x, g x⁆⟫) (frameVolume e) :=
    (hf.continuous.inner (hl hg)).integrable_of_hasCompactSupport
      (hfc.mono fun x hx h0 => hx (by simp [h0]))
  have h1 : ∀ x, covDeriv e A g i x + frameDivergence he i x • g x =
      frameDeriv e i g x + frameDivergence he i x • g x + ⁅A i x, g x⁆ := fun x =>
    add_right_comm _ _ _
  simp only [h1, inner_add_right (𝕜 := ℝ) (E := ℍ[ℝ]) _ (_ + _)]
  simp only [covDeriv, inner_add_left, inner_lie_left (hA0 i _), ← sub_eq_add_neg]
  rw [integral_sub i1 i3, integral_add i2 i3, h]
  ring

/-- **The second derivatives in `L²`**: exchanging them produces terms with the curvature and the
structure functions. -/
theorem integral_sq_norm_covDeriv_covDeriv (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hfc : HasCompactSupport f) (i j : ι) :
    ∫ x, ‖covDeriv e A (covDeriv e A f j) i x‖ ^ 2 ∂frameVolume e =
      ∫ x, (⟪covDeriv e A (covDeriv e A f j) j x + frameDivergence he j x • covDeriv e A f j x,
          covDeriv e A (covDeriv e A f i) i x⟫ -
        ⟪covDeriv e A f j x, ⁅curvature he A i j x, covDeriv e A f i x⁆ +
          ∑ k, structureFunction he i j k x • covDeriv e A (covDeriv e A f i) k x +
          frameDivergence he i x • covDeriv e A (covDeriv e A f i) j x⟫ +
        ⟪covDeriv e A (covDeriv e A f j) i x, ⁅curvature he A i j x, f x⁆ +
          ∑ k, structureFunction he i j k x • covDeriv e A f k x⟫) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set p := covDeriv e A f
  set d := frameDivergence he
  set c := structureFunction he
  have hp : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (p k) := fun k => contMDiff_covDeriv he hA hf k
  have hpc : ∀ k, HasCompactSupport (p k) := fun k => hasCompactSupport_covDeriv (e := e) A hfc k
  have hh := fun k l => contMDiff_covDeriv he hA (hp k) l
  have hd : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (d k) := contMDiff_frameDivergence he
  have hF : ∀ {u : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅curvature he A i j x, u x⁆ := fun hu =>
    (contDiff_mul.comp_contMDiff ((contMDiff_curvature he hA i j).prodMk_space hu)).sub
      (contDiff_mul.comp_contMDiff (hu.prodMk_space (contMDiff_curvature he hA i j)))
  have hc : ∀ {u : ι → M → ℍ[ℝ]}, (∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k)) →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ∑ k, c i j k x • u k x := fun hu =>
    ContMDiff.sum fun k _ => (contMDiff_structureFunction he i j k).smul (hu k)
  set Z : M → ℍ[ℝ] := fun x => ⁅curvature he A i j x, f x⁆ + ∑ k, c i j k x • p k x
  have hZ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Z := (hF hf).add (hc hp)
  have h1 : ∀ x, covDeriv e A (covDeriv e A (p j) i) i x + d i x • covDeriv e A (p j) i x =
      covDeriv e A (covDeriv e A (p i) i) j x + d j x • covDeriv e A (p i) i x -
        d j x • covDeriv e A (p i) i x + (⁅curvature he A i j x, p i x⁆ +
          ∑ k, c i j k x • covDeriv e A (p i) k x + d i x • covDeriv e A (p i) j x) +
        (covDeriv e A Z i x + d i x • Z x) := fun x => by
    rw [show covDeriv e A (p j) i = fun y => covDeriv e A (p i) j y + Z y from
      funext fun y => covDeriv_covDeriv_comm he hA hf i j y,
      covDeriv_fun_add A ((hh i j).mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
      covDeriv_covDeriv_comm he hA (hp i) i j x, smul_add]
    abel
  have hi : ∀ {u v : M → ℍ[ℝ]}, Continuous u → Continuous v → HasCompactSupport u →
      Integrable (fun x => ⟪u x, v x⟫) (frameVolume e) := fun hu hv huc =>
    (hu.inner hv).integrable_of_hasCompactSupport (huc.mono fun x hx h0 => hx (by simp [h0]))
  have hδ : ∀ k {u : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      Continuous fun x => covDeriv e A u k x + d k x • u x := fun k u hu =>
    (contMDiff_covDeriv he hA hu k).continuous.add ((hd k).smul hu).continuous
  set W : M → ℍ[ℝ] := fun x => ⁅curvature he A i j x, p i x⁆ +
    ∑ k, c i j k x • covDeriv e A (p i) k x + d i x • covDeriv e A (p i) j x
  have hW : Continuous W := (((hF (hp i)).add (hc (hh i))).add ((hd i).smul (hh i j))).continuous
  have h2 := integral_inner_covDeriv he hA hA0 (hp j) (hh j i) (hpc j) i
  have h3 := integral_inner_covDeriv he hA hA0 (hp j) (hh i i) (hpc j) j
  have h4 := integral_inner_covDeriv he hA hA0 (hp j) hZ (hpc j) i
  have i1 := hi (hp j).continuous (hδ j (hh i i)) (hpc j)
  have i2 : Integrable (fun x => ⟪p j x, d j x • covDeriv e A (p i) i x⟫) (frameVolume e) :=
    hi (hp j).continuous ((hd j).smul (hh i i)).continuous (hpc j)
  have i3 := hi (hp j).continuous hW (hpc j)
  have i4 := hi (hp j).continuous (hδ i hZ) (hpc j)
  have i5 := hi (hh j j).continuous (hh i i).continuous (hasCompactSupport_covDeriv A (hpc j) j)
  have i6 := hi (hh j i).continuous hZ.continuous (hasCompactSupport_covDeriv A (hpc j) i)
  have h5 : ∫ x, ⟪p j x, covDeriv e A (covDeriv e A (p j) i) i x +
      d i x • covDeriv e A (p j) i x⟫ ∂frameVolume e =
      ∫ x, ⟪p j x, covDeriv e A (covDeriv e A (p i) i) j x + d j x • covDeriv e A (p i) i x⟫
        ∂frameVolume e - ∫ x, ⟪p j x, d j x • covDeriv e A (p i) i x⟫ ∂frameVolume e +
      ∫ x, ⟪p j x, W x⟫ ∂frameVolume e +
      ∫ x, ⟪p j x, covDeriv e A Z i x + d i x • Z x⟫ ∂frameVolume e := by
    have j1 : Integrable (fun x => ⟪p j x, covDeriv e A (covDeriv e A (p i) i) j x +
      d j x • covDeriv e A (p i) i x⟫ - ⟪p j x, d j x • covDeriv e A (p i) i x⟫) (frameVolume e) :=
      i1.sub i2
    have j2 : Integrable (fun x => ⟪p j x, covDeriv e A (covDeriv e A (p i) i) j x +
      d j x • covDeriv e A (p i) i x⟫ - ⟪p j x, d j x • covDeriv e A (p i) i x⟫ +
        ⟪p j x, W x⟫) (frameVolume e) := j1.add i3
    rw [← integral_sub i1 i2, ← integral_add j1 i3, ← integral_add j2 i4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [h1 x, inner_add_right _ (_ - _ + _ : ℍ[ℝ]), inner_add_right _ (_ - _ : ℍ[ℝ]),
      inner_sub_right]
    rfl
  have h6 : ∀ x, ⟪covDeriv e A (p j) j x + d j x • p j x, covDeriv e A (p i) i x⟫ -
      ⟪p j x, W x⟫ + ⟪covDeriv e A (p j) i x, Z x⟫ =
      ⟪covDeriv e A (p j) j x, covDeriv e A (p i) i x⟫ +
        ⟪p j x, d j x • covDeriv e A (p i) i x⟫ - ⟪p j x, W x⟫ +
        ⟪covDeriv e A (p j) i x, Z x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq] at h2
  refine Eq.trans ?_ (integral_congr_ae (ae_of_all _ fun x => (h6 x).symm))
  have j1 : Integrable (fun x => ⟪covDeriv e A (p j) j x, covDeriv e A (p i) i x⟫ +
    ⟪p j x, d j x • covDeriv e A (p i) i x⟫) (frameVolume e) := i5.add i2
  have j2 : Integrable (fun x => ⟪covDeriv e A (p j) j x, covDeriv e A (p i) i x⟫ +
    ⟪p j x, d j x • covDeriv e A (p i) i x⟫ - ⟪p j x, W x⟫) (frameVolume e) := j1.sub i3
  rw [integral_add j2 i6, integral_sub j1 i3, integral_add i5 i2, h2, h5, h3, h4]
  ring

end Calculus

section Estimate

/-- The norm of a commutator of quaternions. -/
theorem norm_commutator_le (p q : ℍ[ℝ]) : ‖⁅p, q⁆‖ ≤ 2 * (‖p‖ * ‖q‖) := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]
  ring

/-- The inequality of Cauchy and Schwarz for nonnegative functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (ae_of_all ν hf0)
    (ae_of_all ν hg0) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- The norm in `L²` as an integral. -/
theorem eLpNorm_two_eq_ofReal_sqrt {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {f : X → V} (hf : MemLp f 2 ν) :
    eLpNorm f 2 ν = ENNReal.ofReal (√(∫ x, ‖f x‖ ^ 2 ∂ν)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

/-- Young's inequality with a coefficient. -/
private theorem coefficient_mul_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b N s : ℝ} (ha : |a| ≤ s * N) (hb : 0 < b) (u v : V) :
    a * ⟪u, v⟫ ≤ b * ‖u‖ ^ 2 + s ^ 2 / (4 * b) * (N ^ 2 * ‖v‖ ^ 2) := by
  have h1 : a * ⟪u, v⟫ ≤ s * N * (‖u‖ * ‖v‖) := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul ha (abs_real_inner_le_norm u v) (abs_nonneg _) ((abs_nonneg a).trans ha)))
  refine h1.trans ?_
  have h2 := sq_nonneg (2 * b * ‖u‖ - s * N * ‖v‖)
  have h3 : b * ‖u‖ ^ 2 + s ^ 2 / (4 * b) * (N ^ 2 * ‖v‖ ^ 2) - s * N * (‖u‖ * ‖v‖) =
      (2 * b * ‖u‖ - s * N * ‖v‖) ^ 2 / (4 * b) := by
    field_simp
    ring
  have h4 := div_nonneg h2 (by positivity : (0 : ℝ) ≤ 4 * b)
  linarith

/-- The terms with the structure functions `c` and the divergences `d` of the frame. -/
private theorem sum_structure_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : Fin 4 → Fin 4 → V) (p : Fin 4 → V) {d : Fin 4 → ℝ} {c : Fin 4 → Fin 4 → Fin 4 → ℝ} {N : ℝ}
    (hc : ∀ i j k, |c i j k| ≤ N) (hd : ∀ i, |d i| ≤ 4 * N) :
    ∑ i, ∑ j, (⟪h j j + d j • p j, h i i⟫ - ⟪p j, ∑ k, c i j k • h k i + d i • h j i⟫ +
      ⟪h i j, ∑ k, c i j k • p k⟫) ≤ 3 / 2 * ‖∑ i, (h i i + d i • p i)‖ ^ 2 +
        800 * (N ^ 2 * ∑ i, ‖p i‖ ^ 2) + 4⁻¹ * ∑ i, ∑ j, ‖h i j‖ ^ 2 := by
  set L := ∑ i, (h i i + d i • p i)
  set P := ∑ i, ‖p i‖ ^ 2
  set Q := ∑ i, ∑ j, ‖h i j‖ ^ 2
  have h1 : ∑ i, ∑ j, ⟪h j j + d j • p j, h i i⟫ ≤ 3 / 2 * ‖L‖ ^ 2 + 32 * (N ^ 2 * P) := by
    have h2 : ∑ i, ∑ j, ⟪h j j + d j • p j, h i i⟫ = ‖L‖ ^ 2 - ∑ i, d i * ⟪L, p i⟫ := by
      have h3 : ∑ i, h i i = L - ∑ i, d i • p i := by
        simp only [L, Finset.sum_add_distrib, add_sub_cancel_right]
      simp only [← sum_inner, ← inner_sum]
      rw [h3, inner_sub_right, real_inner_self_eq_norm_sq, inner_sum]
      simp only [real_inner_smul_right, L]
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      coefficient_mul_inner_le (a := -d i) (b := 1 / 8) (s := 4) ((abs_neg _).trans_le (hd i))
        (by norm_num) L (p i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, nsmul_eq_mul] at h3
    rw [h2]
    norm_num at h3
    linarith
  have h2 : -∑ i, ∑ j, ⟪p j, ∑ k, c i j k • h k i⟫ ≤ 256 * (N ^ 2 * P) + 1 / 16 * Q := by
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
      (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        coefficient_mul_inner_le (a := -c i j k) (b := 1 / 64) (s := 1)
          ((abs_neg _).trans_le ((hc i j k).trans_eq (one_mul N).symm)) (by norm_num) (h k i) (p j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, nsmul_eq_mul] at h3
    rw [Finset.sum_comm (f := fun i k => ‖h k i‖ ^ 2)] at h3
    simp only [inner_sum, real_inner_smul_right]
    simp only [real_inner_comm (p _)] at h3
    norm_num at h3
    linarith
  have h3 : -∑ i, ∑ j, ⟪p j, d i • h j i⟫ ≤ 256 * (N ^ 2 * P) + 1 / 16 * Q := by
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
      (_ : j ∈ Finset.univ) => coefficient_mul_inner_le (a := -d i) (b := 1 / 16) (s := 4)
        ((abs_neg _).trans_le (hd i)) (by norm_num) (h j i) (p j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, nsmul_eq_mul] at h3
    rw [Finset.sum_comm (f := fun i k => ‖h k i‖ ^ 2)] at h3
    simp only [real_inner_smul_right, ← Finset.mul_sum]
    simp only [real_inner_comm (p _)] at h3
    norm_num at h3
    linarith
  have h4 : ∑ i, ∑ j, ⟪h i j, ∑ k, c i j k • p k⟫ ≤ 256 * (N ^ 2 * P) + 1 / 16 * Q := by
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
      (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        coefficient_mul_inner_le (a := c i j k) (b := 1 / 64) (s := 1)
          ((hc i j k).trans_eq (one_mul N).symm) (by norm_num) (h i j) (p k)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul] at h3
    simp only [inner_sum, real_inner_smul_right]
    norm_num at h3
    linarith
  have h5 : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, inner_add_right] at h1 ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
  {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hfc : HasCompactSupport f)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The divergences of the frame. -/
theorem abs_frameDivergence_le {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (i : Fin 4) (x : M) : |frameDivergence he i x| ≤ 4 * N :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => hN x j i j).trans_eq (by simp))

include hA hA0 hf hfc

/-- The second derivatives are bounded by the Laplacian, the curvature and lower terms. -/
theorem integral_hessian_le {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {s : ℝ} (hfs : ∀ x, ‖f x‖ ≤ s) :
    ∫ x, ∑ i, ∑ j, ‖covDeriv e A (covDeriv e A f j) i x‖ ^ 2 ∂frameVolume e ≤
      3 * ∫ x, ‖covLaplacian he A f x‖ ^ 2 ∂frameVolume e +
        (16 * ∫ x, √(energyDensity he A x) * ‖covForm e A f x‖ ^ 2 ∂frameVolume e +
          128 * (s ^ 2 * ∫ x, energyDensity he A x ∂frameVolume e) +
          1600 * (N ^ 2 * ∫ x, ‖covForm e A f x‖ ^ 2 ∂frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set p := covDeriv e A f with hp
  set h := fun i j => covDeriv e A (p j) i with hh
  set ε := energyDensity he A
  set F := curvature he A
  set d := frameDivergence he
  set c := structureFunction he
  have hps := fun k => contMDiff_covDeriv he hA hf k
  have hpc := fun k => hasCompactSupport_covDeriv (e := e) A hfc k
  have hhs := fun i j => contMDiff_covDeriv he hA (hps j) i
  have hhc := fun i j => hasCompactSupport_covDeriv (e := e) A (hpc j) i
  have hF := fun i j => (contMDiff_curvature he hA i j).continuous
  have hl : ∀ i j {u : M → ℍ[ℝ]}, Continuous u → Continuous fun x => ⁅F i j x, u x⁆ :=
    fun i j u hu => ((hF i j).mul hu).sub (hu.mul (hF i j))
  have hd : ∀ i, Continuous (d i) := continuous_frameDivergence he
  have hc : ∀ i j {u : Fin 4 → M → ℍ[ℝ]}, (∀ k, Continuous (u k)) →
      Continuous fun x => ∑ k, c i j k x • u k x := fun i j u hu =>
    continuous_finsetSum _ fun k _ => (contMDiff_structureFunction he i j k).continuous.smul (hu k)
  have hi : ∀ {u v : M → ℍ[ℝ]}, Continuous u → Continuous v → HasCompactSupport u →
      Integrable (fun x => ⟪u x, v x⟫) (frameVolume e) := fun hu hv huc =>
    (hu.inner hv).integrable_of_hasCompactSupport (huc.mono fun x hx h0 => hx (by simp [h0]))
  have i1 : ∀ i j, Integrable (fun x => ⟪h j j x + d j x • p j x, h i i x⟫) (frameVolume e) :=
    fun i j => by
      simp only [real_inner_comm (h i i _)]
      exact hi (hhs i i).continuous ((hhs j j).continuous.add ((hd j).smul (hps j).continuous))
        (hhc i i)
  have i2 := fun i j => hi (hps j).continuous (((hl i j (hps i).continuous).add
    (hc i j fun k => (hhs k i).continuous)).add ((hd i).smul (hhs j i).continuous)) (hpc j)
  have i3 := fun i j => hi (hhs i j).continuous ((hl i j hf.continuous).add
    (hc i j fun k => (hps k).continuous)) (hhc i j)
  have i4 : ∀ i j, Integrable (fun x => ‖h i j x‖ ^ 2) (frameVolume e) := fun i j =>
    (hi (hhs i j).continuous (hhs i j).continuous (hhc i j)).congr
      (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have i5 : Integrable (fun x => ‖covLaplacian he A f x‖ ^ 2) (frameVolume e) := by
    have h1 := (contMDiff_covLaplacian he hA hf).continuous
    exact (hi h1 h1 (hasCompactSupport_covLaplacian he A hfc)).congr
      (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have hPc : Continuous fun x => ‖covForm e A f x‖ ^ 2 :=
    (continuous_covForm he (fun i => (hA i).continuous) hf).norm.pow 2
  have hPs : HasCompactSupport fun x => ‖covForm e A f x‖ ^ 2 :=
    (hasCompactSupport_covForm (e := e) A hfc).mono fun x hx h0 => hx (by simp [h0])
  have i6 : Integrable (fun x => √(ε x) * ‖covForm e A f x‖ ^ 2) (frameVolume e) := by
    have h1 : Continuous ε :=
      continuous_finsetSum _ fun i _ => ((hF _ _).norm.pow 2).add ((hF _ _).norm.pow 2)
    exact (h1.sqrt.mul hPc).integrable_of_hasCompactSupport (hPs.mul_left (f := fun x => √(ε x)))
  have i7 : Integrable (fun x => ‖covForm e A f x‖ ^ 2) (frameVolume e) :=
    hPc.integrable_of_hasCompactSupport hPs
  have i8 := integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ
    fun j _ => i4 i j
  set T : Fin 4 → Fin 4 → M → ℝ := fun i j x => ⟪h j j x + d j x • p j x, h i i x⟫ -
    ⟪p j x, ⁅F i j x, p i x⁆ + ∑ k, c i j k x • h k i x + d i x • h j i x⟫ +
    ⟪h i j x, ⁅F i j x, f x⁆ + ∑ k, c i j k x • p k x⟫ with hT
  have i9 : ∀ i j, Integrable (T i j) (frameVolume e) := fun i j =>
    ((i1 i j).sub (i2 i j)).add (i3 i j)
  have key : ∫ x, ∑ i, ∑ j, ‖h i j x‖ ^ 2 ∂frameVolume e =
      ∫ x, ∑ i, ∑ j, T i j x ∂frameVolume e := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i4 i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i9 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i4 i j, integral_finsetSum _ fun j _ => i9 i j]
    exact Finset.sum_congr rfl fun j _ => integral_sq_norm_covDeriv_covDeriv he hA hA0 hf hfc i j
  have hpt : ∀ x, ∑ i, ∑ j, T i j x ≤ 3 / 2 * ‖covLaplacian he A f x‖ ^ 2 +
        (8 * (√(ε x) * ‖covForm e A f x‖ ^ 2) + 64 * (s ^ 2 * ε x) +
          800 * (N ^ 2 * ‖covForm e A f x‖ ^ 2)) +
        2⁻¹ * ∑ i, ∑ j, ‖h i j x‖ ^ 2 := fun x => by
    have h0 : ∀ i j, ‖F i j x‖ ≤ √(ε x) := fun i j =>
      Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i j x)
    have h2 : ∀ i j, -⟪p j x, ⁅F i j x, p i x⁆⟫ ≤ √(ε x) * (‖p i x‖ ^ 2 + ‖p j x‖ ^ 2) :=
      fun i j => by
      have h3 := (abs_real_inner_le_norm (p j x) ⁅F i j x, p i x⁆).trans
        (mul_le_mul_of_nonneg_left (norm_commutator_le _ _) (norm_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right (h0 i j)
        (mul_nonneg (norm_nonneg (p i x)) (norm_nonneg (p j x)))
      have h5 := mul_nonneg (Real.sqrt_nonneg (ε x)) (sq_nonneg (‖p i x‖ - ‖p j x‖))
      nlinarith [neg_abs_le ⟪p j x, ⁅F i j x, p i x⁆⟫]
    have h6 : ∀ i j, ⟪h i j x, ⁅F i j x, f x⁆⟫ ≤ 4⁻¹ * ‖h i j x‖ ^ 2 + 4 * (s ^ 2 * ε x) :=
      fun i j => by
      have h3 := (real_inner_le_norm (h i j x) ⁅F i j x, f x⁆).trans
        (mul_le_mul_of_nonneg_left (norm_commutator_le _ _) (norm_nonneg _))
      have h4 : (‖F i j x‖ * ‖f x‖) ^ 2 ≤ s ^ 2 * ε x := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hfs x) 2)
          (sq_norm_curvature_le he A i j x) (sq_nonneg _) (sq_nonneg _)
      nlinarith [sq_nonneg (‖h i j x‖ - 4 * (‖F i j x‖ * ‖f x‖))]
    have h7 : ‖covForm e A f x‖ ^ 2 = ∑ i, ‖p i x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (h2 i j) (h6 i j)
    have h9 := sum_structure_le (fun i j => h i j x) (fun i => p i x) (fun i j k => hN x i j k)
      fun i => abs_frameDivergence_le he hN i x
    rw [← covLaplacian_apply, ← h7] at h9
    have h10 : ∑ i, ∑ j, T i j x = ∑ i, ∑ j, (-⟪p j x, ⁅F i j x, p i x⁆⟫ +
        ⟪h i j x, ⁅F i j x, f x⁆⟫) + ∑ i, ∑ j, (⟪h j j x + d j x • p j x, h i i x⟫ -
          ⟪p j x, ∑ k, c i j k x • h k i x + d i x • h j i x⟫ +
          ⟪h i j x, ∑ k, c i j k x • p k x⟫) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hT, add_assoc, inner_add_right]
      ring
    rw [h10]
    simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← h7, nsmul_eq_mul] at h8 h9 ⊢
    push_cast at h8
    linarith
  have j1 : Integrable (fun x => 3 / 2 * ‖covLaplacian he A f x‖ ^ 2) (frameVolume e) :=
    i5.const_mul _
  have j2 : Integrable (fun x => 8 * (√(ε x) * ‖covForm e A f x‖ ^ 2)) (frameVolume e) :=
    i6.const_mul _
  have j3 : Integrable (fun x => 64 * (s ^ 2 * ε x)) (frameVolume e) := (hE.const_mul _).const_mul _
  have j4 : Integrable (fun x => 800 * (N ^ 2 * ‖covForm e A f x‖ ^ 2)) (frameVolume e) :=
    (i7.const_mul _).const_mul _
  have j5 : Integrable (fun x => 2⁻¹ * ∑ i, ∑ j, ‖h i j x‖ ^ 2) (frameVolume e) := i8.const_mul _
  have h9 := integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    i9 i j) ((j1.add ((j2.add j3).add j4)).add j5) hpt
  simp only [Pi.add_apply] at h9
  have j6 : Integrable (fun x => 8 * (√(ε x) * ‖covForm e A f x‖ ^ 2) + 64 * (s ^ 2 * ε x))
    (frameVolume e) := j2.add j3
  have j7 : Integrable (fun x => 8 * (√(ε x) * ‖covForm e A f x‖ ^ 2) + 64 * (s ^ 2 * ε x) +
    800 * (N ^ 2 * ‖covForm e A f x‖ ^ 2)) (frameVolume e) := j6.add j4
  have j8 : Integrable (fun x => 3 / 2 * ‖covLaplacian he A f x‖ ^ 2 +
    (8 * (√(ε x) * ‖covForm e A f x‖ ^ 2) + 64 * (s ^ 2 * ε x) +
      800 * (N ^ 2 * ‖covForm e A f x‖ ^ 2))) (frameVolume e) := j1.add j7
  rw [← key, integral_add j8 j5, integral_add j1 j7, integral_add j6 j4, integral_add j2 j3] at h9
  simp only [integral_const_mul] at h9
  linarith

/-- The first derivatives in `L⁴`, by parts. -/
theorem integral_norm_covForm_four_le {s : ℝ} (hfs : ∀ x, ‖f x‖ ≤ s) :
    ∫ x, (‖covForm e A f x‖ ^ 2) ^ 2 ∂frameVolume e ≤
      s * ∫ x, ‖covForm e A f x‖ ^ 2 * (‖covLaplacian he A f x‖ +
        2 * √(∑ i, ∑ j, ‖covDeriv e A (covDeriv e A f j) i x‖ ^ 2)) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set p := covDeriv e A f with hp
  set h := fun i j => covDeriv e A (p j) i with hh
  set P : M → ℝ := fun x => ‖covForm e A f x‖ ^ 2
  have hps := fun k => contMDiff_covDeriv he hA hf k
  have hpc := fun k => hasCompactSupport_covDeriv (e := e) A hfc k
  have hhs : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h i j) := fun i j =>
    contMDiff_covDeriv he hA (hps j) i
  have hP : ∀ x, P x = ∑ j, ⟪p j x, p j x⟫ := fun x => by
    simp only [real_inner_self_eq_norm_sq]
    exact PiLp.norm_sq_eq_of_L2 _ _
  have hin : ∀ {u v : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪u x, v x⟫ := fun hu hv =>
    contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hu hv
  have hPs : ContMDiff I 𝓘(ℝ) ∞ P := by
    rw [show P = fun x => ∑ j, ⟪p j x, p j x⟫ from funext hP]
    exact ContMDiff.sum fun j _ => hin (hps j) (hps j)
  have hdP : ∀ i x, frameDeriv e i P x = ∑ j, 2 * ⟪p j x, h i j x⟫ := fun i x => by
    rw [show P = fun x => ∑ j, ⟪p j x, p j x⟫ from funext hP, frameDeriv_finsetSum e i _ fun j _ =>
      (hin (hps j) (hps j)).mdifferentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frameDeriv_fun_inner (hA0 i x) ((hps j).mdifferentiableAt (by simp))
      ((hps j).mdifferentiableAt (by simp)), real_inner_comm, two_mul]
  have hi : ∀ {u v : M → ℍ[ℝ]}, Continuous u → Continuous v → HasCompactSupport u →
      Integrable (fun x => ⟪u x, v x⟫) (frameVolume e) := fun hu hv huc =>
    (hu.inner hv).integrable_of_hasCompactSupport (huc.mono fun x hx h0 => hx (by simp [h0]))
  have hsm : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => P y • p i y := fun i => hPs.smul (hps i)
  have i1 := fun i => hi (hps i).continuous (hsm i).continuous (hpc i)
  set D : Fin 4 → M → ℍ[ℝ] := fun i x => covDeriv e A (fun y => P y • p i y) i x +
    frameDivergence he i x • P x • p i x with hD
  have i2 : ∀ i, Integrable (fun x => ⟪f x, D i x⟫) (frameVolume e) := fun i =>
    hi hf.continuous ((contMDiff_covDeriv he hA (hsm i) i).continuous.add
      ((continuous_frameDivergence he i).smul (hsm i).continuous)) hfc
  have h2 : ∫ x, P x ^ 2 ∂frameVolume e = ∫ x, -∑ i, ⟪f x, D i x⟫ ∂frameVolume e := by
    rw [integral_neg, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib,
      ← Finset.sum_congr rfl fun i _ => integral_inner_covDeriv he hA hA0 hf (hsm i) hfc i,
      ← integral_finsetSum _ fun i _ => i1 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, ← Finset.mul_sum, sq]
    exact congrArg _ (hP x)
  have h3 : ∀ x, -∑ i, ⟪f x, D i x⟫ ≤
      s * (P x * (‖covLaplacian he A f x‖ + 2 * √(∑ i, ∑ j, ‖h i j x‖ ^ 2))) := fun x => by
    have h4 : ∀ i, covDeriv e A (fun y => P y • p i y) i x =
        P x • h i i x + (∑ j, 2 * ⟪p j x, h i j x⟫) • p i x := fun i => by
      rw [covDeriv_fun_smul A (hPs.mdifferentiableAt (by simp))
        ((hps i).mdifferentiableAt (by simp)), hdP]
    have hs0 : 0 ≤ s := (norm_nonneg _).trans (hfs x)
    have hP0 : 0 ≤ P x := sq_nonneg _
    have h5 : -⟪f x, covLaplacian he A f x⟫ ≤ s * ‖covLaplacian he A f x‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hfs x) (norm_nonneg _)))
    have h6 : ∀ i j, -(2 * ⟪p j x, h i j x⟫ * ⟪f x, p i x⟫) ≤
        2 * s * (‖p i x‖ * ‖p j x‖ * ‖h i j x‖) := fun i j => by
      have h7 := mul_le_mul (abs_real_inner_le_norm (p j x) (h i j x))
        ((abs_real_inner_le_norm (f x) (p i x)).trans
          (mul_le_mul_of_nonneg_right (hfs x) (norm_nonneg _))) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h7
      nlinarith [neg_abs_le (⟪p j x, h i j x⟫ * ⟪f x, p i x⟫)]
    have h8 : ∑ i, ∑ j, ‖p i x‖ * ‖p j x‖ * ‖h i j x‖ ≤ P x * √(∑ i, ∑ j, ‖h i j x‖ ^ 2) := by
      have h9 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun z : Fin 4 × Fin 4 => ‖p z.1 x‖ * ‖p z.2 x‖) fun z => ‖h z.1 z.2 x‖
      have h10 : ∑ i, ∑ j, (‖p i x‖ * ‖p j x‖) ^ 2 = P x ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hP, real_inner_self_eq_norm_sq]
        ring
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h9
      rwa [h10, Real.sqrt_sq hP0] at h9
    have h11 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h6 i j
    simp only [← Finset.mul_sum, Finset.sum_neg_distrib] at h11
    have h12 : ∑ i, ⟪f x, D i x⟫ =
        P x * ⟪f x, covLaplacian he A f x⟫ + ∑ i, ∑ j, 2 * ⟪p j x, h i j x⟫ * ⟪f x, p i x⟫ := by
      rw [covLaplacian_apply, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hD, h4, inner_add_right, real_inner_smul_right, ← Finset.sum_mul]
      ring
    rw [h12]
    nlinarith [mul_le_mul_of_nonneg_left h5 hP0, mul_le_mul_of_nonneg_left h8 hs0]
  rw [h2, ← integral_const_mul]
  refine integral_mono ?_ ?_ h3
  · exact (integrable_finsetSum _ fun i _ => i2 i).neg
  · have hh0 := (contMDiff_covLaplacian he hA hf).continuous
    refine (Continuous.integrable_of_hasCompactSupport (hPs.continuous.mul (hh0.norm.add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hhs i j).continuous.norm.pow 2).sqrt))) ((hasCompactSupport_covForm (e := e) A hfc).mono
          fun x hx h0 => hx (by simp [P, h0]))).const_mul s

/-- **The first derivatives in `L⁴`** are bounded by the Laplacian and themselves in `L²`, the
supremum of the function and the energy of the connection. -/
theorem eLpNorm_covForm_four_sq_le {N : ℝ≥0}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {s ν : ℝ≥0}
    (hfs : ∀ x, ‖f x‖ ≤ s) (hν : ∫ x, energyDensity he A x ∂frameVolume e ≤ ν ^ 2) :
    eLpNorm (covForm e A f) 4 (frameVolume e) ^ 2 ≤
      s * (5 * eLpNorm (covLaplacian he A f) 2 (frameVolume e) + 72 * (s * ν) +
        80 * (N * eLpNorm (covForm e A f) 2 (frameVolume e))) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  have hAc := fun i => (hA i).continuous
  have hhs := fun i j => (contMDiff_covDeriv he hA (contMDiff_covDeriv he hA hf j) i).continuous
  have hL : MemLp (covLaplacian he A f) 2 μ := (contMDiff_covLaplacian he hA
    hf).continuous.memLp_of_hasCompactSupport (hasCompactSupport_covLaplacian he A hfc)
  set P : M → ℝ := fun x => ‖covForm e A f x‖ ^ 2
  set R : M → ℝ := fun x => √(∑ i, ∑ j, ‖covDeriv e A (covDeriv e A f j) i x‖ ^ 2)
  have hPc : Continuous P := (continuous_covForm he hAc hf).norm.pow 2
  have hP : MemLp P 2 μ := hPc.memLp_of_hasCompactSupport
    ((hasCompactSupport_covForm (e := e) A hfc).mono fun x hx h0 => hx (by simp [P, h0]))
  have hR : MemLp R 2 μ := by
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hhs i j).norm.pow 2).sqrt.memLp_of_hasCompactSupport (HasCompactSupport.intro hfc
        fun x hx => ?_)
    have h0 : ∀ i j, covDeriv e A (covDeriv e A f j) i x = 0 := fun i j =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hx (tsupport_covDeriv_subset A f j (tsupport_covDeriv_subset A _ i h))
    simp [h0]
  have hε : MemLp (fun x => √(energyDensity he A x)) 2 μ := by
    have hF := fun i j => (contMDiff_curvature he hA i j).continuous
    have hc : Continuous (energyDensity he A) :=
      continuous_finsetSum _ fun i _ => ((hF _ _).norm.pow 2).add ((hF _ _).norm.pow 2)
    refine (memLp_two_iff_integrable_sq_norm hc.sqrt.aestronglyMeasurable).2
      (hE.congr (ae_of_all _ fun x => ?_))
    show _ = ‖√(energyDensity he A x)‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (energyDensity_nonneg he A x)]
  have hP0 : ∀ x, 0 ≤ P x := fun x => sq_nonneg _
  have h1 := integral_hessian_le he hA hA0 hf hfc hN hE hfs
  have h2 := integral_norm_covForm_four_le he hA hA0 hf hfc hfs
  have h3 := integral_mul_le_sqrt_mul_sqrt hP0 (fun x => norm_nonneg (covLaplacian he A f x)) hP
    hL.norm
  have h4 := integral_mul_le_sqrt_mul_sqrt hP0 (fun x => Real.sqrt_nonneg _) hP hR
  have h5 := integral_mul_le_sqrt_mul_sqrt (fun x => Real.sqrt_nonneg (energyDensity he A x)) hP0
    hε hP
  have h6 : ∀ x, R x ^ 2 = ∑ i, ∑ j, ‖covDeriv e A (covDeriv e A f j) i x‖ ^ 2 := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have h7 : ∀ x, √(energyDensity he A x) ^ 2 = energyDensity he A x := fun x =>
    Real.sq_sqrt (energyDensity_nonneg he A x)
  have i1 : Integrable (fun x => P x * ‖covLaplacian he A f x‖) μ := hP.integrable_mul hL.norm
  have i2 : Integrable (fun x => P x * R x) μ := hP.integrable_mul hR
  have h8 : ∫ x, P x * (‖covLaplacian he A f x‖ + 2 * R x) ∂μ =
      ∫ x, P x * ‖covLaplacian he A f x‖ ∂μ + 2 * ∫ x, P x * R x ∂μ := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [h8] at h2
  simp only [h7] at h5
  simp only [← h6] at h1
  set Y := √(∫ x, P x ^ 2 ∂μ)
  set D := √(∫ x, ‖covLaplacian he A f x‖ ^ 2 ∂μ) with hDdef
  set X := √(∫ x, R x ^ 2 ∂μ)
  have hY : Y ^ 2 = ∫ x, P x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hD : D ^ 2 = ∫ x, ‖covLaplacian he A f x‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hX : X ^ 2 = ∫ x, R x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  set Z := √(∫ x, P x ∂μ) with hZdef
  have hZ : Z ^ 2 = ∫ x, P x ∂μ := Real.sq_sqrt (integral_nonneg hP0)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hs0 := s.coe_nonneg
  have hν0 := ν.coe_nonneg
  have hN0 := N.coe_nonneg
  have h9 : Y ≤ s * (D + 2 * X) := by
    rcases hY0.eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_left ?_ h
      have h11 := hY.trans_le (h2.trans (mul_le_mul_of_nonneg_left
        (add_le_add h3 (mul_le_mul_of_nonneg_left h4 zero_le_two)) hs0))
      nlinarith
  have h10 : X ≤ 2 * D + 36 * (s * ν) + 40 * (N * Z) := by
    have h11 := h5.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hν0).2 hν) hY0)
    have h12 : X ^ 2 ≤ 3 * D ^ 2 + (16 * (ν * (s * (D + 2 * X))) + 128 * (s ^ 2 * ν ^ 2) +
        1600 * (N ^ 2 * Z ^ 2)) := by
      rw [hX, hD, hZ]
      refine h1.trans ?_
      have h13 := mul_le_mul_of_nonneg_left h9 hν0
      have h14 := mul_le_mul_of_nonneg_left hν (sq_nonneg (s : ℝ))
      linarith
    have h15 : (X - 16 * (s * ν)) ^ 2 ≤ (2 * D + 20 * (s * ν) + 40 * (N * Z)) ^ 2 := by
      have h16 := mul_nonneg hs0 hν0
      have h17 := mul_nonneg hN0 hZ0
      nlinarith [mul_nonneg h16 hD0, sq_nonneg D, sq_nonneg (s * ν : ℝ), mul_nonneg h17 hD0,
        mul_nonneg h17 h16]
    have h17 := abs_le_of_sq_le_sq' h15 (by positivity)
    linarith [h17.2]
  have h11 : eLpNorm (covForm e A f) 4 μ ^ 2 = ENNReal.ofReal Y := by
    have h12 := eLpNorm_norm_rpow (μ := μ) (p := 2) (covForm e A f) (q := 2) two_pos
    simp only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat] at h12
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← h12, eLpNorm_two_eq_ofReal_sqrt hP]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [h11, eLpNorm_two_eq_ofReal_sqrt hL,
    eLpNorm_two_eq_ofReal_sqrt (memLp_covForm he hAc hf hfc 2), ← hDdef, ← hZdef,
    ← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := ν), ← ENNReal.ofReal_coe_nnreal (p := N), ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_ofNat 72,
    ← ENNReal.ofReal_ofNat 80, ← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul hN0,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hs0]
  refine ENNReal.ofReal_le_ofReal (h9.trans (mul_le_mul_of_nonneg_left ?_ hs0))
  linarith

end Estimate

end FurtherProofs.PropertyP
