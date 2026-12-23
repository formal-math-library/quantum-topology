/-
The derivative of functions which intertwine two connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary

/-!
# Functions between two connections

A function `f` with values in the quaternions is a homomorphism from the bundle with the connection
`B` to the one with the connection `A`; its covariant derivative is `df + A f - f B`.  The form
`f* (df + A f - f B)` generalises the difference of `B` and the transform of `A` by `f`, which it is
for unit functions.

## Main definition

* `FurtherProofs.PropertyP.homDeriv e A B f`: the covariant derivative.

## Main results

* `FurtherProofs.PropertyP.homDeriv_comm`: its commutator is the difference of the curvatures.
* `FurtherProofs.PropertyP.covExtDeriv_star_mul_homDeriv`: the exterior derivative of the form.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- The covariant derivative `df + A f - f B` of the function `f`. -/
def homDeriv (e : ι → (x : M) → TangentSpace I x) (A B : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (i : ι)
    (x : M) : ℍ[ℝ] :=
  frameDeriv e i f x + A i x * f x - f x * B i x

theorem homDeriv_apply (e : ι → (x : M) → TangentSpace I x) (A B : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ])
    (i : ι) (x : M) :
    homDeriv e A B f i x = frameDeriv e i f x + A i x * f x - f x * B i x := rfl

/-- The case of a function with values in the endomorphisms of one bundle. -/
theorem covDeriv_eq_homDeriv (e : ι → (x : M) → TangentSpace I x) (A : ι → M → ℍ[ℝ])
    (f : M → ℍ[ℝ]) : covDeriv e A f = homDeriv e A A f := by
  funext k y
  rw [covDeriv, homDeriv_apply, Ring.lie_def, add_sub_assoc]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Fintype ι] in
theorem contMDiff_homDeriv (he : IsLocalFrameOn I E ∞ e univ) {A B : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (homDeriv e A B f i) :=
  ((contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hf).add
    (contDiff_mul.comp_contMDiff ((hA i).prodMk_space hf))).sub
    (contDiff_mul.comp_contMDiff (hf.prodMk_space (hB i)))

/-- **The commutator of the derivatives** is the difference of the curvatures. -/
theorem homDeriv_comm (he : IsLocalFrameOn I E ∞ e univ) {A B : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i j : ι) (x : M) :
    homDeriv e A B (homDeriv e A B f j) i x - homDeriv e A B (homDeriv e A B f i) j x -
        ∑ k, structureFunction he i j k x • homDeriv e A B f k x =
      curvature he A i j x * f x - f x * curvature he B i j x := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x := (hf x).mdifferentiableAt (by simp)
  have hAd : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := fun k =>
    (hA k x).mdifferentiableAt (by simp)
  have hBd : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (B k) x := fun k =>
    (hB k x).mdifferentiableAt (by simp)
  have hdd : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e k f) x := fun k =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hf x).mdifferentiableAt (by simp)
  have key : ∀ k l, frameDeriv e k (homDeriv e A B f l) x =
      frameDeriv e k (frameDeriv e l f) x +
        (A l x * frameDeriv e k f x + frameDeriv e k (A l) x * f x) -
        (f x * frameDeriv e k (B l) x + frameDeriv e k f x * B l x) := fun k l => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => A l y * f y) x :=
      ((hAd l).hasMFDerivAt.mul' hfd.hasMFDerivAt).mdifferentiableAt
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => -(f y * B l y)) x :=
      (hfd.hasMFDerivAt.mul' (hBd l).hasMFDerivAt).mdifferentiableAt.neg
    have h3 : frameDeriv e k (fun y => -(f y * B l y)) x =
        -frameDeriv e k (fun y => f y * B l y) x :=
      frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hfd.hasMFDerivAt.mul' (hBd l).hasMFDerivAt).mdifferentiableAt
    have h4 := frameDeriv_fun_add e k ((hdd l).add h1) h2
    have h5 := frameDeriv_fun_add e k (hdd l) h1
    rw [h3, frameDeriv_fun_mul e k hfd (hBd l)] at h4
    rw [frameDeriv_fun_mul e k (hAd l) hfd] at h5
    have h6 : homDeriv e A B f l = fun y => (frameDeriv e l f + fun y => A l y * f y) y +
        -(f y * B l y) := funext fun y => sub_eq_add_neg _ _
    rw [h6, h4]
    refine (congrArg (· + _) h5).trans ?_
    rw [sub_eq_add_neg]
  have hc : frameDeriv e i (frameDeriv e j f) x = frameDeriv e j (frameDeriv e i f) x +
      ∑ k, structureFunction he i j k x • frameDeriv e k f x := by
    rw [← frameDeriv_frameDeriv_sub he i j hf x]
    abel
  have hs : ∑ k, structureFunction he i j k x • homDeriv e A B f k x =
      ∑ k, structureFunction he i j k x • frameDeriv e k f x +
        (∑ k, structureFunction he i j k x • A k x) * f x -
        f x * ∑ k, structureFunction he i j k x • B k x := by
    simp only [homDeriv, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [hs, homDeriv_apply e A B (homDeriv e A B f j), homDeriv_apply e A B (homDeriv e A B f i),
    key, key, hc]
  simp only [homDeriv_apply, curvature, extDeriv, Ring.lie_def]
  noncomm_ring

/-- The covariant exterior derivative of a covariant derivative is the bracket with the
curvature. -/
theorem covExtDeriv_covDeriv (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (i j : ι) (x : M) :
    covExtDeriv he A (covDeriv e A f) i j x = ⁅curvature he A i j x, f x⁆ := by
  rw [Ring.lie_def, ← homDeriv_comm he hA hA hf i j x, covDeriv_eq_homDeriv, covExtDeriv, extDeriv,
    homDeriv_apply e A A (homDeriv e A A f j), homDeriv_apply e A A (homDeriv e A A f i),
    Ring.lie_def, Ring.lie_def]
  abel

/-- **The exterior derivative of the form `f* (df + A f - f B)`.** -/
theorem covExtDeriv_star_mul_homDeriv (he : IsLocalFrameOn I E ∞ e univ) {A B : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (hA0 : ∀ i x, (A i x).re = 0) (hB0 : ∀ i x, (B i x).re = 0)
    {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i j : ι) (x : M) :
    covExtDeriv he B (fun k y => star (f y) * homDeriv e A B f k y) i j x =
      star (homDeriv e A B f i x) * homDeriv e A B f j x -
        star (homDeriv e A B f j x) * homDeriv e A B f i x +
        star (f x) * (curvature he A i j x * f x - f x * curvature he B i j x) := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x := (hf x).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (f y)) x :=
    (conjugation.contDiff.comp_contMDiff hf x).mdifferentiableAt (by simp)
  have hst : ∀ k, frameDeriv e k (fun y => star (f y)) x = star (frameDeriv e k f x) := fun k =>
    frameDeriv_clm_apply e k conjugation hfd
  have hhd : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (homDeriv e A B f k) x := fun k =>
    (contMDiff_homDeriv he hA hB hf k x).mdifferentiableAt (by simp)
  have himag : ∀ {v : ℍ[ℝ]}, v.re = 0 → star v = -v := fun {v} hv => Quaternion.star_eq_neg.2 hv
  have hc := homDeriv_comm he hA hB hf i j x
  have key : ∀ k l, frameDeriv e k (fun y => star (f y) * homDeriv e A B f l y) x =
      star (f x) * frameDeriv e k (homDeriv e A B f l) x +
        star (frameDeriv e k f x) * homDeriv e A B f l x := fun k l => by
    rw [frameDeriv_fun_mul e k hsd (hhd l), hst]
  have hstar : ∀ k, star (frameDeriv e k f x) = star (homDeriv e A B f k x) + star (f x) * A k x -
      B k x * star (f x) := fun k => by
    simp only [homDeriv_apply, star_add, star_sub, star_mul, himag (hA0 k x), himag (hB0 k x)]
    noncomm_ring
  have hsum : ∑ k, structureFunction he i j k x • (star (f x) * homDeriv e A B f k x) =
      star (f x) * ∑ k, structureFunction he i j k x • homDeriv e A B f k x := by
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [covExtDeriv, extDeriv, key, key, hsum, hstar, hstar, ← hc,
    homDeriv_apply e A B (homDeriv e A B f j), homDeriv_apply e A B (homDeriv e A B f i),
    Ring.lie_def, Ring.lie_def]
  noncomm_ring

end FurtherProofs.PropertyP
