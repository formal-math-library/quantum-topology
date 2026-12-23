/-
Necks over one surface whose frame is turned.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.AnnulusLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar

/-!
# Turned necks

The frame of the surface of a neck is turned by a map to the circle, and the left label of the neck
is divided by this map.  The product of the surface and a circle does not change: only the angle is
turned.

## Main definition

* `FurtherProofs.PropertyP.SurfaceNeck.IsTurned`

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsTurned.exists_isCircleProduct`: the cylinders over the
  product with the circle are the same, and so are the two necks.
* `FurtherProofs.PropertyP.SurfaceNeck.IsTurned.exists_isPart`: the map between the two necks.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The neck `K'` is `K` with the frame turned by the map `u` to the circle, and its left label is
that of `K` divided by `u`. -/
structure SurfaceNeck.IsTurned (K K' : SurfaceNeck) (u : K → ℂ) (i : K' → K) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u
  norm_eq_one (s : K) : ‖u s‖ = 1
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i
  bijective : Function.Bijective i
  right_eq : IsSquareTimes univ (fun s => K.right (i s)) K'.right
  left_eq : IsSquareTimes univ (fun s => K.left (i s) * conj (u (i s))) K'.left
  normal_eq (j : Fin 3) (s : K') : K'.normal j s = K.normal j (i s)
  mfderiv_eq (j : Fin 3) (s : K') : mfderiv (𝓡 2) (𝓡 2) i s (K'.tangent j s) = ∑ k : Fin 3,
    normalMatrix (normalField K.normal (i s)) (u (i s)) j.succ k.succ • K.tangent k (i s)

/-- Frames which differ by a shear are joined by a segment of frames. -/
private theorem linearIndependent_shear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f f' : Fin 3 → V} (hf : LinearIndependent ℝ f) {n β : Fin 3 → ℝ} (hn : ∑ i, n i * n i = 1)
    (h : ∑ i, n i • f' i = ∑ i, n i • f i) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det)
    (hβ : ∀ i, ∑ j, A i j • f' j = ∑ j, A i j • f j + β i • ∑ k, n k • f k) (t : ℝ) :
    LinearIndependent ℝ fun i => f i + t • (f' i - f i) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin 3 → ℝ, ∀ i, f' i - f i = γ i • ∑ k, n k • f k := by
    refine ⟨fun i => ∑ j, A⁻¹ i j * β j, fun i => ?_⟩
    have h1 : ∀ g : Fin 3 → V, g i = ∑ j, A⁻¹ i j • ∑ k, A j k • g k := fun g => by
      rw [sum_smul_sum_smul, Matrix.nonsing_inv_mul _ hA]
      simp [Matrix.one_apply]
    rw [h1 f', h1 f]
    simp only [hβ, smul_add, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_smul,
      mul_smul]
  have h1 : ∀ (c : Fin 3 → ℝ) (r : ℝ), ∑ i, c i • f i + r • ∑ k, n k • f k = 0 →
      ∀ i, c i = -(r * n i) := fun c r hc i => by
    refine eq_neg_of_add_eq_zero_left (Fintype.linearIndependent_iff.1 hf
      (fun i => c i + r * n i) ?_ i)
    rw [← hc]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have h2 : ∑ i, n i * γ i = 0 := by
    have h3 := h1 (fun _ => 0) (∑ i, n i * γ i) (by
      rw [← sub_eq_zero.2 h, ← Finset.sum_sub_distrib, Finset.sum_smul]
      simp only [← smul_sub, hγ, zero_smul, Finset.sum_const_zero, zero_add, mul_smul])
    have h4 : ∑ k, (∑ i, n i * γ i) * n k * n k = 0 := Finset.sum_eq_zero fun k _ => by
      rw [neg_eq_zero.1 (h3 k).symm, zero_mul]
    simpa only [mul_assoc, ← Finset.mul_sum, hn, mul_one] using h4
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h3 := h1 c (t * ∑ i, c i * γ i) (by
    rw [← hc]
    simp only [hγ, smul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul, smul_smul]
    simp only [mul_left_comm])
  have h4 : ∑ i, c i * γ i = 0 := by
    refine (Finset.sum_congr rfl fun i _ => congrArg (· * γ i) (h3 i)).trans ?_
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, h2, mul_zero, neg_zero]
  intro i
  rw [h3, h4, mul_zero, zero_mul, neg_zero]

/-- The rotation about the normal does not change the normal. -/
private theorem sum_normalMatrix_mul {S : Type} {n : Fin 3 → S → ℝ} {s : S}
    (hs : normalField n s * normalField n s = -1) {c : ℂ} (hc : ‖c‖ = 1) (i : Fin 3) :
    ∑ j : Fin 3, normalMatrix (normalField n s) c i.succ j.succ * n j s = n i s ∧
      ∑ j : Fin 3, n j s * normalMatrix (normalField n s) c j.succ i.succ = n i s := by
  have h1 := (im_of_mul_self hs).2
  simp only [normalField] at h1
  rw [normalMatrix_eq_of hs hc]
  constructor <;> rw [Fin.sum_univ_three] <;> fin_cases i <;> simp [normalField] <;> first
    | linear_combination (1 - c.re) * n 0 s * h1
    | linear_combination (1 - c.re) * n 1 s * h1
    | linear_combination (1 - c.re) * n 2 s * h1

private theorem exp_arg {c : ℂ} (hc : ‖c‖ = 1) : Complex.exp (Complex.arg c * Complex.I) = c := by
  have h := Complex.norm_mul_exp_arg_mul_I c
  rwa [hc, Complex.ofReal_one, one_mul] at h

private theorem mul_exp_sub_arg {c : ℂ} (hc : ‖c‖ = 1) (x : ℝ) :
    c * Complex.exp ((x - Complex.arg c : ℝ) * Complex.I) = Complex.exp (x * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_arg hc]
  exact mul_div_cancel₀ _ (norm_ne_zero_iff.1 (hc ▸ one_ne_zero))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K K' : SurfaceNeck} {u : K → ℂ} {i : K' → K} {J : K × ℝ → N}

/-- Near a point a map to the circle has a smooth angle. -/
private theorem exists_angle (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u) (hu1 : ∀ s, ‖u s‖ = 1) (s₀ : K) :
    ∃ ψ : K → ℝ, ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ ψ s₀ ∧ ψ s₀ = Complex.arg (u s₀) ∧
      ∀ s, Complex.exp (ψ s * Complex.I) = u s := by
  have h1 : u s₀ * conj (u s₀) = 1 := by
    rw [Complex.mul_conj', hu1, Complex.ofReal_one, one_pow]
  refine ⟨fun s => (Complex.log (u s * conj (u s₀))).im + Complex.arg (u s₀), ?_, ?_, fun s => ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z * conj (u s₀))).im) (u s₀) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ (((Complex.contDiffAt_log (n := ∞) (by
        rw [id, h1]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ).comp (u s₀)
          (contDiffAt_id.mul contDiffAt_const))
    exact (h2.comp_contMDiffAt (hu s₀)).add contMDiffAt_const
  · simp [h1]
  · beta_reduce
    rw [Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add, exp_arg (hu1 s₀), exp_arg (by
      rw [norm_mul, Complex.norm_conj, hu1, hu1, one_mul]), mul_assoc, mul_comm (conj _), h1,
      mul_one]

/-- Angles which give the same point of the circle. -/
private theorem apply_eq_of_exp_eq (hJ : IsCircleProduct J) (s : K) {x y : ℝ}
    (h : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I)) : J (s, x) = J (s, y) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (x : ℂ) = y + k * (2 * Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; ring)
  have h2 : x = y + k * (2 * Real.pi) := by exact_mod_cast h1
  refine hJ.eq_iff.2 ⟨rfl, -k, ?_⟩
  push_cast
  linarith

/-- The change of the angle by the map `u`. -/
private def turnAngle (u : K → ℂ) (i : K' → K) (q : K' × ℝ) : K × ℝ :=
  (i q.1, q.2 - Complex.arg (u (i q.1)))

/-- The derivative of the product with the circle after the change of the angle. -/
private theorem SurfaceNeck.IsTurned.exists_hasMFDerivAt (h : K.IsTurned K' u i)
    (hJ : IsCircleProduct J) (q : K' × ℝ) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (J ∘ turnAngle u i) q ∧
      ∃ β : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (J ∘ turnAngle u i) q
          ((x, r) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (turnAngle u i q)
          ((mfderiv (𝓡 2) (𝓡 2) i q.1 x, r - β x) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  obtain ⟨ψ, hψ, hψ0, hψu⟩ := exists_angle h.contMDiff h.norm_eq_one (i q.1)
  let G (p : K' × ℝ) : K × ℝ := (i p.1, p.2 - ψ (i p.1))
  have h0 : G q = turnAngle u i q := by
    simp only [G, turnAngle, hψ0]
  have h1 : J ∘ turnAngle u i = J ∘ G := funext fun p => apply_eq_of_exp_eq hJ _ (by
    rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub,
      hψu, exp_arg (h.norm_eq_one _)])
  have hi := (h.isLocalDiffeomorph q.1).contMDiffAt
  have hG : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G q :=
    (hi.comp q contMDiffAt_fst).prodMk
      (contMDiffAt_snd.sub ((hψ.comp q.1 hi).comp q contMDiffAt_fst))
  have hJs := hJ.isLocalDiffeomorph.contMDiff (G q)
  rw [h1]
  have hψi := hψ.comp q.1 hi
  have hG' := ((hi.mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hasMFDerivAt_fst (I := 𝓡 2)
    (I' := 𝓘(ℝ, ℝ)) q)).prodMk ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q).sub
      ((hψi.mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hasMFDerivAt_fst (I := 𝓡 2)
        (I' := 𝓘(ℝ, ℝ)) q)))
  refine ⟨hJs.comp q hG, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ ∘ i) q.1, fun x r => ?_⟩
  rw [← h0]
  exact DFunLike.congr_fun ((hJs.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hG').mfderiv
    ((x, r) : EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The product with the circle after the change of the angle. -/
private theorem SurfaceNeck.IsTurned.isCircleProduct [IsManifold (𝓡 3) ∞ N] (h : K.IsTurned K' u i)
    (hJ : IsCircleProduct J) : IsCircleProduct (J ∘ turnAngle u i) where
  isLocalDiffeomorph q := by
    obtain ⟨-, β, hβ⟩ := h.exists_hasMFDerivAt hJ q
    have h1 := ((hJ.isLocalDiffeomorph (turnAngle u i q)).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have h2 := ((h.isLocalDiffeomorph q.1).mfderivToContinuousLinearEquiv (by simp)).bijective
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun q => (h.exists_hasMFDerivAt hJ q).1) ⟨?_, fun y => ?_⟩
    · rintro ⟨x, r⟩ ⟨x', r'⟩ h3
      have h4 := h1.1 ((hβ x r).symm.trans (h3.trans (hβ x' r')))
      obtain rfl : x = x' := h2.1 (congrArg Prod.fst h4)
      exact Prod.ext rfl (sub_left_injective (congrArg Prod.snd h4))
    · obtain ⟨⟨x, r⟩, rfl⟩ := h1.2 y
      obtain ⟨x, rfl⟩ := h2.2 x
      refine ⟨(x, r + β x), (hβ x (r + β x)).trans ?_⟩
      rw [add_sub_cancel_right]
      rfl
  surjective y := by
    obtain ⟨⟨s, θ⟩, rfl⟩ := hJ.surjective y
    obtain ⟨s, rfl⟩ := h.bijective.2 s
    exact ⟨(s, θ + Complex.arg (u (i s))), by simp [turnAngle]⟩
  eq_iff {p q} := by
    refine hJ.eq_iff.trans ((and_congr_left' h.bijective.1.eq_iff).trans (and_congr_right fun h1 =>
      exists_congr fun k => ?_))
    simp only [turnAngle, h1]
    constructor <;> intro h2 <;> linarith

/-- The direction of the circle in the turned frame. -/
private theorem SurfaceNeck.IsTurnedFrame.sum_smul_eq {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {v : N → ℍ[ℝ]} (h : K.IsTurnedFrame J f v) (q : K × ℝ) :
    ∑ j, K.normal j q.1 • (f j (J q) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h1 : ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ∑ j, K.normal j q.1 • ((K.tangent j q.1, K.normal j q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact (K.isStableFrame.sum_smul q.1).symm
    · rw [Prod.snd_sum]
      exact (K.isStableFrame.sum_mul_self q.1).symm
  have h2 := K.isStableFrame.normal_mul_self q.1
  rw [h1]
  refine Eq.trans ?_ (map_sum (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q) _ _).symm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (congrArg (K.normal j q.1 • ·)
    (h.mfderiv_eq j q)).symm.trans (map_smul (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q) _ _).symm)
  rw [h.field_eq]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, (sum_normalMatrix_mul h2 (Complex.norm_exp_ofReal_mul_I _) _).2]

/-- Rotations of the imaginary part one after the other. -/
private theorem submatrix_normalMatrix_mul {s : ℍ[ℝ]} (hs : s * s = -1) {c d : ℂ} (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) : (normalMatrix s c).submatrix Fin.succ Fin.succ *
      (normalMatrix s d).submatrix Fin.succ Fin.succ =
        (normalMatrix s (c * d)).submatrix Fin.succ (Fin.succ : Fin 3 → Fin 4) := by
  ext i j
  have h1 := congrFun (congrFun (normalMatrix_mul hs hc hd) i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, (normalMatrix_apply_zero hs hc i).2, zero_mul,
    zero_add] at h1
  exact h1

/-- **The turned frames are joined by segments**: they differ by a shear in the direction of the
circle. -/
private theorem SurfaceNeck.IsTurned.linearIndependent (h : K.IsTurned K' u i)
    (hJ : IsCircleProduct J) {f f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
    (hf : ∀ y, LinearIndependent ℝ fun i => f i y) (hF : K.IsTurnedFrame J f v)
    (hF' : K'.IsTurnedFrame (J ∘ turnAngle u i) f' v) (q : K' × ℝ) (t : ℝ) :
    LinearIndependent ℝ fun j => f j (J (turnAngle u i q)) +
      t • (f' j (J (turnAngle u i q)) - f j (J (turnAngle u i q))) := by
  obtain ⟨-, β, hβ⟩ := h.exists_hasMFDerivAt hJ q
  have hν := K.isStableFrame.normal_mul_self (i q.1)
  have hv : v (J (turnAngle u i q)) = normalField K.normal (i q.1) := hF.field_eq _
  have hu := h.norm_eq_one (i q.1)
  have he (r : ℝ) : ‖Complex.exp (r * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I r
  have hξ := hF.sum_smul_eq (turnAngle u i q)
  let M (c : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
    (normalMatrix (normalField K.normal (i q.1)) c).submatrix Fin.succ Fin.succ
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (turnAngle u i q)
  refine linearIndependent_shear (hf _) (K.isStableFrame.sum_mul_self (i q.1)) ?_
    (A := M (Complex.exp (q.2 * Complex.I))) ?_ (β := fun j => -β (K'.tangent j q.1))
    (fun j => ?_) t
  · refine Eq.trans ?_ hξ.symm
    have h1 := hF'.sum_smul_eq q
    simp only [h.normal_eq] at h1
    refine h1.trans ((hβ 0 1).trans ?_)
    rw [map_zero, sub_zero]
    exact congrArg (fun x => D (x, 1)) (map_zero (mfderiv (𝓡 2) (𝓡 2) i q.1))
  · have h1 := submatrix_normalMatrix_mul hν (c := conj (Complex.exp (q.2 * Complex.I)))
      ((Complex.norm_conj _).trans (he q.2)) (he q.2)
    rw [Complex.conj_mul', he, Complex.ofReal_one, one_pow, normalMatrix_one hν] at h1
    exact Matrix.isUnit_det_of_left_inverse (h1.trans (by ext i j; simp [Matrix.one_apply]))
  · have h1 : ((mfderiv (𝓡 2) (𝓡 2) i q.1 (K'.tangent j q.1), K'.normal j q.1) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = ∑ k, M (u (i q.1)) j k •
          ((K.tangent k (i q.1), K.normal k (i q.1)) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact h.mfderiv_eq j q.1
      · rw [Prod.snd_sum]
        exact (h.normal_eq j q.1).trans (sum_normalMatrix_mul hν hu j).1.symm
    have h2 : ∀ k, D (K.tangent k (i q.1), K.normal k (i q.1)) =
        ∑ l, M (Complex.exp ((q.2 - Complex.arg (u (i q.1)) : ℝ) * Complex.I)) k l •
          (f l (J (turnAngle u i q)) : EuclideanSpace ℝ (Fin 3)) := fun k =>
      (hF.mfderiv_eq k (turnAngle u i q)).trans (by rw [hv]; rfl)
    have h3 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), D (x, a - b) = D (x, a) - b • D (0, 1) :=
      fun x a b => by
        rw [← map_smul, ← map_sub]
        exact congrArg D (Prod.ext (by simp) (by simp))
    have h4 := (hF'.mfderiv_eq j q).symm.trans (hβ _ _)
    have hv' : v ((J ∘ turnAngle u i) q) = normalField K.normal (i q.1) := hv
    rw [hv'] at h4
    refine h4.trans ((h3 _ _ _).trans ?_)
    rw [h1, map_sum, sub_eq_add_neg, ← neg_smul]
    congr 1
    · simp only [map_smul, h2]
      refine (sum_smul_sum_smul _ _ (fun l => (f l (J (turnAngle u i q)) :
        EuclideanSpace ℝ (Fin 3))) j).trans ?_
      rw [submatrix_normalMatrix_mul hν hu (he _), mul_exp_sub_arg hu]
    · exact congrArg _ hξ.symm

section Neck

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- **Polar coordinates of a neck** are those of a whole cylinder. -/
private theorem SurfaceNeck.IsTurnedFrame.exists_neckLift (hF : K.IsTurnedFrame J f v)
    (hJ : IsCircleProduct J) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {a b : N → ℂ} (H : IsStack a b []) {l r : K → ℂ} (hl : IsSquareTimes univ K.left l)
    (hr : IsSquareTimes univ K.right r)
    (ha : ∀ q, a (J q) = l q.1 * Complex.exp (q.2 * Complex.I)) (hb : ∀ q, b (J q) = r q.1) :
    ∃ g : K.piece → (H.cylinder hf).piece, Piece.IsPart g ∧ Function.Surjective g ∧
      Piece.CarriesField g (fun x => normalField K.normal (K.base x).2)
        (fun x => v ((H.cylinder hf).base x).2) ∧
      ∀ x, (H.cylinder hf).base (g x) = annulusMap J 0 1 (K.base x) := by
  have hlog : ∀ w : ℂ × K, w.1 ≠ 0 → (w ∈ K.region ↔ Real.log ‖w.1‖ ∈ Ioo (-1) 1) := fun w hw =>
    and_congr (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw)).symm
      (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).symm
  have hg : MapsTo (annulusMap J 0 1 : ℂ × K → ℝ × H.cylinder hf) K.region
      (H.cylinder hf).part := fun w hw => by
    have h1 : (annulusMap J 0 1 w).1 = Real.log ‖w.1‖ := by simp [annulusMap]
    exact ⟨⟨h1 ▸ (hlog w (ne_zero_of_mem hw)).1 hw, trivial⟩, one_ne_zero⟩
  obtain ⟨c, hc, hc'⟩ := hl
  obtain ⟨d, hd, hd'⟩ := hr
  have hAA : ∀ i, IsSquareTimes K.region (K.label i)
      fun w => (H.cylinder hf).label i (annulusMap J 0 1 w) := by
    have h0 : ∀ w ∈ K.region, ((√‖w.1‖ : ℝ) : ℂ) ≠ 0 := fun w hw =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 (ne_zero_of_mem hw)))
    refine Fin.forall_fin_two.2 ⟨⟨fun w => c w.2 * ((√‖w.1‖ : ℝ) : ℂ)⁻¹,
      (hc.comp continuousOn_snd fun _ _ => trivial).mul (ContinuousOn.inv₀ (by fun_prop) h0),
      fun w hw => ⟨mul_ne_zero (hc' _ trivial).1 (inv_ne_zero (h0 w hw)), ?_⟩⟩,
      ⟨fun w => d w.2, (hd.comp continuousOn_snd fun _ _ => trivial),
        fun w _ => ⟨(hd' _ trivial).1, (hb _).trans (hd' _ trivial).2⟩⟩⟩
    have h1 : ((√‖w.1‖ : ℝ) : ℂ) ^ 2 = ‖w.1‖ := by
      exact_mod_cast congrArg Complex.ofReal (Real.sq_sqrt (norm_nonneg w.1))
    have h2 : a (J (w.2, Complex.arg w.1)) =
        (c w.2 * ((√‖w.1‖ : ℝ) : ℂ)⁻¹) ^ 2 * (K.left w.2 * w.1) := by
      rw [ha, (hc' w.2 trivial).2, mul_pow, inv_pow, h1]
      linear_combination c w.2 ^ 2 * K.left w.2 * (‖w.1‖ : ℂ)⁻¹ *
        Complex.norm_mul_exp_arg_mul_I w.1 - c w.2 ^ 2 * K.left w.2 *
          Complex.exp (Complex.arg w.1 * Complex.I) *
            mul_inv_cancel₀ (h1 ▸ pow_ne_zero 2 (h0 w hw) : (‖w.1‖ : ℂ) ≠ 0)
    exact (mul_one _).trans h2
  obtain ⟨g, h1, h2, h3⟩ := hF.exists_annulusLift hJ hf K.isLabelling (H.cylinder hf).isLabelling
    (fun w hw => ne_zero_of_mem hw) one_pos hg hAA
  refine ⟨g, h1, fun y => ?_, h2, h3⟩
  obtain ⟨w, hw, hw0, hwy⟩ := hJ.exists_polar_eq one_ne_zero (t := 0) ((H.cylinder hf).base y)
  rw [sub_zero, div_one] at hw
  obtain ⟨x, rfl⟩ := SurfaceNeck.range_base.symm.subset
    ((hlog w hw0).2 (hw ▸ (HoledCylinder.base_mem y).1.1))
  obtain ⟨k, hk⟩ := HoledCylinder.base_eq_iff (C := H.cylinder hf).1 ((h3 x).trans hwy)
  exact ⟨k • x, (h1.map_smul k x).trans hk⟩

/-- **A turned neck gives the same cylinders.**  If the frame of a neck is turned by a map to the
circle and its left label is divided by this map, then the product of its surface and a circle is
that of the first neck with another angle, and the cylinders and necks over it are the same. -/
theorem SurfaceNeck.IsTurned.exists_isCircleProduct (h : K.IsTurned K' u i) (hJ : IsCircleProduct J)
    (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) :
    ∃ (J' : K' × ℝ → N) (f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
      (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ) (p' : N → K'),
      IsCircleProduct J' ∧ K'.IsTurnedFrame J' f' v ∧ (∀ q, p' (J' q) = q.1) ∧
      (∀ y, i (p' y) = p y) ∧
      (∀ q, u (p (J' q)) * z (J' q) = Complex.exp (q.2 * Complex.I)) ∧
      (∀ {a b : N → ℂ} {L : List (ℝ × (N → ℂ))} (H : IsStack a b L),
        ∃ e : (H.cylinder hf).piece → (H.cylinder hf').piece, Piece.IsPart e ∧
          Piece.CarriesField e (fun x => v ((H.cylinder hf).base x).2)
            (fun x => v ((H.cylinder hf').base x).2) ∧
          ∀ x, (H.cylinder hf').base (e x) = (H.cylinder hf).base x) ∧
      ∃ m : K.piece → K'.piece, Piece.IsPart m ∧ Function.Surjective m ∧
        Piece.CarriesField m (fun x => normalField K.normal (K.base x).2)
          (fun x => normalField K'.normal (K'.base x).2) ∧
        (∀ x, ‖K'.plane (m x)‖ = ‖K.plane x‖) ∧
        ∀ x t ε, annulusMap J' t ε (K'.base (m x)) = annulusMap J t ε (K.base x) := by
  have hJ' := h.isCircleProduct hJ
  obtain ⟨f', v', hf', -, hF'⟩ := hJ'.exists_isTurnedFrame (K := K')
  obtain rfl : v' = v := funext fun y => by
    obtain ⟨q, rfl⟩ := hJ'.surjective y
    refine (hF'.field_eq q).trans (Eq.trans ?_ (hF.field_eq (turnAngle u i q)).symm)
    simp only [normalField, h.normal_eq]
    rfl
  have hff' : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun j =>
      f j y + t • (f' j y - f j y) := fun y t _ => by
    obtain ⟨q, rfl⟩ := hJ'.surjective y
    exact h.linearIndependent hJ (fun y => hf.linearIndependent (mem_univ y)) hF hF' q t
  have he : ∀ {a b : N → ℂ} {L : List (ℝ × (N → ℂ))} (H : IsStack a b L),
      ∃ e : (H.cylinder hf).piece → (H.cylinder hf').piece, Function.Surjective e ∧
        Piece.IsPart e ∧ Piece.CarriesField e (fun x => v' ((H.cylinder hf).base x).2)
          (fun x => v' ((H.cylinder hf').base x).2) ∧
        ∀ x, (H.cylinder hf').base (e x) = (H.cylinder hf).base x := fun H =>
    H.exists_map_of_sq H hf hf' hff' (c := fun _ => 1) (d := fun _ => 1) continuous_const
      continuous_const (by simp) (by simp) (Q := fun _ => 1) contMDiff_const (by simp) (by simp)
      (by simp)
  have hzu : ∀ q, u (p ((J ∘ turnAngle u i) q)) * z ((J ∘ turnAngle u i) q) =
      Complex.exp (q.2 * Complex.I) := fun q => by
    rw [Function.comp_apply, hp, hz]
    exact mul_exp_sub_arg (h.norm_eq_one _) _
  refine ⟨J ∘ turnAngle u i, f', hf', fun y => (Equiv.ofBijective i h.bijective).symm (p y), hJ',
    hF', fun q => ?_, fun y => (Equiv.ofBijective i h.bijective).apply_symm_apply _, hzu,
    fun H => (he H).imp fun e h => h.2, ?_⟩
  · exact (congrArg (Equiv.ofBijective i h.bijective).symm (hp _)).trans
      ((Equiv.ofBijective i h.bijective).symm_apply_apply q.1)
  have hps : ContMDiff (𝓡 3) (𝓡 2) ∞ p :=
    (hJ.isLocalDiffeomorph.contMDiff_comp_iff hJ.surjective).1 (contMDiff_fst.congr hp)
  have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z :=
    (hJ.isLocalDiffeomorph.contMDiff_comp_iff hJ.surjective).1 (ContMDiff.congr
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contMDiff.comp contMDiff_snd) hz)
  have hz1 : ∀ y, ‖z y‖ = 1 := fun y => by
    obtain ⟨q, rfl⟩ := hJ.surjective y
    rw [hz, Complex.norm_exp_ofReal_mul_I]
  have H : IsStack (fun y => K.left (p y) * z y) (fun y => K.right (p y)) [] :=
    ⟨.mul ⟨K.contMDiff_left.comp hps, fun _ => K.norm_left _⟩ ⟨hzs, hz1⟩,
      ⟨K.contMDiff_right.comp hps, fun _ => K.norm_right _⟩, by simp⟩
  obtain ⟨e, hes, he, hev, heb⟩ := he H
  obtain ⟨g, hg, hgs, hgv, hgb⟩ := hF.exists_neckLift hJ hf H (l := K.left) (r := K.right)
    ⟨fun _ => 1, continuousOn_const, by simp⟩ ⟨fun _ => 1, continuousOn_const, by simp⟩
    (fun q => by rw [hp, hz]) fun q => by rw [hp]
  obtain ⟨g', hg', hgs', hgv', hgb'⟩ := hF'.exists_neckLift hJ' hf' H h.left_eq.symm h.right_eq.symm
    (fun q => by
      have h1 := hzu q
      have h2 : p ((J ∘ turnAngle u i) q) = i q.1 := hp _
      have h3 := Complex.conj_mul' (u (i q.1))
      rw [h.norm_eq_one, Complex.ofReal_one, one_pow] at h3
      rw [← h1, h2]
      linear_combination -K.left (i q.1) * z ((J ∘ turnAngle u i) q) * h3)
    fun q => congrArg K.right (hp _)
  obtain ⟨k, hk, hkg, hgk⟩ := hg'.exists_symm hgs'
  have hkv := hgv'.symm hg' hk hkg hgk
  have hm : ∀ x, annulusMap (J ∘ turnAngle u i) 0 1 (K'.base (k (e (g x)))) =
      annulusMap J 0 1 (K.base x) := fun x => by
    rw [← hgb', hgk, ← hgb]
    exact heb _
  have hmn : ∀ x, ‖K'.plane (k (e (g x)))‖ = ‖K.plane x‖ := fun x => by
    have h1 := congrArg Prod.fst (hm x)
    simp only [annulusMap, zero_add, one_mul] at h1
    exact Real.log_injOn_pos (norm_pos_iff.2 (plane_ne_zero _)) (norm_pos_iff.2 (plane_ne_zero _))
      h1
  refine ⟨k ∘ e ∘ g, hk.comp (he.comp hg), hkg.surjective.comp (hes.comp hgs),
    hkv.comp (hev.comp hgv he hg) hk (he.comp hg), hmn, fun x t ε => Prod.ext ?_
      (congrArg Prod.snd (hm x) :)⟩
  exact congrArg (fun r => t + ε * Real.log r) (hmn x)

end Neck

/-- **The map of a neck to the turned one**: the coordinate of the plane is multiplied by `u`. -/
theorem SurfaceNeck.IsTurned.exists_isPart (h : K.IsTurned K' u i) :
    ∃ m : K.piece → K'.piece, Piece.IsPart m ∧ Function.Surjective m ∧
      Piece.CarriesField m (fun x => normalField K.normal (K.base x).2)
        (fun x => normalField K'.normal (K'.base x).2) ∧
      ∀ x, K'.plane (m x) = u (K.base x).2 * K.plane x ∧ i (K'.base (m x)).2 = (K.base x).2 := by
  obtain ⟨N, _, _, _, _, _, _, J, hJ⟩ := FurtherProofs.PropertyP.exists_isCircleProduct K
  obtain ⟨f, v, hf, -, hF⟩ := hJ.exists_isTurnedFrame
  obtain ⟨p, -, hp⟩ := hJ.exists_comp_eq (F := Prod.fst) contMDiff_fst fun _ _ => rfl
  obtain ⟨z, -, hz⟩ := hJ.exists_comp_eq (I := 𝓘(ℝ, ℂ))
    (F := fun q => Complex.exp (q.2 * Complex.I))
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contMDiff.comp contMDiff_snd)
    fun s t => by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨J', f', hf', p', -, -, hp', hip, huz, -, m, hm, hms, hmf, hmn, hma⟩ :=
    h.exists_isCircleProduct (hf := hf) hJ hF hp hz
  refine ⟨m, hm, hms, hmf, fun x => ?_⟩
  have h1 : J' ((K'.base (m x)).2, Complex.arg (K'.plane (m x))) =
      J ((K.base x).2, Complex.arg (K.plane x)) := congrArg Prod.snd (hma x 0 1)
  have h2 := huz ((K'.base (m x)).2, Complex.arg (K'.plane (m x)))
  rw [h1, hp, hz] at h2
  constructor
  · rw [← Complex.norm_mul_exp_arg_mul_I (K'.plane (m x)), ← h2, hmn, mul_left_comm,
      Complex.norm_mul_exp_arg_mul_I]
  · have h3 := hip (J' ((K'.base (m x)).2, Complex.arg (K'.plane (m x))))
    rwa [hp', h1, hp] at h3

end FurtherProofs.PropertyP
