/-
Hitchin's operators in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HitchinFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondDerivative

/-!
# Hitchin's operators in homogeneous coordinates

A section of the `k`-th power of the line bundle is, in homogeneous coordinates of the moduli space,
a homogeneous function of degree `k` on a cone.  Hitchin's operator differentiates it along the
velocity of the coordinates and corrects this by a differential operator of order two with quadratic
coefficients.

## Main definitions and results

* `FurtherTheory.Faithful.frameVelocity`: the derivatives of the coordinates in the parameters.
* `FurtherTheory.Faithful.frameOperator`: the operator.
* `FurtherTheory.Faithful.IsHitchinFrame.contMDiffAt_frameOperator`: it is smooth in all parameters.
-/

open FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups Matrix

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

section Family

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {φ : T → E → ℂ} {x₀ : T × E}

/-- The differentials of a smooth family of functions are smooth in the parameter and the point
together. -/
theorem contDiffAt_fderiv_family (h : ContDiffAt ℝ ∞ (fun x : T × E => φ x.1 x.2) x₀) :
    ContDiffAt ℝ ∞ (fun x : T × E => fderiv ℝ (φ x.1) x.2) x₀ :=
  ContDiffAt.fderiv (f := fun x : T × E => φ x.1) (g := fun x => x.2) (n := ∞)
    (ContDiffAt.comp (x₀, x₀.2) (g := fun x : T × E => φ x.1 x.2)
      (f := fun x : (T × E) × E => (x.1.1, x.2)) h (by fun_prop)) contDiffAt_snd (by simp)

/-- The derivatives of one type of a smooth family of functions are smooth in the parameter and the
point together. -/
theorem contDiffAt_wirtinger_family (h : ContDiffAt ℝ ∞ (fun x : T × E => φ x.1 x.2) x₀) (c : ℂ)
    (e : E) : ContDiffAt ℝ ∞ (fun x : T × E => wirtinger c e (φ x.1) x.2) x₀ :=
  have h' := fun v : E =>
    (contDiffAt_fderiv_family h).clm_apply contDiffAt_const (g := fun _ => v)
  ((h' e).add ((h' _).const_smul c)).const_smul (2 : ℂ)⁻¹

end Family

/-- The derivatives of the coordinates of a point in the direction `i` of the coordinate space. -/
def frameVelocity (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (p : IrrTotal Q) (a : Fin m) : ℂ :=
  deriv (fun t : ℝ => Z (y + t • EuclideanSpace.single i 1) p.1 a) 0

/-- **Hitchin's operator in homogeneous coordinates**: the derivative along the velocity of the
coordinates, corrected by the second order operator with the coefficients `q`. -/
def frameOperator (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ) (k l : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (s : IrrTotal Q → ℂ) (p : IrrTotal Q) : ℂ :=
  fderiv ℝ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p.1) (frameVelocity Z y i p) -
    (2 * ((k : ℂ) + l))⁻¹ *
      polynomialOperator (q y i) (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p.1)

namespace IsMovingFrame

variable (hF : IsMovingFrame Q C W Z) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}
  {s : IrrTotal Q → ℂ}

include hF hy

/-- The coordinates turn as the sections of the line bundle do. -/
theorem frame_smul {c : Circle} {p p' : IrrTotal Q} (h : c • p.1 = p'.1) :
    Z y p.1 = (c : ℂ) • Z y p'.1 := funext fun a => by
  have h1 := (hF.mem_verlindeFibre y hy a).1.2 c p p' h
  rw [PNat.one_coe, pow_one] at h1
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact h1.symm

/-- Sections of the `k`-th power are homogeneous of degree `k` in the coordinates. -/
theorem isHomogeneousAlong (hs : s ∈ Q.smoothSections k) :
    IsHomogeneousAlong (fun p : IrrTotal Q => Z y p.1) k s := fun p p' a h => by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 p'.1).1 (hF.proj_eq y hy p.1 p'.1 a h).symm
  have h1 := hF.frame_smul hy hc
  beta_reduce at h
  rw [h, smul_smul] at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
  have h2 : (c : ℂ) * a = 1 := mul_right_cancel₀ hi (by
    rw [one_mul]
    exact (congrFun h1 i).symm)
  rw [← hs.2 c p p' hc, mul_comm (s p'), ← mul_assoc, ← mul_pow, mul_comm a, h2, one_pow, one_mul]

/-- Functions on the moduli space are homogeneous of degree zero in the coordinates. -/
theorem isHomogeneousAlong_proj (f : irreducibleModuli g n d → ℂ) :
    IsHomogeneousAlong (fun p : IrrTotal Q => Z y p.1) 0 fun p => f (Q.projIrr p) :=
  fun p p' a h => by
  rw [pow_zero, one_mul]
  exact congrArg f (Subtype.ext (hF.proj_eq y hy p.1 p'.1 a h))

/-- The coordinates are smooth over the irreducible locus. -/
theorem contMDiff_frame : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞
    fun p : IrrTotal Q => Z y p.1 :=
  contMDiff_pi_space.2 fun a => (hF.mem_verlindeFibre y hy a).1.1

/-- The derivatives of the single coordinates. -/
theorem mfderiv_frame_apply (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (a : Fin m) :
    (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) :
      Fin m → ℂ) a =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p : IrrTotal Q => Z y p.1 a) p v) : ℂ) := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a).hasMFDerivAt
    (x := Z y p.1)).comp p ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
    h.mfderiv).symm

/-- The coordinates are immersive and transversal to the rays. -/
theorem eq_zero_of_smul_add (p : IrrTotal Q) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (h : r • Z y p.1 + (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) = 0) : r = 0 ∧ v = 0 := by
  have h1 : Q.dproj p v = 0 := hF.dproj_eq_zero y hy p v (-r) (by
    rw [neg_smul, Complex.coe_smul]
    exact eq_neg_of_add_eq_zero_right h)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
  have h2 := mfderiv_of_dproj_eq_zero ((hF.mem_verlindeFibre y hy a).2.1 p) h1
  have h3 := congrFun h a
  rw [Pi.add_apply, hF.mfderiv_frame_apply hy, h2, Pi.smul_apply, Complex.real_smul,
    Pi.zero_apply] at h3
  have h4 : ((r : ℂ) - (Q.θ p v : ℝ) * Complex.I) * Z y p.1 a = 0 := by
    push_cast at h3
    linear_combination h3
  have h5 := (mul_eq_zero.1 h4).resolve_right ha
  have h6 : r = 0 := by simpa using congrArg Complex.re h5
  have h7 : Q.θ p v = 0 := by simpa using congrArg Complex.im h5
  exact ⟨h6, eq_zero_of_dproj_of_θ Q h1 h7⟩

/-- The coordinates are smooth in the parameter and the point together. -/
theorem contMDiffAt_frame (p : IrrTotal Q) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1)))
      𝓘(ℝ, Fin m → ℂ) ∞ (fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => Z x.1 x.2.1) (y, p) :=
  hF.contMDiffOn_frame.contMDiffAt (prod_mem_nhds (hF.isOpen.mem_nhds hy) univ_mem)

/-- The coordinates of one point depend differentiably on the parameter. -/
theorem hasFDerivAt_frame (p : IrrTotal Q) (a : Fin m) :
    HasFDerivAt (fun y => Z y p.1 a) (fderiv ℝ (fun y => Z y p.1 a) y) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun y => Z y p.1) y :=
    ContMDiffAt.comp (f := fun y => (y, p)) y (hF.contMDiffAt_frame hy p)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contDiffAt_pi.1 h1.contDiffAt a).differentiableAt (by simp)).hasFDerivAt

/-- The velocity of the coordinates is their derivative. -/
theorem frameVelocity_apply (i : Fin N) (p : IrrTotal Q) (a : Fin m) : frameVelocity Z y i p a =
    fderiv ℝ (fun y => Z y p.1 a) y (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have h2 : y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by simp
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h2]; exact hF.hasFDerivAt_frame hy p a)
    h1).deriv

/-- The velocity of the coordinates of a point. -/
theorem hasDerivAt_frame (i : Fin N) (p : IrrTotal Q) (a : Fin m) :
    HasDerivAt (fun t : ℝ => Z (y + t • EuclideanSpace.single i 1) p.1 a)
      (frameVelocity Z y i p a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have h2 : y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by simp
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h2]; exact hF.hasFDerivAt_frame hy p a)
    h1).differentiableAt.hasDerivAt

/-- Where the coordinates of two points differ by a constant matrix, so do their velocities. -/
theorem frameVelocity_mulVec {A : Matrix (Fin m) (Fin m) ℂ} {p p' : IrrTotal Q}
    (h : ∀ y ∈ W, Z y p'.1 = A *ᵥ Z y p.1) (i : Fin N) :
    frameVelocity Z y i p' = A *ᵥ frameVelocity Z y i p := funext fun a => by
  have h1 : HasDerivAt (fun t : ℝ => (A *ᵥ Z (y + t • EuclideanSpace.single i 1) p.1) a)
      ((A *ᵥ frameVelocity Z y i p) a) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hF.hasDerivAt_frame hy i p b).const_mul (A a b)
  refine (hF.hasDerivAt_frame hy i p' a).unique (h1.congr_of_eventuallyEq ?_)
  have h2 : Tendsto (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0) (𝓝 y) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h2.eventually (hF.isOpen.mem_nhds hy)] with t ht
  rw [h _ ht]

/-- The velocity of the coordinates is smooth. -/
theorem contMDiffAt_frameVelocity (i : Fin N) (p : IrrTotal Q) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1)))
      𝓘(ℝ, Fin m → ℂ) ∞ (fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q =>
        frameVelocity Z x.1 i x.2) (y, p) := by
  refine contMDiffAt_pi_space.2 fun a => ?_
  refine (contMDiffAt_fderiv_fst (F := fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q =>
    Z x.1 x.2.1 a) (contMDiffAt_pi_space.1 (hF.contMDiffAt_frame hy p) a)
      (EuclideanSpace.single i 1)).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (hF.isOpen.mem_nhds hy) univ_mem] with x hx
  exact hF.frameVelocity_apply hx.1 i x.2 a

/-- The functions on the cone of a smooth family of sections. -/
theorem contDiffAt_coneFunction_frame (hm : moduliDim g n + 2 = 2 * m) {s : ℝ → IrrTotal Q → ℂ}
    (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (x : ℝ) (p : IrrTotal Q) :
    ContDiffAt ℝ ∞ (fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin m → ℂ) =>
      coneFunction (fun p : IrrTotal Q => Z x.1.1 p.1) k (s x.1.2) x.2) ((y, x), Z y p.1) := by
  refine contDiffAt_coneFunction (T := EuclideanSpace ℝ (Fin N) × ℝ)
    (Z := fun t (p : IrrTotal Q) => Z t.1 p.1) (S := fun t => s t.2) ?_
    (hF.eq_zero_of_smul_add hy p) (by omega) ?_ ?_
  · exact ContMDiffAt.comp ((y, x), p) (hF.contMDiffAt_frame hy p)
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  · exact (hss.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
  · filter_upwards [continuousAt_fst.eventually (hF.isOpen.mem_nhds hy)] with t ht
    exact hF.isHomogeneousAlong ht (hs t.2)

end IsMovingFrame

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}

include hF hy

omit hy in
/-- The quadratic polynomials as sums over the monomials of degree two. -/
theorem exists_eval_tensor : ∃ S : Finset (Fin m →₀ ℕ), ∀ y ∈ W, ∀ i a b z,
    MvPolynomial.eval z (q y i a b) = ∑ e ∈ S, (q y i a b).coeff e * ∏ j, z j ^ e j := by
  have hfin : {e : Fin m →₀ ℕ | e.degree ≤ 2}.Finite := Finsupp.finite_of_degree_le 2
  refine ⟨hfin.toFinset, fun y hy i a b z => ?_⟩
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun e he => ?_) fun e _ he => by
    rw [MvPolynomial.notMem_support_iff.1 he, zero_mul]
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := hF.isHomogeneous_tensor y hy i a b (MvPolynomial.mem_support_iff.1 he)
  rw [← h, Finsupp.degree_eq_weight_one]
  rfl

/-- The quadratic polynomials depend smoothly on the parameter and the point together. -/
theorem contDiffAt_tensor (i : Fin N) (a b : Fin m) (z : Fin m → ℂ) : ContDiffAt ℝ ∞
    (fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) => MvPolynomial.eval x.2 (q x.1 i a b))
      (y, z) := by
  obtain ⟨S, hS⟩ := hF.exists_eval_tensor
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) =>
    ∑ e ∈ S, (q x.1 i a b).coeff e * ∏ j, x.2 j ^ e j) ?_ ?_
  · refine ContDiffAt.sum fun e _ => ContDiffAt.mul ?_ ?_
    · exact ContDiffAt.comp (g := fun y => (q y i a b).coeff e) (f := Prod.fst) (y, z)
        ((hF.contDiffOn_coeff i a b e).contDiffAt (hF.isOpen.mem_nhds hy)) contDiffAt_fst
    · exact contDiffAt_prod fun j _ => ((contDiff_apply ℝ ℂ j).comp contDiff_snd).contDiffAt.pow _
  · filter_upwards [prod_mem_nhds (hF.isOpen.mem_nhds hy) univ_mem] with x hx
    exact hS x.1 hx.1 i a b x.2

/-- **The operators depend smoothly on all parameters.** -/
theorem contMDiffAt_frameOperator (hm : moduliDim g n + 2 = 2 * m) {s : ℝ → IrrTotal Q → ℂ}
    (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (l : ℕ) (i : Fin N) (x : ℝ) (p : IrrTotal Q) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q =>
        frameOperator Z q k l x.1.1 i (s x.1.2) x.2) ((y, x), p) := by
  have h1 := hF.contDiffAt_coneFunction_frame hy hm hs hss x p
  set φ : EuclideanSpace ℝ (Fin N) × ℝ → (Fin m → ℂ) → ℂ := fun t =>
    coneFunction (fun p : IrrTotal Q => Z t.1 p.1) k (s t.2) with hφ
  have hpr : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ).prod (𝓡 (moduliDim g n + 1)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) ∞
      (fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q => (x.1.1, x.2)) ((y, x), p) :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  -- the operator as a function of the parameters, the coordinates and their velocity
  have hH : ContDiffAt ℝ ∞
      (fun x : ((EuclideanSpace ℝ (Fin N) × ℝ) × (Fin m → ℂ)) × (Fin m → ℂ) =>
        fderiv ℝ (φ x.1.1) x.1.2 x.2 - (2 * (((k : ℕ) : ℂ) + l))⁻¹ *
          polynomialOperator (q x.1.1.1 i) (φ x.1.1) x.1.2)
      (((y, x), Z y p.1), frameVelocity Z y i p) := by
    refine ContDiffAt.sub ?_ (contDiffAt_const.mul (ContDiffAt.sum fun a _ =>
      ContDiffAt.sum fun b _ => ContDiffAt.mul ?_ ?_))
    · exact ((contDiffAt_fderiv_family h1).comp _ contDiffAt_fst).clm_apply contDiffAt_snd
    · exact ContDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) =>
        MvPolynomial.eval x.2 (q x.1 i a b)) (f := fun x : ((EuclideanSpace ℝ (Fin N) × ℝ) ×
          (Fin m → ℂ)) × (Fin m → ℂ) => (x.1.1.1, x.1.2)) (((y, x), Z y p.1), frameVelocity Z y i p)
            (hF.contDiffAt_tensor hy i a b (Z y p.1)) (by fun_prop)
    · exact (contDiffAt_wirtinger_family (φ := fun t => dHol (Pi.single b 1) (φ t))
        (contDiffAt_wirtinger_family h1 _ _) _ _).comp _ contDiffAt_fst
  exact ContMDiffAt.comp (f := fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q =>
    ((x.1, Z x.1.1 x.2.1), frameVelocity Z x.1.1 i x.2)) ((y, x), p) hH.contMDiffAt
      ((contMDiffAt_fst.prodMk_space (ContMDiffAt.comp ((y, x), p) (hF.contMDiffAt_frame hy p)
        hpr)).prodMk_space (ContMDiffAt.comp ((y, x), p) (hF.contMDiffAt_frameVelocity hy i p) hpr))

end IsHitchinFrame

end FurtherTheory.Faithful

end
