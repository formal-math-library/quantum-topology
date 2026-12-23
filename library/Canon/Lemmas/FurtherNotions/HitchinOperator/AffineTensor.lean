/-
Hitchin's tensor in the affine charts of the moduli space for `(2, 2, 0)`.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HitchinFrame
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.CircleBundle
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineChart

/-!
# Hitchin's tensor in affine charts

The tensor of a variation of the complex structure of the moduli space for `(2, 2, 0)` is given by
quadratic polynomials of the homogeneous coordinates.  In the affine charts it is a symmetric matrix
of polynomials.

## Main definition

* `FurtherNotions.HitchinOperator.affineTensor`: the matrix.

## Main result

* `FurtherNotions.HitchinOperator.variationPairing_affineChart`
-/

open Complex FurtherTheory.Faithful MvPolynomial QuantumRep.SUn Disproofs
open scoped Manifold Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The point of the projective space with the affine coordinates `X`, and the coordinate `1` at the
place `j`. -/
def affinePoint (j : Fin 4) : Fin 4 → MvPolynomial (Fin 3) ℂ :=
  j.insertNth (α := fun _ => MvPolynomial (Fin 3) ℂ) 1 X

/-- The covector of the homogeneous coordinates that gives the differential of the `k`-th affine
coordinate. -/
def affineCovector (j : Fin 4) (k : Fin 3) : Fin 4 → MvPolynomial (Fin 3) ℂ :=
  j.insertNth (α := fun _ => MvPolynomial (Fin 3) ℂ) (-X k) (Pi.single k 1)

/-- The matrix of the tensor with the values `q` in the affine coordinates. -/
def affineTensor (j : Fin 4) (q : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ) :=
  Matrix.of fun k l => ∑ a, ∑ b, bind₁ (affinePoint j) (q a b) * affineCovector j k a *
    affineCovector j l b

/-- The matrix is symmetric. -/
theorem isSymm_affineTensor (j : Fin 4) {q : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hq : ∀ a b, q a b = q b a) : (affineTensor j q).IsSymm := by
  refine Matrix.IsSymm.ext fun k l => ?_
  rw [affineTensor, Matrix.of_apply, Matrix.of_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hq]; ring

/-- The values of the tensor at a covector. -/
theorem sum_eval_affineTensor {j : Fin 4} {q : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hq : ∀ a b, (q a b).IsHomogeneous 2) {z : Fin 4 → ℂ} (hz : z j ≠ 0) {w : Fin 3 → ℂ}
    (hw : ∀ k, z (j.succAbove k) = w k * z j) (b : Fin 3 → ℂ) {β : Fin 4 → ℂ}
    (hβ : ∀ a, z j * β a = ∑ k, b k * eval w (affineCovector j k a)) :
    ∑ a, ∑ c, eval z (q a c) * β a * β c =
      ∑ k, ∑ l, eval w (affineTensor j q k l) * b k * b l := by
  have h1 : (fun a => eval w (affinePoint j a)) = (z j)⁻¹ • z := by
    funext a
    obtain rfl | ⟨i, rfl⟩ := j.eq_self_or_eq_succAbove a
    · simp [affinePoint, hz]
    · simp [affinePoint, hw, hz, mul_comm]
  have h2 : ∀ a c, eval z (q a c) = z j ^ 2 * eval w (bind₁ (affinePoint j) (q a c)) :=
      fun a c => by
    have h3 : eval w (bind₁ (affinePoint j) (q a c)) = eval (fun a => eval w (affinePoint j a))
      (q a c) := eval₂Hom_bind₁ _ _ _ _
    rw [h3, h1, eval_smul_of_isHomogeneous (hq a c), inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hz)]
  let t : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ := fun a c k l =>
    eval w (bind₁ (affinePoint j) (q a c)) * eval w (affineCovector j k a) *
      eval w (affineCovector j l c) * b k * b l
  have h3 : ∀ a c, eval z (q a c) * β a * β c = ∑ k, ∑ l, t a c k l := fun a c => by
    rw [h2, show z j ^ 2 * eval w (bind₁ (affinePoint j) (q a c)) * β a * β c =
      eval w (bind₁ (affinePoint j) (q a c)) * ((z j * β a) * (z j * β c)) by ring, hβ, hβ,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [t]; ring
  have h4 : ∀ k l, eval w (affineTensor j q k l) * b k * b l = ∑ a, ∑ c, t a c k l := fun k l => by
    simp only [t, affineTensor, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
  calc ∑ a, ∑ c, eval z (q a c) * β a * β c = ∑ a, ∑ c, ∑ k, ∑ l, t a c k l :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => h3 a c
    _ = ∑ a, ∑ k, ∑ l, ∑ c, t a c k l := Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ a, ∑ c, t a c k l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, eval w (affineTensor j q k l) * b k * b l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (h4 k l).symm

/-- A complex linear covector in terms of the differentials of holomorphic coordinates. -/
theorem eq_sum_dComplex {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {J : M → E → E} {r : ℕ} {c : OpenPartialHomeomorph M (Fin r → ℂ)}
    (hc : IsHolomorphicChart 𝓘(ℝ, E) J c) {m : M} (hm : m ∈ c.source) {lam : E →L[ℝ] ℂ}
    (hlam : ∀ v, lam (J m v) = I * lam v) (v : E) :
    lam v = ∑ k, lam (rawDeriv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) c.symm (c m) (Pi.single k 1)) *
      dComplex 𝓘(ℝ, E) (fun x => c x k) m v := by
  let D : (Fin r → ℂ) →L[ℝ] E := rawDeriv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) c.symm (c m)
  let D' : E →L[ℝ] Fin r → ℂ := rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℂ) c m
  have h1 : D (D' v) = v :=
    congrArg (fun A : E →L[ℝ] E => A v) (hc.mdifferentiable.symm_comp_deriv hm)
  have h2 := eq_sum_of_I_smul (L := (lam.comp D).toLinearMap) (fun w => by
    have h := hc.rawDeriv_symm_I_smul (c.map_source hm) w
    rw [c.left_inv hm] at h
    exact (congrArg lam h).trans (hlam _)) (D' v)
  rw [← h1]
  refine h2.trans (Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (congrArg _ ?_))
  rw [h1]
  exact (congrArg (fun L : E →L[ℝ] ℂ => L v)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) k).hasMFDerivAt.comp m
      (hc.mdifferentiable.mdifferentiableAt hm).hasMFDerivAt).mfderiv).symm

/-- The values of the covectors of the affine coordinates. -/
theorem sum_affineCovector_mul (j : Fin 4) (k : Fin 3) (w : Fin 3 → ℂ) (u : Fin 4 → ℂ) :
    ∑ a, eval w (affineCovector j k a) * u a = u (j.succAbove k) - w k * u j := by
  have h : ∀ l, eval w (affineCovector j k (j.succAbove l)) = (Pi.single k 1 : Fin 3 → ℂ) l :=
    fun l => by
      obtain rfl | hl := eq_or_ne l k <;> simp [affineCovector, *]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [h, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  simp [affineCovector]
  ring

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
  {y : EuclideanSpace ℝ (Fin N)} {j : Fin 4}
  {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)} {p : IrrTotal Q}

/-- The differentials of the affine coordinates in homogeneous coordinates. -/
theorem sum_affineCovector_mul_rawDeriv (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (hc : IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c)
    (hp : Z y p.1 j ≠ 0) (k : Fin 3) (v : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1))) :
    letI := Q.charted
    ∑ a, eval (c (Q.projIrr p)) (affineCovector j k a) *
      rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) (fun p : IrrTotal Q => Z y p.1) p v a =
        Z y p.1 j * dComplex (𝓡 (moduliDim 2 2)) (fun x => c x k) (Q.projIrr p) (Q.dproj p v) := by
  let := Q.charted
  let := Q.isManifold
  have hZ := (contMDiff_pi_space.2 fun a =>
    (hF.mem_verlindeFibre y hy a).1.1).mdifferentiable (by simp) p
  have h1 : ∀ a, HasMFDerivAt (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) (fun p : IrrTotal Q => Z y p.1 a) p
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) a).comp (rawDeriv
        (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) (fun p : IrrTotal Q => Z y p.1) p)) := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) a).hasMFDerivAt.comp p
      hZ.hasMFDerivAt
  have h2 : ∀ᶠ p' in 𝓝 p, Z y p'.1 (j.succAbove k) = c (Q.projIrr p') k * Z y p'.1 j := by
    filter_upwards [(h1 j).1.eventually_ne hp] with p' hp'
    rw [hc.apply_projIrr, div_mul_cancel₀ _ hp']
  have h3 := ((((hc.isHolomorphicChart.holomorphic _ ((hc.mem_source_iff p).2 hp) k).1
    |>.mdifferentiableAt (by simp)).hasMFDerivAt.comp p (Q.contMDiff_proj.mdifferentiable
      (by simp) p).hasMFDerivAt).mul (h1 j)).congr_of_eventuallyEq h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ] ℂ => L v)
    ((h1 (j.succAbove k)).mfderiv.symm.trans h3.mfderiv)
  rw [sum_affineCovector_mul, sub_eq_iff_eq_add']
  exact h4

/-- Hitchin's tensor in the affine charts, at one covector. -/
theorem variationPairing_self_affineChart (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (hc : IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c)
    (hp : Z y p.1 j ≠ 0) (i : Fin N) {lam : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hlam : ∀ v, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) =
      I * lam v) :
    letI := Q.charted
    variationPairing Q C y i (Q.projIrr p) lam lam =
      ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) *
        lam (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p))
          (Pi.single k 1)) *
        lam (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p))
          (Pi.single l 1)) := by
  let := Q.charted
  have hm := (hc.mem_source_iff p).2 hp
  set b : Fin 3 → ℂ := fun k => lam (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm
    (c (Q.projIrr p)) (Pi.single k 1))
  let β : Fin 4 → ℂ := fun a =>
    (Z y p.1 j)⁻¹ * ∑ k, b k * eval (c (Q.projIrr p)) (affineCovector j k a)
  have hβ : ∀ u : Fin 4 → ℂ, β ⬝ᵥ u = (Z y p.1 j)⁻¹ *
      ∑ k, b k * ∑ a, eval (c (Q.projIrr p)) (affineCovector j k a) * u a := fun u => by
    simp only [β, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  have hz : ∀ k, Z y p.1 (j.succAbove k) = c (Q.projIrr p) k * Z y p.1 j := fun k => by
    rw [hc.apply_projIrr, div_mul_cancel₀ _ hp]
  have hX : ∀ v, lam v = (Q.curvatureForm (Q.projIrr p)
      ((2 : ℝ) • formVector Q (Q.projIrr p) (reCLM.comp lam)) v -
        I * Q.curvatureForm (Q.projIrr p) ((2 : ℝ) • formVector Q (Q.projIrr p) (reCLM.comp lam))
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v)) / 2 :=
    fun v => by
      have h : ∀ v, Q.curvatureForm (Q.projIrr p) ((2 : ℝ) • formVector Q (Q.projIrr p)
          (reCLM.comp lam)) v = 2 * curvatureMap Q (Q.projIrr p) (formVector Q (Q.projIrr p)
            (reCLM.comp lam)) v := fun v => by
        change curvatureMap Q _ _ v = _
        rw [map_smul]
        rfl
      rw [h, h, eq_curvatureMap_sub hlam]
      push_cast
      ring
  rw [variationPairing_self hX, ← hF.sum_tensor y hy i p _ β ⟨?_, fun v => ?_⟩]
  · exact sum_eval_affineTensor (hF.isHomogeneous_tensor y hy i) hp hz b fun a =>
      mul_inv_cancel_left₀ hp _
  · simp [hβ, sum_affineCovector_mul, hz]
  · refine Eq.trans ?_ (hX _)
    have h := fun k => sum_affineCovector_mul_rawDeriv hF hy hc hp k v
    refine (hβ _).trans ?_
    rw [eq_sum_dComplex hc.isHolomorphicChart hm hlam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (congrArg (fun t => (Z y p.1 j)⁻¹ * (b k * t)) (h k)).trans ?_
    rw [mul_left_comm (b k), inv_mul_cancel_left₀ hp]

/-- **Hitchin's tensor in the affine charts.** -/
theorem variationPairing_affineChart (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (hc : IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c)
    (hp : Z y p.1 j ≠ 0) (i : Fin N) {lam mu : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hlam : ∀ v, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) =
      I * lam v)
    (hmu : ∀ v, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) =
      I * mu v) :
    letI := Q.charted
    variationPairing Q C y i (Q.projIrr p) lam mu =
      ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) *
        lam (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p))
          (Pi.single k 1)) *
        mu (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p))
          (Pi.single l 1)) := by
  let := Q.charted
  have h1 := fun {lam} => variationPairing_self_affineChart hF hy hc hp i (lam := lam)
  have h2 := variationPairing_sub (i := i) (a := 1) (a' := 1) (b := 1) (b' := 1) hlam hmu hlam hmu
  rw [h1 hlam, h1 hmu, variationPairing_comm hmu hlam, h1 fun v => by
    simp only [sub_apply, smul_apply, hlam, hmu, smul_eq_mul]
    ring] at h2
  have h3 : ∀ a b : Fin 3 → ℂ, ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) *
      (a k - b k) * (a l - b l) =
        ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) * a k * a l -
          2 * ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) * a k * b l +
            ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) * b k * b l :=
    fun a b => by
      have h4 : ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) * b k * a l =
          ∑ k, ∑ l, eval (c (Q.projIrr p)) (affineTensor j (q y i) k l) * a k * b l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [(isSymm_affineTensor j (hF.tensor_symm y hy i)).apply]
        ring
      rw [two_mul, ← sub_sub]
      nth_rw 2 [← h4]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [sub_apply, one_smul, h3] at h2
  linear_combination (2⁻¹ : ℂ) * h2

end FurtherNotions.HitchinOperator

end
