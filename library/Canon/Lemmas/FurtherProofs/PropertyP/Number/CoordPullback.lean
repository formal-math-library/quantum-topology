/-
Connections on the product of the plane and the covering of the curve, in coordinates.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCoord
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Connections in the coordinates of the plane and of the covering

On the product of the plane and the covering of the curve of genus two there are the coordinate of
the plane and, near the ordinary points, the coordinate of the covering.  A smooth section `ψ` of
the second coordinate gives the map `Prod.map id ψ` from the coordinates to the product.  This file
gives the components and the curvature of a connection in these coordinates.

## Main definitions

* `FurtherProofs.PropertyP.perpCoeff X v`: the coefficients, perpendicular to the axis, of `v` in
  terms of the numbers `X`.
* `FurtherProofs.PropertyP.coordVector n u p v`: the components in the frame of a vector.

## Main results

* `FurtherProofs.PropertyP.mdifferentiableAt_section`: the section is holomorphic.
* `FurtherProofs.PropertyP.formPullback_section_fst`,
  `FurtherProofs.PropertyP.formPullback_section_snd`: the components of a form.
* `FurtherProofs.PropertyP.contDiffOn_coordRe`: they are smooth.
* `FurtherProofs.PropertyP.formCurvature_section`: the curvature of anti-self-dual connections.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion Topology
open Set Manifold
open Complex (I)
open FloerAnalysis.Diag.Hyperelliptic
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Quarter turns -/

/-- The coefficients, perpendicular to the axis, of the number `v` in terms of the numbers `X`. -/
def perpCoeff (X : Fin 3 → ℂ) (v : ℂ) (k : Fin 3) : ℝ :=
  2 / (∑ j, Complex.normSq (X j)) * (v * conj (X k)).re

section Turn

variable {n : Fin 3 → ℝ} {X : Fin 3 → ℂ} (hX : IsQuarterTurn n X)
include hX

theorem IsQuarterTurn.sum_perpCoeff_mul (v : ℂ) : ∑ k, perpCoeff X v k * n k = 0 := by
  have h1 := congrArg (fun z => (v * conj z).re) hX.sum_smul
  simp only [map_sum, Finset.mul_sum, Complex.re_sum, map_zero, mul_zero, Complex.zero_re] at h1
  simp only [perpCoeff, mul_assoc, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1)
  simp
  ring

theorem IsQuarterTurn.sum_perpCoeff_smul (hX0 : X ≠ 0) (v : ℂ) :
    ∑ k, perpCoeff X v k • X k = v := by
  have hS : ((∑ j, Complex.normSq (X j) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sum_normSq_ne_zero hX0)
  have h1 : ∀ k, perpCoeff X v k • X k = (v * Complex.normSq (X k) + conj v * (X k * X k)) /
      (∑ j, Complex.normSq (X j) : ℝ) := fun k => by
    have h2 := Complex.add_conj (v * conj (X k))
    rw [map_mul, Complex.conj_conj] at h2
    rw [perpCoeff, Complex.real_smul, Complex.normSq_eq_conj_mul_self]
    push_cast at h2 ⊢
    linear_combination (-X k / ∑ j, (Complex.normSq (X j) : ℂ)) * h2
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hX.sum_mul_self,
    mul_zero, add_zero]
  rw [← Complex.ofReal_sum, mul_div_cancel_right₀ _ hS]

theorem IsQuarterTurn.perpCoeff_I_mul (v : ℂ) (k : Fin 3) : perpCoeff X (I * v) k =
    n (k + 1) * perpCoeff X v (k + 2) - n (k + 2) * perpCoeff X v (k + 1) := by
  have h1 := congrArg (fun z => (v * conj z).re) (hX k)
  simp only [map_mul, map_sub, Complex.conj_I, Complex.real_smul, Complex.conj_ofReal] at h1
  have h2 : (I * v * conj (X k)).re =
      n (k + 1) * (v * conj (X (k + 2))).re - n (k + 2) * (v * conj (X (k + 1))).re := by
    simp at h1 ⊢
    linarith
  simp only [perpCoeff, h2]
  ring

end Turn

/-! ### The components of forms -/

/-- An imaginary quaternion is the combination of the units with its parts. -/
theorem sum_quaternionPart_smul {q : ℍ[ℝ]} (hq : q.re = 0) :
    ∑ l, quaternionPart l q • partUnit l = q := by
  have hI : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hJ : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [Fin.sum_univ_three, quaternionPart_apply, partUnit, hI, hJ, hq]

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The components of the form in the direction `v`. -/
private theorem sum_re_smul_partUnit {A : Fin 3 → ℍ[ℝ]} (hA : ∀ k, (A k).re = 0)
    (p : curveRoots.Cover) (v : ℂ) : ∑ l, (v * coordCoeff u A p l).re • partUnit l =
      ∑ k, perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) v k • A k := by
  conv_rhs => enter [2, k]; rw [← sum_quaternionPart_smul (hA k)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [coordCoeff, complexCoeff, mul_smul_comm, Complex.smul_re, Finset.mul_sum, Complex.re_sum,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, Complex.smul_re, smul_eq_mul, perpCoeff]
  ring

/-- The component in the direction `1`. -/
theorem coordRe_eq_sum {A : Fin 3 → ℍ[ℝ]} (hA : ∀ k, (A k).re = 0) (p : curveRoots.Cover) :
    coordRe u A p =
      ∑ k, perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) 1 k • A k := by
  rw [← sum_re_smul_partUnit hA]
  simp only [one_mul]
  rfl

/-- The component in the direction `i`. -/
theorem neg_coordIm_eq_sum {A : Fin 3 → ℍ[ℝ]} (hA : ∀ k, (A k).re = 0) (p : curveRoots.Cover) :
    -coordIm u A p =
      ∑ k, perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) I k • A k := by
  rw [← sum_re_smul_partUnit hA]
  simp only [Complex.I_mul_re, neg_smul, Finset.sum_neg_distrib]
  rfl

/-! ### The coordinates -/

/-- The components in the frame of the vector with the coordinates `v`. -/
def coordVector (n : Fin 3 → Curve 2 → ℝ) (u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r)
    (p : curveRoots.Cover) (v : ℂ × ℂ) : Fin 4 → ℝ :=
  Fin.cons v.1.re fun k => v.1.im * n k (curveRoots.proj p) +
    perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) v.2 k

private theorem coordVector_snd (p : curveRoots.Cover) (v : ℂ) : coordVector n u p (0, v) =
    Fin.cons 0 (perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) v) := by
  simp [coordVector]

private theorem coordVector_one (p : curveRoots.Cover) :
    coordVector n u p (1, 0) = Fin.cons 1 0 := by
  have h : ∀ X k, perpCoeff X 0 k = 0 := fun X k => by simp [perpCoeff]
  simp only [coordVector, h]
  simp
  rfl

private theorem coordVector_I (p : curveRoots.Cover) :
    coordVector n u p (I, 0) = Fin.cons 0 fun k => n k (curveRoots.proj p) := by
  have h : ∀ X k, perpCoeff X 0 k = 0 := fun X k => by simp [perpCoeff]
  simp [coordVector, h]

/-- The curvature of an anti-self-dual connection on two vectors. -/
private theorem sum_sum_smul_eq {F : Fin 4 → Fin 4 → ℍ[ℝ]} (hF : ∀ i j, F j i = -F i j)
    (hF0 : ∀ i, selfDual F i = 0) {n r r' : Fin 3 → ℝ}
    (h : ∀ k, r' k = n (k + 1) * r (k + 2) - n (k + 2) * r (k + 1)) :
    ∑ i, ∑ j, ((Fin.cons 0 r : Fin 4 → ℝ) i * (Fin.cons 0 n : Fin 4 → ℝ) j) • F i j =
      -∑ i, ∑ j, ((Fin.cons 0 r' : Fin 4 → ℝ) i * (Fin.cons 1 0 : Fin 4 → ℝ) j) • F i j := by
  have h0 : ∀ i, F i i = 0 := fun i => (smul_eq_zero.1 ((two_smul ℝ (F i i)).trans
    (eq_neg_iff_add_eq_zero.1 (hF i i)))).resolve_left two_ne_zero
  have e0 := hF0 0
  have e1 := hF0 1
  have e2 := hF0 2
  simp only [selfDual, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three,
    h, zero_mul, mul_zero, zero_smul, zero_add, mul_one, Pi.zero_apply, add_zero, h0, smul_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.reduceAdd, hF 0 _, hF 1 2,
    hF 1 3, hF 2 3] at *
  linear_combination (norm := module) (r 1 * n 2 - r 2 * n 1) • e0 + (r 0 * n 1 - r 1 * n 0) • e2 -
    (r 0 * n 2 - r 2 * n 0) • e1

section Coordinates

variable (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
  {D : Set ℂ} (hD : IsOpen D) {ψ : ℂ → curveRoots.Cover} (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ D)
  (hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ) {ξ : ℂ} (hξ : ξ ∈ D)

include hu in
/-- The derivatives of the coordinate of the covering. -/
theorem isQuarterTurn_frameDeriv_coverCoord {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) : IsQuarterTurn (fun i => n i (curveRoots.proj p))
      fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p := by
  simpa using isQuarterTurn_frameDeriv (n := fun i p => n i (curveRoots.proj p)) (s := 1)
    (by simpa using isQuarterTurn_liftFrame hu p) (mdifferentiableAt_coverCoord hp.1)

include hn in
theorem frameDeriv_coverCoord_ne_zero {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) :
    (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p) ≠ 0 := by
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  exact frameDeriv_ne_zero (hn.liftFrame curveRoots) (mdifferentiableAt_coverCoord hp.1)
    (mfderiv_coverCoord_ne_zero hp)

include hD hψ hψ' hξ in
/-- The derivatives of a section of the coordinate and of the coordinate are inverse. -/
private theorem exists_clm_section : ∃ (T : ℂ →L[ℂ] ℂ) (L : ℂ →L[ℝ] ℂ), T 1 ≠ 0 ∧
    mfderiv 𝓘(ℂ) 𝓘(ℂ) coverCoord (ψ ξ) = T ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ξ L ∧
      (∀ z, T z = z * T 1) ∧ ∀ v, T (L v) = v := by
  have hψd := ((hψ.contMDiffAt (hD.mem_nhds hξ)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hasMFDerivAt_restrictScalars (mdifferentiableAt_coverCoord (hψ' ξ hξ).1.1)
  obtain ⟨T, hT⟩ : ∃ T : ℂ →L[ℂ] ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) coverCoord (ψ ξ) = T := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ξ = L := ⟨_, rfl⟩
  rw [hL] at hψd
  rw [hT] at h1
  have h2 : HasFDerivAt (fun ξ' => coverCoord (ψ ξ')) ((T.restrictScalars ℝ).comp L) ξ :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1.comp ξ hψd)
  refine ⟨T, L, fun h => mfderiv_coverCoord_ne_zero (hψ' ξ hξ).1
    (hT.trans (ContinuousLinearMap.ext_ring h)), hT, hψd, fun z => ?_, fun v => ?_⟩
  · rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2.unique ((hasFDerivAt_id ξ).congr_of_eventuallyEq
      ((hD.eventually_mem hξ).mono fun ξ' h => (hψ' ξ' h).2)))

include hD hψ hψ' hξ in
/-- Smooth sections of the coordinate of the covering are holomorphic. -/
theorem mdifferentiableAt_section : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ ξ := by
  obtain ⟨T, L, hT1, -, hL, hT, hTL⟩ := exists_clm_section hD hψ hψ' hξ
  have h1 : (ContinuousLinearMap.mul ℂ ℂ (T 1)⁻¹).restrictScalars ℝ = L := by
    refine ContinuousLinearMap.ext fun v => mul_right_cancel₀ hT1 ?_
    rw [← hT (L v), hTL]
    show (T 1)⁻¹ * v * T 1 = v
    field_simp
  exact HasMFDerivAt.mdifferentiableAt (f' := ContinuousLinearMap.mul ℂ ℂ (T 1)⁻¹)
    ⟨hL.1, hL.2.of_restrictScalars ℝ h1⟩

include hn hu hD hψ hψ' hξ in
/-- The derivative of a section of the coordinate of the covering. -/
theorem mfderiv_section_eq_sum (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ξ v =
    ∑ k, perpCoeff (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord (ψ ξ)) v k •
      curveRoots.liftFrame u k (ψ ξ) := by
  have hx := mdifferentiableAt_coverCoord (hψ' ξ hξ).1.1
  obtain ⟨T, L, hT1, hT', hL, hT, hTL⟩ := exists_clm_section hD hψ hψ' hξ
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → ℂ,
    (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord (ψ ξ)) = X := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin 3 → ℂ, ∀ k, curveRoots.liftFrame u k (ψ ξ) = U k := ⟨_, fun k => rfl⟩
  have h1 : ∀ k, T (U k) = X k := fun k => by
    rw [← hU, ← hX]
    exact (congrArg (fun L : ℂ →L[ℂ] ℂ => L _) hT').symm.trans (frameDeriv_eq_mfderiv hx k).symm
  have h2 := (isQuarterTurn_frameDeriv_coverCoord hu (hψ' ξ hξ).1).sum_perpCoeff_smul
    (frameDeriv_coverCoord_ne_zero hn (hψ' ξ hξ).1) v
  have h3 : L v = ∑ k, perpCoeff X v k • U k := by
    refine mul_right_cancel₀ hT1 ?_
    rw [← hT, hTL, ← hT]
    refine Eq.trans ?_ (map_sum (T.restrictScalars ℝ) _ _).symm
    simp only [map_smul, ContinuousLinearMap.coe_restrictScalars', h1]
    rw [← hX, h2]
  simp only [hU, hX]
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hL.mfderiv).trans h3

include hn hu hD hψ hψ' hξ in
/-- The derivative of the coordinates. -/
theorem mfderiv_prodMap_section (z : ℂ) (v : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (Prod.map id ψ) (z, ξ) v =
      ∑ k, coordVector n u (ψ ξ) v k • coverFrame n u k (z, ψ ξ) := by
  have hψd := (hψ.contMDiffAt (hD.mem_nhds hξ)).mdifferentiableAt (by simp)
  have hX := isQuarterTurn_frameDeriv_coverCoord hu (hψ' ξ hξ).1
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (Prod.map id ψ) (z, ξ) _ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, ξ))).hasMFDerivAt.prodMk (hψd.hasMFDerivAt.comp (z, ξ)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, ξ))).hasMFDerivAt)
  have h2 : ∑ k : Fin 3, coordVector n u (ψ ξ) v k.succ * n k (curveRoots.proj (ψ ξ)) = v.1.im := by
    simp only [coordVector, Fin.cons_succ, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, hn.sum_mul_self, hX.sum_perpCoeff_mul, mul_one, add_zero]
  have h3 : ∀ U : Fin 3 → ℂ, ∑ k, n k (curveRoots.proj (ψ ξ)) • U k = 0 →
      ∑ k : Fin 3, coordVector n u (ψ ξ) v k.succ • U k = ∑ k, perpCoeff
        (fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord (ψ ξ)) v.2 k • U k :=
    fun U hU => by
      simp only [coordVector, Fin.cons_succ, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hU, smul_zero, zero_add]
  rw [h1.mfderiv]
  refine Eq.trans (Prod.ext ?_ ?_) (sum_smul_stableFrame (coordVector n u (ψ ξ) v) (z, ψ ξ)).symm
  · have h4 : v.1 = v.1.re • (1 : ℂ) + v.1.im • I := by simp
    rw [← h2] at h4
    exact h4
  · exact (mfderiv_section_eq_sum hn hu hD hψ hψ' hξ v.2).trans
      (h3 (fun k => curveRoots.liftFrame u k (ψ ξ)) ((hn.liftFrame curveRoots).sum_smul _)).symm

include hψ in
theorem contMDiffOn_prodMap_section : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    (Prod.map (id : ℂ → ℂ) ψ) (univ ×ˢ D) :=
  contDiff_fst.contMDiff.contMDiffOn.prodMk (hψ.comp contDiff_snd.contMDiff.contMDiffOn
    fun _ hx => hx.2)

include hn hu hD hψ hψ' hξ in
/-- **The components** of a form in the coordinates. -/
theorem formPullback_prodMap_section (A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]) (z : ℂ)
    (v : ℂ × ℂ) : formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A (z, ξ) v =
      ∑ k, coordVector n u (ψ ξ) v k • A k (z, ψ ξ) := by
  rw [formPullback_apply, mfderiv_prodMap_section hn hu hD hψ hψ' hξ]
  exact Finset.sum_congr rfl fun k _ => congrArg (· • A k (z, ψ ξ))
    ((isLocalFrameOn_coverFrame hn).coeff_sum_smul (mem_univ _) _ k)

include hn hu hD hψ hψ' hξ in
/-- The components in the directions of the plane. -/
theorem formPullback_section_fst (A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]) (z : ℂ) :
    formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A (z, ξ) (1, 0) = A 0 (z, ψ ξ) ∧
      formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A (z, ξ) (I, 0) =
        ∑ k, n k (curveRoots.proj (ψ ξ)) • A k.succ (z, ψ ξ) := by
  simp [formPullback_prodMap_section hn hu hD hψ hψ' hξ, coordVector_one, coordVector_I,
    Fin.sum_univ_succ (n := 3)]

include hn hu hD hψ hψ' hξ in
/-- The components in the directions of the covering. -/
theorem formPullback_section_snd {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {z : ℂ}
    (hA : ∀ k, (A k (z, ψ ξ)).re = 0) :
    formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A (z, ξ) (0, 1) =
        coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ) ∧
      formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A (z, ξ) (0, I) =
        -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ) := by
  simp [formPullback_prodMap_section hn hu hD hψ hψ' hξ, coordVector_snd,
    Fin.sum_univ_succ (n := 3), coordRe_eq_sum fun k => hA (Fin.succ k),
    neg_coordIm_eq_sum fun k => hA (Fin.succ k)]

include hn hu hD hψ hψ' in
/-- The components in the directions of the covering are smooth. -/
theorem contDiffOn_coordRe {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
    (hA : ∀ k, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (A k)) (hA0 : ∀ k z, (A k z).re = 0) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => coordRe u (fun k => A k.succ (x.1, ψ x.2)) (ψ x.2))
        (univ ×ˢ D) ∧
      ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => coordIm u (fun k => A k.succ (x.1, ψ x.2)) (ψ x.2))
        (univ ×ˢ D) := by
  have h1 := contDiffOn_formPullback (he := isLocalFrameOn_coverFrame hn) (isOpen_univ.prod hD)
    (contMDiffOn_prodMap_section hψ) hA
  have h2 : ∀ x ∈ (univ : Set ℂ) ×ˢ D, _ := fun x hx =>
    formPullback_section_snd hn hu hD hψ hψ' hx.2 (A := A) (z := x.1) fun k => hA0 k _
  exact ⟨(h1.clm_apply contDiffOn_const).congr fun x hx => (h2 x hx).1.symm,
    (h1.clm_apply contDiffOn_const).neg.congr fun x hx => neg_eq_iff_eq_neg.1 (h2 x hx).2.symm⟩

include hn hu hD hψ hψ' hξ in
/-- **The curvature** of an anti-self-dual connection in the coordinates. -/
theorem formCurvature_section {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
    (hA : ∀ k, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (A k)) {z : ℂ}
    (hF : ∀ j, selfDualCurvature (isLocalFrameOn_coverFrame hn) A j (z, ψ ξ) = 0) (v : ℂ) :
    formCurvature (formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A) (z, ξ) (0, v)
      (I, 0) = -formCurvature (formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A) (z, ξ)
        (0, I * v) (1, 0) := by
  have he := isLocalFrameOn_coverFrame hn
  have h1 := curvature_formPullback (he := he) (isOpen_univ.prod hD)
    (contMDiffOn_prodMap_section hψ) hA (x := (z, ξ)) ⟨mem_univ z, hξ⟩
  have h2 : ∀ (v : ℂ × ℂ) k, he.coeff k (z, ψ ξ) (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (Prod.map id ψ) (z, ξ) v) = coordVector n u (ψ ξ) v k := fun v k => by
    rw [mfderiv_prodMap_section hn hu hD hψ hψ' hξ]
    exact he.coeff_sum_smul (mem_univ _) _ k
  have h3 : ∀ v w : ℂ × ℂ, formCurvature (formPullback he (Prod.map id ψ) A) (z, ξ) v w =
      ∑ i, ∑ j, (coordVector n u (ψ ξ) v i * coordVector n u (ψ ξ) w j) •
        curvature he A i j (z, ψ ξ) := fun v w => by
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg₂ (fun a b : ℝ => (a * b) • curvature he A i j (z, ψ ξ)) (h2 v i) (h2 w j)
  set X : Fin 3 → ℂ := fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord (ψ ξ)
  have h4 := sum_sum_smul_eq (F := fun i j => curvature he A i j (z, ψ ξ))
    (fun i j => curvature_neg he A i j _) hF (n := fun k => n k (curveRoots.proj (ψ ξ)))
    (r := perpCoeff X v) (r' := perpCoeff X (I * v))
    ((isQuarterTurn_frameDeriv_coverCoord hu (hψ' ξ hξ).1).perpCoeff_I_mul v)
  rw [h3, h3, coordVector_snd, coordVector_snd, coordVector_I, coordVector_one]
  exact h4

end Coordinates

end FurtherProofs.PropertyP
