/-
The Hodge star of two-forms and anti-self-duality in coordinates.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Metric
import Canon.Lemmas.Manifold.HodgeStarInverse

/-!
# Anti-self-duality in coordinates

In a positive coordinate system with frame `e i` and Gram matrix `G` the Hodge star of a two-form
`β` of a three-manifold has the components `(√(det G))⁻¹ ∑ j, G i j β (e (j + 1), e (j + 2))`.
An anti-self-dual connection in temporal gauge therefore solves `N ∂a/∂t = -F a`.

## Main results

* `Gauge.CylinderDecay.sqrt_det_smul_hodgeStar_two_form`: the Hodge star on any positive basis.
* `Gauge.CylinderDecay.sum_coordWeight_smul_hodgeStar`: the weights invert it.
* `Gauge.CylinderDecay.sum_coordWeight_smul_deriv_form`: the flow equation.
-/

open Module Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

section Star

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- The Hodge star of a two-form on a positively oriented basis with Gram matrix `G`. -/
theorem sqrt_det_smul_hodgeStar_two_form {p : M} (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
    (hb : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      o.toFun p) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ i j, G i j = g.inner p (b i) (b j))
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (i : Fin 3) :
    Real.sqrt G.det • Manifold.hodgeStar g o 1 β p ![b i] =
      ∑ j, G i j • β p ![b (j + 1), b (j + 2)] := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨B, hB, hBo⟩ := Manifold.exists_orthonormal_oriented_basis g o h3 p
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A = (B.toMatrix b)ᵀ := ⟨_, rfl⟩
  have hb' : ∀ k, b k = ∑ m, A k m • B m := fun k => by
    rw [hA]
    exact (B.sum_repr (b k)).symm
  have hdet : 0 < A.det := by
    have h := (B.reindex _).orientation_eq_iff_det_pos
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) |>.1
        (hBo.trans hb.symm)
    have h' : 0 < B.det b := by
      simpa [Basis.det_reindex, Function.comp_def] using h
    rwa [Basis.det_apply, ← det_transpose, ← hA] at h'
  have hGA : G = A * Aᵀ := by
    ext k l
    rw [hG, hb' k, hb' l]
    simp [hB, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  have hsq : Real.sqrt G.det = A.det := by
    rw [hGA, det_mul, det_transpose, ← pow_two, Real.sqrt_sq hdet.le]
  let T : TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] V :=
    LinearMap.mk₂ ℝ (fun x y => β p ![x, y])
      (fun x x' y => (β p).toAlternatingMap.map_vecCons_add ![y] x x')
      (fun c x y => (β p).toAlternatingMap.map_vecCons_smul ![y] c x)
      (fun x y y' => ((β p).toAlternatingMap.curryLeft x).map_vecCons_add ![] y y')
      (fun c x y => ((β p).toAlternatingMap.curryLeft x).map_vecCons_smul ![] c y)
  have hTs : ∀ x y, T y x = -T x y := fun x y => by
    have h := (β p).toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from
      funext fun t => by fin_cases t <;> rfl] at h
    exact h
  have hT0 : ∀ x, T x x = 0 := fun x =>
    (β p).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  let S : TangentSpace (𝓡 3) p →ₗ[ℝ] V :=
    { toFun := fun x => Manifold.hodgeStar g o 1 β p ![x]
      map_add' := fun x y =>
        (Manifold.hodgeStar g o 1 β p).toAlternatingMap.map_vecCons_add ![] x y
      map_smul' := fun c x =>
        (Manifold.hodgeStar g o 1 β p).toAlternatingMap.map_vecCons_smul ![] c x }
  have hS : ∀ m, S (B m) = T (B (m + 1)) (B (m + 2)) := fun m =>
    Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB hBo β m
  show Real.sqrt G.det • S (b i) = ∑ j, G i j • T (b (j + 1)) (b (j + 2))
  rw [hsq, hGA]
  simp only [hb', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hS,
    Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, det_fin_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    hT0, hTs (B 0) (B 1), hTs (B 1) (B 2), hTs (B 2) (B 0)]
  module

variable {ψ : OpenPartialHomeomorph M Coord} {x : Coord}

/-- The weight of the coordinate system turns the Hodge star of a two-form into its components. -/
theorem sum_coordWeight_smul_hodgeStar (h : IsSmoothSystem ψ) (ho : IsPositiveSystem o ψ)
    (hx : x ∈ ψ.target) (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (i : Fin 3) :
    ∑ j, coordWeight g ψ x i j • Manifold.hodgeStar g o 1 β (ψ.symm x) ![coordFrame ψ x j] =
      β (ψ.symm x) ![coordFrame ψ x (i + 1), coordFrame ψ x (i + 2)] := by
  obtain ⟨b, hb, hbo⟩ := ho x hx
  have key := sqrt_det_smul_hodgeStar_two_form g o b hbo (G := coordGram g ψ x)
    (fun k l => by rw [hb, hb]; rfl) β
  simp only [hb] at key
  have hpos := (posDef_coordGram g h hx).det_pos
  have hGG : (coordGram g ψ x)⁻¹ * coordGram g ψ x = 1 :=
    nonsing_inv_mul _ hpos.ne'.isUnit
  calc ∑ j, coordWeight g ψ x i j • Manifold.hodgeStar g o 1 β (ψ.symm x) ![coordFrame ψ x j]
      = ∑ j, (coordGram g ψ x)⁻¹ i j • ∑ l, coordGram g ψ x j l •
          β (ψ.symm x) ![coordFrame ψ x (l + 1), coordFrame ψ x (l + 2)] := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← key, coordWeight, Matrix.smul_apply, smul_eq_mul, mul_comm, mul_smul]
    _ = ∑ l, ((coordGram g ψ x)⁻¹ * coordGram g ψ x) i l •
          β (ψ.symm x) ![coordFrame ψ x (l + 1), coordFrame ψ x (l + 2)] := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
    _ = _ := by simp [hGG, Matrix.one_apply]

end Star

section Flow

universe w

open MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The local form of a path of connections on a fixed vector is differentiable in positive
time. -/
theorem differentiableAt_form_apply (A : HalfCylinderConnection P) (k : P.ι) {t : ℝ} (ht : 0 < t)
    {p : M} (hp : p ∈ P.baseSet k) (v : TangentSpace (𝓡 3) p) :
    DifferentiableAt ℝ (fun s => (A.spatial s).form k p ![v]) t := by
  set z := extChartAt (𝓡 3) p p with hz
  have hzD : z ∈ P.chartDomain k p := ⟨mem_extChartAt_target p, by simpa [hz] using hp⟩
  have hnhds : P.chartDomain k p ∈ 𝓝 z := by
    refine Filter.inter_mem ((isOpen_extChartAt_target p).mem_nhds hzD.1) ?_
    exact (continuousAt_extChartAt_symm p).preimage_mem_nhds
      ((P.isOpen_baseSet k).mem_nhds (by simpa using hp))
  have hat := (A.smoothOn_spatial k p).contDiffAt (x := (t, z))
    (prod_mem_nhds (Ici_mem_nhds ht) hnhds)
  have hd : DifferentiableAt ℝ (fun s : ℝ =>
      Manifold.formInChartB (𝓡 3) p ((A.spatial s).form k) z) t :=
    (hat.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        Manifold.formInChartB (𝓡 3) p ((A.spatial q.1).form k) q.2)
      t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have key : ∀ q, q = p → ∀ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] 𝔸,
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸 from η q).compContinuousLinearMap
          (tangentCoordChange (𝓡 3) p q q)
        (![v] : Fin 1 → EuclideanSpace ℝ (Fin 3)) = η p ![v] := by
    rintro q rfl η
    refine congrArg (η q) (funext fun j => ?_)
    exact (tangentCoordChange_self (mem_extChartAt_source q)).trans rfl
  exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸
      (![v] : Fin 1 → EuclideanSpace ℝ (Fin 3))).differentiableAt.comp t hd).congr_of_eventuallyEq
    (Eventually.of_forall fun s =>
      (key _ (extChartAt_to_inv p) ((A.spatial s).form k)).symm)

variable (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  {o : Manifold.Orientation (𝓡 3) M} {ψ : OpenPartialHomeomorph M Coord} {x : Coord}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The flow equation.**  An anti-self-dual connection in temporal gauge satisfies
`N ∂a/∂t = -F a` in every positive coordinate system. -/
theorem sum_coordWeight_smul_deriv_form {A : HalfCylinderConnection P}
    (hA : A.IsAntiSelfDual g o) {k : P.ι} (h0 : ∀ s y, A.temporal k s y = 0)
    (h : IsSmoothSystem ψ) (ho : IsPositiveSystem o ψ) (Φ : 𝔸 →L[ℝ] F) {t : ℝ} (ht : 0 < t)
    (hx : x ∈ ψ.target) (hk : ψ.symm x ∈ P.baseSet k) (i : Fin 3) :
    ∑ j, coordWeight g ψ x i j •
        deriv (fun s => Φ ((A.spatial s).form k (ψ.symm x) ![coordFrame ψ x j])) t =
      -Φ ((A.spatial t).curvature k (ψ.symm x)
        ![coordFrame ψ x (i + 1), coordFrame ψ x (i + 2)]) := by
  have hd : ∀ v : TangentSpace (𝓡 3) (ψ.symm x),
      deriv (fun s => Φ ((A.spatial s).form k (ψ.symm x) ![v])) t =
        -Φ (Manifold.hodgeStar g o 1 ((A.spatial t).curvature k) (ψ.symm x) ![v]) := fun v => by
    have he := hA k t ht.le (ψ.symm x) hk v
    have hz : A.temporal k t = fun _ => 0 := funext (h0 t)
    rw [HalfCylinderConnection.electricField, derivWithin_of_mem_nhds (Ici_mem_nhds ht), hz] at he
    simp only [mfderiv_const, _root_.zero_apply, map_zero, mul_zero, zero_mul,
      sub_zero, add_zero] at he
    rw [← map_neg, ← he]
    exact (Φ.hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_form_apply A k ht hk v).hasDerivAt).deriv
  simp only [hd, smul_neg, Finset.sum_neg_distrib, neg_inj, ← map_smul, ← map_sum]
  exact congrArg Φ (sum_coordWeight_smul_hodgeStar g o h ho hx _ i)

end Flow

end Gauge.CylinderDecay

end
