/-
The centraliser parts of the difference of two pairs of fields near a Nahm pole.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.BoundaryFrame
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeCloseness

/-!
# Centraliser parts near a Nahm pole

The Nahm pole boundary condition asks that certain parts of the fields in the centraliser of the
triple tend to zero at the boundary, in one gauge near each boundary point.  For the difference of
two pairs of fields this does not depend on the gauge.

## Main definitions

* `KapustinWitten.IsPoleGauge`: the data of the boundary condition in one chart.
* `KapustinWitten.HasCentralLimit`: the condition on the centraliser parts of a difference.

## Main results

* `KapustinWitten.HasCentralLimit.change`: it does not depend on the chart and the gauge.
-/

open Set Filter Topology FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

section Functionals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Bounded functionals `Λ x` that each tend to zero along `Y` do so together. -/
theorem tendsto_apply_self {X : Type*} {l : Filter X} {Y : X → V} {Λ : X → V →L[ℝ] ℝ} {B : ℝ}
    (hB : ∀ᶠ x in l, ‖Λ x‖ ≤ B) (h : ∀ᶠ x in l, Tendsto (fun x' => Λ x (Y x')) l (𝓝 0)) :
    Tendsto (fun x => Λ x (Y x)) l (𝓝 0) := by
  let S : Submodule ℝ (V →L[ℝ] ℝ) :=
    { carrier := {ℓ | Tendsto (fun x => ℓ (Y x)) l (𝓝 0)}
      add_mem' := fun h h' => by simpa using Tendsto.add h h'
      zero_mem' := tendsto_const_nhds
      smul_mem' := fun r ℓ h => by simpa using Tendsto.const_mul r h }
  let b := Module.finBasis ℝ S
  let c := fun k => LinearMap.toContinuousLinearMap (b.coord k)
  have hlim : Tendsto (fun x => ∑ k, ‖c k‖ * B * ‖(b k : V →L[ℝ] ℝ) (Y x)‖) l (𝓝 0) := by
    have h1 (k) : Tendsto (fun x => ‖c k‖ * B * ‖(b k : V →L[ℝ] ℝ) (Y x)‖) l (𝓝 0) := by
      simpa using ((b k).2 : Tendsto _ _ _).norm.const_mul (‖c k‖ * B)
    simpa using tendsto_finsetSum Finset.univ fun k _ => h1 k
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hB, h] with x hx hS
  have e : Λ x = ∑ k, c k ⟨Λ x, hS⟩ • (b k : V →L[ℝ] ℝ) :=
    (congrArg S.subtype (b.sum_repr ⟨Λ x, hS⟩)).symm.trans (map_sum S.subtype _ _)
  rw [e, _root_.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [_root_.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (((c k).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)

/-- A family of functionals that is smooth up to `y = 0`, and there tends to zero along `Y`, tends
to zero along `Y` if this is `O(y^(ε-1))`. -/
theorem tendsto_apply_of_boundary {Y : Coord → V} {Λ : Coord → V →L[ℝ] ℝ} {z₀ : Coord}
    (h0 : z₀ 3 = 0) (hΛ : ContDiffWithinAt ℝ 1 Λ {z | 0 ≤ z 3} z₀) {l : Filter Coord}
    (hl : l ≤ 𝓝[{z | 0 < z 3}] z₀) {C ε : ℝ} (hε : 0 < ε)
    (hY : ∀ᶠ z in l, ‖Y z‖ ≤ C * z 3 ^ (ε - 1))
    (hb : ∀ᶠ z in 𝓝[{z : Coord | 0 ≤ z 3}] z₀, z 3 = 0 →
      Tendsto (fun w => Λ z (Y w)) l (𝓝 0)) :
    Tendsto (fun z => Λ z (Y z)) l (𝓝 0) := by
  obtain ⟨K, T, hT, hK⟩ := hΛ.exists_lipschitzOnWith (convex_halfSpace_ge
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0)
  have hp : Tendsto (fun z : Coord => Function.update z 3 0) l (𝓝[{z : Coord | 0 ≤ z 3}] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun z => by simp⟩
    have h : Continuous fun z : Coord => Function.update z 3 (0 : ℝ) :=
      continuous_id.update 3 continuous_const
    have := (h.tendsto z₀).mono_left (hl.trans nhdsWithin_le_nhds)
    rwa [Function.update_eq_self_iff.2 h0.symm] at this
  have hpos : ∀ᶠ z in l, 0 < z 3 := hl self_mem_nhdsWithin
  have h1 : Tendsto (fun z => Λ (Function.update z 3 0) (Y z)) l (𝓝 0) := by
    refine tendsto_apply_self (Λ := fun z => Λ (Function.update z 3 0)) (B := ‖Λ z₀‖ + 1) ?_ ?_
    · exact ((hΛ.continuousWithinAt.tendsto.comp hp).norm.eventually
        (gt_mem_nhds (lt_add_one _))).mono fun z hz => le_of_lt hz
    · exact (hp.eventually hb).mono fun z hz => hz (by simp)
  have h2 : Tendsto (fun z => (Λ z - Λ (Function.update z 3 0)) (Y z)) l (𝓝 0) := by
    have hy : Tendsto (fun z : Coord => z 3) l (𝓝 0) :=
      h0 ▸ ((continuous_apply 3).tendsto z₀).mono_left (hl.trans nhdsWithin_le_nhds)
    refine squeeze_zero_norm' (a := fun z => K * C * z 3 ^ ε) ?_ ?_
    · filter_upwards [hY, hpos, hp hT, hl.trans (nhdsWithin_mono _ fun z (h : 0 < z 3) => h.le) hT]
        with z hzY hz3 hz1 hz2
      have hd : ‖Λ z - Λ (Function.update z 3 0)‖ ≤ K * z 3 := by
        refine (hK.norm_sub_le hz2 hz1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
        refine (pi_norm_le_iff_of_nonneg hz3.le).2 fun k => ?_
        rcases eq_or_ne k 3 with rfl | hk
        · simp [abs_of_pos hz3]
        · simp [hk, hz3.le]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hd hzY (norm_nonneg _)
        (mul_nonneg K.2 hz3.le)).trans (le_of_eq ?_))
      rw [Real.rpow_sub_one hz3.ne']
      field_simp
    · simpa [Real.zero_rpow hε.ne'] using (hy.rpow_const (Or.inr hε.le)).const_mul (K * C)
  simpa using h2.add h1

end Functionals

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The chart `φ`, the member `i` of the cover, the gauge `u` with inverse `v` and the coframe `e`
are data of the Nahm pole boundary condition of exponent `ε`. -/
def IsPoleGauge (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸)
    (F : Fields P) (ε : ℝ) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (u v : Coord → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
  (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
    ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
  ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
    ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
      (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
  (∃ C : ℝ, ∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
    ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤
        C * z 3 ^ (ε - 1) ∧
      ‖v z * F.higgsIn φ i z μ * u z -
          (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
        C * z 3 ^ (ε - 1)) ∧
  ∀ ℓ : 𝔸 →L[ℝ] ℝ,
    (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
    ∀ z₀ ∈ domain φ, z₀ 3 = 0 →
      (∀ a : Fin 3, Tendsto (fun z => ℓ (v z * F.connectionIn φ i z a.castSucc * u z +
          v z * fderiv ℝ u z (Pi.single a.castSucc 1)))
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) ∧
      Tendsto (fun z => ℓ (v z * F.higgsIn φ i z 3 * u z))
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸}
  {F F' : Fields P} {ε : ℝ} {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι}
  {u v u' v' : Coord → 𝔸} {e e' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

/-- At a boundary point the change between two gauges of the boundary condition preserves the span
of the triple. -/
theorem IsPoleGauge.conj_mem_span (hε : 0 < ε) (hφ : IsPoleGauge g o t F ε φ i u v e)
    (hψ : IsPoleGauge g o t F ε ψ j u' v' e') {z : Coord} (hz : z ∈ domain φ) (h0 : z 3 = 0)
    (hzψ : param φ z ∈ ψ.source) (a : Fin 3) :
    v z * P.transition i j (param φ z) * u' (coords ψ (param φ z)) * t a *
      (v' (coords ψ (param φ z)) * P.transition j i (param φ z) * u z) ∈
        Submodule.span ℝ (range t) := by
  obtain ⟨⟨hφo, -, hi⟩, ⟨hu, hv, huv⟩, ⟨he, hge⟩, ⟨C, hC⟩, -⟩ := hφ
  obtain ⟨⟨hψo, -, hj⟩, ⟨hu', hv', huv'⟩, ⟨he', -⟩, ⟨C', hC'⟩, -⟩ := hψ
  set p := coords ψ (param φ z) with hp_def
  have hp : p ∈ domain ψ := coords_mem_domain hzψ
  have hp0 : p 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hp)
    exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφo.1 hψo.1 hz hzψ).1 h)
  have hpφ : param ψ p ∈ φ.source := by rw [param_coords hzψ]; exact param_mem_source hz
  obtain ⟨-, -, h1, h2⟩ := huv z hz
  let f : 𝔸 →ₗ[ℝ] 𝔸 := LinearMap.mulLeftRight ℝ
    (v z * P.transition i j (param φ z) * u' p, v' p * P.transition j i (param φ z) * u z)
  have hf (X : 𝔸) : f X = v z * P.transition i j (param φ z) * u' p * X *
      (v' p * P.transition j i (param φ z) * u z) := rfl
  set T := Submodule.span ℝ (range t)
  have hlim (b : Fin 3) : ∑ a, e (Fin.init z) a b • t a ∈ T.map f := by
    have hne := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz
    have k1 := (tendsto_smul_connectionIn_higgsIn (t := t) (F := F) (i := i) hε hu hv
      (fun z hz => (huv z hz).2.2.1) he hC hz h0 b.castSucc).2
    have k2 := (tendsto_smul_change hφo.1 hψo.1 hi hj hz h0 hzψ
      (tendsto_div_coords hφo.1 hψo.1 hp hp0 hpφ)
      (tendsto_smul_connectionIn_higgsIn (t := t) (F := F) (i := j) hε hu' hv'
        (fun z hz => (huv' z hz).2.2.1) he' hC' hp hp0) b.castSucc).2
    have k3 := congrArg (fun X => v z * X * u z) (tendsto_nhds_unique k1 k2)
    simp only [Fin.snoc_castSucc] at k3
    have k4 (X : 𝔸) : v z * (u z * X * v z) * u z = X := by
      rw [mul_assoc (u z), ← mul_assoc (v z), h2, one_mul, mul_assoc, h2, mul_one]
    rw [k4] at k3
    have hS (ν : Fin 4) : (Fin.snoc (fun b => ∑ a, e' (Fin.init p) a b • t a) 0 : Fin 4 → 𝔸) ν ∈
        T := by
      induction ν using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using T.zero_mem
      | cast b =>
        simp only [Fin.snoc_castSucc]
        exact T.sum_mem fun a _ => T.smul_mem _ (Submodule.subset_span (mem_range_self a))
    rw [k3, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun ν _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨_, hS ν, ?_⟩)
    simp only [hf, mul_assoc]
    rfl
  have hT : T ≤ T.map f := by
    refine Submodule.span_le.2 (range_subset_iff.2 fun c => ?_)
    have hM : e (Fin.init z) * (e (Fin.init z))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (hge z hz).1.ne'.isUnit
    have h : t c = ∑ b, (e (Fin.init z))⁻¹ b c • ∑ a, e (Fin.init z) a b • t a := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, mul_comm ((e (Fin.init z))⁻¹ _ c), ← Matrix.mul_apply, hM,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [SetLike.mem_coe, h]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hlim b)
  have hfin : FiniteDimensional ℝ T := FiniteDimensional.span_of_finite ℝ (finite_range t)
  rw [← hf, Submodule.eq_of_le_of_finrank_le hT (Submodule.finrank_map_le f T)]
  exact ⟨t a, Submodule.subset_span (mem_range_self a), rfl⟩

/-- At a boundary point the change between two gauges of the boundary condition preserves the
functionals that vanish on the brackets with the triple. -/
theorem IsPoleGauge.apply_conj_bracket [CompleteSpace 𝔸] (hε : 0 < ε)
    (hφ : IsPoleGauge g o t F ε φ i u v e) (hψ : IsPoleGauge g o t F ε ψ j u' v' e') {z : Coord}
    (hz : z ∈ domain φ) (h0 : z 3 = 0) (hzψ : param φ z ∈ ψ.source) {ℓ : 𝔸 →L[ℝ] ℝ}
    (hℓ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) (a : Fin 3)
    {X : 𝔸} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ℓ (v z * P.transition i j (param φ z) * u' (coords ψ (param φ z)) * (t a * X - X * t a) *
      (v' (coords ψ (param φ z)) * P.transition j i (param φ z) * u z)) = 0 := by
  have hspan := hφ.conj_mem_span hε hψ hz h0 hzψ a
  obtain ⟨huG, hvG, huv, hvu⟩ := hφ.2.1.2.2 z hz
  obtain ⟨huG', hvG', huv', hvu'⟩ := hψ.2.1.2.2 _ (coords_mem_domain hzψ)
  have hij : param φ z ∈ P.baseSet i ∩ P.baseSet j :=
    ⟨hφ.1.2.2 (param_mem_source hz), hψ.1.2.2 hzψ⟩
  have h3 : P.transition i j (param φ z) * P.transition j i (param φ z) = 1 := by
    rw [P.transition_mul i j i _ ⟨hij, hij.1⟩, P.transition_self i _ hij.1]
  have h4 : P.transition j i (param φ z) * P.transition i j (param φ z) = 1 := by
    rw [P.transition_mul j i j _ ⟨hij.symm, hij.2⟩, P.transition_self j _ hij.2]
  set H := v z * P.transition i j (param φ z) * u' (coords ψ (param φ z))
  set K := v' (coords ψ (param φ z)) * P.transition j i (param φ z) * u z
  have hone {a b c a' b' c' : 𝔸} (ha : a * a' = 1) (hb : b * b' = 1) (hc : c * c' = 1) :
      a * b * c * (c' * b' * a') = 1 := by
    rw [mul_assoc, mul_assoc c', ← mul_assoc c, hc, one_mul, mul_assoc, ← mul_assoc b, hb, one_mul,
      ha]
  have hHK : H * K = 1 := hone hvu h3 huv'
  have hKH : K * H = 1 := hone hvu' h4 huv
  have hX' : H * X * K ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    Gauge.units_conj_mem_span_lieAlgebra ⟨H, K, hHK, hKH⟩
      (mul_mem (mul_mem hvG (P.transition_mem i j _ hij)) huG')
      (mul_mem (mul_mem hvG' (P.transition_mem j i _ hij.symm)) huG) hX
  have e1 : H * (t a * X - X * t a) * K =
      H * t a * K * (H * X * K) - H * X * K * (H * t a * K) := by
    have (Y Z : 𝔸) : H * Y * K * (H * Z * K) = H * (Y * Z) * K := by
      rw [mul_assoc (H * Y), ← mul_assoc K, ← mul_assoc K, hKH, one_mul]
      simp only [mul_assoc]
    rw [this, this, mul_sub, sub_mul]
  rw [e1]
  refine Submodule.span_induction (p := fun Y _ => ℓ (Y * (H * X * K) - H * X * K * Y) = 0) ?_ ?_ ?_
    ?_ hspan
  · rintro _ ⟨b, rfl⟩
    exact hℓ b _ hX'
  · simp
  · intro Y Z _ _ hY hZ
    rw [add_mul, mul_add, add_sub_add_comm, map_add, hY, hZ, add_zero]
  · intro r Y _ hY
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, hY, smul_zero]

/-- The inward unit normal at a boundary point is the same in all product charts. -/
theorem chartJacobian_last (hφ : IsOrientedChart o φ) (hψ : IsOrientedChart o ψ)
    (hpφ : IsProductChart g φ) (hpψ : IsProductChart g ψ) {z : Coord} (hz : z ∈ domain φ)
    (h0 : z 3 = 0) (hzψ : param φ z ∈ ψ.source)
    (hdet : ((gram g ψ (coords ψ (param φ z))).submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (b : Fin 3) : chartJacobian φ ψ z 3 b.castSucc = 0 := by
  set p := coords ψ (param φ z)
  have hp : p ∈ domain ψ := coords_mem_domain hzψ
  have hp0 : p 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hp)
    exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφ.1 hψ.1 hz hzψ).1 h)
  have hpφ' : param ψ p ∈ φ.source := by rw [param_coords hzψ]; exact param_mem_source hz
  set J := chartJacobian φ ψ z
  set K := chartJacobian ψ φ p
  have hKJ : K * J = 1 := mul_eq_one_comm.1 (chartJacobian_mul hφ hψ.1 hz hzψ)
  have hm : K * gram g φ z = gram g ψ p * Jᵀ := by
    rw [gram_eq_mul g hφ.1 hψ.1 hz hzψ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKJ, Matrix.one_mul]
  refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (v := fun b => J 3 b.castSucc) ?_) b
  funext c
  have hc := congrFun (congrFun hm c.castSucc) 3
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hc
  simp only [(hpφ.2.1 z hz).2, mul_zero, Finset.sum_const_zero, zero_add, Matrix.transpose_apply]
    at hc
  rw [Fin.sum_univ_castSucc, show K c.castSucc (Fin.last 3) = 0 from
    chartJacobian_castSucc hψ.1 hφ.1 hp hp0 hpφ' c, zero_mul,
    show gram g ψ p c.castSucc (Fin.last 3) = 0 from (hpψ.2.1 p hp).2 c, zero_mul, add_zero] at hc
  exact hc.symm

/-- In the gauge `u` the parts in the centraliser of the triple of the tangential components of
`A' - A` and of the normal component of `Φ' - Φ` tend to zero at the boundary point `z₀`. -/
def HasCentralLimit (t : Fin 3 → 𝔸) (F F' : Fields P)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (u v : Coord → 𝔸) (z₀ : Coord) :
    Prop :=
  ∀ ℓ : 𝔸 →L[ℝ] ℝ,
    (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
    (∀ a : Fin 3, Tendsto (fun z => ℓ (v z *
        (F'.connectionIn φ i z a.castSucc - F.connectionIn φ i z a.castSucc) * u z))
      (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) ∧
    Tendsto (fun z => ℓ (v z * (F'.higgsIn φ i z 3 - F.higgsIn φ i z 3) * u z))
      (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)

/-- **The condition on the centraliser parts does not depend on the chart and the gauge** of the
boundary condition. -/
theorem HasCentralLimit.change [FiniteDimensional ℝ 𝔸] (hε : 0 < ε)
    (hφ : IsPoleGauge g o t F ε φ i u v e) (hψ : IsPoleGauge g o t F ε ψ j u' v' e')
    (hF : IsClose ε F F') {z₀ : Coord} (hz₀ : z₀ ∈ domain φ) (h0 : z₀ 3 = 0)
    (hzψ : param φ z₀ ∈ ψ.source)
    (h : HasCentralLimit t F F' ψ j u' v' (coords ψ (param φ z₀))) :
    HasCentralLimit t F F' φ i u v z₀ := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  intro ℓ hℓ
  have hφm := hφ.1.1.1
  have hψm := hψ.1.1.1
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  set T := coords ψ ∘ param φ with hT
  set l := 𝓝[domain φ ∩ {z | 0 < z 3}] z₀
  let H : Coord → 𝔸 := fun z => v z * P.transition i j (param φ z) * u' (T z)
  let K : Coord → 𝔸 := fun z => v' (T z) * P.transition j i (param φ z) * u z
  have hTO : ContDiffOn ℝ ∞ T O := contDiffOn_coords_param hφm hψm
  have hTd : MapsTo T O (domain ψ) := fun z hz => coords_mem_domain hz.2
  have hij {z : Coord} (hz : z ∈ O) : param φ z ∈ P.baseSet i ∩ P.baseSet j :=
    ⟨hφ.1.2.2 (param_mem_source hz.1), hψ.1.2.2 hz.2⟩
  have hH : ContDiffOn ℝ ∞ H O := ((hφ.2.1.2.1.mono inter_subset_left).mul
    ((contDiffOn_transition_param hφm i j).mono fun z hz => ⟨hz.1, hij hz⟩)).mul
      (hψ.2.1.1.comp hTO hTd)
  have hK : ContDiffOn ℝ ∞ K O := ((hψ.2.1.2.1.comp hTO hTd).mul
    ((contDiffOn_transition_param hφm j i).mono fun z hz => ⟨hz.1, (hij hz).symm⟩)).mul
      (hφ.2.1.1.mono inter_subset_left)
  have hJ (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun z => chartJacobian φ ψ z μ ν) O :=
    contDiffOn_pi.1 ((hTO.fderivWithin (uniqueDiffOn_overlap hφm ψ) le_rfl).clm_apply
      contDiffOn_const) ν
  let Λ (μ : Fin 4) (z : Coord) : (Fin 4 → 𝔸) →L[ℝ] ℝ := ∑ ν, chartJacobian φ ψ z μ ν •
    (ℓ ∘L ContinuousLinearMap.mulLeftRight ℝ 𝔸 (H z) (K z) ∘L ContinuousLinearMap.proj ν)
  have hO : O ∈ 𝓝[{z : Coord | 0 ≤ z 3}] z₀ := by
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
    have h1 : 𝓝[domain φ] z₀ = 𝓝[{w : Coord | 0 ≤ w 3}] z₀ := by
      rw [hUe, inter_comm]
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ hz₀).1))
    exact h1 ▸ overlap_mem_nhdsWithin hφm hz₀ hzψ
  have hΛ (μ : Fin 4) : ContDiffWithinAt ℝ 1 (Λ μ) {z | 0 ≤ z 3} z₀ := by
    refine ContDiffWithinAt.mono_of_mem_nhdsWithin (s := O) ?_ hO
    have h1 : ContDiffOn ℝ ∞ (Λ μ) O := ContDiffOn.sum fun ν _ => (hJ μ ν).smul
      (contDiffOn_const.clm_comp ((((ContinuousLinearMap.mulLeftRight ℝ 𝔸).contDiff.comp_contDiffOn
        hH).clm_apply hK).clm_comp contDiffOn_const))
    exact (h1 z₀ ⟨hz₀, hzψ⟩).of_le (by simp)
  have hev : ∀ᶠ z in l, z ∈ O ∧ 0 < z 3 :=
    Eventually.and ((nhdsWithin_mono _ inter_subset_left) (overlap_mem_nhdsWithin hφm hz₀ hzψ) :
      ∀ᶠ z in l, z ∈ O) (mem_of_superset self_mem_nhdsWithin fun z hz => hz.2)
  have hTt : Tendsto T l (𝓝[domain ψ ∩ {w | 0 < w 3}] (T z₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hTO.continuousOn z₀ ⟨hz₀, hzψ⟩).tendsto.mono_left
      (le_inf inf_le_left (le_principal_iff.2 (hev.mono fun z hz => hz.1))),
      hev.mono fun z hz => ⟨hTd hz.1, (coords_param_pos_iff hφm hψm hz.1.1 hz.1.2).2 hz.2⟩⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ z in l, ∀ ν,
      ‖v' (T z) * (F'.connectionIn ψ j (T z) ν - F.connectionIn ψ j (T z) ν) * u' (T z)‖ ≤
          C * z 3 ^ (ε - 1) ∧
        ‖v' (T z) * (F'.higgsIn ψ j (T z) ν - F.higgsIn ψ j (T z) ν) * u' (T z)‖ ≤
          C * z 3 ^ (ε - 1) := by
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1 hO
    let B := Metric.closedBall z₀ (r / 2) ∩ {z : Coord | 0 ≤ z 3}
    have hB : IsCompact B := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_apply 3))
    have hBO : B ⊆ O := fun z hz =>
      hrO ⟨Metric.closedBall_subset_ball (half_lt_self hr) hz.1, hz.2⟩
    have hTB : IsCompact (T '' B) := hB.image_of_continuousOn (hTO.continuousOn.mono hBO)
    have hTBd : T '' B ⊆ domain ψ := image_subset_iff.2 fun z hz => hTd (hBO hz)
    obtain ⟨c, D, hc, -, hcD⟩ := exists_mul_le_coords_le_mul hφm hψm hB hBO
    obtain ⟨C, hC⟩ := hF ψ hψm j hψ.1.2.2 (T '' B) hTB hTBd
    obtain ⟨Cu, hCu⟩ := hTB.exists_bound_of_continuousOn (hψ.2.1.1.continuousOn.mono hTBd)
    obtain ⟨Cv, hCv⟩ := hTB.exists_bound_of_continuousOn (hψ.2.1.2.1.continuousOn.mono hTBd)
    refine ⟨|Cv| * (|C| * (c ^ (ε - 1) + D ^ (ε - 1))) * |Cu|, ?_⟩
    filter_upwards [hev, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z₀ (half_pos hr))]
      with z hz hzr ν
    have hzB : z ∈ B := ⟨hzr, hz.2.le⟩
    have hTz : T z ∈ T '' B := mem_image_of_mem T hzB
    have hpos : 0 < T z 3 := (coords_param_pos_iff hφm hψm hz.1.1 hz.1.2).2 hz.2
    have key {X : 𝔸} (hX : ‖X‖ ≤ C * T z 3 ^ (ε - 1)) : ‖v' (T z) * X * u' (T z)‖ ≤
        |Cv| * (|C| * (c ^ (ε - 1) + D ^ (ε - 1))) * |Cu| * z 3 ^ (ε - 1) := by
      have h1 : ‖X‖ ≤ |C| * ((c ^ (ε - 1) + D ^ (ε - 1)) * z 3 ^ (ε - 1)) :=
        hX.trans (mul_le_mul (le_abs_self C) (rpow_le_of_comparable hc hz.2 (hcD z hzB).1
          (hcD z hzB).2) (Real.rpow_nonneg hpos.le _) (abs_nonneg C))
      calc ‖v' (T z) * X * u' (T z)‖ ≤ ‖v' (T z)‖ * ‖X‖ * ‖u' (T z)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ |Cv| * (|C| * ((c ^ (ε - 1) + D ^ (ε - 1)) * z 3 ^ (ε - 1))) * |Cu| :=
            mul_le_mul (mul_le_mul ((hCv _ hTz).trans (le_abs_self _)) h1 (norm_nonneg _)
              (abs_nonneg _)) ((hCu _ hTz).trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans h1))
        _ = _ := by ring
    exact ⟨key (hC _ hTz hpos ν).1, key (hC _ hTz hpos ν).2⟩
  have key (μ : Fin 4) (η : Coord → Fin 4 → 𝔸)
      (hη : ∀ᶠ z in l, ∀ ν, ‖v' (T z) * η (T z) ν * u' (T z)‖ ≤ C * z 3 ^ (ε - 1))
      (hb : ∀ z ∈ O, z 3 = 0 → ∀ ν, chartJacobian φ ψ z μ ν = 0 ∨
        Tendsto (fun w => ℓ (H z * (v' w * η w ν * u' w) * K z))
          (𝓝[domain ψ ∩ {w | 0 < w 3}] (T z₀)) (𝓝 0)) :
      Tendsto (fun z => Λ μ z fun ν => v' (T z) * η (T z) ν * u' (T z)) l (𝓝 0) := by
    refine tendsto_apply_of_boundary h0 (hΛ μ) (nhdsWithin_mono _ inter_subset_right) hε
      (C := C) ?_ ?_
    · filter_upwards [hη] with z hz
      exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hz 0))).2 hz
    · filter_upwards [hO] with z hz hz0
      have h1 (ν : Fin 4) : Tendsto (fun w => chartJacobian φ ψ z μ ν •
          ℓ (H z * (v' (T w) * η (T w) ν * u' (T w)) * K z)) l (𝓝 0) := by
        rcases hb z hz hz0 ν with h | h
        · simpa [h] using tendsto_const_nhds
        · simpa using (h.comp hTt).const_smul (chartJacobian φ ψ z μ ν)
      simpa [Λ] using tendsto_finsetSum Finset.univ fun ν _ => h1 ν
  have hΛe {z : Coord} (hz : z ∈ O) (μ : Fin 4) (η : Fin 4 → 𝔸) :
      (Λ μ z fun ν => v' (T z) * η ν * u' (T z)) = ℓ (v z * (P.transition i j (param φ z) *
        (∑ ν, chartJacobian φ ψ z μ ν • η ν) * P.transition j i (param φ z)) * u z) := by
    have h1 (X : 𝔸) : u' (T z) * (v' (T z) * X) = X := by
      rw [← mul_assoc, (hψ.2.1.2.2 _ (hTd hz)).2.2.1, one_mul]
    simp only [Λ, H, K, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.mulLeftRight_apply, mul_assoc, h1,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]
  have hcen {z : Coord} (hz : z ∈ O) (hz0 : z 3 = 0) :=
    h (ℓ ∘L ContinuousLinearMap.mulLeftRight ℝ 𝔸 (H z) (K z)) fun a X hX =>
      hφ.apply_conj_bracket hε hψ hz.1 hz0 hz.2 hℓ a hX
  refine ⟨fun a => (key a.castSucc (fun w ν => F'.connectionIn ψ j w ν - F.connectionIn ψ j w ν)
    (hC.mono fun z hz ν => (hz ν).1) fun z hz hz0 ν => ?_).congr' ?_,
    (key 3 (fun w ν => F'.higgsIn ψ j w ν - F.higgsIn ψ j w ν)
      (hC.mono fun z hz ν => (hz ν).2) fun z hz hz0 ν => ?_).congr' ?_⟩
  · induction ν using Fin.lastCases with
    | last => exact Or.inl (chartJacobian_castSucc hφm hψm hz.1 hz0 hz.2 a)
    | cast b => exact Or.inr ((hcen hz hz0).1 b)
  · filter_upwards [hev] with z hz
    rw [hΛe hz.1, (components_sub_eq_sum hφm hψm F F' hz.1.1 hz.2 hz.1.2 (hij hz.1).1
      (hij hz.1).2 _).1]
    rfl
  · induction ν using Fin.lastCases with
    | last => exact Or.inr (hcen hz hz0).2
    | cast b =>
      refine Or.inl (chartJacobian_last hφ.1.1 hψ.1.1 hφ.1.2.1 hψ.1.2.1 hz.1 hz0 hz.2 ?_ b)
      have hdet := hψ.2.2.1.2 _ (coords_mem_domain hz.2)
      rw [← hdet.2, Matrix.det_mul, Matrix.det_transpose]
      exact (mul_pos hdet.1 hdet.1).ne'
  · filter_upwards [hev] with z hz
    rw [hΛe hz.1, (components_sub_eq_sum hφm hψm F F' hz.1.1 hz.2 hz.1.2 (hij hz.1).1
      (hij hz.1).2 _).2]
    rfl

end KapustinWitten
