/-
Near a smooth pair the gradient of the perturbed functional is given by its derivative.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Derivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Bounds

/-!
# The gradient near a pair

The gradient of the Chern-Simons-Dirac functional is a quadratic polynomial without derivatives in
the quadratic part, and a tame perturbation is differentiable in all Sobolev norms from the second
order on.  So near a smooth pair the gradient is given by its derivative, up to a small multiple of
the distance in the same norm.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_apply_sub_le`: tame perturbations.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gradient_sub_le`: the gradient.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed
open EllipticFredholm (toCompletion norm_toCompletion denseRange_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y} {k : ℕ}

/-- **A tame perturbation near a pair** is given by its derivative. -/
theorem exists_fieldNorm_apply_sub_le (hq : IsTame he u q) (hx : IsSmoothField x) (hk : 2 ≤ k)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ h, IsSmoothField h → fieldNorm e k h ≤ ε →
      fieldNorm e k (q (x + h) - q x - fieldDerivative q ![h] x) ≤ η * fieldNorm e k h := by
  set ι := toCompletion (pathSeminorm he k)
  have hn : ∀ z, ‖ι z‖ = pathNormNat e k z.1 := norm_toCompletion (pathSeminorm he k)
  obtain ⟨G, hG, hd⟩ := exists_contDiff_slicewise hq hk (denseRange_toCompletion _) hn
    (κ := ι) (C := 1) fun z => (hn z).trans_le (one_mul _).ge
  let c : ∀ {h : MonopoleFloer.Field Y}, IsSmoothField h → smoothPaths Y := fun {h} hh =>
    ⟨fun _ => h, isSmoothFamily_const hh⟩
  have hc : ∀ {h : MonopoleFloer.Field Y} (hh : IsSmoothField h), ‖ι (c hh)‖ = fieldNorm e k h :=
    fun hh => (hn _).trans (pathNormNat_const k _)
  have hG1 := (hG.differentiable (by simp) (ι (c hx))).hasFDerivAt.isLittleO
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (hG1.def hη)
  refine ⟨ε / 2, half_pos hε, fun h hh hhε => ?_⟩
  have hxh : IsSmoothField (x + h) := ⟨hx.1.add hh.1, hx.2.add hh.2⟩
  have h1 : ι (c hxh) - ι (c hx) = ι (c hh) := by
    rw [← map_sub]
    refine congrArg ι (Subtype.ext (funext fun t => ?_))
    exact add_sub_cancel_left x h
  have h2 := hε' (y := ι (c hxh)) (by
    rw [dist_eq_norm, h1, hc hh]
    exact hhε.trans_lt (half_lt_self hε))
  have h3 : ∀ {z : MonopoleFloer.Field Y} (hz : IsSmoothField z),
      G (ι (c hz)) = ι (hq.isSmoothMap.onPaths Fin.elim0 (c hz)) := fun hz => by
    rw [← hd 0 (c hz) Fin.elim0, iteratedFDeriv_zero_apply]
  have h4 : fderiv ℝ G (ι (c hx)) (ι (c hh)) =
      ι (hq.isSmoothMap.onPaths (fun _ : Fin 1 => c hh) (c hx)) := by
    rw [← hd 1 (c hx) fun _ => c hh, iteratedFDeriv_one_apply]
  rw [h1, h3 hxh, h3 hx, h4, ← map_sub, ← map_sub, hn, hc hh] at h2
  refine ((pathNormNat_const k _).symm.trans ?_).trans_le h2
  refine congrArg (pathNormNat e k) (funext fun t => ?_)
  exact congrArg (q (x + h) - q x - fieldDerivative q · x)
    (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- The quadratic part of the gradient in all orders from the second on. -/
theorem exists_fieldNorm_quadraticPart_le [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, IsSmoothField h → IsSmoothField (quadraticPart he u h) ∧
      fieldNorm e k (quadraticPart he u h) ≤ C * fieldNorm e k h ^ 2 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQCLM (direction he u y) :=
    imQCLM.contMDiff.comp hn
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le he hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]) k hk
  choose A hA0 hA using fun j => exists_jetNorm_bilin_le he hE (cliffordCLM j) k hk
  set β : Fin 3 → ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun i => ((ContinuousLinearMap.lsmul ℝ ℝ).flip ∘L
    ((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))).flip with hβ
  choose B hB0 hB using fun j => exists_jetNorm_bilin_le he hE (β j) k hk
  set D := jetNorm e k fun y => imQCLM (direction he u y)
  have hD0 : 0 ≤ D := jetNorm_nonneg _ _
  refine ⟨(k + 1) * ((∑ i, B i + ∑ i, A i) * (P * D * 4 ^ k)), mul_nonneg (by positivity)
    (mul_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hB0 i)
      (Finset.sum_nonneg fun i _ => hA0 i)) (by positivity)), fun h hh => ?_⟩
  set H := fieldNorm e k h
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  obtain ⟨h2, h1⟩ := jetNorm_component_le he hh k
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => h.2 y * imQCLM (direction he u y) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hh.2 hW
  have h3 : jetNorm e k (fun y => h.2 y * imQCLM (direction he u y)) ≤ P * (2 ^ k * H * D) :=
    (hP _ hh.2 _ hW).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hD0) hP0)
  have h4 : 2 ^ k * H * (P * (2 ^ k * H * D)) = P * D * 4 ^ k * H ^ 2 := by
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    ring
  have h5 : ∀ j, jetNorm e k (fun y => (quadraticPart he u h).1 y j) ≤
      A j * (P * D * 4 ^ k * H ^ 2) := fun j => by
    rw [← h4]
    exact (hA j _ hh.2 _ hφ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h2 h3 (jetNorm_nonneg _ _) (by positivity)) (hA0 j))
  have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      β i (h.1 y i) (h.2 y * imQCLM (direction he u y)) := fun i =>
    contMDiff_bilin (β i) (contMDiff_pi_space.1 hh.1 i) hφ
  have h6 : (quadraticPart he u h).2 =
      ∑ i, fun y => β i (h.1 y i) (h.2 y * imQCLM (direction he u y)) := by
    funext y
    simp [quadraticPart, hβ, imQCLM_apply, smul_smul, div_eq_inv_mul]
  have hQ : IsSmoothField (quadraticPart he u h) := by
    refine ⟨contMDiff_pi_space.2 fun j => contMDiff_bilin (cliffordCLM j) hh.2 hφ, ?_⟩
    rw [h6]
    simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => hs i
  have h7 : jetNorm e k (quadraticPart he u h).2 ≤ ∑ i, B i * (P * D * 4 ^ k * H ^ 2) := by
    rw [h6]
    refine (jetNorm_sum_le he k _ hs).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← h4]
    exact (hB i _ (contMDiff_pi_space.1 hh.1 i) _ hφ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h1 i) h3 (jetNorm_nonneg _ _) (by positivity)) (hB0 i))
  refine ⟨hQ, (fieldNorm_le_jetNorm he hQ k).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add h7 (Finset.sum_le_sum fun j _ => h5 j)).trans_eq ?_)
    (by positivity)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivative of the unperturbed gradient. -/
theorem fieldDerivative_gradient_eq_sub {h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) : fieldDerivative (gradient he u fun _ => 0) ![h] x =
      gradient he u (fun _ => 0) (x + h) - gradient he u (fun _ => 0) x - quadraticPart he u h := by
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b c : V),
      deriv (fun s : ℝ => a + s • b + s ^ 2 • c) 0 = b := fun a b c => by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const c)
    exact h1.deriv.trans (by simp)
  have h1 := gradient_add_smul he u hx hh
  exact Prod.ext
    (funext fun y => (congrArg (deriv · 0) (funext fun s =>
      congrFun (congrArg Prod.fst (h1 s)) y)).trans (key _ _ _))
    (funext fun y => (congrArg (deriv · 0) (funext fun s =>
      congrFun (congrArg Prod.snd (h1 s)) y)).trans (key _ _ _))

/-- **The gradient near a pair** is given by its derivative. -/
theorem exists_fieldNorm_gradient_sub_le [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsTame he u q)
    (hx : IsSmoothField x) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ h, IsSmoothField h → fieldNorm e k h ≤ ε → fieldNorm e k (gradient he u q (x + h) -
      gradient he u q x - fieldDerivative (gradient he u q) ![h] x) ≤ η * fieldNorm e k h := by
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_quadraticPart_le (he := he) hn hk
  obtain ⟨ε, hε, hq'⟩ := exists_fieldNorm_apply_sub_le hq hx hk (half_pos hη)
  refine ⟨min ε (η / (2 * (C + 1))), lt_min hε (by positivity), fun h hh hhε => ?_⟩
  have h0 : 0 ≤ fieldNorm e k h := Real.sqrt_nonneg _
  have hxh : IsSmoothField (x + h) := ⟨hx.1.add hh.1, hx.2.add hh.2⟩
  have h1 : gradient he u q (x + h) - gradient he u q x - fieldDerivative (gradient he u q) ![h] x =
      quadraticPart he u h + (q (x + h) - q x - fieldDerivative q ![h] x) := by
    rw [fieldDerivative_gradient_eq_add hn hq.isSmoothMap hx hh, gradient_eq_add he u q (x + h),
      gradient_eq_add he u q x, fieldDerivative_gradient_eq_sub hx hh]
    abel
  have hD := isSmoothField_fieldDerivative hq.isSmoothMap hx hh
  have h2 := isSmoothField_apply hq.smooth hxh
  have h3 := isSmoothField_apply hq.smooth hx
  rw [h1]
  refine (fieldNorm_add_le he k (hC h hh).1
    ⟨(h2.1.sub h3.1).sub hD.1, (h2.2.sub h3.2).sub hD.2⟩).trans
      ((add_le_add (hC h hh).2 (hq' h hh (hhε.trans (min_le_left _ _)))).trans ?_)
  have h4 : fieldNorm e k h * (2 * (C + 1)) ≤ η :=
    (le_div_iff₀ (by positivity)).1 (hhε.trans (min_le_right _ _))
  nlinarith [mul_le_mul_of_nonneg_right h4 h0, sq_nonneg (fieldNorm e k h)]

end FurtherProofs.MonopoleKnot
