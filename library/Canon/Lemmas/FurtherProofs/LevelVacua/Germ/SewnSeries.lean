/-
Sums of the series of forms sewn along a lift.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Convergence
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SewnCoefficients
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Iso
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.SewingTensors
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.MotionCurves
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Sums along a lift

The series of the labels at the node assemble into the sewn form.  The convolution of a series of
forms with the operators and scalars of a series of motions grows at most geometrically with it,
and sums to the value of the sum at the operator of the sums.  Series with geometric bounds on
their terms and derivatives are differentiated term by term.

## Main results

* `LevelVacua.isSewnForm_of_hasSum`: the sewn form.
* `LevelVacua.exists_norm_connectionSeries_le`,
  `LevelVacua.hasSum_connectionSeries`: the convolution.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT ModularFunctor Filter FarTopology.ConformalBlocks

namespace LevelVacua

section Connection

variable {D : LevelData} {S : MarkedSurface} {l : S.points → D.Label} {m : ℕ}

/-- The operator of a motion is linear in the series. -/
theorem motionOperator_smul_add (a b : ℂ) (ℓ ℓ' : PointIndex S m → LaurentSeries ℂ)
    (v : StateSpace D l m) :
    motionOperator D l (fun i => a • ℓ i + b • ℓ' i) v =
      a • motionOperator D l ℓ v + b • motionOperator D l ℓ' v := by
  obtain ⟨w, M, hw⟩ := exists_motionOperator_eq_sum (D := D) (l := l) v
  obtain ⟨n, hn⟩ := Finite.exists_le fun i =>
    max (-(ℓ i).order) (-(ℓ' i).order)
  have h0 : ∀ i, ∀ k < -n, (ℓ i).coeff k = 0 ∧ (ℓ' i).coeff k = 0 := fun i k hk =>
    ⟨HahnSeries.coeff_eq_zero_of_lt_order (by have := (max_le_iff.1 (hn i)).1; omega),
      HahnSeries.coeff_eq_zero_of_lt_order (by have := (max_le_iff.1 (hn i)).2; omega)⟩
  rw [hw (-n) M le_rfl _ fun i k hk => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul, (h0 i k hk).1,
        (h0 i k hk).2, smul_zero, smul_zero, add_zero],
    hw (-n) M le_rfl ℓ fun i k hk => (h0 i k hk).1, hw (-n) M le_rfl ℓ' fun i k hk => (h0 i k hk).2]
  simp only [Finset.smul_sum, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib]

/-- **The convolution of a series of forms with a series of motions** grows at most
geometrically, uniformly over any set of such series. -/
theorem exists_norm_connectionSeries_le {X : Type*} {L : X → ℕ → PointIndex S m → LaurentSeries ℂ}
    {s : X → ℕ → ℂ} {n : ℕ} {M R : ℝ} (hR : 0 ≤ R)
    (hL : ∀ x k i, ∀ j < -(n : ℤ), (L x k i).coeff j = 0)
    (hLb : ∀ x k i (j : ℤ), ‖(L x k i).coeff j‖ ≤ M * R ^ (k + j.natAbs))
    (hs : ∀ x k, ‖s x k‖ ≤ M * R ^ k) {F : X → ℕ → Module.Dual ℂ (StateSpace D l m)}
    (hF : ∀ v, ∃ C, ∀ x d, ‖F x d v‖ ≤ C * R ^ d) (w : StateSpace D l m) :
    ∃ C, ∀ x d, ‖∑ k ∈ Finset.range (d + 1),
      (F x (d - k) (motionOperator D l (L x k) w) + s x k * F x (d - k) w)‖ ≤
        C * (2 * R) ^ d := by
  obtain ⟨e, b, he⟩ := exists_motionOperator_eq_sum (D := D) (l := l) w
  choose C hC using hF
  refine ⟨∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, M * R ^ j.natAbs * C (e i j) + M * C w,
    fun x d => ?_⟩
  have hexp : ∀ k, F x (d - k) (motionOperator D l (L x k) w) =
      ∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, (L x k i).coeff j * F x (d - k) (e i j) := fun k => by
    simp only [he _ b le_rfl _ (hL x k), map_sum, map_smul, smul_eq_mul]
  simp only [hexp, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_mul, Finset.sum_mul]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun i _ => ?_)
    (norm_convolution_le hR (hs x) (hC w x) d)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  exact norm_convolution_le hR (fun k => (hLb x k i j).trans_eq (by rw [pow_add]; ring))
    (hC (e i j) x) d

/-- **The sum of the convolution** is the value of the sum at the operator of the sums. -/
theorem hasSum_connectionSeries {L : ℕ → PointIndex S m → LaurentSeries ℂ} {s : ℕ → ℂ} {n : ℕ}
    {z : ℂ} (hL : ∀ k i, ∀ j < -(n : ℤ), (L k i).coeff j = 0)
    (hLs : ∀ i j, Summable fun k => z ^ k * (L k i).coeff j) {σ : ℂ}
    (hs : HasSum (fun k => s k * z ^ k) σ) {F : ℕ → Module.Dual ℂ (StateSpace D l m)}
    {Φ : Module.Dual ℂ (StateSpace D l m)} (hF : ∀ v, HasSum (fun d => F d v * z ^ d) (Φ v))
    (w : StateSpace D l m) :
    HasSum (fun d => (∑ k ∈ Finset.range (d + 1),
        (F (d - k) (motionOperator D l (L k) w) + s k * F (d - k) w)) * z ^ d)
      (Φ (motionOperator D l (liftSum L n z) w + σ • w)) := by
  obtain ⟨e, b, he⟩ := exists_motionOperator_eq_sum (D := D) (l := l) w
  have hval : Φ (motionOperator D l (liftSum L n z) w + σ • w) =
      (∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) b, (liftSum L n z i).coeff j * Φ (e i j)) + σ * Φ w := by
    rw [he _ b le_rfl _ fun i j hj => by rw [coeff_liftSum, if_pos hj]]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have hterm : ∀ i, ∀ j ∈ Finset.Icc (-(n : ℤ)) b,
      HasSum (fun d => (∑ k ∈ Finset.range (d + 1), (L k i).coeff j * F (d - k) (e i j)) * z ^ d)
        ((liftSum L n z i).coeff j * Φ (e i j)) := fun i j hj => by
    refine hasSum_convolution (a := fun k => (L k i).coeff j) (b := fun d => F d (e i j)) ?_ (hF _)
    rw [coeff_liftSum, if_neg (not_lt.2 (Finset.mem_Icc.1 hj).1)]
    exact (hLs i j).hasSum.congr_fun fun k => mul_comm _ _
  rw [hval]
  refine ((hasSum_sum fun i _ => hasSum_sum (hterm i)).add
    (hasSum_convolution hs (hF w))).congr_fun fun d => ?_
  rw [Finset.sum_add_distrib, add_mul]
  refine congrArg (· + _) ?_
  simp only [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
  simp only [he _ b le_rfl _ (hL k), map_sum, map_smul, smul_eq_mul]

end Connection

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The coefficient at a tensor is the form at one tensor. -/
theorem exists_sewnCoeff_eq_apply (G : S.Glueing p q g S') (γ : SewingFamily D)
    (l : S'.points → D.Label) (μ : D.Label) (d : ℤ) (w : StateSpace D l m) :
    ∃ v, ∀ Ψ, sewnCoeff G γ l μ d Ψ w = Ψ v :=
  ⟨_, fun _ => rfl⟩

/-- **The sewn form from the series of the labels.** -/
theorem isSewnForm_of_hasSum [Fintype D.Label] (G : S.Glueing p q g S') (γ : SewingFamily D)
    (h : ℂ → ℂ) {t : ℝ} (ht : 0 < t) {l : S'.points → D.Label} {c : PointedCurve S m}
    (Ψ : NodeVacua G l c) {Φ : D.Label → Module.Dual ℂ (StateSpace D l m)}
    (hΦ : ∀ μ w, HasSum (fun d : ℕ => sewnCoeff G γ l μ d (Ψ μ).1 w * (t : ℂ) ^ d) (Φ μ w)) :
    IsSewnForm G γ h t l c Ψ (h t • ∑ μ, ((t ^ D.conformalWeight μ : ℝ) : ℂ) • Φ μ) := by
  classical
  intro u' u hu hk
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  set f : D.Label × ℕ → ℂ := fun i => sewingCoefficient h i.1 t i.2 *
    (Ψ i.1).1 (sewingTensor G γ l i.1 i.2 (u i.1))
  have h1 : ∀ μ, HasSum (fun i => if i.1 = μ then f i else 0)
      (h t * (((t ^ D.conformalWeight μ : ℝ) : ℂ) * Φ μ (PiTensorProduct.tprod ℂ u'))) :=
    fun μ => by
    have hmem : ∀ i : D.Label × ℕ, i ∉ Set.range (Prod.mk μ) → (if i.1 = μ then f i else 0) = 0 :=
      fun i hi => if_neg fun e => hi ⟨i.2, Prod.ext e.symm rfl⟩
    refine ((Prod.mk_right_injective μ).hasSum_iff hmem).1 ?_
    refine (((hΦ μ _).mul_left _).mul_left _).congr_fun fun d => ?_
    simp only [Function.comp_apply, if_pos, f, sewingCoefficient]
    refine Eq.trans ?_ (congrArg (fun a => h t * (((t ^ D.conformalWeight μ : ℝ) : ℂ) *
      (a * (t : ℂ) ^ d))) (sewnCoeff_tprod _ _ (hu μ) (hk μ))).symm
    rw [Real.rpow_add_natCast ht.ne']
    push_cast
    rw [mul_assoc, mul_assoc]
    exact congrArg _ (congrArg _ (mul_comm _ _))
  refine (hasSum_sum fun μ _ => h1 μ).congr_fun fun i => ?_
  rw [Finset.sum_ite_eq Finset.univ i.1 fun _ => f i, if_pos (Finset.mem_univ _)]

end LevelVacua

end
