/-
Locality of the time averages of local elements under the dynamics of finite-range terms.
-/
import Canon.Lemmas.LatticeDynamics.LimitDynamics
import Canon.Lemmas.LatticeDynamics.SetTerms
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.VolumeFlow
import Canon.Quantum.Lattice.KuboHall

/-!
# Time averages are local

The dynamics of bounded terms of finite range is the limit of the evolutions of the balls around a
site.  The averages of two local elements against a weight of stretched exponential decay therefore
almost commute when the elements are far apart, to every power of the distance.

* `FurtherTheory.ballSequence`: the terms in the balls around a site.
* `FurtherTheory.tendsto_heisenberg_ballHamiltonian`: the dynamics as their limit.
* `FurtherTheory.exists_hasRapidApprox_filteredEvolution`: averages are approximated in balls.
* `FurtherTheory.exists_norm_commutator_le_of_hasRapidApprox`: distant averages almost commute.
-/

open Filter Topology MeasureTheory
open Quantum.Lattice LatticeDynamics

namespace FurtherTheory

variable {V : Type*} [DecidableEq V] {G : SiteGeometry V}

/-- The small sets in the balls around a site. -/
noncomputable def ballSequence (G : SiteGeometry V) (R : ℕ) (x₀ : V) :
    VolumeSequence G (SmallSet G R) :=
  smallSetSequence G R (fun n => G.ball x₀ n) (G.ball_mono x₀)
    fun x => ⟨G.dist x₀ x, (G.mem_ball _ _ _).2 le_rfl⟩

/-- Two elements approximated in the balls around two sites commute up to every inverse power of
the distance. -/
theorem exists_norm_commutator_le_of_hasRapidApprox {A : Type*} [CStarAlgebra A]
    {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P) {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∃ C, 0 < C ∧ ∀ {x y : V} {a b : A} {K K' : ℝ}, HasRapidApprox P G x a K c →
      HasRapidApprox P G y b K' c →
      ‖a * b - b * a‖ ≤ C * (K * K') * ((1 + G.dist x y : ℝ) ^ p)⁻¹ := by
  obtain ⟨C, hC, hpow⟩ := exists_one_add_pow_mul_exp_neg_le p hc
  refine ⟨6 * 3 ^ p * C, by positivity, fun {x y a b K K'} ha hb => ?_⟩
  set k := (G.dist x y - 1) / 2 with hk
  obtain ⟨a', ha', haa⟩ := ha.2 k
  obtain ⟨b', hb', hbb⟩ := hb.2 k
  have hK := ha.nonneg
  have hK' := hb.nonneg
  set e := Real.exp (-(c * logDampedExponent k)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2
    (neg_nonpos.2 (mul_nonneg hc.le (logDampedExponent_nonneg k.cast_nonneg)))
  have hdecay : e ≤ 3 ^ p * C * ((1 + G.dist x y : ℝ) ^ p)⁻¹ := by
    have h1 : (1 + G.dist x y : ℝ) ≤ 3 * (1 + k) := by
      exact_mod_cast (show 1 + G.dist x y ≤ 3 * (1 + k) by omega)
    have h2 := hpow k k.cast_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc e * (1 + G.dist x y : ℝ) ^ p ≤ e * (3 * (1 + k)) ^ p := by gcongr
      _ = 3 ^ p * ((1 + k) ^ p * e) := by rw [mul_pow]; ring
      _ ≤ 3 ^ p * C := by gcongr
  rcases (G.dist x y).eq_zero_or_pos with h0 | h0
  · have h1 : 1 ≤ C := by simpa [logDampedExponent] using hpow 0 le_rfl
    have h3 : (1 : ℝ) ≤ 3 ^ p := one_le_pow₀ (by norm_num)
    rw [h0, Nat.cast_zero, add_zero, one_pow, inv_one, mul_one]
    calc ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := norm_commutator_le a b
      _ ≤ 2 * K * K' := by gcongr; exacts [ha.1, hb.1]
      _ = 2 * 1 * 1 * (K * K') := by ring
      _ ≤ 6 * 3 ^ p * C * (K * K') := by gcongr; norm_num
  have hcomm : a' * b' = b' * a' := (hP.commute (Finset.disjoint_left.2 fun z hz hz' => by
    have h1 := (G.mem_ball _ _ _).1 hz
    have h2 := (G.mem_ball _ _ _).1 hz'
    have h3 := G.dist_triangle x y z
    have h4 := G.dist_comm y z
    omega) a' ha' b' hb').eq
  have ha'n : ‖a'‖ ≤ 2 * K := by
    calc ‖a'‖ ≤ ‖a‖ + ‖a - a'‖ := norm_le_norm_add_norm_sub a a'
      _ ≤ K + K * 1 := add_le_add ha.1 (haa.trans (mul_le_mul_of_nonneg_left he1 hK))
      _ = 2 * K := by ring
  calc ‖a * b - b * a‖
      = ‖((a - a') * b - b * (a - a')) + (a' * (b - b') - (b - b') * a')‖ := by
        congr 1
        simp only [mul_sub, sub_mul, hcomm]
        abel
    _ ≤ 2 * (K * e) * K' + 2 * (2 * K) * (K' * e) :=
        (norm_add_le _ _).trans (add_le_add ((norm_commutator_le _ _).trans
          (by gcongr; exact hb.1)) ((norm_commutator_le _ _).trans (by gcongr)))
    _ = 6 * (K * K') * e := by ring
    _ ≤ 6 * (K * K') * (3 ^ p * C * ((1 + G.dist x y : ℝ) ^ p)⁻¹) := by gcongr
    _ = _ := by ring

variable {d : V → ℕ} {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset V, VolumeOp d X} {R : ℕ}

/-- The terms of the small sets. -/
noncomputable def smallTerm (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (i : SmallSet G R) : A := ι i.1 (Φ i.1)

/-- The Hamiltonian of the small terms in the ball of radius `n`. -/
noncomputable def ballHamiltonian (G : SiteGeometry V) (R : ℕ)
    (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (Φ : ∀ X : Finset V, VolumeOp d X) (x₀ : V)
    (n : ℕ) : A :=
  LatticeDynamics.volumeHamiltonian G (ballSequence G R x₀) (smallTerm ι Φ) n

omit [DecidableEq V] in
/-- The balls exhaust the sites. -/
theorem tendsto_ball_atTop (G : SiteGeometry V) (x₀ : V) :
    Tendsto (fun n => G.ball x₀ n) atTop atTop := tendsto_atTop.2 fun s => by
  obtain ⟨N, hN⟩ := (ballSequence G 0 x₀).exists_subset_volume s
  exact eventually_atTop.2 ⟨N, hN⟩

/-- The term of the empty set is central. -/
theorem commute_apply_empty (hι : IsQuasiLocalAlgebra d ι) (a : VolumeOp d ∅) (x : A) :
    Commute (ι ∅ a) x :=
  congrFun (Continuous.ext_on hι.dense (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const) fun y hy => by
      obtain ⟨Y, b, rfl⟩ := Set.mem_iUnion.1 hy
      exact hι.commute_apply (Finset.disjoint_empty_left Y) _ b) x

section Range

variable (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
include hR

/-- The Hamiltonian of a ball is the sum of its small terms and a central element. -/
theorem apply_volumeHamiltonian_ball (hι : IsQuasiLocalAlgebra d ι) (x₀ : V) (n : ℕ) :
    ι (G.ball x₀ n) (Quantum.Lattice.volumeHamiltonian Φ (G.ball x₀ n)) =
      ι ∅ (Φ ∅) + ballHamiltonian G R ι Φ x₀ n := by
  rw [hι.apply_volumeHamiltonian, sum_powerset_eq_add_sum_smallSetsIn (G := G) (R := R)
    (G.ball x₀ n) (fun Z => ι Z (Φ Z)) fun Z ⟨x, hx, y, hy, hxy⟩ => by
      rw [show Φ Z = 0 from by_contra fun h0 => hxy.not_ge (hR Z h0 x hx y hy), map_zero]]
  exact congrArg (ι ∅ (Φ ∅) + ·)
    (Finset.sum_coe_sort (smallSetsIn G R (G.ball x₀ n)) (smallTerm ι Φ)).symm

/-- **The dynamics along balls.** For bounded terms of finite range the dynamics is the limit of
the evolutions of the balls around a site, on every element. -/
theorem tendsto_heisenberg_ballHamiltonian {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : IsDynamics ι Φ τ) (x₀ : V) (t : ℝ) (x : A) :
    Tendsto (fun n => heisenberg (ballHamiltonian G R ι Φ x₀ n) t x) atTop (𝓝 (τ t x)) := by
  have hι := hτ.isQuasiLocalAlgebra
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have hP := hι.isLocalNet_localRange
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  obtain ⟨σ, hσ, -⟩ := exists_limit_dynamics (ballSequence G R x₀) hP hM0
    (h := smallTerm ι Φ) (fun i => apply_mem_localRange _ _) hsa
    (fun i => by simpa [smallTerm, hι.norm_apply] using hM i.1) hι.dense_localRange
  have hHsa := LatticeDynamics.isSelfAdjoint_volumeHamiltonian (ballSequence G R x₀) hsa
  have hσsub : ∀ x y, σ t x - σ t y = σ t (x - y) := fun x y =>
    tendsto_nhds_unique ((hσ t x).sub (hσ t y))
      ((hσ t _).congr fun n => by simp [heisenberg, mul_sub, sub_mul])
  have hcont : Continuous (σ t) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hσsub]
    exact le_of_tendsto (hσ t _).norm (.of_forall fun n =>
      norm_heisenberg_le (hHsa n) t _)).continuous
  have hστ : σ t x = τ t x := by
    refine congrFun (Continuous.ext_on hι.dense hcont (StarAlgEquiv.isometry (τ t)).continuous
      fun y hy => ?_) x
    obtain ⟨Y, b, rfl⟩ := Set.mem_iUnion.1 hy
    refine tendsto_nhds_unique (hσ t _)
      (((hτ.tendsto t Y b).comp (tendsto_ball_atTop G x₀)).congr fun n => ?_)
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have hec := fun x => commute_apply_empty hι (Φ ∅) x
    have hc : Commute (NormedSpace.exp ((Complex.I * t) • ι ∅ (Φ ∅)))
        (NormedSpace.exp ((Complex.I * t) • ballHamiltonian G R ι Φ x₀ n) * ι Y b) :=
      ((hec _).smul_left _).exp_left
    change _ = heisenberg (ballHamiltonian G R ι Φ x₀ n) t _
    simp only [Function.comp_apply, heisenberg, apply_volumeHamiltonian_ball hR hι, smul_add]
    rw [NormedSpace.exp_add_of_commute (((hec _).smul_left _).smul_right _),
      neg_add_rev, NormedSpace.exp_add_of_commute
        ((((hec _).symm.smul_left _).smul_right _).neg_left.neg_right),
      mul_assoc (NormedSpace.exp ((Complex.I * t) • ι ∅ (Φ ∅))), hc.eq, mul_assoc, mul_assoc,
      ← mul_assoc (NormedSpace.exp ((Complex.I * t) • ι ∅ (Φ ∅))),
      (((hec _).smul_left _).exp_left).eq, mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, mul_one, mul_assoc]
  exact hστ ▸ hσ t x

/-- **Averages are local.** The average of a local element against a weight of stretched
exponential decay is approximated in the balls around its support, with constants that depend only
on the size of the support. -/
theorem exists_hasRapidApprox_filteredEvolution {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {W : ℝ → ℝ} (hW : Integrable W) {K η : ℝ}
    (hη : 0 < η) (hdec : ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|))) (R₀ : ℕ) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ (x : V) (X : Finset V), X ⊆ G.ball x R₀ → ∀ a : VolumeOp d X,
      HasRapidApprox (localRange ι) G x (filteredEvolution τ W (ι X a)) (C * ‖a‖ + 1) c := by
  have hι := hτ.isQuasiLocalAlgebra
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact ⟨1, 1, one_pos, one_pos, fun x => isEmptyElim x⟩
  obtain ⟨C, c, hC, hc, h⟩ := exists_hasRapidApprox_smearedEvolution (ballSequence G R x₀)
    hι.isLocalNet_localRange ((norm_nonneg _).trans (hM ∅)) hW hη hdec R₀
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  refine ⟨C, c, hC, hc, fun x X hX a => ?_⟩
  rw [← hι.norm_apply X a]
  refine HasRapidApprox.of_tendsto (tendsto_smearedEvolution hW
    (LatticeDynamics.isSelfAdjoint_volumeHamiltonian (ballSequence G R x₀) hsa)
    fun t => tendsto_heisenberg_ballHamiltonian hR hM hτ x₀ t (ι X a)) (.of_forall fun n => ?_)
  exact h (smallTerm ι Φ) (fun i => apply_mem_localRange _ _) hsa
    (fun i => by simpa [smallTerm, hι.norm_apply] using hM i.1) x X hX _
    (apply_mem_localRange X a) n

end Range

end FurtherTheory
