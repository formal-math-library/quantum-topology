/-
The defect of the connection scalars of a lift, and sums of sewn series along a path.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Factor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnDeformation
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SewnCoefficients
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SewnSeries
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Sewn series along a path

The connection of a plumbed curve differs from that of the normalised curve: along a lift the
scalar of the first less the series of the scalars of the second is holomorphic and vanishes at
zero.  Along a path a lift of zero differentiates the sums of the series of horizontal vacua: the
derivative is the value at the operator of the sums plus the series of the scalars.

## Main results

* `LevelVacua.exists_scalarDefect`: the defect, with uniform radius and bound.
* `LevelVacua.hasDerivAt_sewnSum`: the derivative of the sums along the path.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Metric Set Filter FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The scalar of the connection is the central charge times that of central charge one. -/
theorem connectionScalar_eq_centralCharge_mul (D : LevelData)
    (ℓ σ : PointIndex S m → LaurentSeries ℂ) :
    connectionScalar D ℓ σ =
      D.centralCharge * FarTopology.ConformalBlocks.connectionScalar 2 1 ℓ σ := by
  simp only [connectionScalar, FarTopology.ConformalBlocks.connectionScalar, centralCharge]
  norm_num
  ring

/-- The operator of the connection is linear in the series of the motion. -/
theorem apply_connectionOperator_smul_add {l : S.points → D.Label}
    (Φ : Module.Dual ℂ (StateSpace D l m)) (a b : ℂ) (ℓ ℓ' σ : PointIndex S m → LaurentSeries ℂ)
    (u : StateSpace D l m) :
    Φ (connectionOperator D l (fun i => a • ℓ i + b • ℓ' i) σ u) =
      a * (Φ (motionOperator D l ℓ u) + connectionScalar D ℓ σ * Φ u) +
        b * (Φ (motionOperator D l ℓ' u) + connectionScalar D ℓ' σ * Φ u) := by
  rw [connectionOperator_apply, motionOperator_smul_add]
  simp only [connectionScalar_eq_centralCharge_mul, connectionScalar_smul_add, map_add, map_smul,
    smul_eq_mul]
  ring

/-- **The defect of the scalars along a lift.**  The scalar of the sums of a lift against those of
a series of connections of the plumbed curves, less the series of the scalars of the connection
of the normalised curve, is holomorphic and zero at zero.  Radius and bound depend only on the
constants of growth. -/
theorem exists_scalarDefect (D : LevelData) (G : S.Glueing p q g S') (m n : ℕ) {M R : ℝ}
    (hR : 1 ≤ R) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (a : ℂ) (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
      (σ : PointIndex S m → LaurentSeries ℂ) (σs : ℕ → PointIndex S' m → LaurentSeries ℂ),
      IsSewingLift p q a ℓ n M R → (∀ i, ∀ j < (0 : ℤ), (σ i).coeff j = 0) →
      (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) →
      (∀ i, σs 0 i = σ (glueingPointIndex G i)) →
      (∀ k i, ∀ j < (0 : ℤ), (σs k i).coeff j = 0) →
      (∀ k i (j : ℤ), ‖(σs k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) →
      ∀ d : ℂ → ℂ, (∀ z, d z = connectionScalar D
          (fun i => liftSum ℓ n z (glueingPointIndex G i)) (liftSum σs 0 z) -
            ∑' k, connectionScalar D (ℓ k) σ * z ^ k) →
      DifferentiableOn ℂ d (ball 0 r) ∧ d 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) r, ‖d z‖ ≤ B) ∧
        ∀ k, ‖connectionScalar D (ℓ k) σ‖ ≤ B * r⁻¹ ^ k := by
  obtain ⟨r, B, hr, hB, h⟩ :=
    FarTopology.ConformalBlocks.exists_scalarDefect G 2 1 m n (M := M) hR
  refine ⟨r, ‖D.centralCharge‖ * B, hr, by positivity,
    fun a ℓ σ σs hℓ hσ hσb h0 hσs hσsb d hd => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h a ℓ σ σs hℓ hσ hσb h0 hσs hσsb _ fun _ => rfl
  simp only [connectionScalar_eq_centralCharge_mul D, mul_assoc, tsum_mul_left, ← mul_sub] at hd
  obtain rfl := funext hd
  refine ⟨h1.const_mul _, mul_eq_zero_of_right _ h2, fun z hz => ?_, fun k => ?_⟩
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h3 z hz) (norm_nonneg _))
  · rw [connectionScalar_eq_centralCharge_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4 k) (norm_nonneg _)

/-- **The sums of the sewn series along a path.**  A lift of zero whose order zero is a motion of
the path and whose higher orders are motions of the curves differentiates the sums of the series
of horizontal vacua, when these grow geometrically uniformly along the path. -/
theorem hasDerivAt_sewnSum {G : S.Glueing p q g S'} {γ : SewingFamily D}
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) {c : ℝ → PointedCurve S m}
    {l : S'.points → D.Label} {μ : D.Label} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    {n : ℕ} {M R : ℝ} {L : ℝ → ℕ → PointIndex S m → LaurentSeries ℂ}
    {σ : ℝ → PointIndex S m → LaurentSeries ℂ} (hR : 1 ≤ R)
    (hL : ∀ s ∈ J, IsSewingLift p q 0 (L s) n M R)
    (hV₀ : ∀ s ∈ J, ∃ V, PointedCurve.IsMotion c s V (L s 0))
    (hV : ∀ s ∈ J, ∀ k, 1 ≤ k → ∃ t V, PointedCurve.IsMotion (fun _ => c s) t V (L s k))
    (hσ : ∀ s ∈ J, IsNormalisedConnectionAt (c s) (σ s))
    (hsc : ∀ s ∈ J, ∀ k, ‖connectionScalar D (L s k) (σ s)‖ ≤ M * R ^ k)
    {Ψ : ℝ → Module.Dual ℂ (StateSpace D (G.label l μ) m)}
    (hΨ : ∀ s ∈ J, Ψ s ∈ vacua D (c s) (G.label l μ)) (hhor : IsHorizontal D c (G.label l μ) Ψ)
    (hb : ∀ w, ∃ C, ∀ s ∈ J, ∀ d : ℕ, ‖sewnCoeff G γ l μ d (Ψ s) w‖ ≤ C * R ^ d) {z : ℂ}
    (hz : ‖z‖ * (2 * R) < 1) {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (hΦ : ∀ s ∈ J, ∀ w, HasSum (fun d : ℕ => sewnCoeff G γ l μ d (Ψ s) w * z ^ d) (Φ s w)) {s : ℝ}
    (hs : s ∈ J) (w : StateSpace D l m) :
    HasDerivAt (fun u => Φ u w)
      (Φ s (motionOperator D l
          (fun i => liftSum (L s) n z (glueingPointIndex G i)) w +
        (∑' k, connectionScalar D (L s k) (σ s) * z ^ k) • w)) s := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hne := fun i => PointedCurve.glueingPointIndex_ne (m := m) G i
  have hpoles : ∀ x : J, ∀ k i, ∀ j < -(n : ℤ),
      (L x k (glueingPointIndex G i)).coeff j = 0 := fun x k i j hj =>
    (hL _ x.2).poles k _ (hne i).1 (hne i).2 j hj
  have hbJ : ∀ v, ∃ C, ∀ (x : J) (d : ℕ), ‖sewnCoeff G γ l μ d (Ψ x) v‖ ≤ C * R ^ d := fun v =>
    (hb v).imp fun C h x => h x x.2
  obtain ⟨C, hC⟩ := hb w
  obtain ⟨C', hC'⟩ := exists_norm_connectionSeries_le
    (L := fun (x : J) k i => L x k (glueingPointIndex G i))
    (s := fun (x : J) k => connectionScalar D (L x k) (σ x)) hR0 hpoles
    (fun x k i => (hL _ x.2).growth k _) (fun x => hsc _ x.2)
    (F := fun (x : J) (d : ℕ) => sewnCoeff G γ l μ d (Ψ x)) hbJ w
  -- the terms
  let f' : ℕ → ℝ → ℂ := fun d u => ∑ k ∈ Finset.range (d + 1),
    (sewnCoeff G γ l μ ((d - k : ℕ) : ℤ) (Ψ u)
        (motionOperator D l
          (fun i => L u k (glueingPointIndex G i)) w) +
      connectionScalar D (L u k) (σ u) * sewnCoeff G γ l μ ((d - k : ℕ) : ℤ) (Ψ u) w)
  have hterm : ∀ d : ℕ, ∀ u ∈ J,
      HasDerivAt (fun u => sewnCoeff G γ l μ d (Ψ u) w) (f' d u) u := fun d u hu => by
    obtain ⟨v, hv⟩ := exists_sewnCoeff_eq_apply G γ l μ (d : ℤ) w
    obtain ⟨V, hV'⟩ := hV₀ u hu
    simp only [hv]
    refine (hhor u V _ _ hV' (hσ u hu) v).congr_deriv ?_
    have h := sum_sewnCoeff_connection hγ (hL u hu) (hσ u hu) (hV u hu) (hΨ u hu)
      (ψ₀ := (Ψ u).comp (connectionOperator D _ (L u 0) (σ u))) (fun _ => rfl) w d
    rw [zero_mul, zero_mul, zero_add, hv] at h
    refine h.trans (Finset.sum_congr rfl fun k hk => ?_)
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have hbound : ∀ d : ℕ, ∀ u ∈ J, ‖sewnCoeff G γ l μ d (Ψ u) w‖ ≤ C * (2 * R) ^ d :=
    fun d u hu => (hC u hu d).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR0 (by linarith) d)
      (by simpa using (norm_nonneg _).trans (hC u hu 0))
  have hd := hasDerivAt_tsum_parameter hJ hJc hterm hbound
    (fun d u hu => hC' ⟨u, hu⟩ d) (by linarith) hz hs
  have hzR : ‖z‖ * R < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)).trans_lt hz
  have hsum := hasSum_connectionSeries (L := fun k i => L s k (glueingPointIndex G i))
    (F := fun d : ℕ => sewnCoeff G γ l μ d (Ψ s)) (hpoles ⟨s, hs⟩)
    (fun i j => ((hL s hs).summable_coeff hzR _ j).of_norm)
    (analyticOnNhd_tsum_pow hR0 (hsc s hs) (r := (2 * R)⁻¹) (by
      field_simp; norm_num) |>.2.1 z (mem_ball_zero_iff.2 <| by
      rwa [← one_div, lt_div_iff₀ (by linarith)])) (hΦ s hs) w
  refine (hd.congr_deriv hsum.tsum_eq).congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds hs] with u hu
  exact (hΦ u hu w).tsum_eq.symm

end LevelVacua

end
