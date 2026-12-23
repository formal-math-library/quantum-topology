/-
The sewn series over slices converge to vacua of the plumbed curves and solve the connection.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SliceSums
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SliceConvergence
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SliceFamilies
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SliceFunctions
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.Span
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Vacua

/-!
# Sums of the sewn series over slices

Over a set of normalised curves with common bounds let families of functions with uniform bounds
kill the sewn series of vacua and give, at each small parameter, the functions of the plumbed
curves.  Lifts of `t d/dt` with common bounds give at spanning tensors the equation of a regular
singular point, so the series converge on one disc for all the curves, their sums are vacua of the
plumbed curves, and times `t ^ Δ` these solve the connection along the parameter.

## Main results

* `LevelVacua.exists_norm_connectionScalar_le`: the scalars grow geometrically.
* `LevelVacua.exists_sewnSums_of_families`: the sums from such families.
* `LevelVacua.exists_sewnSums`: the sums for curves with bounds at the node.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT CFT.Propagation ModularFunctor Metric Set LieAlgebra TopologicalRecursion

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

open FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- **The scalars of the connection along a lift grow geometrically**, with bounds from those of
the lift and of the connection. -/
theorem exists_norm_connectionScalar_le (D : LevelData) (S : MarkedSurface) (m n : ℕ) (M : ℝ)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ A, 0 ≤ A ∧ ∀ {p q : S.points} {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ}
      {σ : PointIndex S m → LaurentSeries ℂ}, IsSewingLift p q r ℓ n M R →
        (∀ i, ∀ j < (0 : ℤ), (σ i).coeff j = 0) →
        (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) →
          ∀ k, ‖connectionScalar D (ℓ k) σ‖ ≤ A * (2 * R ^ 3) ^ k := by
  obtain ⟨A, hA, h⟩ := FarTopology.ConformalBlocks.exists_norm_connectionScalar_le 2 1 S m n M hR
  refine ⟨‖D.centralCharge‖ * A, by positivity, fun {p q r ℓ σ} hℓ hσ hσb k => ?_⟩
  have hc : connectionScalar D (ℓ k) σ =
      D.centralCharge * FarTopology.ConformalBlocks.connectionScalar 2 1 (ℓ k) σ := by
    simp only [connectionScalar, FarTopology.ConformalBlocks.connectionScalar, centralCharge]
    norm_num
    ring
  rw [hc, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hℓ hσ hσb k) (norm_nonneg _)

open scoped Classical in
/-- **The sums of the sewn series over slices.**  Families which reach the monomials, kill the
sewn series of vacua and give the functions matched across the node, with lifts of `t d/dt`, give
one disc of convergence for all labels and vacua, on which the sums are vacua of the plumbed
curves and solve the connection; coefficients bounded in the slices grow there uniformly. -/
theorem exists_sewnSums_of_families (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) {X : Type} (c : X → PointedCurve S m)
    {ρ : ℝ} (hrad : ∀ x, IsDiscRadius (c x).insertion ρ) {r₀ : ℝ} (hr₀ : 0 < r₀) {n₀ : ℤ}
    {E : Set (seriesFamilies (sliceFunctions X r₀) (PointIndex S' m))} (hρr : r₀ ≤ ρ * ρ)
    (hE : ∀ i, ∀ k < (0 : ℤ), ∃ e ∈ E, ∀ xz j, ∀ d < n₀, (monomialAt i k j - e.1 xz j).coeff d = 0)
    (hkill : ∀ l μ x, ∀ Ψ ∈ vacua D (c x) (G.label l μ),
      ∀ F : StateSpace D l m →ₗ[ℂ] PowerSeries ℂ,
      (∀ w (d : ℕ), PowerSeries.coeff d (F w) = sewnCoeff G γ l μ d Ψ w) →
      ∀ e ∈ E, ∀ y v, curvePairing (slicesHom hr₀ x) F
        (familyAction (ι := PointIndex S' m)
          (ρ := fun i : PointIndex S' m => D.rep (pointWeight D l i))
          (fun _ => D.isSmoothModule_rep _) y e (constCurve _ v)) = 0)
    (hmatch : ∀ x, ∀ z ∈ ball (0 : ℂ) r₀, z ≠ 0 → ∀ d : PointIndex S' m → LaurentSeries ℂ,
      (∃ f : (c x).complexStructure.Curve → ℂ,
        IsMatched (c x).insertion (Sum.inl p) (Sum.inl q) ρ z f ∧
        ∀ i, (d i).IsExpansionAtZero
          (f ∘ ((c x).insertion.coord (glueingPointIndex G i)).symm)) →
      ∃ e ∈ E, e.1 (x, z) = d) {n' : ℕ} {M' R' : ℝ} {L : X → ℕ → PointIndex S m → LaurentSeries ℂ}
    {σ : X → PointIndex S m → LaurentSeries ℂ} (hL : ∀ x, IsSewingLift p q 1 (L x) n' M' R')
    (hV : ∀ x k, ∃ t V, PointedCurve.IsMotion (fun _ => c x) t V (L x k))
    (hσ : ∀ x, IsNormalisedConnectionAt (c x) (σ x))
    (hσ₀ : ∀ x i, ∀ j < (0 : ℤ), (σ x i).coeff j = 0)
    (hσb : ∀ x i (j : ℤ), ‖(σ x i).coeff j‖ ≤ M' * R' ^ j.natAbs) :
    ∃ t₁ > (0 : ℝ), ∀ (l : S'.points → D.Label) (μ : D.Label)
      (Ψ : X → Module.Dual ℂ (StateSpace D (G.label l μ) m)),
      (∀ x, Ψ x ∈ vacua D (c x) (G.label l μ)) →
      ((∀ w (d : ℕ), ∃ B, ∀ x, ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ B) →
        ∀ w, ∃ C, ∀ x (d : ℕ), ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ C * t₁⁻¹ ^ d) ∧
      ∃ Φ : X → ℂ → Module.Dual ℂ (StateSpace D l m),
        (∀ x, ∀ z ∈ ball (0 : ℂ) t₁, ∀ w,
          HasSum (fun d : ℕ => sewnCoeff G γ l μ d (Ψ x) w * z ^ d) (Φ x z w)) ∧
        (∀ x, ∀ t ∈ Ioo 0 t₁, ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G (c x) t c' →
          Φ x (t : ℂ) ∈ vacua D c' l) ∧
        ∀ x, ∀ t ∈ Ioo 0 t₁, ∀ w,
          HasDerivAt (fun u : ℝ => ((u ^ D.conformalWeight μ : ℝ) : ℂ) * Φ x (u : ℂ) w)
            (((t ^ (D.conformalWeight μ - 1) : ℝ) : ℂ) * Φ x (t : ℂ)
              (motionOperator D l (fun i => liftSum (L x) n' (t : ℂ) (glueingPointIndex G i)) w +
                (∑' k, connectionScalar D (L x k) (σ x) * (t : ℂ) ^ k) • w)) t := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun l μ Ψ _ => ⟨fun _ _ => ⟨0, fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  have hR' : 1 ≤ R' := (hL hX.some).one_le
  -- one bound for the series and the scalars
  obtain ⟨A, hA0, hA⟩ := exists_norm_connectionScalar_le D S m n' M' hR'
  set R₁ := 2 * R' ^ 3 with hR₁def
  have hR₁ : R' ≤ R₁ := by
    have h := pow_le_pow_right₀ hR' (show 1 ≤ 3 by norm_num)
    rw [pow_one] at h
    linarith [zero_le_one.trans hR']
  have hR₁' : 0 < R₁ := lt_of_lt_of_le (zero_lt_one.trans_le hR') hR₁
  set r₁ := min r₀ (2 * R₁)⁻¹
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁R : r₁ * R₁ < 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR₁'.le).trans_lt (by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hR₁'.ne']
      norm_num)
  -- the families on the smaller disc
  have hle : sliceFunctions X r₀ ≤ sliceFunctions X r₁ := fun f hf =>
    ⟨fun x => (hf.1 x).mono (ball_subset_ball (min_le_left _ _)), hf.2.choose, fun x z hz =>
      hf.2.choose_spec x z (ball_subset_ball (min_le_left _ _) hz)⟩
  let res : seriesFamilies (sliceFunctions X r₀) (PointIndex S' m) →
      seriesFamilies (sliceFunctions X r₁) (PointIndex S' m) :=
    fun e => ⟨e.1, e.2.1, fun i k => hle (e.2.2 i k)⟩
  set R₀ := (r₁ / 2)⁻¹
  set T := 4 * R₀ + 2
  have hT : 0 < T := by positivity
  set t₁ := min r₁ T⁻¹
  have ht₁ : 0 < t₁ := lt_min hr₁ (inv_pos.2 hT)
  refine ⟨t₁, ht₁, fun l μ Ψ hΨ => ?_⟩
  set lab := fun i : PointIndex S' m => pointWeight D l i
  obtain ⟨u, hu⟩ := exists_span_module D lab (E := res '' E) (n₀ := n₀) fun i k hk => by
    obtain ⟨e, he, hd⟩ := hE i k hk
    exact ⟨res e, ⟨e, he, rfl⟩, hd⟩
  -- the formal forms
  let φ : X → StateSpace D l m →ₗ[ℂ] PowerSeries ℂ := fun x =>
    { toFun := fun w => PowerSeries.mk fun d => sewnCoeff G γ l μ d (Ψ x) w
      map_add' := fun v w => PowerSeries.ext fun d => by simp
      map_smul' := fun a w => PowerSeries.ext fun d => by simp }
  have hφ : ∀ x w (d : ℕ), PowerSeries.coeff d (φ x w) = sewnCoeff G γ l μ d (Ψ x) w :=
    fun x w d => PowerSeries.coeff_mk d (fun d => sewnCoeff G γ l μ d (Ψ x) w)
  have hkill' : ∀ x, ∀ e ∈ res '' E, ∀ y v, curvePairing (slicesHom hr₁ x) (φ x)
      (familyAction (ι := PointIndex S' m) (ρ := fun i : PointIndex S' m => D.rep (lab i))
        (fun _ => D.isSmoothModule_rep _) y e (constCurve _ v)) = 0 := by
    rintro x _ ⟨e, he, rfl⟩ y v
    exact hkill l μ x (Ψ x) (hΨ x) (φ x) (hφ x) e he y v
  -- the equation
  set Δ : ℂ := (D.conformalWeight μ : ℂ)
  set s := fun x k => connectionScalar D (L x k) (σ x)
  set L' := fun x k (i : PointIndex S' m) => L x k (glueingPointIndex G i)
  have hL'0 : ∀ x k i, ∀ j < -(n' : ℤ), (L' x k i).coeff j = 0 := fun x k i =>
    (hL x).poles k _ (PointedCurve.glueingPointIndex_ne G i).1
      (PointedCurve.glueingPointIndex_ne G i).2
  have hL'b : ∀ x k i (j : ℤ), ‖(L' x k i).coeff j‖ ≤ max M' A * R₁ ^ (k + j.natAbs) :=
    fun x k i j => ((hL x).growth k _ j).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (zero_le_one.trans hR') hR₁ _) (by positivity)
      (hA0.trans (le_max_right _ _)))
  have hsb : ∀ x k, ‖s x k‖ ≤ max M' A * R₁ ^ k := fun x k => by
    have h := hA (hL x) (hσ₀ x) (hσb x) k
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  choose Gw hGv hGc using fun w => exists_connectionCurve (D := D) hr₁
    (l := l) (hR'.trans hR₁) hL'0 hL'b hsb hr₁R w
  have heq : ∀ w x, PowerSeries.mk (fun d : ℕ => ((d : ℂ) + Δ) * PowerSeries.coeff d (φ x w)) =
      curvePairing (slicesHom hr₁ x) (φ x) (Gw w) := by
    intro w x
    refine PowerSeries.ext fun d => ?_
    rw [PowerSeries.coeff_mk, hGc w x (φ x) d, hφ]
    have h := sum_sewnCoeff_connection (m := m) hγ (G := G) (l := l) (μ := μ) (hL x) (hσ x)
      (fun k _ => hV x k) (hΨ x) (ψ₀ := 0) (fun v => by
        obtain ⟨t, V, hV⟩ := hV x 0
        exact connectionOperator_eq_zero_of_isMotion_const hV (hσ x) (hΨ x) v) w d
    rw [sewnCoeff_zero, add_zero, one_mul, add_comm Δ] at h
    refine h.trans (Finset.sum_congr rfl fun k hk => ?_)
    have hk' : ((d - k : ℕ) : ℤ) = (d : ℤ) - k := by
      have := Finset.mem_range_succ_iff.1 hk
      omega
    rw [hφ, hφ, hk']
  have huni : (∀ w (d : ℕ), ∃ B, ∀ x, ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ B) →
      ∀ w, ∃ C, ∀ x (d : ℕ), ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ C * T ^ d := fun hbd w => by
    obtain ⟨C, hC⟩ := exists_norm_coeff_le_of_slices (R₀ := R₀)
      (σ := fun x => slicesHom hr₁ x) (φ := φ) (fun _ => D.isSmoothModule_rep _)
      (by positivity) (exists_norm_coeff_slicesHom_le hr₁) hkill' hu
      (fun v _ d => by simpa only [hφ] using hbd v d) Δ (fun v _ => ⟨Gw v, heq v⟩) (constCurve _ w)
    refine ⟨C, fun x d => ?_⟩
    simpa only [curvePairing_constCurve, hφ] using hC x d
  have hone : ∀ x w, ∃ C, ∀ d : ℕ, ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ C * T ^ d := fun x w => by
    obtain ⟨C, hC⟩ := exists_norm_coeff_le_of_slices (X := Unit) (R₀ := R₀)
      (σ := fun _ => slicesHom hr₁ x) (φ := fun _ => φ x) (fun _ => D.isSmoothModule_rep _)
      (by positivity) (fun f => (exists_norm_coeff_slicesHom_le hr₁ f).imp fun _ h _ => h x)
      (fun _ => hkill' x) hu (fun v _ d => ⟨_, fun _ => le_rfl⟩) Δ
      (fun v _ => ⟨Gw v, fun _ => heq v x⟩) (constCurve _ w)
    refine ⟨C, fun d => ?_⟩
    simpa only [curvePairing_constCurve, hφ] using hC () d
  choose C hC using hone
  -- the sums
  have hsum : ∀ x w, ∀ z ∈ ball (0 : ℂ) t₁,
      Summable fun d : ℕ => sewnCoeff G γ l μ d (Ψ x) w * z ^ d := fun x w z hz => by
    have hz' : T * ‖z‖ < 1 := by
      rw [mul_comm, ← lt_div_iff₀ hT, one_div]
      exact (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hz').mul_left
      (C x w)) fun d => ?_
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC x w d) (by positivity)
  let Φ : X → ℂ → Module.Dual ℂ (StateSpace D l m) :=
    fun x z => if hz : z ∈ ball (0 : ℂ) t₁ then
      { toFun := fun w => ∑' d : ℕ, sewnCoeff G γ l μ d (Ψ x) w * z ^ d
        map_add' := fun v w => by
          simp only [map_add, add_mul]
          exact (hsum x v z hz).tsum_add (hsum x w z hz)
        map_smul' := fun a w => by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
          exact tsum_mul_left }
    else 0
  have hΦ : ∀ x, ∀ z ∈ ball (0 : ℂ) t₁, ∀ w,
      HasSum (fun d : ℕ => sewnCoeff G γ l μ d (Ψ x) w * z ^ d) (Φ x z w) := fun x z hz w => by
    simp only [Φ, dif_pos hz]
    exact (hsum x w z hz).hasSum
  have hΦ' : ∀ x, ∀ v, ∀ z ∈ ball (0 : ℂ) t₁,
      HasSum (fun d => PowerSeries.coeff d (φ x v) * z ^ d) (Φ x z v) := fun x v z hz => by
    simpa only [hφ] using hΦ x z hz v
  have hpair : ∀ x F z, z ∈ ball (0 : ℂ) t₁ → HasSum
      (fun d => PowerSeries.coeff d (curvePairing (slicesHom hr₁ x) (φ x) F) * z ^ d)
      (Φ x z (F.1 (x, z))) := fun x F z hz =>
    hasSum_curvePairing_slices hr₁ x (min_le_left _ _) (hΦ' x) F hz
  have hmem : ∀ t : ℝ, t ∈ Ioo 0 t₁ → (t : ℂ) ∈ ball (0 : ℂ) t₁ := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  refine ⟨fun hbd w => ?_, Φ, hΦ, fun x t ht c' hpl => ?_, fun x t ht w => ?_⟩
  · obtain ⟨C', hC'⟩ := huni hbd w
    exact ⟨|C'|, fun x d => (hC' x d).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ hT.le ((le_inv_comm₀ hT ht₁).2 (min_le_right _ _)) d) (by positivity)
      (abs_nonneg _))⟩
  · -- vacua of the plumbed curve
    have ht₀ : t < r₀ := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    refine (SetLike.ext_iff.1 (vacua_eq_dualAnnihilator (D := D) (l := l) c') _).2 ?_
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    induction hv using Submodule.span_induction with
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a b _ hb => rw [map_smul, hb, smul_zero]
    | mem v hv =>
      obtain ⟨d, hd, y, w, rfl⟩ := hv
      obtain ⟨f, hf, hfd⟩ := (mem_expansions_iff_isMatched hpl (hrad x)
        (ht₀.trans_le hρr) d).1 hd
      obtain ⟨e, he, rfl⟩ := hmatch x (t : ℂ) (ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) (hmem t ht))
        (Complex.ofReal_ne_zero.2 ht.1.ne') d ⟨f, hf, hfd⟩
      have h := hpair x (familyAction (ι := PointIndex S' m)
        (ρ := fun i : PointIndex S' m => D.rep (lab i))
        (fun _ => D.isSmoothModule_rep _) y (res e) (constCurve _ w)) t (hmem t ht)
      rw [hkill' x _ ⟨e, he, rfl⟩ y w] at h
      simp only [map_zero, zero_mul] at h
      exact h.unique hasSum_zero
  · -- the connection
    have hb : HasSum (fun d : ℕ => ((d : ℂ) + Δ) * PowerSeries.coeff d (φ x w) * (t : ℂ) ^ d)
        (Φ x t ((Gw w).1 (x, (t : ℂ)))) := by
      have h := hpair x (Gw w) t (hmem t ht)
      rw [← heq w x] at h
      simpa only [PowerSeries.coeff_mk] using h
    have h := hasDerivAt_rpow_mul_sum (hΦ' x) w ht.1 ht.2 (D.conformalWeight μ) hb
    rw [hGv w x (t : ℂ)] at h
    exact h

open scoped Classical in
/-- **The sums of the sewn series over slices with bounds at the node**: one disc of convergence
for all labels and vacua. -/
theorem exists_sewnSums (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) {X : Type} (c : X → PointedCurve S m)
    {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hb : ∀ x, HasNodalBounds (c x) p q ρ n M R) {n' : ℕ} {M' R' : ℝ}
    {L : X → ℕ → PointIndex S m → LaurentSeries ℂ} {σ : X → PointIndex S m → LaurentSeries ℂ}
    (hL : ∀ x, IsSewingLift p q 1 (L x) n' M' R')
    (hV : ∀ x k, ∃ t V, PointedCurve.IsMotion (fun _ => c x) t V (L x k))
    (hσ : ∀ x, IsNormalisedConnectionAt (c x) (σ x))
    (hσ₀ : ∀ x i, ∀ j < (0 : ℤ), (σ x i).coeff j = 0)
    (hσb : ∀ x i (j : ℤ), ‖(σ x i).coeff j‖ ≤ M' * R' ^ j.natAbs) :
    ∃ t₁ > (0 : ℝ), ∀ (l : S'.points → D.Label) (μ : D.Label)
      (Ψ : X → Module.Dual ℂ (StateSpace D (G.label l μ) m)),
      (∀ x, Ψ x ∈ vacua D (c x) (G.label l μ)) →
      ((∀ w (d : ℕ), ∃ B, ∀ x, ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ B) →
        ∀ w, ∃ C, ∀ x (d : ℕ), ‖sewnCoeff G γ l μ d (Ψ x) w‖ ≤ C * t₁⁻¹ ^ d) ∧
      ∃ Φ : X → ℂ → Module.Dual ℂ (StateSpace D l m),
        (∀ x, ∀ z ∈ ball (0 : ℂ) t₁, ∀ w,
          HasSum (fun d : ℕ => sewnCoeff G γ l μ d (Ψ x) w * z ^ d) (Φ x z w)) ∧
        (∀ x, ∀ t ∈ Ioo 0 t₁, ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G (c x) t c' →
          Φ x (t : ℂ) ∈ vacua D c' l) ∧
        ∀ x, ∀ t ∈ Ioo 0 t₁, ∀ w,
          HasDerivAt (fun u : ℝ => ((u ^ D.conformalWeight μ : ℝ) : ℂ) * Φ x (u : ℂ) w)
            (((t ^ (D.conformalWeight μ - 1) : ℝ) : ℂ) * Φ x (t : ℂ)
              (motionOperator D l (fun i => liftSum (L x) n' (t : ℂ) (glueingPointIndex G i)) w +
                (∑' k, connectionScalar D (L x k) (σ x) * (t : ℂ) ^ k) • w)) t := by
  obtain ⟨r₀, hr₀, n₀, E, hρr, hE, hkill, hmatch⟩ := exists_sliceFamilies G γ hγ c hM hR hρ hb
  exact exists_sewnSums_of_families G γ hγ c (fun x => (hb x).radius) hr₀ hρr hE hkill hmatch hL
    hV hσ hσ₀ hσb

end LevelVacua

end
