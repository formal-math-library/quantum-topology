/-
The coefficients of the sewn series as forms of the glued surface, and their connection.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnCoefficients
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Regular
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.Connection
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.SewingTensors

/-!
# The coefficients of the sewn series

The coefficient of degree `d` of the series sewn from a form `Ψ` is a form of the glued surface:
on compatible tensors it is the value of `Ψ` at the sewing tensor.  A lift of `r t d/dt` whose
orders act on `Ψ` by forms `ψ k` gives the recursion of the connection for these forms: the
operators of the orders on the glued surface give the coefficient times `r (Δ + d)` and the
coefficients of the `ψ k`.  Motions of a constant path act on a vacuum by scalars.

## Main definitions

* `LevelVacua.sewnCoeff`: the coefficient.

## Main results

* `LevelVacua.sum_sewnCoeff_motionOperator`: the recursion.
* `LevelVacua.sum_sewnCoeff_connection`: the recursion along motions.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

open scoped Classical in
/-- The coefficient of degree `d` of the series sewn from `Ψ`, as a form of the glued surface. -/
def sewnCoeff (G : S.Glueing p q g S') (γ : SewingFamily D) (l : S'.points → D.Label) (μ : D.Label)
    (d : ℤ) (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m)) : Module.Dual ℂ (StateSpace D l m) :=
  branchForm (branchValue G l μ Ψ)
    (fun i => moduleCast D (branchWeight_some_some G l μ i))
    (TensorProduct.map (moduleCast D (branchWeight_some_none G l μ).symm).toLinearMap
      (moduleCast D (branchWeight_none G l μ).symm).toLinearMap (γ μ d))

variable {G : S.Glueing p q g S'} {γ : SewingFamily D} {l : S'.points → D.Label}
  {μ : D.Label}

/-- The coefficient on compatible tensors is the value at the sewing tensor. -/
theorem sewnCoeff_tprod (d : ℤ) (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m))
    {u' : ∀ i, D.module (pointWeight (m := m) D l i)}
    {u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)}
    (hu : ∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y)) (G.label_collapse l μ y x hx)
        (u (Sum.inl x)) = u' (Sum.inl y)) (hk : ∀ k, u (Sum.inr k) = u' (Sum.inr k)) :
    sewnCoeff G γ l μ d Ψ (PiTensorProduct.tprod ℂ u') = Ψ (sewingTensor G γ l μ d u) :=
  branchForm_branchValue G γ l μ d Ψ u' u hu hk

/-- The coefficient is linear in the form. -/
theorem sewnCoeff_sub_smul (d : ℤ) (a : ℂ)
    (Ψ Ψ' : Module.Dual ℂ (StateSpace D (G.label l μ) m)) (w : StateSpace D l m) :
    sewnCoeff G γ l μ d (Ψ' - a • Ψ) w =
      sewnCoeff G γ l μ d Ψ' w - a * sewnCoeff G γ l μ d Ψ w :=
  rfl

/-- The coefficient of the zero form. -/
theorem sewnCoeff_zero (d : ℤ) (w : StateSpace D l m) : sewnCoeff G γ l μ d 0 w = 0 :=
  rfl

/-- Operators of series commute with the change between modules of equal weights. -/
theorem moduleCast_fieldOperator {w w' : D.Label} (h : w = w') (ℓ : LaurentSeries ℂ)
    (x : D.module w) :
    moduleCast D h (fieldOperator D w ℓ x) = fieldOperator D w' ℓ (moduleCast D h x) := by
  subst h
  rfl

open scoped Classical in
/-- **The operator of a motion on the glued surface** acts on the coefficient by the operators
at the points other than the branches. -/
theorem sewnCoeff_motionOperator (d : ℤ) (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (ℓ : PointIndex S m → LaurentSeries ℂ) {u' : ∀ i, D.module (pointWeight (m := m) D l i)}
    {u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)}
    (hu : ∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y)) (G.label_collapse l μ y x hx)
        (u (Sum.inl x)) = u' (Sum.inl y)) (hk : ∀ k, u (Sum.inr k) = u' (Sum.inr k)) :
    sewnCoeff G γ l μ d Ψ (motionOperator D l (fun i => ℓ (glueingPointIndex G i))
        (PiTensorProduct.tprod ℂ u')) =
      ∑ i ∈ (Finset.univ \ {Sum.inl p, Sum.inl q} : Finset (PointIndex S m)),
        Ψ (sewingTensor G γ l μ d (Function.update u i
          (fieldOperator D (pointWeight D (G.label l μ) i) (ℓ i) (u i)))) := by
  have hinj : ∀ {i j : PointIndex S' m}, glueingPointIndex G i = glueingPointIndex G j → i = j :=
    fun h => Option.some_injective _ (Option.some_injective _ ((bijective_branchIndex G).1 h))
  have hne : ∀ i : PointIndex S' m,
      glueingPointIndex G i ≠ Sum.inl p ∧ glueingPointIndex G i ≠ Sum.inl q := fun i =>
    ⟨fun h => Option.some_ne_none i (Option.some_injective _
        ((bijective_branchIndex G).1 (a₁ := some (some i)) (a₂ := some none) h)),
      fun h => Option.some_ne_none _
        ((bijective_branchIndex G).1 (a₁ := some (some i)) (a₂ := none) h)⟩
  rw [motionOperator, LinearMap.sum_apply, map_sum]
  refine Finset.sum_bij (fun i _ => glueingPointIndex G i) (fun i _ => ?_)
    (fun i _ j _ h => hinj h) (fun j hj => ?_) (fun i _ => ?_)
  · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_insert.1 h with h | h
    exacts [(hne i).1 h, (hne i).2 (Finset.mem_singleton.1 h)]
  · have hj' := (Finset.mem_sdiff.1 hj).2
    obtain ⟨k, hk'⟩ := (bijective_branchIndex G).2 j
    match k, hk' with
    | none, h => exact (hj' (Finset.mem_insert_of_mem (Finset.mem_singleton.2 h.symm))).elim
    | some none, h => exact (hj' (Finset.mem_insert.2 (Or.inl h.symm))).elim
    | some (some i), h => exact ⟨i, Finset.mem_univ _, h⟩
  · rw [PiTensorProduct.map_tprod, @update_id_apply _ (Classical.decEq _)]
    refine sewnCoeff_tprod d Ψ (fun y x hx => ?_) fun k => ?_
    · obtain rfl : x = (⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩ : S.points) :=
        Subtype.ext hx.symm
      by_cases hy : Sum.inl y = i
      · subst hy
        refine Eq.trans ?_ (@Function.update_self _ _ (Classical.decEq _) (Sum.inl y) _ u').symm
        refine Eq.trans (congrArg _ (Function.update_self
          (glueingPointIndex G (Sum.inl y)) _ u)) ?_
        exact (moduleCast_fieldOperator _ _ _).trans (congrArg _ (hu y _ hx))
      · refine Eq.trans ?_ (@Function.update_of_ne _ _ (Classical.decEq _) _ _ hy _ u').symm
        refine Eq.trans (congrArg _ (Function.update_of_ne ?_ _ u)) (hu y _ hx)
        exact fun h => hy (hinj h)
    · by_cases hk' : Sum.inr k = i
      · subst hk'
        refine Eq.trans ?_ (@Function.update_self _ _ (Classical.decEq _) (Sum.inr k) _ u').symm
        exact (Function.update_self (glueingPointIndex G (Sum.inr k)) _ u).trans
          (congrArg _ (hk k))
      · refine Eq.trans ?_ (@Function.update_of_ne _ _ (Classical.decEq _) _ _ hk' _ u').symm
        refine Eq.trans (Function.update_of_ne ?_ _ u) (hk k)
        exact fun h => hk' (hinj h)

variable (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a))

include hγ

/-- **The recursion of the connection for the coefficients.**  The orders of a lift of `r t d/dt`
which act on `Ψ` by the forms `ψ k` give on the glued surface the coefficient times `r (Δ + d)`
and the coefficients of the `ψ k`. -/
theorem sum_sewnCoeff_motionOperator {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ} {n : ℕ}
    {M R : ℝ} (hℓ : IsSewingLift p q r ℓ n M R) (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (ψ : ℕ → Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (hψ : ∀ k v, Ψ (motionOperator D (G.label l μ) (ℓ k) v) = ψ k v) (w : StateSpace D l m)
    (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), sewnCoeff G γ l μ ((d : ℤ) - k) Ψ
        (motionOperator D l (fun i => ℓ k (glueingPointIndex G i)) w) =
      r * ((D.conformalWeight μ : ℂ) + d) * sewnCoeff G γ l μ d Ψ w +
        ∑ k ∈ Finset.range (d + 1), sewnCoeff G γ l μ ((d : ℤ) - k) (ψ k) w := by
  classical
  induction w using PiTensorProduct.induction_on with
  | smul_tprod a u' =>
    obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
    have h := apply_sum_sewingTensor_connection G γ hγ l μ
      (fun i k => (ℓ k (Sum.inl p)).coeff ((i : ℤ) - k + 1))
      (fun i j => (ℓ i (Sum.inl q)).coeff ((j : ℤ) - i + 1)) hℓ.branches ℓ (fun _ _ => rfl)
      hℓ.left_below (fun _ _ => rfl) hℓ.right_below Ψ ψ hψ (u μ) d
    simp only [map_smul, smul_eq_mul, sewnCoeff_motionOperator _ Ψ _ (hu μ) (hk μ),
      sewnCoeff_tprod _ _ (hu μ) (hk μ), ← Finset.mul_sum]
    linear_combination a * h
  | add x y hx hy =>
    simp only [map_add, Finset.sum_add_distrib]
    linear_combination hx + hy

omit hγ

variable (D) in
/-- The scalar `c / 12 ∑ Res (σ ℓ)` of the connection. -/
def connectionScalar (ℓ σ : PointIndex S m → LaurentSeries ℂ) : ℂ :=
  D.centralCharge / 12 * ∑ i, (σ i * ℓ i).coeff (-1)

/-- The operator of the connection is that of the motion plus the scalar. -/
theorem connectionOperator_apply {l : S.points → D.Label} (ℓ σ : PointIndex S m → LaurentSeries ℂ)
    (v : StateSpace D l m) :
    connectionOperator D l ℓ σ v = motionOperator D l ℓ v + connectionScalar D ℓ σ • v :=
  rfl

/-- A motion of a constant path acts on a vacuum by minus the scalar of the connection. -/
theorem apply_motionOperator_of_isMotion_const {c : PointedCurve S m} {l : S.points → D.Label}
    {t : ℝ} {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (hσ : IsNormalisedConnectionAt c σ) {Φ : Module.Dual ℂ (StateSpace D l m)}
    (hΦ : Φ ∈ vacua D c l) (v : StateSpace D l m) :
    Φ (motionOperator D l ℓ v) = (-connectionScalar D ℓ σ) * Φ v := by
  have h := connectionOperator_eq_zero_of_isMotion_const hV hσ hΦ v
  rw [connectionOperator_apply, map_add, map_smul, smul_eq_mul] at h
  linear_combination h

include hγ

/-- **The recursion along motions.**  When the higher orders of the lift are motions of the
constant path and the order zero acts on the vacuum by `ψ₀`, the connection of the series has
the coefficients of `ψ₀` and of the scalars. -/
theorem sum_sewnCoeff_connection {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ} {n : ℕ}
    {M R : ℝ} (hℓ : IsSewingLift p q r ℓ n M R) {c : PointedCurve S m}
    {σ : PointIndex S m → LaurentSeries ℂ} (hσ : IsNormalisedConnectionAt c σ)
    (hV : ∀ k, 1 ≤ k → ∃ t V, PointedCurve.IsMotion (fun _ => c) t V (ℓ k))
    {Ψ ψ₀ : Module.Dual ℂ (StateSpace D (G.label l μ) m)} (hΨ : Ψ ∈ vacua D c (G.label l μ))
    (hψ₀ : ∀ v, Ψ (connectionOperator D (G.label l μ) (ℓ 0) σ v) = ψ₀ v) (w : StateSpace D l m)
    (d : ℕ) :
    r * ((D.conformalWeight μ : ℂ) + d) * sewnCoeff G γ l μ d Ψ w +
        sewnCoeff G γ l μ d ψ₀ w =
      ∑ k ∈ Finset.range (d + 1),
        (sewnCoeff G γ l μ ((d : ℤ) - k) Ψ
            (motionOperator D l (fun i => ℓ k (glueingPointIndex G i)) w) +
          connectionScalar D (ℓ k) σ * sewnCoeff G γ l μ ((d : ℤ) - k) Ψ w) := by
  rw [Finset.sum_add_distrib, sum_sewnCoeff_motionOperator hγ hℓ Ψ
    (fun k => (if k = 0 then ψ₀ else 0) - connectionScalar D (ℓ k) σ • Ψ) (fun k v => ?_) w d,
    add_assoc, ← Finset.sum_add_distrib]
  · refine congrArg _ ?_
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, sub_zero, if_true, sewnCoeff_sub_smul]
      ring
    · intro k _ hk
      simp only [if_neg hk, sewnCoeff_sub_smul, sewnCoeff_zero]
      ring
    · simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h : Ψ (motionOperator D _ (ℓ 0) v) + connectionScalar D (ℓ 0) σ * Ψ v = ψ₀ v :=
        ((map_add Ψ _ _).trans (congrArg _ (map_smul Ψ _ _))).symm.trans (hψ₀ v)
      rw [if_pos rfl]
      exact eq_sub_of_add_eq h
    · obtain ⟨t, V, hV⟩ := hV k hk
      refine (apply_motionOperator_of_isMotion_const hV hσ hΨ v).trans ?_
      rw [if_neg (Nat.pos_iff_ne_zero.1 hk), zero_sub]
      exact neg_mul _ _

end LevelVacua

end
