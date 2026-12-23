/-
Small perturbations by twin traces on several bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Good

/-!
# Small perturbations by twin traces

A small perturbation has critical connections only on bundles with flat connections.  So for
finitely many bundles over a closed connected three-orbifold there is a small perturbation by twin
traces which is good on each bundle whose flat connections are irreducible, and has no critical
connections on the bundles without flat ones.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_forall_exists_isCritical`: bundles without flat
  connections.
* `FurtherProofs.Orbifold.TwinBundle.IsTerm.norm_toFun_le`: the gradient of a perturbation.
* `FurtherProofs.Orbifold.TwinBundle.exists_isGood_of_irreducible`: good perturbations.
-/

open scoped Manifold Quaternion NNReal Topology
open Filter TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}

/-- **Bundles without flat connections**: small perturbations have no critical connections. -/
theorem SliceTerm.exists_forall_exists_isCritical [ConnectedSpace X] (F : QuaternionBundle T) :
    ∃ r > 0, ∀ S : SliceTerm F, (∀ a, F.IsConnection a → ∀ x, ‖S.toFun a x‖ ≤ r) →
      ∀ a, S.IsCritical a → ∃ b, (0 : SliceTerm F).IsCritical b := by
  by_contra! hcon
  choose S hS a ha hb using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb', -⟩ := (0 : SliceTerm F).exists_isCritical (l := hyperfilter ℕ)
    (fun n => (ha n).1) fun ε hε => by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε
      refine (h0.filter_mono Nat.hyperfilter_le_atTop).mono fun n hn x => ?_
      have h1 : (0 : SliceTerm F).gradient (a n) x = -(S n).toFun (a n) x := PiLp.ext fun i =>
        (add_zero _).trans (eq_neg_of_add_eq_zero_left
          (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
            (((S n).isCritical_iff.1 (ha n)).2 x)))
      rw [h1, norm_neg]
      exact (hS n _ (ha n).1 x).trans hn
  exact hb 0 b hb'

variable {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X} {Y : TwinBundle T e R} {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})}

/-- **The gradient** of a perturbation is at most the sum of the bounds `G` of its parts. -/
theorem TwinBundle.IsTerm.norm_toFun_le {S : SliceTerm Y.bundle} (hS : Y.IsTerm π S)
    {G : TwinData {y : U | y.1.1 ∈ R} → ℝ} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hG : ∀ D Q, Y.IsTerm [(1, D)] Q → ∀ x, ‖Q.toFun a x‖ ≤ G D) (ha : Y.bundle.IsConnection a)
    (x : X) : ‖S.toFun a x‖ ≤ (π.map fun t => |t.1| * G t.2).sum := by
  choose Q hQ using fun j : Fin π.length => Y.exists_isTerm [(1, π[j].2)]
  rw [SliceTerm.toFun_eq_add_sum (S := 0) (R := Q) (c := fun j => π[j].1) (fun b hb => ?_) ha,
    ← Fin.sum_univ_fun_getElem]
  · refine (congrArg norm (zero_add _)).trans_le ?_
    rw [Finset.sum_apply]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG _ _ (hQ j) x) (abs_nonneg _)
  · rw [hS.function_eq hb, SliceTerm.zero_function, zero_add, eval, ← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun j _ => by simp [(hQ j).function_eq hb, eval]

/-- **Good perturbations**, also if some bundles have reducible flat connections or none. -/
theorem TwinBundle.exists_isGood_of_irreducible {X : Type} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [IsNearlyDouble (𝓡 3) X] [SecondCountableTopology X] [ConnectedSpace X]
    {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X} (hU : IsFull U)
    (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty) {ι : Type*} [Finite ι]
    (Y : ι → TwinBundle T e R) {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) {C : ℝ≥0}
    (hC : ∀ F : QuaternionBundle T, F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S →
        (∀ a, S.IsCritical a → ∃ b, (0 : SliceTerm (Y i).bundle).IsCritical b) ∧
          ((∀ b, (0 : SliceTerm (Y i).bundle).IsCritical b → (Y i).bundle.IsIrreducibleOver R b) →
            S.IsRegular ∧ (∀ a, S.IsCritical a → (Y i).bundle.IsIrreducibleOver R a) ∧
              ∀ A ∈ S.smallInstantons (hC _) k, S.IsRegularWith ∅ A) := by
  choose G hG using exists_norm_toFun_le (T := T) (e := e) (R := R)
  choose r hr hri using fun i => SliceTerm.exists_forall_exists_isCritical (Y i).bundle
  have hle {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
    mem_of_superset (Ioc_mem_nhdsGT hr) fun _ h => h.2
  obtain ⟨δ, ⟨hδε, hδr⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ ε ∧ ∀ i, δ ≤ r i) ∧ 0 < δ :=
    (((hle hε).and (eventually_all.2 fun i => hle (hr i))).and self_mem_nhdsWithin).exists
  obtain ⟨π, h1, h2⟩ := exists_isGood hU hR hR' hR0
    (Y := fun i : {i // ∀ b, (0 : SliceTerm (Y i).bundle).IsCritical b →
      (Y i).bundle.IsIrreducibleOver R b} => Y i) (fun i => i.2) hδ (fun D => |N D| + |G D|) hC k
  have h3 {f : TwinData {y : U | y.1.1 ∈ R} → ℝ} (hf : ∀ D, f D ≤ |N D| + |G D|) :
      (π.map fun t => |t.1| * f t.2).sum ≤ δ :=
    (List.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)).trans h1
  refine ⟨π, (h3 fun D => le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _)).trans hδε,
    fun i S hS => ⟨hri i S fun a ha x => (hS.norm_toFun_le (fun D Q hQ => hG D _ Q hQ a ha) ha
      x).trans ((h3 fun D => le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _)).trans (hδr i)),
      fun h => h2 ⟨i, h⟩ S hS⟩⟩

end FurtherProofs.Orbifold
