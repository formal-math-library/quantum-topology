/-
Necks on which all critical points are flat and regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet

/-!
# Flat systems of critical points

If all critical points of a term on a closed three-manifold are flat and regular, then they are a
system of critical points for long necks, as soon as their values give positive indices.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsFlatSystem S x m`: the critical points of the term `S` are
  flat and regular.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsFlatSystem.isNeckSystem`: the system for long necks.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The critical points of the term `S` are flat and regular, and `x` represents each of them once.
If the function of `S` and a charge allow a solution to run from `x k` to `x l`, then its index,
which is given by the levels `m`, is positive.  The charges on a tube with a hole, which come in
half steps, are allowed.  The levels are equal if the function has the same value.  The group of the
twist does not change the classes. -/
structure IsFlatSystem (S : SliceTerm f.isFrame q) (x : κ → Form N) (m : κ → ℝ) : Prop where
  isHolonomyGradient : S.IsHolonomyGradient
  isCritical (k : κ) : S.IsCritical (x k)
  toFun_eq_zero (k : κ) : S.toFun (x k) = 0
  isRegular (k : κ) : S.IsRegular (x k)
  exists_gaugeTransform_eq (A : Form N) : S.IsCritical A →
    ∃ k, ∃ u ∈ gaugeGroup (𝓡 3) q, gaugeTransform f.toFun u A = x k
  eq_of_isGaugeEquivalent (k l : κ) : IsGaugeEquivalent f.toFun q (x k) (x l) → k = l
  exists_abs_function_le : ∃ β : ℝ, ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β
  one_le (k l : κ) (n : ℤ) : S.function (x l) - S.function (x k) <
      2 * Real.pi ^ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G / 2 * n) →
    1 ≤ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G / 2 * n) + m l - m k
  level_eq (k l : κ) : S.function (x k) = S.function (x l) → m k = m l
  isGaugeEquivalent_conj (k : κ) (g : G) :
    IsGaugeEquivalent f.toFun q (x k) fun i y => (q g)⁻¹ * x k i y * q g

namespace IsFlatSystem

variable {x : κ → Form N} {m : κ → ℝ}

/-- The index for the charges on a whole tube. -/
theorem one_le_of_lt {S : SliceTerm f.isFrame q} (hS : S.IsFlatSystem x m) (k l : κ) (n : ℤ)
    (h : S.function (x l) - S.function (x k) <
      2 * Real.pi ^ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n)) :
    1 ≤ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n) + m l - m k := by
  have h1 : (Nat.card G : ℝ) / 2 * ((2 * n : ℤ) : ℝ) = Nat.card G * n := by
    push_cast
    ring
  have h2 := hS.one_le k l (2 * n)
  rw [h1] at h2
  exact h2 h

theorem curvature_eq_zero {S : SliceTerm f.isFrame q} (hS : S.IsFlatSystem x m) (k : κ)
    (i j : Fin 3) (y : N) : curvature f.isFrame (x k) i j y = 0 :=
  (hS.isCritical k).curvature_eq_zero (fun i => congrFun (congrFun (hS.toFun_eq_zero k) i) y) i j

variable [T2Space N] [CompactSpace N] [ConnectedSpace N] [Finite κ]

/-- The critical points are quiet. -/
theorem isQuietSystem [Finite G] {S : SliceTerm f.isFrame q} (hS : S.IsFlatSystem x m)
    (ht : IsTwist f.toFun q) : S.IsQuietSystem x := by
  obtain ⟨P, π, hP⟩ := hS.isHolonomyGradient.exists_gradient_eq
  exact SliceTerm.isQuietSystem hP ht hS.isCritical hS.toFun_eq_zero hS.isRegular
    hS.exists_gaugeTransform_eq

/-- **The system for long necks.** -/
theorem isNeckSystem [MulAction (Fin 2 → ℤˣ) N] {S : SliceTerm f.isFrame pairTwist}
    (hS : S.IsFlatSystem x m) (ht : IsTwist f.toFun pairTwist) {V : Set N} (hV : V.Nonempty) :
    S.IsNeckSystem V x m where
  isQuietSystem := hS.isQuietSystem ht
  eq_of_isGaugeEquivalent := hS.eq_of_isGaugeEquivalent _ _
  isSteep := by
    obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
    exact (hS.isQuietSystem ht).isSteep ht hS.eq_of_isGaugeEquivalent hβ hS.one_le_of_lt
  exists_abs_function_le := hS.exists_abs_function_le
  inter_connectedComponent_nonempty y := by
    rwa [PreconnectedSpace.connectedComponent_eq_univ, inter_univ]

end IsFlatSystem

end FurtherProofs.PropertyP.SliceTerm
