/-
The critical connections of layers of loops as those of a perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ClosedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.RegularSystem

/-!
# Critical systems of layers of loops

If the critical connections of a term of layers of loops are regular and fall into at most `n`
classes, then they are the critical points of a perturbed Chern-Simons function and have at most `n`
representatives.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsHolonomyGradient.exists_isRegularSystem`: the system.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

/-- If among `n + 1` elements two are related, there are `n` elements such that each one is related
to one of them. -/
theorem exists_representatives {X : Type*} {r : X → X → Prop} (hr : ∀ x y, r x y → r y x)
    {p : X → Prop} {n : ℕ}
    (h : ∀ x : Fin (n + 1) → X, (∀ i, p (x i)) → ∃ i j, i ≠ j ∧ r (x i) (x j)) :
    ∃ m ≤ n, ∃ x : Fin m → X, (∀ i, p (x i)) ∧ ∀ y, p y → ∃ i, r y (x i) := by
  classical
  let Q : ℕ → Prop := fun m => ∃ x : Fin m → X, (∀ i, p (x i)) ∧ ∀ i j, r (x i) (x j) → i = j
  obtain ⟨x, hx, hxr⟩ := Nat.findGreatest_spec (P := Q) n.zero_le
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨_, Nat.findGreatest_le n, x, hx, fun y hy => ?_⟩
  by_contra! hcon
  have h1 : Q (Nat.findGreatest Q n + 1) := by
    refine ⟨Fin.cons y x, Fin.cases hy hx, Fin.cases (Fin.cases (fun _ => rfl) fun j hj => ?_)
      fun i => Fin.cases (fun hi => ?_) fun j hj => congrArg _ (hxr i j hj)⟩
    · exact (hcon j hj).elim
    · exact (hcon i (hr _ _ hi)).elim
  rcases (Nat.findGreatest_le (P := Q) n).lt_or_eq with hm | hm
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hm h1
  · rw [hm] at h1
    obtain ⟨x', hx', hxr'⟩ := h1
    obtain ⟨i, j, hij, hr'⟩ := h x' hx'
    exact hij (hxr' i j hr')

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}

/-- **The critical connections** of a slice term which is the gradient of a holonomy
perturbation. -/
theorem SliceTerm.IsHolonomyGradient.exists_isRegularSystem [CompactSpace N] [T2Space N]
    [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {S : SliceTerm f.isFrame q}
    (hS : S.IsHolonomyGradient) (hreg : ∀ A, S.IsCritical A → S.IsRegular A) {n : ℕ}
    (hn : ∀ A : Fin (n + 1) → Form N, (∀ i, S.IsCritical (A i)) →
      ∃ i j, i ≠ j ∧ IsGaugeEquivalent f.toFun q (A i) (A j)) :
    ∃ (P : PerturbationFamily f) (π : P.Element),
      (∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A) ∧
      ∃ m ≤ n, ∃ x : Fin m → Form N, (∀ i, S.IsCritical (x i)) ∧ IsRegularSystem P π q x := by
  obtain ⟨P, π, h⟩ := hS.exists_gradient_eq
  obtain ⟨m, hm, x, hx, hall⟩ := exists_representatives
    (r := fun A B => IsGaugeEquivalent f.toFun q A B) (fun _ _ h => h.symm) hn
  exact ⟨P, π, h, m, hm, x, hx, SliceTerm.isRegularSystem h hx (fun j => hreg _ (hx j)) hall⟩

end FurtherProofs.PropertyP
