/-
Singular value gaps from the contraction of the lines of two flags.
-/
import Canon.Lemmas.FurtherNotions.Anosov.FlowSplitting
import Canon.Lemmas.FurtherNotions.FlowSpace.FlagLines

/-!
# Gaps from the lines of two flags

Over a space with a cocompact flow let two continuous families of transverse flags be given that are
constant along the orbits and are carried to each other by a representation.  If the flow contracts
the quotients of the lengths in consecutive lines of the two flags exponentially, in one or the
other order of the lines, then the singular values of the representation separate exponentially
along the orbits.

## Main results

* `FurtherNotions.FlowSpace.exists_ratio_le_of_flags`
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller FurtherNotions.Anosov
open scoped MatrixGroups

namespace FurtherNotions.FlowSpace

variable {G X : Type*} [Group G] [TopologicalSpace X] {m : ℕ} {ρ : G →* RealPGL m}

/-- **Gaps from contracted lines.**  The order of the lines does not matter. -/
theorem exists_ratio_le_of_flags (F : CocompactFlow G X) {ξ η : X → RealFlag m} (hξ : Continuous ξ)
    (hη : Continuous η) (hξη : ∀ x, IsTransverse (ξ x) (η x)) (hξf : ∀ t x, ξ (F.flow t x) = ξ x)
    (hηf : ∀ t x, η (F.flow t x) = η x)
    (hξρ : ∀ g (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ x, ξ (F.hol g x) = A • ξ x)
    (hηρ : ∀ g (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ x, η (F.hol g x) = A • η x)
    {N : X → (Fin m → ℝ) → ℝ} (hNc : Continuous fun q : X × (Fin m → ℝ) => N q.1 q.2)
    (hN0 : ∀ x v, v ≠ 0 → 0 < N x v) (hNs : ∀ x (r : ℝ) v, N x (r • v) = |r| * N x v)
    (hN : ∀ g (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → |A.val.det| = 1 → ∀ x v,
      N (F.hol g x) (A.val *ᵥ v) = N x v) {c C : ℝ} (hc : 0 ≤ c)
    (h : (∀ x t, 0 ≤ t → ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w, pairLine (ξ x) (η x) i *ᵥ v = v →
        pairLine (ξ x) (η x) j *ᵥ w = w → N (F.flow t x) v * N x w ≤
          C * Real.exp (-c * t) * (N x v * N (F.flow t x) w)) ∨
      ∀ x t, 0 ≤ t → ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w, pairLine (ξ x) (η x) i *ᵥ v = v →
        pairLine (ξ x) (η x) j *ᵥ w = w → N (F.flow t x) w * N x v ≤
          C * Real.exp (-c * t) * (N x w * N (F.flow t x) v)) :
    ∃ C', ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ g, F.flow t x ∈ F.tile g → ∀ A : GL (Fin m) ℝ,
      (A : RealPGL m) = ρ g → ∀ p, p + 1 < m → ratio A p ≤ C' * Real.exp (-c * t) := by
  have hc' : ∀ i, Continuous fun x => pairLine (ξ x) (η x) i := fun i =>
    continuous_iff_continuousAt.2 fun x => (continuousAt_pairLine (hξη x) i).comp
      (f := fun x => (ξ x, η x)) (hξ.prodMk hη).continuousAt
  rcases h with h | h
  · have hP := fun x => isLineSplitting_pairLine (hξη x)
    exact F.exists_ratio_le (P := fun i x => pairLine (ξ x) (η x) i)
      hc' (fun x => (hP x).mul_eq) (fun x => (hP x).sum_eq)
      (fun i x => (hP x).trace_eq i) (fun i t x => by rw [hξf, hηf])
      (fun i g A hA x => by rw [hξρ g A hA, hηρ g A hA, pairLine_smul (hξη x)]) hNc hN0 hNs hN hc h
  · have hP := fun x => (isLineSplitting_pairLine (hξη x)).rev
    exact F.exists_ratio_le (P := fun i x => pairLine (ξ x) (η x) i.rev)
      (fun i => hc' i.rev) (fun x => (hP x).mul_eq)
      (fun x => (hP x).sum_eq) (fun i x => (hP x).trace_eq i) (fun i t x => by rw [hξf, hηf])
      (fun i g A hA x => by rw [hξρ g A hA, hηρ g A hA, pairLine_smul (hξη x)]) hNc hN0 hNs hN hc
      fun x t ht i j hij v w hv hw => h x t ht j.rev i.rev (by simp only [Fin.val_rev]; omega) w v
        hw hv

end FurtherNotions.FlowSpace
