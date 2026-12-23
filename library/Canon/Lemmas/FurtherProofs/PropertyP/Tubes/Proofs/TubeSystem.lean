/-
Data on tubes with constant solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapData
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeData

/-!
# Constant solutions on tubes

A tube is a half of a twisted space which joins two parts of its neck.  It has a perturbation in
general position whose solutions of the smallest index are the constant paths of the critical points
on its slices.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_forall_isRegularData`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}
  {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ}
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {κ : Type*} [Finite κ] [DecidableEq κ] {S : SliceTerm f.isFrame pairTwist}
  {S' : SliceTerm hg pairTwist} {x : κ → Form M} {m : κ → ℝ} {ht : IsTwist f.toFun pairTwist}
  {V : Set M} {V' : Set N}

/-- **Data in general position on a tube**, whose solutions of the smallest index are the constant
paths `X k` of critical points, if the term `S'` on the slices of the end is the term `S` on those
of the tube. -/
theorem exists_forall_isRegularData (h : R.IsTube f.toFun A c φ τ j)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g (φ s))
    (hS : S.IsFlatSystem x m) (hSl : S.IsLoopSum ht V) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hV' : ∀ s y, φ s y ∈ V' ↔ y ∈ V)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
      S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
        (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
    {κ' : Type*} {Y : κ' → Fin 3 → N → ℍ[ℝ]} {p : κ' → ℤˣ → κ}
    (hY : ∀ k (s : ℤˣ) i y, Y k i (φ s y) = -((s : ℤ) : ℝ) • x (p k s) i y) {l : κ' → ℝ} {a₀ : ℝ}
    (hl : ∀ k, l k = m (p k (-1)) - m (p k 1) + a₀) (ϑ : Type) [Fintype ϑ] :
    ∃ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) (X : κ → Fin 4 → R.toPiece → ℍ[ℝ]),
      (∀ k, IsConnection (𝓡 4) pairTwist (X k) ∧ ∀ t, IsConstantAt A j (X k) (x k) t) ∧
      ∀ C : Insertions R.toPiece.frame (Fin 2 → ℤˣ)
        (Fin ([] : List (Place R.toPiece)).length) ϑ ℂ,
        (∀ d : ℝ≥0, (R.later d).IsRegularData S' V' Y l a₀ [] P C) ∧
        R.IsSolutionSystem hg Y l a₀ P C fun k =>
          if p k 1 = p k (-1) then {(X (p k 1), Fin.elim0)} else ∅ := by
  obtain ⟨X, hX, a, ha, H⟩ := h.exists_isRegularData hB hφ hS ht (hg := hg) h.exists_eq hY hl
  obtain ⟨P, hP, -, hC⟩ := h.exists_isCountData hB hSl hV hVG hV' (fun _ y => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial) hSS' hSd (lt_min ha one_pos) (min_le_right _ _)
  refine ⟨P, X, hX, fun C => ?_⟩
  obtain ⟨h1, h2⟩ := H _ P ((isGap_gapCut (lt_min ha one_pos)).mono (min_le_left _ _)) hP C
  exact ⟨fun d => h1 d S' V' (hC d C), h2⟩

end FurtherProofs.PropertyP.TwistedHalf.IsTube
