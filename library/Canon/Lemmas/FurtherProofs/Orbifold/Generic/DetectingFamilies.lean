/-
Finitely many terms on several bundles that detect the kernels at all critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingFamily

/-!
# Finitely many terms on several bundles

Let a family of perturbations act on several bundles over a closed three-orbifold, and let it detect
the kernels of the extended Hessians at the critical connections on each of them.  Then finitely
many members do, also for small combinations of them.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_finite_detecting_of_family`
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N] {T : MetricFrame I N 3}

/-- **Finitely many members of a family of terms on several bundles** detect the kernels of the
extended Hessians at the critical connections of all small combinations on each bundle, if the
family detects them at those of the terms `S i`. -/
theorem exists_finite_detecting_of_family {ι κ : Type*} [Finite ι] {F : ι → QuaternionBundle T}
    {S : ∀ i, SliceTerm (F i)} {R : κ → ∀ i, SliceTerm (F i)}
    (h : ∀ i A (hA : (S i).IsCritical A) u, (S i).hessian hA.1 u = 0 →
      (∀ t, ∫ x, ⟪(R t i).toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0) :
    ∃ (k : ℕ) (t : Fin k → κ), ∃ r > 0, ∀ c : Fin k → ℝ, ‖c‖ ≤ r → ∀ i (P : SliceTerm (F i)),
      (∀ A, (F i).IsConnection A →
        P.function A = (S i).function A + ∑ j, c j * (R (t j) i).function A) →
      ∀ A (hA : P.IsCritical A), ∀ u, P.hessian hA.1 u = 0 →
        (∀ j, ∫ x, ⟪(R (t j) i).toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0 := by
  -- finitely many members on each bundle
  choose k Q hQ r hr hdet using fun i => exists_finite_detecting (S := S i)
    (𝓕 := range fun t => R t i) fun A hA u hu hR => h i A hA u hu fun t => hR _ (mem_range_self t)
  choose t ht using hQ
  -- all of them together, and their small combinations
  let e := Finite.equivFin (Σ i, Fin (k i))
  let t' := fun j => t (e.symm j).1 (e.symm j).2
  choose K hK hnear using fun i => exists_isNear fun j => R (t' j) i
  obtain ⟨ρ, hρ⟩ := Finite.exists_ge fun i => (⟨r i / K i, div_pos (hr i) (hK i)⟩ : Ioi (0 : ℝ))
  refine ⟨_, t', ρ, ρ.2, fun c hc i P hP A hA u hu hR => hdet i P (hnear i c P (S i) hP _
    ((le_div_iff₀ (hK i)).1 (hc.trans (hρ i)))) A hA u hu fun j => ?_⟩
  have h1 : t' (e ⟨i, j⟩) = t i j :=
    congrArg (fun z : Σ i, Fin (k i) => t z.1 z.2) (e.symm_apply_apply _)
  rw [← ht i j, ← h1]
  exact hR _

end FurtherProofs.Orbifold.SliceTerm
