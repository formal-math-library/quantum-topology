/-
The maps of chains which count the monopoles on a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FrequentGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem

/-!
# The maps of a bordism

A metric and a perturbation on a bordism are regular if the monopoles of dimension zero are.  Then
the signed numbers of monopoles are the matrix of a map of chains.  The metric may have longer necks
than that of the bordism: it is given on another bordism, which is diffeomorphic.  The signs belong
to one orientation of the bordism, for all spin-c structures.

## Main definitions

* `FurtherProofs.MonopoleKnot.Bordism.IsInnerDiffeomorphism X X' j`: diffeomorphisms which are the
  identity on the ends.
* `FurtherProofs.MonopoleKnot.Bordism.SignSystem X`: orientations of the linearised equations for
  all spin-c structures and metrics.
* `FurtherProofs.MonopoleKnot.Bordism.Structure.IsMap σ S f`: the map `f` counts the monopoles for
  some regular metric and perturbation.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.Model.exists_lt_time`: each part of a bordism has an end.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

instance (X : Bordism Y Y') : MeasurableSpace X.Space := borel _

instance (X : Bordism Y Y') : BorelSpace X.Space := ⟨rfl⟩

/-- The diffeomorphism `j` keeps the orientation and is the identity on the ends from the time one
on. -/
structure IsInnerDiffeomorphism (X X' : Bordism Y Y')
    (j : OpenPartialHomeomorph X.Space X'.Space) : Prop extends X.IsDiffeomorphism X' j where
  incoming (i : Fin m) (p : ℝ × (Y i).Slice) : p.1 < -1 →
    j ((X.incoming i).map p) = (X'.incoming i).map p
  outgoing (i : Fin n) (p : ℝ × (Y' i).Slice) : 1 < p.1 →
    j ((X.outgoing i).map p) = (X'.outgoing i).map p

/-- Orientations of the linearised equations for all spin-c structures on the bordism `X`, also for
other metrics. -/
structure SignSystem (X : Bordism Y Y') where
  /-- The signs. -/
  sign : ∀ {X₁ : Bordism Y Y'} {j : OpenPartialHomeomorph X₁.Space X.Space},
    X₁.IsDiffeomorphism X j → ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
    (M : X₁.Model N N') {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : M.bundle.Family Λ}, P.IsCylindrical M.ends →
    ∀ x : ∀ k, (slices N N' k).CriticalClass, P.Signs (withLimits M.ends.toEnd x)

variable {X : Bordism Y Y'} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- The map `f` counts the monopoles on the bordism `X` with the spin-c structure `S`, for some
regular metric and perturbation. -/
def Structure.IsMap (σ : X.SignSystem) (S : X.Structure N N') (f : Chains N →ₗ[ℤ] Chains N') :
    Prop :=
  ∃ (X₁ : Bordism Y Y') (j : OpenPartialHomeomorph X₁.Space X.Space)
    (hj : X₁.IsInnerDiffeomorphism X j) (M : X₁.Model N N') (P : M.bundle.Family Unit),
    M.bundle.AgreesAlong S.bundle j ∧ ∃ hP : P.IsOver M.ends,
      P.IsRegularOver M.ends (fun _ _ => ()) univ 0 ∧
        f = mapOfMatrix (entries (σ.sign hj.toIsDiffeomorphism M hP.isCylindrical)
          (P.problem fun _ _ => ()) univ)

/-- **Each part of a bordism has an end.** -/
theorem Model.exists_lt_time (M : X.Model N N') (t : ℝ) {U : Set X.Space} (hU : IsClopen U)
    (hne : U.Nonempty) : ∃ x ∈ U, t < M.ends.time x := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hy0⟩ := X.exists_pos x
  obtain ⟨z, hz, h1⟩ := X.isEndSystem.exists_lt_of_exists hU
    ⟨y, hU.connectedComponent_subset hx hy, hy0⟩ 1
  refine M.ends.isEndSystem.exists_lt_of_exists hU ⟨z, hz, ?_⟩ t
  obtain ⟨i | i, p, hp, rfl⟩ := X.isEndSystem.exists_map_eq (zero_lt_one.trans h1)
  · have h2 : X.time ((X.incoming i).map p) = -1 * p.1 := X.isEndSystem.apply_map (.inl i) p hp
    have h3 : p.1 + 1 < 0 := by linarith [h1.trans_eq h2]
    have h4 := M.map_incoming i (p.1 + 1, p.2) h3
    rw [add_sub_cancel_right] at h4
    refine lt_of_lt_of_eq ?_ (congrArg M.ends.time h4)
    refine lt_of_lt_of_eq ?_ (M.ends.isEndSystem.apply_map (.inl i) (p.1 + 1, p.2)
      ((M.ends.mem_source_map (.inl i) _).2 ?_)).symm
    all_goals exact (neg_pos.2 h3).trans_eq (neg_one_mul _).symm
  · have h2 : X.time ((X.outgoing i).map p) = 1 * p.1 := X.isEndSystem.apply_map (.inr i) p hp
    have h3 : 0 < p.1 - 1 := by linarith [h1.trans_eq h2]
    have h4 := M.map_outgoing i (p.1 - 1, p.2) h3
    rw [sub_add_cancel] at h4
    refine lt_of_lt_of_eq ?_ (congrArg M.ends.time h4)
    refine lt_of_lt_of_eq ?_ (M.ends.isEndSystem.apply_map (.inr i) (p.1 - 1, p.2)
      ((M.ends.mem_source_map (.inr i) _).2 ?_)).symm
    all_goals exact h3.trans_eq (one_mul _).symm

end FurtherProofs.MonopoleKnot.Bordism
