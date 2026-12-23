/-
Functions with a simple pole at a given point of a closed surface.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.PolarFunctions

/-!
# Existence of functions with one simple pole

For each point of the half-plane off the orbit of `i` there is an invariant function with a simple
pole there, which is otherwise holomorphic off the orbit of `i`.

## Main results

* `LaszloVacuum.exists_isPolarFunction`
-/

open Complex Set Filter Topology FlatConnection UpperHalfPlane CFT
open QuantumRep.SUn LaszloLoops
open scoped Manifold MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {q : ℍ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- Marked points of the surface with the coordinates of the half-plane. -/
theorem exists_insertionData {ι : Type*} (hP : IsUniformisation h P) {q : ι → ℍ}
    (hq : Function.Injective fun i => P (q i)) :
    ∃ Q : InsertionData X ι, (∀ i, Q.point i = P (q i)) ∧
      ∀ i s, (Q.coord i).symm s = P (q i + s) := by
  choose e he h0 _ hs using fun i => hP.exists_coordinate (q i)
  have h1 : ∀ i, (e i).symm 0 = P (q i) := fun i => by rw [hs, add_zero]
  exact ⟨⟨(⟨fun i => P (q i), hq⟩, e), fun i => ⟨he i, (h1 i).subst ((e i).map_target (h0 i)),
    (congrArg (e i) (h1 i)).symm.trans ((e i).right_inv (h0 i))⟩⟩, fun _ => rfl, hs⟩

/-- **A function with one simple pole** at a given point. -/
theorem exists_isPolarFunction (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hq : (q : ℂ) ∉ markedOrbit (mirrorMarking h)) :
    ∃ (f : ℂ → ℂ) (c : LaurentSeries ℂ), IsPolarFunction (mirrorMarking h) q f ∧
      (c.IsExpansionAtZero fun s => f (Complex.I + s)) ∧
        IsPolarExpansion (mirrorMarking h) q c := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  have hne : P q ≠ P UpperHalfPlane.I := fun e => hq ((hP.eq_iff_mem_markedOrbit q).1 e)
  obtain ⟨Q, hQ, hQs⟩ := exists_insertionData hP
    (q := fun i : Option Unit => i.elim q fun _ => UpperHalfPlane.I) (by
      rintro (_ | _) (_ | _) e
      exacts [rfl, absurd e hne, absurd e.symm hne, rfl])
  obtain ⟨c, ⟨F, hF, hc⟩, hc1, hc2⟩ := Q.exists_expansions_order (-1)
  have hfc : (c (some ())).IsExpansionAtZero fun s => F (P (Complex.I + s)) :=
    (hc (some ())).of_eventuallyEq (Eventually.of_forall fun s => congrArg F (hQs (some ()) s))
  have hf : IsPolarFunction (mirrorMarking h) q fun z => F (P z) := by
    refine ⟨fun z hz hzq => ?_, fun x z _ _ => congrArg F ((hP.eq_iff _ _).2 ⟨_, rfl⟩).symm, ?_⟩
    · refine ((hF (P z) ?_).comp (z : ℂ) (hP.mdifferentiableAt z)).differentiableAt
      rintro ⟨_ | _, hi⟩
      · obtain ⟨y, hy⟩ := (hP.eq_iff q z).1 ((hQ none).symm.trans hi)
        exact hzq y hy
      · exact hz ((hP.eq_iff_mem_markedOrbit z).1 (hi.symm.trans (hQ (some ()))))
    · obtain ⟨A, hA, hFA, hco⟩ := (hc none).exists_eq_zpow_mul hc1
      refine ⟨_, hc2, ?_⟩
      have h0 := hco 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        TopologicalRecursion.constantCoeff_taylorSeries, Nat.cast_zero, add_zero] at h0
      rw [← h0, ← add_zero (q : ℂ), ← Filter.map_add_left_nhdsNE, tendsto_map'_iff]
      refine (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hFA, self_mem_nhdsWithin] with s hs hs0
      have h1 : F (P (q + s)) = s ^ (-1 : ℤ) * A s := (congrArg F (hQs none s)).symm.trans hs
      simp only [Function.comp_apply, add_zero, add_sub_cancel_left]
      rw [h1, zpow_neg_one, mul_inv_cancel_left₀ hs0]
  exact ⟨_, _, hf, hfc, hf.isPolarExpansion hP (mirrorMarking_centre hh) hq hfc⟩

end LaszloVacuum

end
