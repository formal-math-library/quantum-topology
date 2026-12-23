import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.NormalForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.MovePunctures

/-!
# Every structure of a trace is glued

The punctures of a pair are moved into the whole orbits; then the pair is that of `T` and `J T`,
which has a normal form.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_spinC_eq`:
  the theorem. -/

open Module Set Filter Bundle FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}

/-- **Every structure of a trace is glued.** -/
theorem exists_joinData_spinC_eq [T2Space X] [T1Space M] (g : Metric4 X) (hD : D.IsRegular)
    (s : SpinCStructure oX) :
    ∃ (P : Finset (ℝ × M)) (G : D.JoinData (P : Set (ℝ × M)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      (pairOfFields oX g (gluedFields G hP)).spinC = s := by
  classical
  induction s using Quot.ind with | mk S₀ =>
  obtain ⟨S, hS, hmem⟩ := S₀.exists_spinC_eq_disjoint hD.thin
  have hc : D.centre ∉ S.punctures := fun h => hmem _ h fun e => D.centre_notMem.1 e.1
  have hsq : ∀ x ∉ S.punctures, ∀ v, S.J x (S.J x v) = -v := fun x hx =>
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx).1
  have hcont : ContinuousOn (fun x => (⟨x, S.J x (D.T x)⟩ : TangentBundle (𝓡∂ 4) X))
      (↑(insert D.centre S.punctures) : Set X)ᶜ :=
    S.isAlmostComplex.1.comp (f := fun x : X => ((0 : ℝ), (⟨x, D.T x⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_const.continuousOn.prodMk
        (D.continuousOn_T.mono (compl_subset_compl.2 (by simp))))
      fun x hx => ⟨left_mem_Icc.2 zero_le_one, fun h => hx (by simp [Finset.mem_coe.1 h])⟩
  let F : IndependentFields X :=
    { points := insert D.centre S.punctures
      isInterior := fun p hp => by
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [D.isInterior_centre, S.isInterior p hp]
      fst := D.T
      snd := fun x => S.J x (D.T x)
      continuousOn_fst := D.continuousOn_T.mono (compl_subset_compl.2 (by simp))
      continuousOn_snd := hcont
      independent := fun x hx => by
        simp only [Finset.mem_insert, not_or] at hx
        exact linearIndependent_apply (hsq x hx.2) (D.T_ne_zero x hx.1) }
  obtain ⟨P, G, hP, he, -⟩ := exists_joinData_of_fields (oX := oX) (g := g) hD F (fun _ _ => rfl)
    fun x hx => (Finset.mem_insert.1 hx).imp id fun h => not_not.1 (hmem x h)
  refine ⟨P, G, hP, ?_⟩
  rw [← he, ← spinC_eq_pairOfFields S F (fun x hx => by simp [F, Finset.mem_coe.1 hx]) fun _ _ => rfl]
  exact hS

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
