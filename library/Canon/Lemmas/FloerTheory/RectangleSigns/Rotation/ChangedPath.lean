/-
Transported signs under changes of sections that move.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Changes of sections that move with the parameter

A change of sections may move along a path of operators, as long as it leaves the unknowns alone
and its images of right-hand sides move continuously.  It then carries the transported sign of a
path to that of the changed path.

## Main results

* `FloerTheory.RectangleSigns.transportSign_of_changes`: the transported sign of the changed path.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **Moving changes keep transported signs.** -/
theorem transportSign_of_changes (R : Realisation U0 T0 Q0 W E) {D D' : ℝ → U → T}
    {L L' : ℝ → W →L[ℝ] E} {C : ℝ → SectionChange U0 T0 Q0 U0 T0 Q0}
    (hC : ∀ τ ∈ Icc (0 : ℝ) 1, (C τ).Intertwines (D τ) (D' τ))
    (hback : ∀ τ, (C τ).back = (C 0).back)
    (hout : ∀ w ∈ T0, ∃ e : ℝ → E, ContinuousOn e (Icc 0 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ h : (C τ).out w ∈ T0, e τ = R.tgt ⟨(C τ).out w, h⟩)
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1))
    (hR' : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D' τ) (L' τ))
    (hL' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L' τ)) (hc' : ContinuousOn L' (Icc 0 1))
    {f₀ f₁ : Border U T} (hf₀ : f₀.IsFraming (D 0) U0 T0 Q0)
    (hf₁ : f₁.IsFraming (D 1) U0 T0 Q0) {s : ℤ}
    (hs : TransportSign D (U0 : Set U) T0 Q0 f₀ f₁ s) :
    TransportSign D' (U0 : Set U) T0 Q0 (f₀.transport (C 0).out (C 0).back)
      (f₁.transport (C 1).out (C 1).back) s := by
  obtain ⟨N, g, g', hg⟩ := R.exists_common_subdivision hR hL hc hR hL hc
  have hI := fun i τ (hτ : τ ∈ uniformPart N i) => uniformPart_subset N i hτ
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rw [hs.eq_sign (R.transportSign_of_uniform hR hL hc (fun i τ hτ => (hg i τ hτ).1) f₀ f₁)]
  have hfr : ∀ i, ∀ τ ∈ uniformPart N i,
      ((g i).transport (C τ).out (C τ).back).IsFraming (D' τ) U0 T0 Q0 := fun i τ hτ =>
    (C τ).isFraming (hC τ (hI i τ hτ)) (hg i τ hτ).1
  have hsteady : ∀ i, FarFloer.Signs.IsSteadyOn R D' (uniformPart N i)
      fun τ => (g i).transport (C τ).out (C τ).back := by
    intro i
    have hli : (i : ℕ) < N + 1 := i.isLt
    have hne : uniformNode N i.castSucc ∈ uniformPart N i :=
      left_mem_Icc.2 ((uniformNode_spec N).2.2.1.monotone (Fin.castSucc_le_succ i))
    obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms (hfr i _ hne).2.1
    choose e he he' using fun j => hout ((g i).ψ j) ((hg i _ hne).1.1 j)
    refine ⟨(g i).m, (g i).n, fun τ j => (C τ).out ((g i).ψ j),
      fun u => (g i).Q ((C 0).back u), (g i).M, fun τ j => e j τ, ℓ,
      continuousOn_pi.2 fun j => (he j).mono (uniformPart_subset N i), ?_, fun τ hτ =>
        ⟨?_, hfr i τ hτ, fun j h => he' j τ (hI i τ hτ) h⟩⟩
    · intro k u
      rw [← hback (uniformNode N i.castSucc)]
      exact hℓ k u
    · show _ = (⟨_, _, _, fun u => (g i).Q ((C 0).back u), _⟩ : Border U T)
      rw [← hback τ]
      rfl
  have key := FarFloer.Signs.transportSign_of_steady_parts hR' hL' hc' hsteady
    ((C 0).isFraming (hC 0 m0) hf₀) ((C 1).isFraming (hC 1 m1) hf₁)
  have hnode : ∀ i : Fin N, uniformNode N i.succ.castSucc ∈ uniformPart N i.castSucc ∧
      uniformNode N i.succ.castSucc ∈ uniformPart N i.succ := fun i =>
    ⟨⟨(uniformNode_spec N).2.2.1.monotone (by simp [Fin.le_def]), le_of_eq rfl⟩,
      ⟨le_rfl, (uniformNode_spec N).2.2.1.monotone (Fin.castSucc_le_succ _)⟩⟩
  have h0 : (0 : ℝ) ∈ uniformPart N 0 := by
    refine ⟨le_of_eq ?_, ((uniformNode_spec N).2.2.2 _).1⟩
    simp [uniformNode]
  have h1 : (1 : ℝ) ∈ uniformPart N (Fin.last N) := by
    refine ⟨((uniformNode_spec N).2.2.2 _).2, le_of_eq ?_⟩
    rw [Fin.succ_last]
    exact (uniformNode_spec N).2.1.symm
  rwa [(C 0).relSign_transport (hC 0 m0) hf₀ (hg 0 0 h0).1,
    (C 1).relSign_transport (hC 1 m1) (hg _ 1 h1).1 hf₁, Finset.prod_congr rfl fun i _ =>
      (C _).relSign_transport (hC _ ((uniformNode_spec N).2.2.2 _))
        (hg i.castSucc _ (hnode i).1).1 (hg i.succ _ (hnode i).2).1] at key

end FloerTheory.RectangleSigns

end
