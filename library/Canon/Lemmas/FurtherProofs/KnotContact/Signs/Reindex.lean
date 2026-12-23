/-
The unknowns and equations of a problem with one end in another order.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule

/-!
# Another order of unknowns and equations

The order of the added unknowns and equations of a framed problem with one end only matters for its
sign, which changes by the signs of the two permutations.

## Main results

* `KnotContact.EndProblem.IsComparable.reindex`: the problem stays framed.
* `KnotContact.EndProblem.HasSign.reindex`: the sign.
-/

open FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace KnotContact.EndProblem

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {P P' : EndProblem}

/-- **Another order** of the added unknowns and equations of a comparable problem. -/
theorem IsComparable.reindex (hP : P.IsComparable top r) (hF : P'.frame = P.frame)
    (hB : P'.potential = P.potential) (u : Fin P'.unknowns ≃ Fin P.unknowns)
    (q : Fin P'.equations ≃ Fin P.equations) (hu : ∀ j, P'.image j = P.image (u j))
    (hq : ∀ i, P'.form i = P.form (q i)) : P'.IsComparable top r := by
  obtain ⟨ρ, hρ⟩ := hP.image_far
  refine ⟨⟨hF ▸ hP.isOver.1, hF ▸ hP.isOver.2, hB ▸ hP.isOver.3, by rw [hF, hB]; exact hP.isOver.4⟩,
    ?_, by simpa only [IsGauge, hF] using hP.exists_gauge, ρ, fun j => by rw [hu]; exact hρ _⟩
  rw [IsFramed, hF, hB]
  exact isFraming_reindex (U0 := discSectionSpace _ P.frame r) (T0 := discTargetSpace _)
    (f := P'.border) (g := P.border) u q hu (fun ξ i => congrFun (hq i) ξ) (fun _ _ => rfl)
    hP.isFramed

/-- **Another order** of the added unknowns and equations changes the sign by those of the two
permutations. -/
theorem HasSign.reindex (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsComparable top r) {σ : ℤˣ} (h : P.HasSign top r σ) (hF : P'.frame = P.frame)
    (hB : P'.potential = P.potential) (hm : P'.unknowns = P.unknowns)
    (hn : P'.equations = P.equations) (u : Equiv.Perm (Fin P.unknowns))
    (q : Equiv.Perm (Fin P.equations)) (hu : ∀ j, P'.image j = P.image (u (Fin.cast hm j)))
    (hq : ∀ i, P'.form i = P.form (q (Fin.cast hn i))) :
    P'.HasSign top r (Equiv.Perm.sign q * Equiv.Perm.sign u * σ) := by
  have hP' := hP.reindex hF hB ((finCongr hm).trans u) ((finCongr hn).trans q) hu hq
  refine h.of_eq_operator R htop hP.isOver hP.isFramed hP'.isFramed hF hB ?_
  rw [Units.val_mul]
  refine relSign_reindex (U0 := discSectionSpace _ P.frame r) (T0 := discTargetSpace _)
    (f := P'.border) (g := P.border) ⟨fun x y => ?_, fun c x => ?_⟩ hm hn u q hu
    (fun ξ i => congrFun (hq i) ξ) (fun _ _ => rfl) hP.isFramed
  exacts [dbarOperator_add x.2.2.1 y.2.2.1, dbarOperator_smul x.2.2.1 c]

end KnotContact.EndProblem

end
