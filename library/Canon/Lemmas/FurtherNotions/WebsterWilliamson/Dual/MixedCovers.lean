import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions

/-!
# The weights of a Weil sheaf are local

If the restrictions of a Weil sheaf to the open substacks of a finite cover are mixed, then so is
the sheaf.

## Main results

* `RefinedNotions.hasPointwiseWeights_of_openCover`: the weights of a sheaf on an open cover.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson WebsterWilliamson

namespace RefinedNotions

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V : WeilSystem S F O}
  {A : Set ℤ}

/-- The restriction to the closed complement of an open substack `U` keeps the weights on an open
substack `T`. -/
theorem hasPointwiseWeights_restriction_cokernel (U : OpenPart S) {T : OpenPart S}
    (h : HasPointwiseWeights ((Weil.restriction F T O).obj V) A) :
    HasPointwiseWeights ((Weil.restriction F T O).obj
      ((cokernel (Adjunction.ofIsRightAdjoint (Weil.restriction F U O)).counit).obj V)) A := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F T O)
  let adjU := Adjunction.ofIsRightAdjoint (Weil.restriction F U O)
  let G := cokernel adjU.counit
  obtain ⟨_, _⟩ : PreservesFiniteLimits G ∧ PreservesFiniteColimits G :=
    exact_cokernel_counit adjU (.ofIsLeftAdjoint (Weil.restriction F U O))
  have hG {V : WeilSystem S F O} {u : ℤ} (h : HasStalkWeights V {u}) :
      HasStalkWeights (G.obj V) {u} := fun P n f hn α hα ↦ by
    by_cases hP : P.point ∈ U.1 F
    · exact absurd hα (not_withEigenvalue_frobeniusStalk f (isZero_memberStalk_closed hP V))
    · let π := (cokernel.π adjU.counit).app V
      have := isIso_systemStalk_map f π (isIso_memberStalk_cokernel_π hP V)
      exact h P n f hn α (((withEigenvalue α).prop_iff_of_iso
        ((mapEndomorphism lim).mapIso (asIso ((systemStalk f).map π)))).2 hα)
  have := comp_preservesFiniteLimits G (Weil.restriction F T O)
  have := comp_preservesFiniteColimits G (Weil.restriction F T O)
  let C := (cokernel adj.counit).obj V
  let π : C ⟶ G.obj C := (cokernel.π adjU.counit).app C
  have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp _ _)
  have hC : IsZero ((Weil.restriction F T O).obj (G.obj C)) :=
    IsZero.of_epi ((Weil.restriction F T O).map π) (kernel_cokernel_counit adj V)
  have : IsIso ((G ⋙ Weil.restriction F T O).map (adj.counit.app V)) :=
    ((shortExact_counit adj V).map_of_exact (G ⋙ Weil.restriction F T O)).isIso_f_iff.2 hC
  exact (((hasPointwiseWeights_leftAdjoint_iff.2 h).map G hG).map (Weil.restriction F T O)
    (·.restriction T)).of_iso (asIso ((G ⋙ Weil.restriction F T O).map (adj.counit.app V))).symm

/-- If the restrictions of a Weil sheaf to finitely many open substacks are mixed with weights in
`A`, and the sheaf has no stalks outside these substacks, then it is mixed with weights in `A`. -/
theorem hasPointwiseWeights_of_openCover (hA : A.Nonempty) (L : List (OpenPart S))
    (h : ∀ U ∈ L, HasPointwiseWeights ((Weil.restriction F U O).obj V) A)
    (hV : ∀ P : GeometricPoint S F, (∀ U ∈ L, P.point ∉ U.1 F) → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj V)) : HasPointwiseWeights V A := by
  induction L generalizing V with
  | nil =>
    obtain ⟨u, hu⟩ := hA
    exact HasStalkWeights.hasPointwiseWeights (fun P n f _ α hα ↦ absurd hα
      (not_withEigenvalue_frobeniusStalk f (hV P (by simp)))) hu
  | cons U L ih =>
    refine hasPointwiseWeights_of_shortExact
      (shortExact_counit (.ofIsRightAdjoint (Weil.restriction F U O)) V)
        (hasPointwiseWeights_leftAdjoint_iff.2 (h U (List.mem_cons_self ..)))
          (ih (fun T hT ↦ hasPointwiseWeights_restriction_cokernel U
            (h T (List.mem_cons_of_mem _ hT))) fun P hP m ↦ ?_)
    by_cases hU : P.point ∈ U.1 F
    · exact isZero_memberStalk_closed hU V m
    · let π := (cokernel.π (Adjunction.ofIsRightAdjoint (Weil.restriction F U O)).counit).app V
      have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp _ _)
      refine (hV P (fun T hT ↦ ?_) m).of_epi ((memberStalk P.toPoint m).map π)
      obtain rfl | hT := List.mem_cons.1 hT
      · exact hU
      · exact hP T hT

end RefinedNotions
