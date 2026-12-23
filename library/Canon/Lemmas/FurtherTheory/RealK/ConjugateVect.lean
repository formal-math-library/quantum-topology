import Canon.AlgebraicTopology.KTheory.Reduced
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The conjugate of a complex vector bundle

Conjugating the scalars gives an additive map on classes of bundles: the error to watch for
wherever a map on complex K-theory is meant to be complex linear on the fibres.
-/

noncomputable section

open Bundle

namespace FurtherTheory.RealK

/-- The total space of a Whitney sum has the topology induced by the two components. -/
theorem sum_isInducing {B : Type} [TopologicalSpace B] (α β : ComplexVectorBundle B) :
    Topology.IsInducing fun p : TotalSpace ℂ (fun x => α.E x × β.E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ α.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ β.E)) :=
  Topology.IsInducing.induced _

/-- The bundle with the same total space and the scalars acting through complex conjugation. -/
def conjugateBundle {B : Type} [TopologicalSpace B] (ξ : ComplexVectorBundle B) :
    ComplexVectorBundle B :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => ConjugateSpace (ξ.E x)) :=
    TopologicalSpace.induced
      (fun p => (⟨p.1, ConjugateSpace.toConj.symm p.2⟩ : TotalSpace ℂ ξ.E)) inferInstance
  have hc : Topology.IsInducing fun p : TotalSpace ℂ (fun x => ConjugateSpace (ξ.E x)) =>
      (⟨p.1, ConjugateSpace.toConj.symm p.2⟩ : TotalSpace ℂ ξ.E) :=
    Topology.IsInducing.induced _
  { E := fun x => ConjugateSpace (ξ.E x)
    continuous_proj := ξ.continuous_proj.comp hc.continuous
    locallyTrivial := fun x => by
      obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
      let b := (Module.finBasis ℂ F).equivFun
      refine ⟨Fin (Module.finrank ℂ F) → ℂ, inferInstance, inferInstance, inferInstance, U,
        fun y =>
          { toFun := fun v => star (b (φ y (ConjugateSpace.toConj.symm v)))
            map_add' := fun v w => by
              show star (b (φ y (ConjugateSpace.toConj.symm v + ConjugateSpace.toConj.symm w))) = _
              rw [map_add, map_add, star_add]
            map_smul' := fun r v => by
              show star (b (φ y (starRingEnd ℂ r • ConjugateSpace.toConj.symm v))) = _
              rw [map_smul, map_smul, star_smul]
              simp },
        fun y =>
          { toFun := fun w => ConjugateSpace.toConj (ψ y (b.symm (star w)))
            map_add' := fun v w => by
              show ψ y (b.symm (star (v + w))) = _
              rw [star_add, map_add, map_add]
              rfl
            map_smul' := fun r v => by
              show ψ y (b.symm (star (r • v))) = starRingEnd ℂ r • ψ y (b.symm (star v))
              rw [star_smul, map_smul, map_smul]
              rfl },
        hU, hx, fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
      · show ψ y (b.symm (star (star (b (φ y _))))) = _
        rw [star_star, LinearEquiv.symm_apply_apply, h₁ y hy]
        rfl
      · show star (b (φ y (ψ y (b.symm (star w))))) = w
        rw [h₂ y hy, LinearEquiv.apply_symm_apply, star_star]
      · refine (ξ.continuous_proj.comp hc.continuous).continuousOn.prodMk ?_
        exact (b.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
          (continuous_snd.comp_continuousOn (c.comp hc.continuous.continuousOn
            fun p hp => hp))).star
      · refine hc.continuousOn_iff.2 (c'.comp (continuous_fst.prodMk
          (b.symm.toLinearMap.continuous_of_finiteDimensional.comp
            continuous_snd.star)).continuousOn fun q hq => ⟨hq.1, Set.mem_univ _⟩) }

/-- The total space of the conjugate has the induced topology. -/
theorem conjugateBundle_isInducing {B : Type} [TopologicalSpace B] (ξ : ComplexVectorBundle B) :
    Topology.IsInducing fun p : TotalSpace ℂ (conjugateBundle ξ).E =>
      (⟨p.1, ConjugateSpace.toConj.symm p.2⟩ : TotalSpace ℂ ξ.E) :=
  Topology.IsInducing.induced _

/-- Conjugation on classes of bundles. -/
def conjugateVect (B : Type) [TopologicalSpace B] : Vect B →+ ComplexKTheory B :=
  AddMonoidHom.mk' (fun v => Algebra.GrothendieckAddGroup.of
    ((Quotient.map conjugateBundle fun ξ η ⟨h, h₁, h₂⟩ =>
    ⟨fun x =>
      { toFun := fun v => ConjugateSpace.toConj (h x (ConjugateSpace.toConj.symm v))
        map_add' := fun v w => map_add (h x) _ _
        map_smul' := fun r v => map_smul (h x) (starRingEnd ℂ r) _
        invFun := fun v => ConjugateSpace.toConj ((h x).symm (ConjugateSpace.toConj.symm v))
        left_inv := fun v => (h x).symm_apply_apply v
        right_inv := fun v => (h x).apply_symm_apply v },
      (conjugateBundle_isInducing η).continuous_iff.2
        (h₁.comp (conjugateBundle_isInducing ξ).continuous),
      (conjugateBundle_isInducing ξ).continuous_iff.2
        (h₂.comp (conjugateBundle_isInducing η).continuous)⟩ : Vect B → Vect B) v))
    fun a b => Quotient.inductionOn₂ a b fun ξ η =>
      (congrArg (fun v : Vect B => Algebra.GrothendieckAddGroup.of v)
        (Quotient.sound (a := conjugateBundle (ξ.whitneySum η))
        (b := (conjugateBundle ξ).whitneySum (conjugateBundle η))
      ⟨fun x =>
        { toFun := fun v => (ConjugateSpace.toConj (ConjugateSpace.toConj.symm v).1,
            ConjugateSpace.toConj (ConjugateSpace.toConj.symm v).2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun v => ConjugateSpace.toConj
            (ConjugateSpace.toConj.symm v.1, ConjugateSpace.toConj.symm v.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl },
        (sum_isInducing _ _).continuous_iff.2 (Continuous.prodMk
          ((conjugateBundle_isInducing ξ).continuous_iff.2 (continuous_fst.comp
            ((sum_isInducing ξ η).continuous.comp
              (conjugateBundle_isInducing _).continuous)))
          ((conjugateBundle_isInducing η).continuous_iff.2 (continuous_snd.comp
            ((sum_isInducing ξ η).continuous.comp
              (conjugateBundle_isInducing _).continuous)))),
        (conjugateBundle_isInducing _).continuous_iff.2
          ((sum_isInducing ξ η).continuous_iff.2 (Continuous.prodMk
            ((conjugateBundle_isInducing ξ).continuous.comp (continuous_fst.comp
              (sum_isInducing _ _).continuous))
            ((conjugateBundle_isInducing η).continuous.comp (continuous_snd.comp
              (sum_isInducing _ _).continuous))))⟩ :
        Vect.mk (conjugateBundle (ξ.whitneySum η)) =
          Vect.mk ((conjugateBundle ξ).whitneySum (conjugateBundle η)))).trans
        (map_add Algebra.GrothendieckAddGroup.of (Vect.mk (conjugateBundle ξ))
          (Vect.mk (conjugateBundle η)))

end FurtherTheory.RealK

end
