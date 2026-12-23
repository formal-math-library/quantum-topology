/-
The involution of a connected semisimple group that twists the gluing of Hamiltonian algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.ChevalleyInvolution
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist

/-!
# The twist of a principal triple

For a principal triple `(e, h, f)` of a connected complex semisimple group there is an involution of
the group whose differential fixes `h`, negates `e` and `f`, and agrees with `-1` on the values of
invariant functions.  As these separate the points of the slice, it is `-1` on the whole slice.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_groupInvolution`: the involution.
* `FurtherTheory.GinzburgKazhdan.exists_groupInvolution_forall`: every Chevalley involution is it up
  to a conjugation.
-/

noncomputable section

open HopfAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- An involution preserves the Killing form. -/
theorem killingForm_lie (θ : GroupInvolution G) (x y : G.LieAlg) :
    killingForm ℂ G.LieAlg x (θ.lie y) = killingForm ℂ G.LieAlg (θ.lie x) y := by
  let E : G.LieAlg ≃ₗ⁅ℂ⁆ G.LieAlg :=
    { θ.lie with
      map_lie' := θ.lie_bracket _ _
      invFun := θ.lie
      left_inv := θ.lie_lie
      right_inv := θ.lie_lie }
  have h := LieAlgebra.killingForm_of_equiv_apply E x (θ.lie y)
  rw [← h]
  exact congrArg (killingForm ℂ G.LieAlg (θ.lie x)) (θ.lie_lie y)

/-- The involution of a principal triple; every involution that is `-1` on a Cartan subalgebra is it
up to a conjugation. -/
theorem exists_groupInvolution_forall [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
    (hehf : ComplexAlgebraicGroup.IsPrincipalSl2Triple e h f) :
    ∃ θ : GroupInvolution G, (∀ θ' : GroupInvolution G,
      (∃ C : LieSubalgebra ℂ G.LieAlg, C.IsCartanSubalgebra ∧ ∀ x ∈ C, θ'.lie x = -x) →
        ∃ u : G.Point, ∀ a, θ'.hom a = pointConjugation u (θ.hom a)) ∧
      θ.lie e = -e ∧ θ.lie h = h ∧ θ.lie f = -f ∧
      (∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
        ∀ x, F (θ.lie x) = F (-x)) ∧
      (∀ x, ⁅f, x⁆ = 0 → θ.lie x = -x) ∧
      ∀ s ∈ ComplexAlgebraicGroup.kostantSlice hehf, ∀ x, s (θ.lie x) = -s x := by
  obtain ⟨ω, s, hω, hc, θ, hθω, hθ, he, hh, hf, hF⟩ :=
    exists_involution_comp_of_isSl2Triple hehf.1 hehf.2
  let Θ : GroupInvolution G := ⟨θ, hθ⟩
  have hlie : ∀ x, Θ.lie x = PointDerivation.map θ x := fun _ ↦ PointDerivation.ext fun _ ↦ rfl
  have hslice : ∀ x, ⁅f, x⁆ = 0 → Θ.lie x = -x := fun x hx ↦ by
    refine neg_eq_iff_eq_neg.1 ((KostantSection.existsUnique_slice hehf.1 hehf.2 (e + x)).unique
      ⟨?_, fun F hF' ↦ ?_⟩ ⟨hx, fun _ _ ↦ rfl⟩)
    · have h0 := Θ.lie_bracket f x
      rw [hx, map_zero, hlie f, hf, neg_lie] at h0
      rw [lie_neg, ← h0]
    · have h0 := hF F hF' (-(e + x))
      rw [← hlie, map_neg, map_add, hlie e, he, neg_neg, neg_add, neg_neg] at h0
      exact h0
  refine ⟨Θ, ?_, (hlie e).trans he, (hlie h).trans hh, (hlie f).trans hf, fun F hF' x ↦ ?_, hslice,
    ?_⟩
  · rintro θ' ⟨C, _, hC⟩
    obtain ⟨m, v, α, hv⟩ := exists_isRootSpanned_of_isCartanSubalgebra C
    obtain ⟨u, hu⟩ := exists_pointConjugation_eq hω θ'.involutive hc ⟨_, m, v, α, hv, fun x hx ↦
      (PointDerivation.ext fun _ ↦ rfl).trans (hC x hx)⟩
    refine ⟨(WithConv.toConv (pointInv (s.comp (ω : G.functions →ₐ[ℂ] G.functions))) *
      WithConv.toConv u).ofConv, fun a ↦ ?_⟩
    have hcomp : (s.comp (ω : G.functions →ₐ[ℂ] G.functions)).comp
        (ω : G.functions →ₐ[ℂ] G.functions) = s := AlgHom.ext fun y ↦ congrArg s (hω y)
    have hθa : θ a = pointConjugation (s.comp (ω : G.functions →ₐ[ℂ] G.functions)) (ω a) := by
      rw [pointConjugation_bialgHom, hcomp, hθω]
      rfl
    rw [hu, show Θ.hom a = θ a from rfl, hθa, ← pointConjugation_pointConjugation,
      pointConjugation_pointInv_pointConjugation]
  · rw [hlie, hF F hF']
  · rintro _ ⟨x, hx, rfl⟩ y
    have hx' : Θ.lie x = -x := by
      have h0 := hslice (x - e) ((ComplexAlgebraicGroup.mem_slodowySlice hehf.1).1 hx)
      rw [map_sub, hlie e, he, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm] at h0
      exact add_left_cancel h0
    rw [killingForm_lie, hx', map_neg, LinearMap.neg_apply]

/-- **The involution of a principal triple.** -/
theorem exists_groupInvolution [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
    (hehf : ComplexAlgebraicGroup.IsPrincipalSl2Triple e h f) :
    ∃ θ : GroupInvolution G, θ.lie e = -e ∧ θ.lie h = h ∧ θ.lie f = -f ∧
      (∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
        ∀ x, F (θ.lie x) = F (-x)) ∧
      (∀ x, ⁅f, x⁆ = 0 → θ.lie x = -x) ∧
      ∀ s ∈ ComplexAlgebraicGroup.kostantSlice hehf, ∀ x, s (θ.lie x) = -s x :=
  let ⟨θ, _, h⟩ := exists_groupInvolution_forall hehf
  ⟨θ, h⟩

end FurtherTheory.GinzburgKazhdan

end
