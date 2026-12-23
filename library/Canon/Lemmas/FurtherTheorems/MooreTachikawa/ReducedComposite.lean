/-
Composites of correspondences and of Hamiltonian algebras.
-/
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety

/-!
# Composites of correspondences and of Hamiltonian algebras

The composite of correspondences is made of the functions on the product that the middle group
fixes, restricted to the zero locus.  For a reductive group it is therefore the symplectic composite
of their Hamiltonian varieties.

## Main results

* `Supplements.Hamiltonian.isSymplecticComposite_toVariety_iff`: over a reductive group the
  composites of two correspondences are the composites of their Hamiltonian varieties.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsReduction.isReducedComposite`: the same for the
  underlying Hamiltonian algebras.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsReduction.isomorphic_of_isReducedComposite`: the two
  composites are isomorphic.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianAlgebra FurtherNotions.Hamiltonian
open FurtherTheorems.MooreTachikawa FurtherTheorems.MooreTachikawa.Correspondence

variable {G H K : ComplexAlgebraicGroup} {X : Correspondence G H} {Y : Correspondence H K}
  {Z : Correspondence G K} {π : invariants X Y →ₐ[ℂ] Z.carrier}

namespace Supplements.Hamiltonian

/-- The functions that vanish on the zero locus of the moment map. -/
theorem radical_momentIdeal_toAlgebra (X : Correspondence G H) (Y : Correspondence H K) :
    (momentIdeal X.toAlgebra Y.toAlgebra).radical = zeroLocusIdeal X Y :=
  congrArg (fun s ↦ (Ideal.span s).radical) (Set.ext fun _ ↦
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, hη⟩⟩)

/-- The composite of two correspondences is the quotient of the functions on the product that the
middle group fixes by those that vanish on the zero locus, with the scaling of the product. -/
theorem isReduction_iff : IsReduction X Y Z π ↔
    IsSubquotient (outer X.toAlgebra Y.toAlgebra) Z.toAlgebra
      (momentIdeal X.toAlgebra Y.toAlgebra).radical (invariants X Y) π ∧
    ∀ t z, ∃ r : invariants X Y, r.1 = Algebra.TensorProduct.map (X.scaling.act t)
      (Y.scaling.act t) z.1 ∧ π r = Z.scaling.act t (π z) := by
  rw [radical_momentIdeal_toAlgebra, isSubquotient_outer_iff]
  exact ⟨fun h ↦ ⟨⟨fun x ↦ (h.surjective x).imp fun z hz ↦ ⟨z.2, hz⟩, h.eq_zero_iff,
    fun z w _ _ ↦ h.bracket z w, fun _ ↦ h.source_act, fun _ ↦ h.target_act,
      fun _ ↦ h.source_comoment, fun _ ↦ h.target_comoment⟩, h.scaling_act⟩,
    fun ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈⟩ ↦ ⟨fun x ↦ (h₁ x).imp fun _ ↦ And.right, h₂,
      fun z w ↦ h₃ z w z.2 w.2, h₄ (), h₅ (), h₆ (), h₇ (), h₈⟩⟩

/-- Over a reductive group the composites of two correspondences are the composites of their
Hamiltonian varieties. -/
theorem isSymplecticComposite_toVariety_iff (hH : IsReductive ℂ H.functions) :
    X.toVariety.IsSymplecticComposite Y.toVariety Z.toVariety ↔ X.IsComposite Y Z := by
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
  refine (isSymplecticComposite_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ) (S := invariants X Y)
    fun z ↦ Algebra.mem_iInf.trans ⟨fun hz _ ↦ hz, fun hz ↦ hz ()⟩).trans
      (exists_congr fun π ↦ Iff.trans ?_ isReduction_iff.symm)
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h trivial, fun h _ ↦ h⟩

end Supplements.Hamiltonian

namespace FurtherTheorems.MooreTachikawa.Correspondence

/-- Over a reductive group the composite of two correspondences is the composite of their
Hamiltonian algebras through the reduced zero locus. -/
theorem IsReduction.isReducedComposite (hH : IsReductive ℂ H.functions) (h : IsReduction X Y Z π) :
    HamiltonianAlgebra.IsReducedComposite X.toAlgebra Y.toAlgebra Z.toAlgebra :=
  Supplements.Hamiltonian.isSymplecticComposite_underlying
    ((Supplements.Hamiltonian.isSymplecticComposite_toVariety_iff hH).2 ⟨π, h⟩)

/-- Over a reductive group every composite of the Hamiltonian algebras of two correspondences is
isomorphic to that of the composite of the correspondences. -/
theorem IsReduction.isomorphic_of_isReducedComposite (hH : IsReductive ℂ H.functions)
    (h : IsReduction X Y Z π)
    {W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ K)}
    (hW : HamiltonianAlgebra.IsReducedComposite X.toAlgebra Y.toAlgebra W) :
    Z.toAlgebra.Isomorphic W :=
  (h.isReducedComposite hH).isomorphic (GarsideBaxter.MooreTachikawa.isomorphic_refl _)
    (GarsideBaxter.MooreTachikawa.isomorphic_refl _) hW

end FurtherTheorems.MooreTachikawa.Correspondence
