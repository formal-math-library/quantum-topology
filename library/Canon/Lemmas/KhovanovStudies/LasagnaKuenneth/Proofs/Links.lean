/-
The Künneth theorem for the homology of separated links.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Degrees
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Homology
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.MirrorProduct

/-!
# The Künneth theorem for separated links

Over a field the product of the classes of two separated links makes the homology of their union
the tensor product of theirs, and in every homological degree `c` the products of degrees `a` and
`c - a` give the classes of that degree.

## Main results

* `KhovanovStudies.LasagnaKuenneth.bijective_lift_sideMul`: **the Künneth theorem.**
* `KhovanovStudies.LasagnaKuenneth.bijective_toModule_sideMul`: the same, degree by degree.
-/

open Knot FoamCat GlFoam Lasagna.GlTwo FloerLinks FurtherProofs.LasagnaAlgebra
open FurtherProofs.SplitProduct (splitMul)
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace KhovanovStudies.LasagnaKuenneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] {L K : SpaceLink}

/-- The homology of a link is the direct sum of its homological degrees. -/
theorem isInternal_column {n : ℕ} (L : Link (𝓡 3) R3 n) :
    DirectSum.IsInternal fun h : ℤ => Ball.column (N := N) (k := k) L h := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun h => Submodule.disjoint_def.2 fun x hx hx' =>
    DirectSum.ext_component k fun p => ?_, eq_top_iff.2 fun x hx => ?_⟩
  · refine Eq.trans ?_ (map_zero (Ball.component (N := N) (k := k) L p)).symm
    show Ball.component L p x = 0
    have key : ∀ i, p.1 ≠ i →
        Ball.column (N := N) (k := k) L i ≤ LinearMap.ker (Ball.component L p) := fun i hi =>
      iSup_le fun q => Ball.part_le_ker_component L fun e => hi (congrArg Prod.fst e).symm
    by_cases hp : p.1 = h
    · exact (iSup₂_le fun i hi => key i fun e => hi (e.symm.trans hp) :
        (⨆ (i) (_ : i ≠ h), Ball.column (N := N) (k := k) L i) ≤ _) hx'
    · exact key h hp hx
  · clear hx
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | of p v =>
      rw [← DirectSum.lof_eq_of k]
      exact Submodule.mem_iSup_of_mem p.1
        (Submodule.mem_iSup_of_mem p.2 (LinearMap.mem_range_self _ v))

variable (hone : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)
  (hμ : IsMovieNatural (diagramMul N k)) (hM : Ball.HasLinkMaps N k) (h : IsSeparated L K)

include hμ hM in
/-- **The Künneth theorem for separated links.** -/
theorem bijective_lift_sideMul :
    Function.Bijective (TensorProduct.lift (sideMul hone hD h)) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨σ⟩ := exists_splitPictures h le_rfl hl hr
  have e : LinkKhR.eval σ.whole ∘ₗ TensorProduct.lift (sideMul hone hD h) =
      TensorProduct.lift (splitMul N k σ.isBeside.sideBySide) ∘ₗ
        TensorProduct.map (LinkKhR.eval σ.left) (LinkKhR.eval σ.right) :=
    TensorProduct.ext' fun x y => eval_sideMul hone hD hμ hM h le_rfl σ x y
  have hb := (bijective_lift_splitMul (D := σ.left.target.diagram) (D' := σ.right.target.diagram)
      (D'' := σ.whole.target.diagram) N (K := k) σ.isBeside.sideBySide σ.left.target.uncoloured
      σ.right.target.uncoloured σ.whole.target.uncoloured).comp
    (TensorProduct.map_bijective (Ball.eval_bijective hone hD σ.left)
      (Ball.eval_bijective hone hD σ.right))
  rw [← LinearMap.coe_comp, ← e, LinearMap.coe_comp] at hb
  exact (Function.Bijective.of_comp_iff' (Ball.eval_bijective hone hD σ.whole) _).1 hb

include hμ hM in
/-- **The Künneth theorem, degree by degree**, for a product read through an embedding `ι` of its
target onto the classes of degree `c`. -/
theorem bijective_toModule_sideMul (c : ℤ) {W : Type} [AddCommGroup W] [Module k W]
    (ι : W →ₗ[k] LinkKhR N k (L.join K h).2) (hι : Function.Injective ι)
    (hιc : LinearMap.range ι = Ball.column (L.join K h).2 c)
    (g : ∀ a, ↥(Ball.column (N := N) (k := k) L.2 a) →ₗ[k]
      ↥(Ball.column (N := N) (k := k) K.2 (c - a)) →ₗ[k] W)
    (hg : ∀ a x y, ι (g a x y) = sideMul hone hD h x.1 y.1) :
    Function.Bijective (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a)) :=
  bijective_toModule_of_addsDegrees (isInternal_column L.2) (isInternal_column K.2)
    (isInternal_column (L.join K h).2) (sideMul hone hD h)
    (bijective_lift_sideMul hone hD hμ hM h)
    (fun _ _ _ hx _ hy => LasagnaAlgebra.sideMul_mem_column hone hD hM hμ h hx hy) c ι hι hιc g hg

end KhovanovStudies.LasagnaKuenneth
