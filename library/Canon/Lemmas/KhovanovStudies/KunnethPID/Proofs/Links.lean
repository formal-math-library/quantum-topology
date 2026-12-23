/-
The Künneth theorem over a principal ideal domain for separated links.
-/
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.KhovanovStudies.KunnethPID.SplitMul
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Degrees
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.LinkTheory
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.SplitPicturesExist

/-!
# The Künneth theorem for separated links over a principal ideal domain

A product of classes of separated links that is the product of diagrams side by side in split
pictures is injective on the tensor product over a principal ideal domain and bijective when the
homology of one link is flat; so are, in every homological degree `c`, the products of degrees
`a` and `c - a`.

## Main results

* `KhovanovStudies.KunnethPID.injective_lift_linkProduct`,
  `surjective_lift_linkProduct`: **the Künneth theorem.**
* `KhovanovStudies.KunnethPID.injective_toModule_linkProduct`,
  `surjective_toModule_linkProduct`: the same, degree by degree.
-/

open Knot FoamCat GlFoam Lasagna.GlTwo FloerLinks FurtherProofs.LasagnaAlgebra
open KhovanovStudies.LasagnaKuenneth (injective_toModule_of_addsDegrees
  surjective_toModule_of_addsDegrees)
open KhovanovStudies.RingMachine (column component part_le_ker_component)
open FurtherProofs.SplitProduct (splitMul)
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace KhovanovStudies.KunnethPID

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- The homology of a link is the direct sum of its homological degrees. -/
theorem isInternal_column {n : ℕ} (L : Link (𝓡 3) R3 n) :
    DirectSum.IsInternal fun h : ℤ => column (N := N) (k := k) L h := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun h => Submodule.disjoint_def.2 fun x hx hx' =>
    DirectSum.ext_component k fun p => ?_, eq_top_iff.2 fun x hx => ?_⟩
  · refine Eq.trans ?_ (map_zero (component (N := N) (k := k) L p)).symm
    show component L p x = 0
    have key : ∀ i, p.1 ≠ i →
        column (N := N) (k := k) L i ≤ LinearMap.ker (component L p) := fun i hi =>
      iSup_le fun q => part_le_ker_component L fun e => hi (congrArg Prod.fst e).symm
    by_cases hp : p.1 = h
    · exact (iSup₂_le fun i hi => key i fun e => hi (e.symm.trans hp) :
        (⨆ (i) (_ : i ≠ h), column (N := N) (k := k) L i) ≤ _) hx'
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

include hone hD in
/-- Flat columns give flat homology of every diagram of the link. -/
theorem flat_khR_of_column {n : ℕ} {L : Link (𝓡 3) R3 n}
    (hflat : ∀ a, Module.Flat k (column (N := N) (k := k) L a)) (P : LinkPicture L) :
    Module.Flat k (KhR N k P.target.diagram) :=
  haveI := hflat
  haveI : Module.Flat k (LinkKhR N k L) := Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun h : ℤ => column (N := N) (k := k) L h)
      (isInternal_column L)).symm
  Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (LinkKhR.eval P) (Ball.eval_bijective hone hD P)).symm

variable [IsDomain k] [IsPrincipalIdealRing k] {L K : SpaceLink} (h : IsSeparated L K)
  (M : LinkKhR N k L.2 →ₗ[k] LinkKhR N k K.2 →ₗ[k] LinkKhR N k (L.join K h).2)
  (heval : ∀ {a b : ℝ}, a ≤ b → ∀ (σ : SplitPictures h a b) (x : LinkKhR N k L.2)
    (y : LinkKhR N k K.2), LinkKhR.eval σ.whole (M x y) =
      splitMul N k σ.isBeside.sideBySide (LinkKhR.eval σ.left x) (LinkKhR.eval σ.right y))

include hone hD heval

/-- **The product of separated links is injective.** -/
theorem injective_lift_linkProduct : Function.Injective (TensorProduct.lift M) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨σ⟩ := exists_splitPictures h le_rfl hl hr
  have e : LinkKhR.eval σ.whole ∘ₗ TensorProduct.lift M =
      TensorProduct.lift (splitMul N k σ.isBeside.sideBySide) ∘ₗ
        TensorProduct.map (LinkKhR.eval σ.left) (LinkKhR.eval σ.right) :=
    TensorProduct.ext' fun x y => heval le_rfl σ x y
  have hb := (injective_lift_splitMul (D := σ.left.target.diagram) (D' := σ.right.target.diagram)
      (D'' := σ.whole.target.diagram) N k σ.isBeside.sideBySide σ.left.target.uncoloured
      σ.right.target.uncoloured σ.whole.target.uncoloured).comp
    (TensorProduct.map_bijective (Ball.eval_bijective hone hD σ.left)
      (Ball.eval_bijective hone hD σ.right)).1
  rw [← LinearMap.coe_comp, ← e, LinearMap.coe_comp] at hb
  exact hb.of_comp

/-- **It is surjective when the homology of one of the two links is flat.** -/
theorem surjective_lift_linkProduct
    (hflat : (∀ a, Module.Flat k (column (N := N) (k := k) L.2 a)) ∨
      ∀ a, Module.Flat k (column (N := N) (k := k) K.2 a)) :
    Function.Surjective (TensorProduct.lift M) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨σ⟩ := exists_splitPictures h le_rfl hl hr
  have e : LinkKhR.eval σ.whole ∘ₗ TensorProduct.lift M =
      TensorProduct.lift (splitMul N k σ.isBeside.sideBySide) ∘ₗ
        TensorProduct.map (LinkKhR.eval σ.left) (LinkKhR.eval σ.right) :=
    TensorProduct.ext' fun x y => heval le_rfl σ x y
  have hb := (bijective_lift_splitMul_of_flat (D := σ.left.target.diagram)
      (D' := σ.right.target.diagram) (D'' := σ.whole.target.diagram) N k σ.isBeside.sideBySide
      σ.left.target.uncoloured σ.right.target.uncoloured σ.whole.target.uncoloured
      (hflat.imp (flat_khR_of_column hone hD · σ.left)
        (flat_khR_of_column hone hD · σ.right))).comp
    (TensorProduct.map_bijective (Ball.eval_bijective hone hD σ.left)
      (Ball.eval_bijective hone hD σ.right))
  rw [← LinearMap.coe_comp, ← e, LinearMap.coe_comp] at hb
  exact ((Function.Bijective.of_comp_iff' (Ball.eval_bijective hone hD σ.whole) _).1 hb).2

variable (c : ℤ) {W : Type} [AddCommGroup W] [Module k W]
  (ι : W →ₗ[k] LinkKhR N k (L.join K h).2)
  (g : ∀ a, ↥(column (N := N) (k := k) L.2 a) →ₗ[k]
    ↥(column (N := N) (k := k) K.2 (c - a)) →ₗ[k] W)
  (hg : ∀ a x y, ι (g a x y) = M x.1 y.1)

include hg

/-- **The products of one total degree are injective.** -/
theorem injective_toModule_linkProduct :
    Function.Injective (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a)) :=
  injective_toModule_of_addsDegrees (isInternal_column L.2) (isInternal_column K.2) M
    (injective_lift_linkProduct hone hD h M heval) c ι g hg

/-- **They give all of their degree when one of the two links has flat homology.** -/
theorem surjective_toModule_linkProduct (hι : Function.Injective ι)
    (hιc : LinearMap.range ι = column (L.join K h).2 c)
    (hadd : ∀ a b, ∀ x ∈ column L.2 a, ∀ y ∈ column K.2 b,
      M x y ∈ column (L.join K h).2 (a + b))
    (hflat : (∀ a, Module.Flat k (column (N := N) (k := k) L.2 a)) ∨
      ∀ a, Module.Flat k (column (N := N) (k := k) K.2 a)) :
    Function.Surjective (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a)) :=
  surjective_toModule_of_addsDegrees (isInternal_column L.2) (isInternal_column K.2)
    (isInternal_column (L.join K h).2) M (surjective_lift_linkProduct hone hD h M heval hflat)
    hadd c ι hι hιc g hg

end KhovanovStudies.KunnethPID
