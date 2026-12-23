/-
The coefficient sum of affine chains of points is the official augmentation.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.Augmentation
import Canon.Lemmas.Port.Topology.SingularHomology.SmallChains

/-!
# The augmentation of affine chains

`Port.affineAugmentation n` adds up the coefficients of a formal chain of points of the standard
simplex `Δⁿ`.  Such a chain is read as a singular `0`-chain by `Port.realizeAffine n 0`.  The
official augmentation of singular chains is `TopCat.singularAugmentation`.

## Main results

* `Published2.Links.SingularHomology.realizeAffine_zero_bijective`: the formal chains of points of
  `Δⁿ` are all its singular `0`-chains.
* `Published2.Links.SingularHomology.singularAugmentation_realizeAffine`: on them
  `Port.affineAugmentation n` is the official augmentation with integral coefficients.
-/

open Finsupp Port

namespace Published2.Links.SingularHomology

variable (n : ℕ)

/-- A singular `0`-simplex is the affine simplex on its one point. -/
theorem affineSimplex_const (σ : SingularSimplex (ClosedSimplex n) 0) :
    affineSimplex (fun _ => σ (simplexVertex 0)) = σ :=
  ContinuousMap.ext fun t => by
    rw [Subsingleton.elim t (simplexVertex 0), affineSimplex_vertex]

/-- Formal chains of points of the standard simplex are the same as its singular `0`-chains. -/
theorem realizeAffine_zero_bijective : Function.Bijective (realizeAffine n 0) := by
  let g : singularChains (ClosedSimplex n) 0 →+ AffineChains n 0 :=
    evalChain fun σ => single (fun _ => σ (simplexVertex 0)) 1
  have hg : ∀ v, g (SingularSimplex.toChain (affineSimplex v)) = single v 1 := fun v => by
    refine (evalChain_toChain _ _).trans (congrArg (single · (1 : ℤ)) (funext fun i => ?_))
    rw [affineSimplex_vertex, Fin.fin_one_eq_zero i]
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun c => ?_, fun c => ?_⟩
  · induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single v a => rw [realizeAffine_single, map_zsmul, hg, smul_single_one]
  · refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (realizeAffine n 0).toAddMonoidHom.comp g) (g := AddMonoidHom.id _) fun σ => ?_) c
    refine (congrArg (realizeAffine n 0) (evalChain_toChain _ σ)).trans ?_
    rw [realizeAffine_single, affineSimplex_const, one_smul]
    rfl

/-- The sum of the coefficients is kept when a formal chain is read as a singular chain. -/
theorem chainAugmentation_realizeAffine (c : AffineChains n 0) :
    chainAugmentation (ClosedSimplex n) (realizeAffine n 0 c) = affineAugmentation n c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single v a => simp [affineAugmentation]

/-- **The augmentations agree**: for every formal chain of points of `Δⁿ`, the sum of its
coefficients is the official augmentation of the singular `0`-chain that it stands for. -/
theorem singularAugmentation_realizeAffine (c : AffineChains n 0) :
    (TopCat.singularAugmentation ℤ (TopCat.of (ClosedSimplex n))).hom (realizeAffine n 0 c) =
      affineAugmentation n c :=
  (DFunLike.congr_fun (chainAugmentation_eq (ClosedSimplex n)) _).symm.trans
    (chainAugmentation_realizeAffine n c)

end Published2.Links.SingularHomology
