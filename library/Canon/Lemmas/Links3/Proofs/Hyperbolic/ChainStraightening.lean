import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Canon.Lemmas.Links3.Proofs.Hyperbolic.StraightSimplices
import Canon.Lemmas.Links3.Proofs.Topology.KuhnTriangulation
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Descent
import Canon.Published3.Hyperbolic.ChainStraightening

/-!
# The straightening of singular chains of a hyperbolic 3-manifold

The proof of the proportionality of the Gromov norm and the volume straightens the singular chains
of the upper half-space and of the complete hyperbolic 3-manifolds that it covers. The official
straightening belongs to a universal covering by the hyperboloid. The identification of the two
models of hyperbolic 3-space carries the one to the other.

## Main definition

* `Published3.Links.ChainStraightening.uniformization`: the universal covering by the hyperboloid.

## Main results

* `Published3.Links.ChainStraightening.straightenChain_push`: chains of hyperbolic 3-space.
* `Published3.Links.ChainStraightening.straightenChain_chainEquiv`: chains of a manifold.
-/

open CategoryTheory Hyperbolic Manifold3.Straighten SingularSubdivision
open Published3.Links.StraightSimplices (toSheet sheetMap lorentzForm_eq_lorentz)
open Published3.Links.Kuhn (chainEquiv)

noncomputable section

namespace Published3.Links.ChainStraightening

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The chain of a singular simplex. -/
theorem chainEquiv_single (σ : C(Splx n, X)) (a : ℤ) : chainEquiv X n (Finsupp.single σ a) =
    (Finsupp.single (((TopCat.of X).toSSetObjEquiv (.op (.mk n))).symm σ) a :
      (TopCat.toSSet.obj (TopCat.of X)).obj (.op (.mk n)) →₀ ℤ) :=
  Finsupp.domLCongr_single _ _ _

/-- **Straightening of the chains of hyperbolic 3-space.** The official straightening of the image
of a chain in a manifold covered by the hyperboloid is the image of the straightened chain. For the
identity of the hyperboloid this is the straightening of the chains of hyperbolic 3-space. -/
theorem straightenChain_push (U : Hyperboloid.Uniformization 3 (TopCat.of X))
    (c : SChain Hyperbolic.UpperHalfSpace n) :
    ((Published3.Hyperbolic.straightenChain U ℤ).f n).hom
        (chainEquiv X n (push (U.cover.comp sheetMap) n c)) =
      chainEquiv X n (push (U.cover.comp sheetMap) n (straightenChain n c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ a =>
    rw [straightenChain_single, push_single, push_single, chainEquiv_single, chainEquiv_single]
    refine Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · a) ?_)
    refine ((TopCat.of X).toSSetObjEquiv _).eq_symm_apply.2 ?_
    refine (Published3.Hyperbolic.straightenSimplex_eq_of_lift U
      (τ := ((TopCat.of X).toSSetObjEquiv _).symm ((U.cover.comp sheetMap).comp σ))
      (σ := sheetMap.comp σ) fun _ => rfl).trans ?_
    exact congrArg U.cover.comp (StraightSimplices.toSheet_comp_straighten σ).symm

variable (S : CompleteStructure X)

/-- The universal covering of a complete hyperbolic 3-manifold by the hyperboloid. -/
def uniformization : Hyperboloid.Uniformization 3 (TopCat.of X) where
  cover := (projMap S).comp toSheet.symm
  isCoveringMap := S.proj_isCoveringMap.comp_homeomorph toSheet.symm
  surjective := S.proj_surj.comp toSheet.symm.surjective
  exists_deck x y h := by
    obtain ⟨g, hg, hxy⟩ := S.proj_eq_iff_exists_mem.1 h
    refine ⟨LinearMap.toMatrix' (lorentzMap g), fun z => toSheet (g (toSheet.symm z)),
      fun v => ?_, fun z => ?_, ?_, ?_⟩
    · rw [LinearMap.toMatrix'_mulVec]
      simp only [lorentzForm_eq_lorentz]
      exact lorentz_lorentzMap g v v
    · rw [LinearMap.toMatrix'_mulVec]
      exact (lorentzMap_toHyperboloid g (toSheet.symm z)).symm.trans
        (congrArg (lorentzMap g) (congrArg Subtype.val (toSheet.apply_symm_apply z)))
    · exact (congrArg toSheet hxy).trans (toSheet.apply_symm_apply y)
    · funext z
      exact (congrArg S.proj (toSheet.symm_apply_apply _)).trans (S.proj_apply_of_mem hg _)

/-- On the upper half-space this is the covering of the manifold by the half-space. -/
theorem cover_comp_sheetMap : (uniformization S).cover.comp sheetMap = projMap S :=
  ContinuousMap.ext fun p => congrArg S.proj (toSheet.symm_apply_apply p)

/-- **Straightening of the chains of a manifold.** -/
theorem straightenChain_chainEquiv (c : SChain X n) :
    ((Published3.Hyperbolic.straightenChain (uniformization S) ℤ).f n).hom (chainEquiv X n c) =
      chainEquiv X n (straightenBase S n c) := by
  obtain ⟨c, rfl⟩ := exists_push_projMap_eq S c
  rw [straightenBase, descend_push S fun g _ => push_straightenChain g, ← cover_comp_sheetMap]
  exact straightenChain_push _ c

end Published3.Links.ChainStraightening
