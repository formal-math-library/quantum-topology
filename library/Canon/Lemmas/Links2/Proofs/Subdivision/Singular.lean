/-
Barycentric subdivision of singular chains: the operators of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Lemmas.Links2.Proofs.Subdivision.AffineChains
import Canon.Lemmas.Links2.Proofs.Subdivision.Degenerate
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# Barycentric subdivision of singular chains: the proofs and the official notions

The singular chains of the proofs are the official ones with integral coefficients
(`Published2.Links.SingularHomology.intEquiv`).  Under this isomorphism the singular chains of
affine chains, barycentric subdivision and the chains of small simplices agree.

The homotopies from the identity to the subdivision are not the same: that of the proofs vanishes on
points, the official one does not.  They differ by degenerate simplices.

## Main results

* `Published2.Links.Subdivision.intEquiv_realizeAffine`, `intEquiv_subdivideChain` and
  `intEquiv_mem_smallChains_iff`: what agrees.
* `Published2.Links.Subdivision.exists_chainHomotopy_zero_ne`: the homotopies are different.
* `Published2.Links.Subdivision.subdivisionHomotopy_sub_chainHomotopy_mem`: they differ by
  degenerate simplices.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Finsupp Published2.Links.SingularHomology

namespace Published2.Links.Subdivision

variable {X : Type} [TopologicalSpace X] {n k : ℕ}

/-- The singular chain of an affine chain along a singular simplex is that of the linear chain. -/
theorem intEquiv_pushChain_realizeAffine (σ : Canon.SingularSimplex X n)
    (c : Canon.AffineChains n k) :
    intEquiv X k (Canon.pushChain σ k (Canon.realizeAffine n k c)) =
      LinearChain.pushforward ℤ (convex_stdSimplex ℝ _) σ k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← smul_single_one w a, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      LinearChain.pushforward_single, Canon.realizeAffine_single, one_smul, Canon.pushChain_toChain,
      intEquiv_toChain]
    rfl

/-- The **singular chain of an affine chain** is that of the same linear chain, for the identity of
the standard simplex. -/
theorem intEquiv_realizeAffine (c : Canon.AffineChains n k) :
    intEquiv _ k (Canon.realizeAffine n k c) =
      LinearChain.pushforward ℤ (convex_stdSimplex ℝ _) (ContinuousMap.id _) k c := by
  rw [← intEquiv_pushChain_realizeAffine, Canon.pushChain_id]

/-- The **barycentric subdivisions** of singular chains agree, for every space and every chain. -/
theorem intEquiv_subdivideChain (c : Canon.singularChains X k) :
    intEquiv X k (Canon.subdivideChain X k c) =
      SingularChain.subdivision ℤ X k (intEquiv X k c) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (intEquiv X k).toAddMonoidHom.comp (Canon.subdivideChain X k))
    (g := (SingularChain.subdivision ℤ X k).toAddMonoidHom.comp (intEquiv X k).toAddMonoidHom)
    fun σ => ?_) c
  change intEquiv X k (Canon.subdivideChain X k σ.toChain) =
    SingularChain.subdivision ℤ X k (intEquiv X k σ.toChain)
  rw [Canon.subdivideChain_toChain, intEquiv_pushChain_realizeAffine, intEquiv_toChain,
    AffineChains.subdivideAffine_eq]
  exact ((SingularChain.subdivision_single ℤ _).trans (by rw [Equiv.apply_symm_apply]; rfl)).symm

/-- **Small chains**: for every family `U` of subsets, a chain is small in the proofs if and only if
the official chain is. -/
theorem intEquiv_mem_smallChains_iff {ι : Type*} (U : ι → Set X) (c : Canon.singularChains X k) :
    intEquiv X k c ∈ SingularChain.smallChains ℤ U k ↔ c ∈ Canon.smallChains U k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [SingularChain.smallChains, supported_eq_span_single] at h
    rw [← (intEquiv X k).symm_apply_apply c]
    refine Submodule.span_induction (p := fun x _ => (intEquiv X k).symm x ∈ Canon.smallChains U k)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨σ, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).symm.surjective s
      replace hs := Set.exists_range_iff.1 hs
      rw [Equiv.apply_symm_apply] at hs
      exact ((intEquiv X k).symm_apply_eq.2 (intEquiv_toChain σ).symm).symm ▸
        Canon.toChain_mem_chainsOf hs
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro a x _ hx
      have h1 := int_smul_eq_zsmul (ModuleCat.isModule _) a x
      exact ((congrArg _ h1).trans (map_zsmul (intEquiv X k).symm a x)).symm ▸ zsmul_mem hx a
  · refine Canon.chainsOf_le (H := (SingularChain.smallChains ℤ U k).toAddSubgroup.comap
      (intEquiv X k).toAddMonoidHom) (fun σ hσ => ?_) h
    change intEquiv X k σ.toChain ∈ SingularChain.smallChains ℤ U k
    rw [intEquiv_toChain]
    refine single_mem_supported ℤ 1 (Set.exists_range_iff.2 ?_)
    rwa [Equiv.apply_symm_apply]

/-- The **homotopies to the subdivision** are different in dimension zero, for every nonempty space:
that of the proofs vanishes, the official one sends a point to the constant edge there. -/
theorem exists_chainHomotopy_zero_ne (X : Type) [TopologicalSpace X] [Nonempty X] :
    ∃ c, intEquiv X 1 (Canon.chainHomotopy X 0 c) ≠
      SingularChain.subdivisionHomotopy ℤ X 0 (intEquiv X 0 c) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let σ : Canon.SingularSimplex X 0 := ContinuousMap.const _ x
  refine ⟨σ.toChain, fun h => ?_⟩
  have h1 := (intEquiv_pushChain_realizeAffine σ _).symm.trans
    ((congrArg _ (Canon.chainHomotopy_toChain σ)).symm.trans h)
  rw [intEquiv_toChain] at h1
  have h2 := h1.trans (SingularChain.subdivisionHomotopy_single ℤ _)
  rw [LinearChain.identity, LinearChain.subdivisionHomotopy, linearCombination_single, one_smul,
    LinearChain.cone_single, LinearChain.pushforward_single, Canon.subdivisionHomotopy,
    LinearMap.zero_apply, map_zero] at h2
  exact one_ne_zero (single_eq_zero.1 h2.symm)

/-- In all dimensions the **homotopies to the subdivision** agree up to degenerate simplices: for
every singular chain the difference of the two values is a sum of degenerate simplices. -/
theorem subdivisionHomotopy_sub_chainHomotopy_mem (c : Canon.singularChains X k) :
    (SingularChain.subdivisionHomotopy ℤ X k (intEquiv X k c) -
        intEquiv X (k + 1) (Canon.chainHomotopy X k c) :
      (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℤ) ∈
      supported ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).degenerate (k + 1)) := by
  let D : Submodule ℤ (OverChains X ℤ (k + 1)) :=
    supported ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).degenerate (k + 1))
  let f : Canon.singularChains X k →+ OverChains X ℤ (k + 1) :=
    (SingularChain.subdivisionHomotopy ℤ X k).toAddMonoidHom.comp (intEquiv X k).toAddMonoidHom -
      (intEquiv X (k + 1)).toAddMonoidHom.comp (Canon.chainHomotopy X k)
  have h : c ∈ Canon.chainsOf fun _ => True := by
    rw [Canon.chainsOf_true]
    exact AddSubgroup.mem_top c
  refine Canon.chainsOf_le (H := D.toAddSubgroup.comap f) (fun σ _ => ?_) h
  have h1 : SingularChain.subdivisionHomotopy ℤ X k (intEquiv X k σ.toChain) =
      LinearChain.pushforward ℤ (convex_stdSimplex ℝ _) σ (k + 1)
        (LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) k (LinearChain.identity k)) := by
    rw [intEquiv_toChain]
    exact (SingularChain.subdivisionHomotopy_single ℤ _).trans (by rw [Equiv.apply_symm_apply])
  have h2 : intEquiv X (k + 1) (Canon.chainHomotopy X k σ.toChain) =
      LinearChain.pushforward ℤ (convex_stdSimplex ℝ _) σ (k + 1)
        (Canon.subdivisionHomotopy k k (LinearChain.identity k)) := by
    rw [Canon.chainHomotopy_toChain, intEquiv_pushChain_realizeAffine]
    rfl
  change SingularChain.subdivisionHomotopy ℤ X k (intEquiv X k σ.toChain) -
    intEquiv X (k + 1) (Canon.chainHomotopy X k σ.toChain) ∈ D
  rw [h1, h2, ← map_sub]
  refine pushforward_mem_degenerate _ _ (homotopy_sub_mem _ rfl (fun k w => ?_) _)
  rw [Canon.subdivisionHomotopy, linearCombination_single, one_smul, AffineChains.affineCone_eq,
    AffineChains.tupleBarycenter_eq, AffineChains.subdivideAffine_eq,
    AffineChains.affineBoundary_eq]

end Published2.Links.Subdivision
