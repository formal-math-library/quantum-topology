/-
Excision from descent along disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.DiscLike
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.OpenCoverColimit
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DiskVertex

/-!
# Excision from descent along disks

At a collar-gluing with pieces and collar in a class of manifolds, the preimages of the disc-like
open subsets of `[-1, 1]` are open subsets in the class, closed under intersections, and every
finite set of points of the manifold lies in one of them.  So a symmetric monoidal functor whose
values have descent along disks sends their cocone to a colimit cocone: it satisfies ⊗-excision.

## Main results

* `FurtherTheory.GluedHomology.isExcisive_of_hasDiskDescent`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits TopologicalSpace
open FactorizationHomology InfinityCat

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {f : C(M, ℝ)} (hf : IsCollarGluing n f)

/-- The open subset in the class over a disc-like subset. -/
abbrev preimageOpen (t : CollarSets P f) : MemberOpens M :=
  ⟨CollarSets.preimage hf t, t.down.2.2⟩

/-- The diagram of preimages of the disc-like subsets among the open subsets of `M`. -/
abbrev preimageDiagram : CollarSets P f ⥤ OpensOver M where
  obj t := (preimageOpen hf t).toOver
  map a := homOfLE (toOver_le (CollarSets.preimage_mono hf (leOfHom a)))

/-- The cylinder of the diagram of preimages below `M` is the nerve of the cocone of
inclusions. -/
theorem coneChain_preimageDiagram :
    ((CollarSets.nerveIso P f).hom ▷ Δ[1] ≫
        SSet.coneChain (preimageDiagram hf) (⊤ : OpensOver M) (fun _ ↦ le_top)) ≫ opensChains M =
      InfinityCat.nerveCocone (preimageCocone P f) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨U, t⟩ ↦ ?_
  let τ := fun i ↦ (SSet.stdSimplex.objEquiv t).toOrderHom i
  let a : DiscLikeIndex P f → Fin 2 → OpensOver M := fun V j ↦
    if j = 0 then (preimageDiagram hf).obj ((CollarSets.ofIndex P f).obj V) else ⊤
  let T := transformationFunctor (preimageCocone P f).ι
  have hobj : ∀ V j, (opensFunctor M).obj (a V j) = T.obj (j, V) := fun V j ↦ by
    fin_cases j <;> rfl
  have hmap : ∀ {V V' : DiscLikeIndex P f} (g : V ⟶ V') {j j'}
      (hj : j ⟶ j') (h : a V j ⟶ a V' j'),
      (opensFunctor M).map h ≍ T.map ((hj, g) : (j, V) ⟶ (j', V')) := by
    intro V V' g j j' hj h
    fin_cases j <;> fin_cases j'
    · exact heq_of_eq (Category.id_comp ((preimageFunctor P f).map g)).symm
    · exact heq_of_eq (Category.comp_id ((preimageCocone P f).ι.app V)).symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom hj) (by decide)
    · exact heq_of_eq (Eq.trans ((opensFunctor M).map_id (⊤ : OpensOver M))
        (Category.id_comp (𝟙 (preimageCocone P f).pt)).symm)
  exact CategoryTheory.Functor.hext (fun i ↦ hobj (U.obj i) (τ i)) fun i i' φ ↦
    hmap (U.map φ) (homOfLE ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ)))
      (homOfLE (SSet.ite_le_ite ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ))
        ((preimageDiagram hf).map ((CollarSets.ofIndex P f).map (U.map φ))).le le_top))

/-- **Excision from descent.**  A symmetric monoidal functor on the manifolds of a class whose
values have descent along disks at every manifold satisfies ⊗-excision. -/
theorem isExcisive_of_hasDiskDescent {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V} (hF : IsSymMonFunctor (MfldOp.proj P) q F)
    (hdesc : ∀ M : Mfld P, HasDiskDescent (underlyingMap F hF.1) M) : IsExcisive P q F := by
  refine ⟨hF, fun M f hgl h₁ h₂ h₀ ↦ ?_⟩
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  let G := opensValues (underlyingMap F hF.1) M
  refine ⟨(CollarSets.nerveIso P f).hom ▷ Δ[1] ≫
    SSet.coneChain (preimageDiagram hgl) (⊤ : OpensOver M) (fun _ ↦ le_top) ≫ G,
    G.app _ (SSet.elementVertex (⊤ : OpensOver M)), ?_, ?_⟩
  · rw [← coneChain_preimageDiagram hgl]
    simp only [G, opensValues, Category.assoc, underlyingMap_ι]
    rw [← Category.assoc (opensMap M), opensMap_ι, Category.assoc]
  · exact isColimitCocone_iff_isColimitCylinder.2
      ((Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff _).2
        ((hdesc M).isColimitCylinder_cover (T := CollarSets P f) (preimageOpen hgl)
          (fun a ↦ CollarSets.preimage_mono hgl (leOfHom a)) ⊤ (fun _ ↦ le_top)
          (fun _ hS _ ↦ CollarSets.exists_subset_preimage hgl h₁ h₂ h₀ hS)
          fun _ _ hV ↦ CollarSets.isWeakEquivalence_above hgl h₁ h₂ h₀ hV))

end FurtherTheory.GluedHomology

end
