import Canon.Lemmas.FactorizationHomology.SurfaceDisksOver
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components.Excision
import Canon.Lemmas.InfinityCat.OperadicNerveKanTypes

/-!
# The functor of a commutative monoid is determined by disks

Finitely many points of a manifold lie in an embedded disjoint union of disks.  So for a commutative
monoid `A` the sets `π₀ D →₀ A`, for the disjoint unions of disks `D` embedded in a manifold `M`,
have the set `π₀ M →₀ A` for colimit: the functor of `A` is a left Kan extension of its restriction
to disks.

## Main results

* `FurtherTheory.GluedHomology.isLeftKanExtendedAt_ofMonoid`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat Topology FactorizationHomology Set

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{0} n}

variable (A : Type) [AddCommMonoid A]

/-- **The functor of a commutative monoid is a left Kan extension from disks.** -/
theorem isLeftKanExtendedAt_ofMonoid (M : Mfld P) :
    IsLeftKanExtendedAt TypeProd.proj (MfldOp.proj P) (DiskOp P) (ofMonoid P A) (mfldVertex M) := by
  have hmem : ∀ N : Mfld P, N.IsDiskUnion → MfldOp.pt N ∈ (DiskOp P).obj (op ⦋0⦌) := fun N hN =>
    (vertex_mem_fullSubcomplex_iff _).2 fun _ => hN
  refine OperadicNerve.isLeftKanExtendedAt_of_existsUnique_desc
    (fun _ _ => Mfld.injective_forget_map) TypeProd.proj TypeProd.underlyingIso
    (ofMonoid P A) (ofMonoid_comp_proj P A) (Mfld.components P ⋙ finsuppFunctor A) (DiskOp P)
    (fun x h₁ h₀ => edge_mem_fullSubcomplex x ((vertex_mem_fullSubcomplex_iff _).1 h₁)
      ((vertex_mem_fullSubcomplex_iff _).1 h₀))
    (mfldVertex M) rfl
    ((ofMonoid_app_pt A M).trans
      (congrArg (fun φ : nerve Type ⟶ nerve TypeProd =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (ConnectedComponents M →₀ A)))
        TypeProd.underlyingIso_hom_ι.symm))
    (fun g => ofMonoid_app_edge A g) fun b γ hγ => ?_
  let ι := Σ D : {D : Mfld P // MfldOp.pt D ∈ (DiskOp P).obj (op ⦋0⦌)}, D.1 ⟶ M
  have hφ : ∀ i : ι, IsOpenEmbedding i.2.1 := fun i => i.2.isOpenEmbedding
  obtain ⟨F, hF, huniq⟩ := existsUnique_components_desc (A := A) hφ
    (fun i => Mfld.exists_isPreconnected_mem_nhds i.1.1)
    (fun S hS => by
      obtain ⟨D, κ, hD, hκ, -⟩ := M.exists_isDiskUnion_range_subset isOpen_univ hS (subset_univ _)
      exact ⟨⟨⟨D, hmem D hD⟩, κ⟩, hκ⟩)
    (fun i => γ i.1.1 i.1.2 i.2) (fun i j S hS hi hj => by
      obtain ⟨D, κ, hD, hκ, hr⟩ := M.exists_isDiskUnion_range_subset
        ((hφ i).isOpen_range.inter (hφ j).isOpen_range) hS (subset_inter hi hj)
      obtain ⟨f, rfl⟩ := Mfld.exists_comp_eq_of_range_subset i.2 κ (hr.trans inter_subset_left)
      obtain ⟨g, hg⟩ := Mfld.exists_comp_eq_of_range_subset j.2 _ (hr.trans inter_subset_right)
      exact ⟨⟨⟨D, hmem D hD⟩, f ≫ i.2⟩, f.1, g.1, hκ, fun x => rfl,
        fun x => congrArg (fun h => h.1 x) hg, fun c => (hγ D i.1.1 f i.2 _ _ c).symm,
        fun c => (hγ D j.1.1 g j.2 (hmem D hD) _ c).symm.trans (by rw [hg])⟩)
  exact ⟨F, fun D hD g c => hF ⟨⟨D, hD⟩, g⟩ c, fun F' hF' => huniq F' fun i => hF' i.1.1 i.1.2 i.2⟩

end FurtherTheory.GluedHomology
