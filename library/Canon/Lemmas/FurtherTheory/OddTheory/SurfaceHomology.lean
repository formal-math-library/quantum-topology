/-
The homology groups of a closed oriented surface have no torsion.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.TotalHomology
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology.Basic

/-!
# The homology of closed oriented surfaces

The integral homology groups of a closed oriented surface, connected or not, have no torsion, and
they vanish above degree two.

## Main results

* `FurtherTheory.OddTheory.isAddTorsionFree_of_connectedComponent`: torsion is seen on components.
* `FurtherTheory.OddTheory.isTorsionFree_homologyGroup`: no torsion on a closed oriented surface.
* `FurtherTheory.OddTheory.subsingleton_homologyGroup_three`: no homology of degree three.
-/

open AlgebraicTopology BordismB CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.OddTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism induces isomorphisms of homology groups. -/
def homologyEquiv (n : ℕ) (e : X ≃ₜ Y) : HomologyGroup n X ≃+ HomologyGroup n Y :=
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n e).toAddEquiv

/-- Torsion-free homology is carried by homeomorphisms. -/
theorem isAddTorsionFree_of_homeomorph (n : ℕ) (e : X ≃ₜ Y)
    [IsAddTorsionFree (HomologyGroup n Y)] : IsAddTorsionFree (HomologyGroup n X) :=
  Function.Injective.isAddTorsionFree (homologyEquiv n e).toAddMonoidHom
    (homologyEquiv n e).injective

/-- In a locally connected space whose components have no torsion in their homology of degree `n`
there is none. -/
theorem isAddTorsionFree_of_connectedComponent [LocallyConnectedSpace X] (n : ℕ)
    (h : ∀ x : X, IsAddTorsionFree (HomologyGroup n (connectedComponent x))) :
    IsAddTorsionFree (HomologyGroup n X) := by
  classical
  let W : ConnectedComponents X → Set X := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hW : ∀ x : X, W x = connectedComponent x := fun x => connectedComponents_preimage_singleton
  have hopen : ∀ c, IsOpen (W c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hW x ▸ isOpen_connectedComponent
  have hbij := bijective_toModule_homologyMap_iUnion ℤ W
    (fun c d hcd => Set.disjoint_left.2 fun x hx hx' => hcd (hx.symm.trans hx'))
    (fun c => ⟨W c, hopen c, inter_eq_left.2 (subset_iUnion W c)⟩) n
  have hfree : ∀ c, IsAddTorsionFree ((singularChainComplexB ℤ (W c)).homology n) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have := h x
    exact isAddTorsionFree_of_homeomorph n (Homeomorph.setCongr (hW x))
  have hsum : IsAddTorsionFree (HomologyGroup n ↥(⋃ c, W c)) := ⟨fun k hk y y' hy => by
    obtain ⟨d, rfl⟩ := hbij.2 y
    obtain ⟨d', rfl⟩ := hbij.2 y'
    refine congrArg _ (DFunLike.ext _ _ fun c => nsmul_right_injective hk ?_)
    have h1 := hbij.1 ((map_nsmul _ k d).trans (hy.trans (map_nsmul _ k d').symm))
    exact DFunLike.congr_fun h1 c⟩
  have huniv : ⋃ c, W c = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, rfl⟩
  exact isAddTorsionFree_of_homeomorph n
    ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr huniv.symm))

/-- The homology of degree zero of a path-connected space has no torsion. -/
theorem isAddTorsionFree_homologyGroup_zero [PathConnectedSpace X] :
    IsAddTorsionFree (HomologyGroup 0 X) := by
  have : PathConnectedSpace (TopCat.of X) := ‹_›
  let e := (asIso (TopCat.singularHomology₀ε (TopCat.of X)
    (ModuleCat.of ℤ (ULift.{0} ℤ)))).toLinearEquiv.trans ULift.moduleEquiv
  exact Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective

/-- The homology of a closed manifold of dimension two vanishes above that dimension. -/
theorem subsingleton_homologyGroup_of_lt (S : ClosedOrientedManifold 2) {n : ℕ} (hn : 2 < n) :
    Subsingleton (HomologyGroup n S.carrier) := by
  have hv := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
    (Manifold.exists_chart_halfSpace (d := 1) (M := S.carrier)) isCompact_univ).1 n hn
  have hempty : IsEmpty ↥((univ : Set S.carrier)ᶜ) := by rw [compl_univ]; infer_instance
  have hbij := relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ ((univ : Set S.carrier)ᶜ)) n
  have : Subsingleton (HomologyGroup n (univ : Set S.carrier)) :=
    ⟨fun a b => hbij.1 ((hv _).trans (hv _).symm)⟩
  exact (homologyEquiv n (Homeomorph.Set.univ S.carrier)).symm.toEquiv.subsingleton

/-- The homology of degree two of a closed surface has no torsion: a class is determined by its
images in the local groups, which are infinite cyclic. -/
theorem isAddTorsionFree_homologyGroup_two (S : ClosedOrientedManifold 2) :
    IsAddTorsionFree (HomologyGroup 2 S.carrier) := by
  choose μ hμ using fun y : S.carrier =>
    homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
      (chartAt (EuclideanSpace ℝ (Fin 2)) y) (mem_chart_source _ y) finrank_euclideanSpace_fin
  let e (y : S.carrier) : homologyAlong ℤ ({y} : Set S.carrier) 2 ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (μ y)) (hμ y)).symm
  let f (y : S.carrier) : (singularChainComplexB ℤ (univ : Set S.carrier)).homology 2 →ₗ[ℤ]
      homologyAlong ℤ ({y} : Set S.carrier) 2 :=
    (relativeHomology.fromAbsolute ℤ (univ : Set S.carrier) {y}ᶜ (subset_univ _) 2).hom
  let F : (singularChainComplexB ℤ (univ : Set S.carrier)).homology 2 →ₗ[ℤ] S.carrier → ℤ :=
    LinearMap.pi fun y => (e y).toLinearMap ∘ₗ f y
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun z hz =>
    eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero ℤ
      (Manifold.exists_chart_halfSpace (d := 1)) z fun y =>
        (e y).injective ((congrFun hz y).trans (map_zero (e y)).symm)
  have : IsAddTorsionFree (HomologyGroup 2 (univ : Set S.carrier)) :=
    Function.Injective.isAddTorsionFree F.toAddMonoidHom hF
  exact isAddTorsionFree_of_homeomorph 2 (Homeomorph.Set.univ S.carrier).symm

/-- **The homology of a closed oriented surface has no torsion.** -/
theorem isTorsionFree_homologyGroup (S : ClosedOrientedManifold 2) (n : ℕ) :
    Module.IsTorsionFree ℤ (HomologyGroup n S.carrier) := by
  rw [Module.isTorsionFree_int_iff_isAddTorsionFree]
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  match n with
  | 0 =>
    refine isAddTorsionFree_of_connectedComponent 0 fun x => ?_
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent S x
    have := hg.pathConnectedSpace
    exact isAddTorsionFree_homologyGroup_zero
  | 1 =>
    refine isAddTorsionFree_of_connectedComponent 1 fun x => ?_
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent S x
    have := hg.pathConnectedSpace
    let y : connectedComponent x := ⟨x, mem_connectedComponent⟩
    obtain ⟨e⟩ := hg.nonempty_addEquiv_abelianization_of_closed y
    let e' : HomologyGroup 1 (connectedComponent x) ≃+ (Fin (2 * g) → ℤ) :=
      (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
        y).symm.trans e
    exact Function.Injective.isAddTorsionFree e'.toAddMonoidHom e'.injective
  | 2 => exact isAddTorsionFree_homologyGroup_two S
  | k + 3 =>
    have := subsingleton_homologyGroup_of_lt S (n := k + 3) (by omega)
    infer_instance

/-- **The homology of a closed oriented surface vanishes in degree three.** -/
theorem subsingleton_homologyGroup_three (S : ClosedOrientedManifold 2) :
    Subsingleton (HomologyGroup 3 S.carrier) :=
  subsingleton_homologyGroup_of_lt S (by decide)

end FurtherTheory.OddTheory

end
