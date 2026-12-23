import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitWitness
import Canon.Lemmas.ComplementaryLemmas.InftyCat.Composition
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherFusion.Ribbon.HoCatProduct

/-!
# The endomorphisms of an identity arrow commute

In a 2-fold Segal space the 2-morphisms from an identity arrow to itself can be composed in two
directions.  So composition of them is commutative, by the argument of Eckmann and Hilton.

## Main results

* `HigherCat.comp_comm_of_sections`: the argument, for functors.
* `HigherCat.comp_comm_idHom`: the endomorphisms of an identity arrow commute.
* `HigherCat.comp_comm_iteratedLooping_base`: so do those of an iterated identity arrow.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

/-- **The argument of Eckmann and Hilton.**  Let `K` be a functor to `M` from a category whose
morphisms are determined by their images under `P` and `Q`.  If `K` has two sections that agree at
`u`, and the endomorphisms of `u` have trivial images under the first one and `P`, and under the
second one and `Q`, then they commute. -/
theorem comp_comm_of_sections {C M : Type*} [Category* C] [Category* M] {P Q K : C ⥤ M}
    [(P.prod' Q).Faithful] {L R : M ⥤ C} (hL : L ⋙ K = 𝟭 M) (hR : R ⋙ K = 𝟭 M) {u : M}
    (e : L.obj u = R.obj u) (hP : ∀ f : u ⟶ u, P.map (L.map f) = 𝟙 _)
    (hQ : ∀ f : u ⟶ u, Q.map (R.map f) = 𝟙 _) (f g : u ⟶ u) : f ≫ g = g ≫ f := by
  have h : L.map f ≫ eqToHom e ≫ R.map g ≫ eqToHom e.symm =
      (eqToHom e ≫ R.map g ≫ eqToHom e.symm) ≫ L.map f :=
    (P.prod' Q).map_injective (Prod.ext (by simp [hP]) (by simp [hQ, eqToHom_map]))
  have h' := congrArg K.map h
  have hf := Functor.congr_hom hL f
  have hg := Functor.congr_hom hR g
  simp only [Functor.comp_map, Functor.id_map] at hf hg
  simp only [Functor.map_comp, eqToHom_map, hf, hg, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi] at h'
  rwa [← Category.assoc, ← Category.assoc, cancel_mono] at h'

open NUpleSimplicialSpace BraidedDualizability.ThreeCells

/-- The degenerate composition witnesses of an identity arrow agree. -/
theorem objMap_leftUnitWitness_idHom {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    objMap (leftUnitWitness X x x) (X.idHom x) = objMap (rightUnitWitness X x x) (X.idHom x) := by
  unfold idHom leftUnitWitness rightUnitWitness
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans
    (.trans (congrArg _ ?_) (SSet.yonedaEquiv_comp (hoPullback.lift _) _))
  dsimp only [hoPullbackFunctor.map]
  erw [hoPullback.lift_map, hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app]
    exact congrArg (fun t => (X.objPoint x).app _ ≫ t.app _)
      (X.curry.σ_comp_σ (le_refl (0 : Fin 1)))
  · rfl

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X) (x : X.Obj)

include hX

/-- Objects with a path to `x` have at most one morphism between them. -/
theorem subsingleton_hom_pathsTo (a b : hoCat (pathsTo X x)) : Subsingleton (a ⟶ b) := by
  have hU := isNFoldSegal_pathsTo hX x
  have k := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hU
  have s := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.isSegalSpace_zeroSlice hU
  have h := isEquivalence_prod'_hoCat_map k k k (𝟙 _) (𝟙 _)
    (fun K => isWeakEquivalence_lift_id_pathsTo x K) s s s
  rw [hoCat.map_id] at h
  refine ⟨fun f g => ?_⟩
  obtain ⟨c, hc⟩ := ((𝟭 _).prod' (𝟭 _)).map_surjective (X := a) (Y := b) (Prod.mkHom f g)
  exact (congrArg Prod.fst hc).symm.trans (congrArg Prod.snd hc)

/-- **The endomorphisms of an identity arrow commute.** -/
theorem comp_comm_idHom (f g : hoCat.mk (X := X.homSpace x x) (X.idHom x) ⟶ hoCat.mk (X.idHom x)) :
    f ≫ g = g ≫ f := by
  have hH := hX.homSpace x x
  have hC := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.compSpace hX x x x
  have kH := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hH
  have kC := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hC
  have sH := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.isSegalSpace_zeroSlice hH
  have sC := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.isSegalSpace_zeroSlice hC
  have := isEquivalence_prod'_hoCat_map kC kH kH (X.compFirst x x x) (X.compSecond x x x)
    (ComplementaryLemmas.isWeakEquivalence_compEdges hX x x x) sC sH sH
  have key {S : hoCat (X.homSpace x x) ⥤ hoCat (X.homSpace x x)}
      (s : X.homSpace x x ⟶ pathsTo X x) (hS : S = hoCat.map (s ≫ pathArrow X x))
      {u : hoCat (X.homSpace x x)} (f : u ⟶ u) : S.map f = 𝟙 _ := by
    subst hS
    have := subsingleton_hom_pathsTo hX x ((hoCat.map s).obj u) ((hoCat.map s).obj u)
    rw [hoCat.map_comp]
    exact (congrArg (hoCat.map (pathArrow X x)).map (Subsingleton.elim _ (𝟙 _))).trans
      ((hoCat.map (pathArrow X x)).map_id _)
  refine comp_comm_of_sections (P := hoCat.map (X.compFirst x x x))
    (Q := hoCat.map (X.compSecond x x x)) (K := hoCat.map (X.compComposite x x x))
    (L := hoCat.map (leftUnitWitness X x x)) (R := hoCat.map (rightUnitWitness X x x)) ?_ ?_ ?_
    (fun f => key (S := hoCat.map (leftUnitWitness X x x) ⋙ hoCat.map (X.compFirst x x x))
      (startPath X x x) ?_ f)
    (fun f => key (S := hoCat.map (rightUnitWitness X x x) ⋙ hoCat.map (X.compSecond x x x))
      (endPath X x x) ?_ f) f g
  · rw [← hoCat.map_comp, leftUnitWitness_composite, hoCat.map_id]
  · rw [← hoCat.map_comp, rightUnitWitness_composite, hoCat.map_id]
  · exact congrArg hoCat.mk (objMap_leftUnitWitness_idHom X x)
  · rw [← hoCat.map_comp, leftUnitWitness_first]
  · rw [← hoCat.map_comp, rightUnitWitness_second]

omit hX x in
/-- **The endomorphisms of an iterated identity arrow commute.** -/
theorem comp_comm_iteratedLooping_base :
    ∀ (k : ℕ) {X : NUpleSimplicialSpace.{u} (1 + (k + 1))} (_ : IsNFoldSegal X) (x : X.Obj)
      (f g : hoCat.mk (iteratedLooping.base (k + 1) X x) ⟶
        hoCat.mk (iteratedLooping.base (k + 1) X x)), f ≫ g = g ≫ f
  | 0, _, hX, x, f, g => comp_comm_idHom hX x f g
  | k + 1, _, hX, x, f, g => comp_comm_iteratedLooping_base k (hX.homSpace x x) _ f g

end HigherCat

end
