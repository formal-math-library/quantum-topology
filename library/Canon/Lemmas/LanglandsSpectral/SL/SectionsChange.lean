import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Restriction of sections along enlargements

Let `N` be a family over `S`, `W₀` a target over `B` under `π : S ⟶ B`, and `s`, `t` two maps to
`S` with the same composite to `B`, `s` with unique lifts from the first vertex, together with a
map of the family at `s` into the one at `t`.  Sections of the target at `t` then restrict to
sections at `s`.  For the finite subsets of a curve, `s ⊆ t` an enlargement and `N` the graphs,
this is restriction from the formal neighbourhood of the larger subset to that of the smaller one.
It keeps sections defined on all of `N₀` and is trivial along a trivial enlargement.

## Main definitions and results

* `LanglandsSpectral.mappingFibration.change`: restriction.
* `LanglandsSpectral.mappingFibration.section_change`: it is trivial on trivial enlargements.
* `LanglandsSpectral.mappingFibration.comap_change`: it keeps restrictions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction
open InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral.mappingFibration

variable {S S' B : SSet.{u}} {π : S ⟶ B} {W₀ : Over B} {N : Over S} {s t : S' ⟶ S}
  (hs : IsDiscreteLeftFibration s) (hπ : s ≫ π = t ≫ π)
  (j : pullback N.hom s ⟶ N.left) (hj : j ≫ N.hom = pullback.snd _ _ ≫ t)

section Triples

variable {K : SSet.{u}} (σ : K ⟶ S')

/-- The arrow at `S'` of a triple at `s`. -/
def changeArrow : arrowTriples (σ ≫ s) N.hom ⟶ (ihom (Δ[1] : SSet.{u})).obj S' :=
  pullback.lift (triplePoint _ _ ≫ σ) (tripleArrow _ _)
    ((Category.assoc _ _ _).trans (triplePoint_comp (σ ≫ s) N.hom)) ≫ hs.arrowsLift

theorem changeArrow_source :
    changeArrow hs σ ≫ arrowSource S' = triplePoint (σ ≫ s) N.hom ≫ σ := by
  rw [changeArrow, Category.assoc, hs.arrowsLift_source, pullback.lift_fst]

theorem changeArrow_map : changeArrow hs σ ≫ (ihom (Δ[1] : SSet.{u})).map s =
    tripleArrow (σ ≫ s) N.hom := by
  rw [changeArrow, Category.assoc, hs.arrowsLift_map, pullback.lift_snd]

theorem changeArrow_target :
    tripleEnd (σ ≫ s) N.hom ≫ N.hom = (changeArrow hs σ ≫ arrowTarget S') ≫ s := by
  rw [Category.assoc, ← map_arrowTarget, ← Category.assoc, changeArrow_map]
  exact (tripleArrow_comp (σ ≫ s) N.hom).symm

/-- The triples at `s` as triples at `t`. -/
def changeTriples : arrowTriples (σ ≫ s) N.hom ⟶ arrowTriples (σ ≫ t) N.hom :=
  triplesLift _ _ (triplePoint _ _) (changeArrow hs σ ≫ (ihom (Δ[1] : SSet.{u})).map t)
    (pullback.lift (tripleEnd _ _) (changeArrow hs σ ≫ arrowTarget S')
      (changeArrow_target hs σ) ≫ j)
    (by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (changeArrow hs σ ≫ ·) (map_arrowSource t).symm)
      rw [← Category.assoc, ← Category.assoc, changeArrow_source])
    (by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (changeArrow hs σ ≫ ·) (map_arrowTarget t)).trans ?_
      rw [Category.assoc, hj, pullback.lift_snd_assoc, Category.assoc])

/-- The change of triples is natural. -/
theorem arrowTriplesMap_changeTriples {K' : SSet.{u}} {σ' : K' ⟶ S'} (k : K' ⟶ K)
    (hk : k ≫ σ = σ') :
    arrowTriplesMap k (show k ≫ σ ≫ s = σ' ≫ s by rw [← hk, Category.assoc]) N.hom ≫
        changeTriples hs j hj σ =
      changeTriples hs j hj σ' ≫
        arrowTriplesMap k (show k ≫ σ ≫ t = σ' ≫ t by rw [← hk, Category.assoc]) N.hom := by
  have ha : arrowTriplesMap k (show k ≫ σ ≫ s = σ' ≫ s by rw [← hk, Category.assoc]) N.hom ≫
      changeArrow hs σ = changeArrow hs σ' := by
    refine hs.arrows_hom_ext ?_ ?_
    · rw [Category.assoc, changeArrow_source, changeArrow_source, ← Category.assoc,
        arrowTriplesMap_point, Category.assoc, hk]
    · rw [Category.assoc, changeArrow_map, changeArrow_map, arrowTriplesMap_arrow]
  refine triples_ext ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplesLift_point _ _ _ _ _ _ _)).trans
      (arrowTriplesMap_point _ _ _))).trans (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ k) (triplesLift_point _ _ _ _ _ _ _))))).symm)
  · rw [Category.assoc, changeTriples, triplesLift_arrow, ← Category.assoc, ha, Category.assoc,
      arrowTriplesMap_arrow, changeTriples, triplesLift_arrow]
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplesLift_end _ _ _ _ _ _ _)).trans
      (Category.assoc _ _ _).symm)).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (arrowTriplesMap_end _ _ _)).trans
          (triplesLift_end _ _ _ _ _ _ _))).symm))
    refine congrArg (· ≫ j) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, arrowTriplesMap_end]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ha]

end Triples

/-- The sections at `t`, over `S` by `s`. -/
abbrev changeSource : Over S :=
  Over.mk (pullback.snd (mappingFibration N ((Over.pullback π).obj W₀)).hom t ≫ s)

include hπ in
/-- The values at `t` lie over those at `s`. -/
theorem changeTriples_adjunctMap {K : SSet.{u}} (σ : K ⟶ S')
    (f : Over.mk (σ ≫ t) ⟶ mappingFibration N ((Over.pullback π).obj W₀)) :
    (changeTriples hs j hj σ ≫ (adjunctMap f ≫ pullback.fst W₀.hom π :)) ≫ W₀.hom =
      arrowTriples.hom (σ ≫ s) N.hom ≫ π := by
  simp only [Category.assoc]
  rw [pullback.condition]
  rw [← Category.assoc (adjunctMap f) _ π]
  refine (congrArg (fun m => changeTriples hs j hj σ ≫ m ≫ π) (adjunctMap_hom f)).trans ?_
  have h : changeTriples hs j hj σ ≫ tripleEnd (σ ≫ t) N.hom ≫ N.hom ≫ π =
      tripleEnd (σ ≫ s) N.hom ≫ N.hom ≫ π := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ N.hom ≫ π) (triplesLift_end _ _ _ _ _ _ _)).trans ?_)
    rw [Category.assoc, reassoc_of% hj, pullback.lift_snd_assoc, ← hπ]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π)
      (changeArrow_target hs σ).symm)).trans (Category.assoc _ _ _)
  exact ((congrArg (changeTriples hs j hj σ ≫ ·) (Category.assoc _ _ _)).trans h).trans
    (Category.assoc _ _ _).symm

/-- Restriction of sections at `t` to sections at `s`. -/
def change : changeSource (π := π) (W₀ := W₀) (N := N) (s := s) (t := t) ⟶
    mappingFibration N ((Over.pullback π).obj W₀) :=
  ofAdjunct (Over.homMk
    (pullback.lift
      (changeTriples hs j hj _ ≫ (adjunctMap (Over.homMk (pullback.fst _ _) pullback.condition :
          Over.mk (pullback.snd (mappingFibration N ((Over.pullback π).obj W₀)).hom t ≫ t) ⟶
            mappingFibration N ((Over.pullback π).obj W₀)) ≫ pullback.fst W₀.hom π :))
      (arrowTriples.hom _ N.hom) (changeTriples_adjunctMap hs hπ j hj _ _))
    (pullback.lift_snd _ _ _))

/-- The values of restricted sections. -/
theorem adjunctMap_comp_change {K : SSet.{u}} (σ : K ⟶ S')
    (f : Over.mk (σ ≫ t) ⟶ mappingFibration N ((Over.pullback π).obj W₀))
    (k : Over.mk (σ ≫ s) ⟶ changeSource (π := π) (W₀ := W₀) (N := N) (s := s) (t := t))
    (h₁ : k.left ≫ pullback.fst _ _ = f.left) (h₂ : k.left ≫ pullback.snd _ _ = σ) :
    (adjunctMap (k ≫ change hs hπ j hj) ≫ pullback.fst W₀.hom π :) =
      changeTriples hs j hj σ ≫ (adjunctMap f ≫ pullback.fst W₀.hom π :) := by
  let f₀ : Over.mk (pullback.snd (mappingFibration N ((Over.pullback π).obj W₀)).hom t ≫ t) ⟶
      mappingFibration N ((Over.pullback π).obj W₀) :=
    Over.homMk (pullback.fst _ _) pullback.condition
  let k' : Over.mk (σ ≫ t) ⟶ Over.mk (pullback.snd
      (mappingFibration N ((Over.pullback π).obj W₀)).hom t ≫ t) :=
    Over.homMk k.left ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) h₂))
  have hf : f = k' ≫ f₀ := Over.OverMorphism.ext h₁.symm
  rw [hf, adjunctMap_comp, adjunctMap_comp, change, adjunctMap_ofAdjunct]
  simp only [Category.assoc]
  refine (congrArg (arrowTriplesMap k.left (Over.w k) N.hom ≫ ·)
    (pullback.lift_fst _ _ _)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (arrowTriplesMap_changeTriples hs j hj _ k.left h₂))).trans (Category.assoc _ _ _)

/-- **Restriction is trivial along a common section of the two maps.** -/
theorem section_change (e : S ⟶ S') (hes : e ≫ s = 𝟙 S) (het : e ≫ t = 𝟙 S)
    (hje : pullback.lift (𝟙 N.left) (N.hom ≫ e)
      (by rw [Category.assoc, hes, Category.comp_id, Category.id_comp]) ≫ j = 𝟙 _)
    {T : Over S} (f : T ⟶ mappingFibration N ((Over.pullback π).obj W₀)) :
    pullback.lift f.left (T.hom ≫ e)
        (by rw [Category.assoc, het, Category.comp_id]; exact Over.w f) ≫
      (change hs hπ j hj).left = f.left := by
  let σ := T.hom ≫ e
  have hσs : σ ≫ s = T.hom := by rw [Category.assoc, hes, Category.comp_id]
  have hσt : σ ≫ t = T.hom := by rw [Category.assoc, het, Category.comp_id]
  let k : Over.mk (σ ≫ s) ⟶ changeSource (π := π) (W₀ := W₀) (N := N) (s := s) (t := t) :=
    Over.homMk (pullback.lift f.left σ ((Over.w f).trans hσt.symm))
      ((pullback.lift_snd_assoc _ _ _ _))
  let f' : Over.mk (σ ≫ t) ⟶ mappingFibration N ((Over.pullback π).obj W₀) :=
    Over.homMk f.left ((Over.w f).trans hσt.symm)
  let is : T ⟶ Over.mk (σ ≫ s) := Over.homMk (𝟙 _) ((Category.id_comp _).trans hσs)
  let it : T ⟶ Over.mk (σ ≫ t) := Over.homMk (𝟙 _) ((Category.id_comp _).trans hσt)
  have hit : it ≫ f' = f := Over.OverMorphism.ext (Category.id_comp _)
  suffices h : is ≫ k ≫ change hs hπ j hj = it ≫ f' by
    have h' := congrArg CommaMorphism.left h
    rw [hit] at h'
    exact (Category.id_comp _).symm.trans h'
  refine hom_ext_adjunctMap (pullback.hom_ext ?_
    ((adjunctMap_hom _).trans (adjunctMap_hom _).symm))
  refine ((congrArg (· ≫ pullback.fst W₀.hom π) (adjunctMap_comp _ _)).trans
    (Category.assoc _ _ _)).trans (Eq.trans ?_ ((congrArg (· ≫ pullback.fst W₀.hom π)
      (adjunctMap_comp _ _)).trans (Category.assoc _ _ _)).symm)
  refine (congrArg (_ ≫ ·) (adjunctMap_comp_change hs hπ j hj σ f' k
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  have ms : 𝟙 T.left ≫ σ ≫ s = T.hom := (Category.id_comp _).trans hσs
  have mt : 𝟙 T.left ≫ σ ≫ t = T.hom := (Category.id_comp _).trans hσt
  change arrowTriplesMap (𝟙 T.left) ms N.hom ≫ changeTriples hs j hj σ =
    arrowTriplesMap (𝟙 T.left) mt N.hom
  have ha : arrowTriplesMap (𝟙 T.left) ms N.hom ≫ changeArrow hs σ =
      tripleArrow T.hom N.hom ≫ (ihom (Δ[1] : SSet.{u})).map e := by
    refine hs.arrows_hom_ext ?_ ?_
    · rw [Category.assoc, changeArrow_source, ← Category.assoc, arrowTriplesMap_point,
        Category.comp_id]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (tripleArrow T.hom N.hom ≫ ·) (map_arrowSource e))).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e)
        (triplePoint_comp T.hom N.hom)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, changeArrow_map, arrowTriplesMap_arrow, Category.assoc,
        ← Functor.map_comp, hes]
      exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, changeTriples, triplesLift_point, arrowTriplesMap_point,
      arrowTriplesMap_point]
  · rw [Category.assoc, changeTriples, triplesLift_arrow, ← Category.assoc, ha, Category.assoc,
      ← Functor.map_comp, het, arrowTriplesMap_arrow]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  · rw [Category.assoc, changeTriples, triplesLift_end, arrowTriplesMap_end, ← Category.assoc]
    refine Eq.trans ?_ ((congrArg (tripleEnd T.hom N.hom ≫ ·) hje).trans (Category.comp_id _))
    rw [← Category.assoc]
    refine congrArg (· ≫ j) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, arrowTriplesMap_end, Category.assoc,
        pullback.lift_fst, Category.comp_id]
    · refine (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowTarget S') ha)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_arrowTarget e)).trans
            (Category.assoc _ _ _).symm)))).trans ?_
      exact ((congrArg (· ≫ e) (tripleArrow_comp T.hom N.hom)).trans (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm

variable {N₀ : Over B} (g : (Over.map π).obj N ⟶ N₀)

/-- **Restriction keeps restrictions of sections over `N₀`.** -/
theorem comap_change (hjg : j ≫ g.left = pullback.fst _ _ ≫ g.left) {K : SSet.{u}} (σ : K ⟶ S')
    (l : K ⟶ (mappingFibration N₀ W₀).left)
    (hl : l ≫ (mappingFibration N₀ W₀).hom = (σ ≫ t) ≫ π) :
    pullback.lift (pullback.lift l (σ ≫ t) hl ≫ (comap π g W₀).left) σ
        (by rw [Category.assoc]; erw [Over.w (comap π g W₀)]; exact pullback.lift_snd _ _ _) ≫
      (change hs hπ j hj).left =
    pullback.lift l (σ ≫ s) (hl.trans (by rw [Category.assoc, Category.assoc, hπ])) ≫
      (comap π g W₀).left := by
  let τ := (σ ≫ t) ≫ π
  let lτ : Over.mk τ ⟶ mappingFibration N₀ W₀ := Over.homMk l hl
  have hτ : (σ ≫ s) ≫ π = τ := by simp only [τ, Category.assoc, hπ]
  let a : ∀ σ₀ : K ⟶ S, σ₀ ≫ π = τ → (Over.mk σ₀ ⟶
      (Over.pullback π).obj (mappingFibration N₀ W₀)) := fun σ₀ h =>
    Over.homMk (pullback.lift l σ₀ (hl.trans h.symm)) (pullback.lift_snd _ _ _)
  have key : ∀ (σ₀ : K ⟶ S) (h : σ₀ ≫ π = τ),
      (adjunctMap (a σ₀ h ≫ comap π g W₀) ≫ pullback.fst W₀.hom π :) =
        alongTriples π g σ₀ τ h ≫ adjunctMap lτ := by
    intro σ₀ h
    rw [adjunctMap_comap]
    refine (pullback.lift_fst _ _ _).trans ?_
    rw [oldAdjunct]
    suffices e : ∀ (τ' : K ⟶ B) (h' : σ₀ ≫ π = τ') (b : Over.mk τ' ⟶ mappingFibration N₀ W₀),
        b.left = l → alongTriples π g σ₀ (σ₀ ≫ π) rfl ≫ adjunctMap (overOld π (a σ₀ h)) =
          alongTriples π g σ₀ τ' h' ≫ adjunctMap b from e τ h lτ rfl
    rintro _ rfl b hb
    obtain rfl : b = overOld π (a σ₀ h) :=
      Over.OverMorphism.ext (hb.trans (pullback.lift_fst _ _ _).symm)
    rfl
  let k : Over.mk (σ ≫ s) ⟶ changeSource (π := π) (W₀ := W₀) (N := N) (s := s) (t := t) :=
    Over.homMk (pullback.lift ((a (σ ≫ t) rfl ≫ comap π g W₀).left) σ
      (Over.w (a (σ ≫ t) rfl ≫ comap π g W₀))) (pullback.lift_snd_assoc _ _ _ _)
  suffices h : k ≫ change hs hπ j hj = a (σ ≫ s) hτ ≫ comap π g W₀ from
    congrArg CommaMorphism.left h
  refine hom_ext_adjunctMap (pullback.hom_ext ?_
    ((adjunctMap_hom _).trans (adjunctMap_hom _).symm))
  refine (adjunctMap_comp_change hs hπ j hj σ (a (σ ≫ t) rfl ≫ comap π g W₀) k
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans ?_
  rw [key _ rfl, key _ hτ, ← Category.assoc]
  refine congrArg (· ≫ adjunctMap lτ) (triples_ext ?_ ?_ ?_)
  · simp only [alongTriples, triplesAlong, changeTriples, triplesLift, triplePoint, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [alongTriples, triplesAlong, changeTriples, triplesLift, tripleArrow, Category.assoc,
      pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Functor.map_comp, ← hπ, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (changeArrow_map hs σ))
  · simp only [alongTriples, triplesAlong, changeTriples, triplesLift, tripleEnd, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, hjg, pullback.lift_fst_assoc]

end LanglandsSpectral.mappingFibration

end
