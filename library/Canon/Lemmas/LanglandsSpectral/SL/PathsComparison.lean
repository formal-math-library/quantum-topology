import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.LanglandsSpectral.SL.PathLifts

/-!
# Paths of maps into a mapping object under a change of family

A map from a family of spaces over `R` to a family over a base `B` of `R` restricts maps into
mapping objects to maps over `R`.  If restriction along the map of families is bijective on
components of sections of affine left fibrations and the target has affine paths, restriction is
bijective on components of paths between any two maps.

## Main results

* `LanglandsSpectral.bijective_mapπ₀_hoPullback_precomp`: paths of maps and sections of the paths.
* `LanglandsSpectral.mappingFibration.restrictMaps_curry`: restriction is precomposition on pairs.
* `LanglandsSpectral.mappingFibration.bijective_mapπ₀_hoPullback_restrictMaps`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open HigherCat SSet.ArrowRetraction DerivedGeometry
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {B K K' : SSet.{u}}

/-- The bijection passes across a square with bijective sides. -/
theorem bijective_mapπ₀_of_square {X Y X' Y' : SSet.{u}} {a : X ⟶ Y} {b : X' ⟶ Y'} {l : X ⟶ X'}
    {r : Y ⟶ Y'} (h : a ≫ r = l ≫ b) (hl : Function.Bijective (SSet.mapπ₀ l))
    (hr : Function.Bijective (SSet.mapπ₀ r)) (hb : Function.Bijective (SSet.mapπ₀ b)) :
    Function.Bijective (SSet.mapπ₀ a) := by
  refine Function.Bijective.of_comp_left (f := SSet.mapπ₀ r) ?_ hr.injective
  have e : SSet.mapπ₀ r ∘ SSet.mapπ₀ a = SSet.mapπ₀ b ∘ SSet.mapπ₀ l := funext fun x ↦
    (SSet.mapπ₀_comp_apply a r x).symm.trans
      ((congrArg (fun m ↦ SSet.mapπ₀ m x) h).trans (SSet.mapπ₀_comp_apply l b x))
  rw [e]
  exact hb.comp hl

/-- Composites of maps bijective on components are. -/
theorem bijective_mapπ₀_comp {X Y Z : SSet.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    (ha : Function.Bijective (SSet.mapπ₀ a)) (hb : Function.Bijective (SSet.mapπ₀ b)) :
    Function.Bijective (SSet.mapπ₀ (a ≫ b)) := by
  rw [show SSet.mapπ₀ (a ≫ b) = SSet.mapπ₀ b ∘ SSet.mapπ₀ a from
    funext fun x ↦ SSet.mapπ₀_comp_apply a b x]
  exact hb.comp ha

/-- An isomorphism is bijective on components. -/
theorem bijective_mapπ₀_of_isIso {X Y : SSet.{u}} (a : X ⟶ Y) [IsIso a] :
    Function.Bijective (SSet.mapπ₀ a) :=
  (isWeakEquivalence_of_isIso a).bijective_mapπ₀

/-- A point of the maps over the base is a map. -/
theorem exists_eq_point {E : SSet.{u}} {k : K ⟶ B} {q : E ⟶ B}
    (x : (Δ[0] : SSet.{u}) ⟶ mapOver k q) : ∃ a ha, x = mapOver.point a ha := by
  let i : K ⟶ K ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K)
  have hi : fst K (Δ[0] : SSet.{u}) ≫ i = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [i]) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨i ≫ (K ◁ x) ≫ mapOver.ev k q, ?_, mapOver.hom_ext _ _ ?_⟩
  · rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  · rw [mapOver.whiskerLeft_point_ev, reassoc_of% hi]

/-- A commuting square of targets gives one of paths. -/
theorem map_square {Z Z₁ Z₂ Z' : SSet.{u}} (c : Z ⟶ Z₁) (c' : Z₁ ⟶ Z') (d : Z ⟶ Z₂) (d' : Z₂ ⟶ Z')
    (h : c ≫ c' = d ≫ d') {x y : (Δ[0] : SSet.{u}) ⟶ Z} {x₁ y₁ : (Δ[0] : SSet.{u}) ⟶ Z₁}
    {x₂ y₂ : (Δ[0] : SSet.{u}) ⟶ Z₂} {x' y' : (Δ[0] : SSet.{u}) ⟶ Z'}
    (hc : x ≫ c = 𝟙 _ ≫ x₁) (hc' : y ≫ c = 𝟙 _ ≫ y₁) (he : x₁ ≫ c' = 𝟙 _ ≫ x')
    (he' : y₁ ≫ c' = 𝟙 _ ≫ y') (hd : x ≫ d = 𝟙 _ ≫ x₂) (hd' : y ≫ d = 𝟙 _ ≫ y₂)
    (hf : x₂ ≫ d' = 𝟙 _ ≫ x') (hf' : y₂ ≫ d' = 𝟙 _ ≫ y') :
    hoPullback.map (𝟙 _) (𝟙 _) c hc hc' ≫ hoPullback.map (𝟙 _) (𝟙 _) c' he he' =
      hoPullback.map (𝟙 _) (𝟙 _) d hd hd' ≫ hoPullback.map (𝟙 _) (𝟙 _) d' hf hf' := by
  refine hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_
  rw [Category.assoc, Category.assoc, hoPullback.map_path, hoPullback.map_path,
    hoPullback.map_path_assoc, hoPullback.map_path_assoc, ← Functor.map_comp, ← Functor.map_comp,
    h]

variable {W : Over B} {k : K ⟶ B} {k' : K' ⟶ B} (j : K' ⟶ K) (hj : j ≫ k = k')

/-- **Paths of maps are sections of the paths.**  Restriction along `j` is bijective on components
of paths between two maps as soon as it is on sections of affine left fibrations, the paths of the
target being affine. -/
theorem bijective_mapπ₀_hoPullback_precomp [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    (hk : SSet.leftFibrations k) (ha : IsAffineMorphism (pathFibreProduct.pairs (𝟙 W) (𝟙 W)))
    (hK : ∀ {E : SSet.{u}} (q : E ⟶ K), SSet.leftFibrations q → IsAffineMorphism q →
      Function.Bijective (SSet.mapπ₀ (mapOver.precomp j (Category.comp_id j) q)))
    (x y : (Δ[0] : SSet.{u}) ⟶ mapOver k W.hom) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.map (f := x) (g := y)
      (f' := x ≫ mapOver.precomp j hj W.hom) (g' := y ≫ mapOver.precomp j hj W.hom) (𝟙 _) (𝟙 _)
      (mapOver.precomp j hj W.hom) (Category.id_comp _).symm (Category.id_comp _).symm)) := by
  obtain ⟨a, hxa, rfl⟩ := exists_eq_point x
  obtain ⟨b, hyb, rfl⟩ := exists_eq_point y
  have hpost : ∀ {L : SSet.{u}} (l : L ⟶ B), mapOver.postcomp l (𝟙 W : W ⟶ W).left (Over.w _) =
      𝟙 (mapOver l W.hom) := fun l ↦ mapOver.hom_ext _ _ (by
    rw [mapOver.whiskerLeft_postcomp_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Over.id_left, Category.comp_id])
  have ha' : (j ≫ a) ≫ W.hom = k' := by rw [Category.assoc, hxa, hj]
  have hb' : (j ≫ b) ≫ W.hom = k' := by rw [Category.assoc, hyb, hj]
  have hpair : j ≫ pathFibreProduct.pairMap a hxa b hyb =
      pathFibreProduct.pairMap (j ≫ a) ha' (j ≫ b) hb' :=
    pullback.hom_ext
      (((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (pullback.lift_fst _ _ _))).trans
        (pullback.lift_fst _ _ _).symm)
      (((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (pullback.lift_snd _ _ _))).trans
        (pullback.lift_snd _ _ _).symm)
  have hpt : ∀ (c : K ⟶ W.left) (hc : c ≫ W.hom = k) (hc' : (j ≫ c) ≫ W.hom = k'),
      mapOver.point c hc ≫ mapOver.precomp j hj W.hom = mapOver.point (j ≫ c) hc' := by
    intro c hc hc'
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_point_ev, mapOver.whiskerLeft_point_ev]
    simp
  let F := mapOver.precomp j hj W.hom
  let ψ := mapOver.precomp j hpair (pathFibreProduct.pairs (𝟙 W) (𝟙 W))
  have hlift : ψ ≫ pathFibreProduct.liftAsMap (𝟙 W) (𝟙 W) (j ≫ a) ha' (j ≫ b) hb' =
      pathFibreProduct.liftAsMap (𝟙 W) (𝟙 W) a hxa b hyb ≫
        mapOver.precomp j hj (pathFibreProduct (𝟙 W) (𝟙 W)).hom := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, mapOver.whiskerLeft_forgetBase_ev, mapOver.whiskerLeft_precomp_ev,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_forgetBase_ev]
  have hpath : Δ[1] ◁ mapOver.precomp j hj (pathFibreProduct (𝟙 W) (𝟙 W)).hom ≫
      pathFibreProduct.mapOverPath (𝟙 W) (𝟙 W) k' =
        pathFibreProduct.mapOverPath (𝟙 W) (𝟙 W) k ≫ F := by
    have h := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _))
      (pathFibreProduct.precomp_toMapOverHoPullback (𝟙 W) (𝟙 W) k j hj)
    simpa only [Category.assoc, pathFibreProduct.toMapOverHoPullback_path,
      pathFibreProduct.toMapOverHoPullback_path_assoc, hoPullback.map_path, ← curry_natural_left,
      ← curry_natural_right, uncurry_curry] using h
  have key := pathFibreProduct.liftsIso_naturality (f := 𝟙 W) (g := 𝟙 W) (f' := 𝟙 W) (g' := 𝟙 W)
    (a := a) (ha := hxa) (b := b) (hb := hyb) (a' := j ≫ a) (ha' := ha') (b' := j ≫ b) (hb' := hb')
    F (by rw [pathFibreProduct.fstImage, pathFibreProduct.fstImage, hpost, hpost, Category.comp_id,
      Category.comp_id]; exact hpt a hxa ha')
    (by rw [pathFibreProduct.sndImage, pathFibreProduct.sndImage, hpost, hpost, Category.comp_id,
      Category.comp_id]; exact hpt b hyb hb') (𝟙 _) ψ
    (by rw [Category.id_comp, hlift, MonoidalCategory.whiskerLeft_comp, Category.assoc, hpath])
  rw [Category.id_comp] at key
  have hψ : Function.Bijective (SSet.mapπ₀ ψ) := by
    let t := pathFibreProduct.pairMap a hxa b hyb
    let sq := IsPullback.of_hasPullback (pathFibreProduct.pairs (𝟙 W) (𝟙 W)) t
    let q := pullback.snd (pathFibreProduct.pairs (𝟙 W) (𝟙 W)) t
    have hql : SSet.leftFibrations q := MorphismProperty.pullback_snd
      (P := SSet.leftHornInclusions.{u}.rlp) _ _ (pathFibreProduct.leftFibrations_pairs _ _ hW)
    have hqa : IsAffineMorphism q := ha.of_isPullback_over
      (pathFibreProduct.leftFibrations_pairs _ _ hW) (p := pullback.fst W.hom W.hom ≫ W.hom)
      (MorphismProperty.comp_mem SSet.leftHornInclusions.{u}.rlp _ _
        (MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{u}.rlp) _ _ hW) hW)
      (by rw [pullback.lift_fst_assoc, hxa]; exact hk) sq
    have h₀ : 𝟙 K ≫ t = pathFibreProduct.pairMap a hxa b hyb := Category.id_comp _
    have h₁ : j ≫ t = pathFibreProduct.pairMap (j ≫ a) ha' (j ≫ b) hb' := hpair
    have hc : ∀ {L : SSet.{u}} {l l' : L ⟶ pullback W.hom W.hom} (_ : l = l')
        (h : 𝟙 L ≫ l = l'), IsIso (mapOver.precomp (𝟙 L) h
          (pathFibreProduct.pairs (𝟙 W) (𝟙 W))) := by
      intro L l l' e h
      subst e
      rw [precomp_id _ _ h rfl]
      infer_instance
    let d₀ : mapOver (𝟙 K ≫ t) (pathFibreProduct.pairs (𝟙 W) (𝟙 W)) ⟶ _ :=
      mapOver.precomp (p := pathFibreProduct.pairMap a hxa b hyb) (𝟙 K)
        ((Category.id_comp _).trans h₀) _
    let d₁ : mapOver (j ≫ t) (pathFibreProduct.pairs (𝟙 W) (𝟙 W)) ⟶ _ :=
      mapOver.precomp (p := pathFibreProduct.pairMap (j ≫ a) ha' (j ≫ b) hb') (𝟙 K')
        ((Category.id_comp _).trans h₁) _
    have : IsIso d₀ := hc h₀ _
    have : IsIso d₁ := hc h₁ _
    let c₀ := (mapOverIsoOfIsPullback sq (𝟙 K)).hom ≫ d₀
    let c₁ := (mapOverIsoOfIsPullback sq j).hom ≫ d₁
    have e : mapOver.precomp j (Category.comp_id j) q ≫ c₁ = c₀ ≫ ψ := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d₁)
        (mapOverIsoOfIsPullback_precomp sq j (Category.comp_id j))).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (_ ≫ ·) (mapOver.hom_ext _ _ ?_)
      simp only [d₀, d₁, ψ, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_precomp_ev]
      simp only [whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    refine bijective_mapπ₀_of_square (l := inv c₀) (r := inv c₁) ?_ (bijective_mapπ₀_of_isIso _)
      (bijective_mapπ₀_of_isIso _) (hK q hql hqa)
    rw [IsIso.comp_inv_eq, Category.assoc, e, IsIso.inv_hom_id_assoc]
  let e₀ := pathFibreProduct.liftsIso (𝟙 W) (𝟙 W) a hxa b hyb
  let e₁ := pathFibreProduct.liftsIso (𝟙 W) (𝟙 W) (j ≫ a) ha' (j ≫ b) hb'
  suffices ∀ (x y : (Δ[0] : SSet.{u}) ⟶ mapOver k W.hom)
      (x' y' : (Δ[0] : SSet.{u}) ⟶ mapOver k' W.hom) (h₀ : x ≫ F = 𝟙 _ ≫ x')
      (h₁ : y ≫ F = 𝟙 _ ≫ y'), x = pathFibreProduct.fstImage (𝟙 W) a hxa →
      y = pathFibreProduct.sndImage (𝟙 W) b hyb →
      x' = pathFibreProduct.fstImage (𝟙 W) (j ≫ a) ha' →
      y' = pathFibreProduct.sndImage (𝟙 W) (j ≫ b) hb' →
      Function.Bijective (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) F h₀ h₁)) by
    refine this _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · exact ((congrArg (_ ≫ ·) (hpost k)).trans (Category.comp_id _)).symm
    · exact ((congrArg (_ ≫ ·) (hpost k)).trans (Category.comp_id _)).symm
    · exact (hpt a hxa ha').trans ((congrArg (_ ≫ ·) (hpost k')).trans (Category.comp_id _)).symm
    · exact (hpt b hyb hb').trans ((congrArg (_ ≫ ·) (hpost k')).trans (Category.comp_id _)).symm
  intro x y x' y' h₀ h₁ hx hy hx' hy'
  subst hx hy hx' hy'
  refine bijective_mapπ₀_of_square (l := e₀.inv) (r := 𝟙 _) (b := ψ ≫ e₁.hom) ?_
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _)
    (bijective_mapπ₀_comp hψ (bijective_mapπ₀_of_isIso _))
  rw [Category.comp_id, key, Iso.inv_hom_id_assoc]

namespace mappingFibration

open InfinityCat.mappingFibration

variable {R : SSet.{u}} (s : R ⟶ B) {N : Over B} {N₁ : Over R} (g : (Over.map s).obj N₁ ⟶ N)
  (W : Over B) (T : Over B)

/-- The product with the base of the smaller family. -/
abbrev overSmall : Over R := (Over.pullback s).obj T

/-- Maps to a mapping object restricted to the family over `R`. -/
def restrictMaps : mapOver T.hom (mappingFibration N W).hom ⟶
    mapOver (overSmall s T).hom (mappingFibration N₁ ((Over.pullback s).obj W)).hom :=
  mapOver.precomp (pullback.fst T.hom s) pullback.condition (mappingFibration N W).hom ≫
    (mapOverIsoOfIsPullback (isPullback_left s (mappingFibration N W)) (overSmall s T).hom).inv ≫
    mapOver.postcomp (overSmall s T).hom (comap s g W).left (Over.w (comap s g W))

/-- Maps over `B` as maps out of the pairs. -/
def pairValues : mapOver T.hom (mappingFibration N W).hom ⟶
    mapOver (pullback.snd T.hom N.hom ≫ N.hom) W.hom :=
  curriedMap T N W ≫ mapOver.precomp (constTriple T.hom N.hom) (constTriple_hom _ _) W.hom

/-- Maps over `R` as maps out of the pairs. -/
def pairValuesSmall :
    mapOver (overSmall s T).hom (mappingFibration N₁ ((Over.pullback s).obj W)).hom ⟶
      mapOver ((pullback.snd (overSmall s T).hom N₁.hom ≫ N₁.hom) ≫ s) W.hom :=
  curriedMap (overSmall s T) N₁ ((Over.pullback s).obj W) ≫
    mapOver.precomp (constTriple _ _) (constTriple_hom _ _) _ ≫
    (mapOverIsoOfIsPullback (isPullback_left s W) _).hom

/-- Currying to pairs is a weak equivalence. -/
theorem isWeakEquivalence_pairValues (hT : SSet.leftFibrations T.hom) :
    IsWeakEquivalence (pairValues W T (N := N)) :=
  (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_precomp_constTriple _ hT _ _)

/-- Currying to pairs over `R` is a weak equivalence. -/
theorem isWeakEquivalence_pairValuesSmall (hT : SSet.leftFibrations T.hom) :
    IsWeakEquivalence (pairValuesSmall s W T (N₁ := N₁)) :=
  (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_precomp_constTriple _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hT) _ _).comp
      (isWeakEquivalence_of_isIso _))

/-- Three restrictions agree with two along a commuting diagram of sources. -/
theorem precomp_three {E S₀ S₁ S₂ S₃ S₄ : SSet.{u}} {π₀ : S₀ ⟶ B} {π₁ : S₁ ⟶ B} {π₂ : S₂ ⟶ B}
    {π₃ : S₃ ⟶ B} {π₄ : S₄ ⟶ B} (q : E ⟶ B) (c : S₀ ⟶ S₁) (a : S₁ ⟶ S₂) (m : S₂ ⟶ S₃)
    (p : S₀ ⟶ S₄) (c' : S₄ ⟶ S₃) (hm : m ≫ π₃ = π₂) (ha : a ≫ π₂ = π₁) (hc : c ≫ π₁ = π₀)
    (hc' : c' ≫ π₃ = π₄) (hp : p ≫ π₄ = π₀) (e : c ≫ a ≫ m = p ≫ c') :
    mapOver.precomp m hm q ≫ mapOver.precomp a ha q ≫ mapOver.precomp c hc q =
      mapOver.precomp c' hc' q ≫ mapOver.precomp p hp q := by
  simp only [precomp_comp]
  congr 1

/-- The map of pairs. -/
def pairsAlong : pullback (overSmall s T).hom N₁.hom ⟶ pullback T.hom N.hom :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst T.hom s) (pullback.snd _ _ ≫ g.left) (by
    rw [Category.assoc, Category.assoc, pullback.condition, Over.w g]
    exact pullback.condition_assoc _)

/-- The map of pairs lies over `B`. -/
theorem pairsAlong_hom : pairsAlong s g T ≫ pullback.snd T.hom N.hom ≫ N.hom =
    (pullback.snd (overSmall s T).hom N₁.hom ≫ N₁.hom) ≫ s := by
  rw [pairsAlong, pullback.lift_snd_assoc, Category.assoc, Over.w g, Category.assoc]
  rfl

/-- The point of a triple does not change. -/
theorem alongTriples_point :
    alongTriples s g (overSmall s T).hom ((overSmall s T).hom ≫ s) rfl ≫
        SSet.ArrowRetraction.triplePoint _ N.hom =
      SSet.ArrowRetraction.triplePoint (overSmall s T).hom N₁.hom :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))

/-- The arrow of a triple is pushed to `B`. -/
theorem alongTriples_arrow :
    alongTriples s g (overSmall s T).hom ((overSmall s T).hom ≫ s) rfl ≫ tripleArrow _ N.hom =
      tripleArrow (overSmall s T).hom N₁.hom ≫ (ihom (Δ[1] : SSet.{u})).map s :=
  (pullback.lift_fst_assoc _ _ _ _).trans (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans (Category.assoc _ _ _).symm)

/-- The end of a triple goes along the map of families. -/
theorem alongTriples_end :
    alongTriples s g (overSmall s T).hom ((overSmall s T).hom ≫ s) rfl ≫ tripleEnd _ N.hom =
      tripleEnd (overSmall s T).hom N₁.hom ≫ g.left :=
  pullback.lift_snd _ _ _

/-- Constant arrows are natural. -/
theorem constArrow_map : constArrow R ≫ (ihom (Δ[1] : SSet.{u})).map s = s ≫ constArrow B := by
  simp only [constArrow, toArrows, Category.assoc, ← curry_natural_left, ← curry_natural_right]
  congr 1

/-- Constant triples and maps of families. -/
theorem constTriple_alongTriples :
    constTriple (overSmall s T).hom N₁.hom ≫
        alongTriples s g (overSmall s T).hom ((overSmall s T).hom ≫ s) rfl ≫
        arrowTriplesMap (pullback.fst T.hom s) pullback.condition N.hom =
      pairsAlong s g T ≫ constTriple T.hom N.hom := by
  let k : pullback T.hom s ⟶ T.left := pullback.fst T.hom s
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (arrowTriplesMap_point k _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ k) (alongTriples_point s g T)))))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (constTriple_point _ _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constTriple_point _ _)).trans
      (pullback.lift_fst _ _ _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (arrowTriplesMap_arrow k _ _)).trans
        (alongTriples_arrow s g T)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (constTriple_arrow _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (constArrow_map s))))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (constTriple_arrow _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _))))).symm
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition.symm).trans
      (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (arrowTriplesMap_end k _ _)).trans (alongTriples_end s g T)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g.left) (constTriple_end _ _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constTriple_end _ _)).trans
      (pullback.lift_snd _ _ _))).symm

/-- **Restriction is precomposition on pairs.** -/
theorem restrictMaps_curry :
    restrictMaps s g W T ≫ pairValuesSmall s W T =
      pairValues W T ≫ mapOver.precomp (pairsAlong s g T) (pairsAlong_hom s g T) W.hom := by
  simp only [restrictMaps, pairValuesSmall, pairValues, Category.assoc]
  rw [mapOverIsoOfIsPullback_precomp]
  have h := postcomp_comap_curriedMap s g (W := W) (overSmall s T)
  rw [reassoc_of% h, Iso.inv_hom_id_assoc]
  let e : (Over.map s).obj (overSmall s T) ⟶ T :=
    Over.homMk (pullback.fst T.hom s) pullback.condition
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (curriedMap_precomp e N W)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact precomp_three W.hom (constTriple (overSmall s T).hom N₁.hom)
    (alongTriples s g (overSmall s T).hom ((overSmall s T).hom ≫ s) rfl)
    (arrowTriplesMap (pullback.fst T.hom s) pullback.condition N.hom)
    (pairsAlong s g T) (constTriple T.hom N.hom) _ _ _ _ _ (constTriple_alongTriples s g T)

variable {s g W T}

/-- The two forms of the product of `T` with the smaller family. -/
def pairsAssoc {z : N₁.left ⟶ B} (hz : N₁.hom ≫ s = z) :
    pullback (overSmall s T).hom N₁.hom ≅ pullback T.hom z where
  hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst T.hom s) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) pullback.condition).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hz))))))
  inv := pullback.lift (pullback.lift (pullback.fst T.hom z) (pullback.snd T.hom z ≫ N₁.hom)
      (by rw [Category.assoc, hz, pullback.condition])) (pullback.snd _ _)
    (pullback.lift_snd _ _ _)
  hom_inv_id := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      erw [pullback.lift_snd, pullback.lift_snd_assoc]
      exact pullback.condition.symm
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

/-- **Restriction is bijective on components of paths.**  The target has affine paths and
restriction along the map of families is bijective on components of sections of affine left
fibrations. -/
theorem bijective_mapπ₀_hoPullback_restrictMaps [SSet.Quasicategory B]
    (hs : SSet.leftFibrations s) (hN : SSet.leftFibrations N.hom) (hW : SSet.leftFibrations W.hom)
    (hT : SSet.leftFibrations T.hom)
    (ha : IsAffineMorphism (pathFibreProduct.pairs (𝟙 W) (𝟙 W)))
    {z : N₁.left ⟶ B} (hz : N₁.hom ≫ s = z) (j : pullback T.hom z ⟶ pullback T.hom N.hom)
    (hj₁ : j ≫ pullback.fst _ _ = pullback.fst _ _)
    (hj₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.left)
    (hK : ∀ {E : SSet.{u}} (q : E ⟶ pullback T.hom N.hom), SSet.leftFibrations q →
      IsAffineMorphism q →
      Function.Bijective (SSet.mapπ₀ (mapOver.precomp j (Category.comp_id j) q)))
    (x y : (Δ[0] : SSet.{u}) ⟶ mapOver T.hom (mappingFibration N W).hom) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.map (f := x) (g := y)
      (f' := x ≫ restrictMaps s g W T) (g' := y ≫ restrictMaps s g W T) (𝟙 _) (𝟙 _)
      (restrictMaps s g W T) (Category.id_comp _).symm (Category.id_comp _).symm)) := by
  have hj : pairsAlong s g T = (pairsAssoc hz).hom ≫ j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hj₁, pairsAlong, pullback.lift_fst, pairsAssoc, pullback.lift_fst]
    · rw [Category.assoc, hj₂, pairsAlong, pullback.lift_snd, pairsAssoc, pullback.lift_snd_assoc]
  have hK' : ∀ {E : SSet.{u}} (q : E ⟶ pullback T.hom N.hom), SSet.leftFibrations q →
      IsAffineMorphism q → Function.Bijective (SSet.mapπ₀ (mapOver.precomp (pairsAlong s g T)
        (Category.comp_id _) q)) := by
    intro E q hq hqa
    have h₁ : (pairsAssoc hz).inv ≫ pairsAlong s g T = j := by rw [hj, Iso.inv_hom_id_assoc]
    let i := mapOver.precomp (p := pairsAlong s g T) (pairsAssoc hz).hom hj.symm q
    have : IsIso i := ⟨mapOver.precomp (pairsAssoc hz).inv h₁ q,
      (precomp_comp q _ _ _ _).trans (precomp_id q _ _ (Iso.inv_hom_id _)),
      (precomp_comp q _ _ _ _).trans (precomp_id q _ _ (Iso.hom_inv_id _))⟩
    rw [show mapOver.precomp (pairsAlong s g T) (Category.comp_id _) q =
        mapOver.precomp j (Category.comp_id j) q ≫ i by
      rw [precomp_comp]; congr 1]
    exact bijective_mapπ₀_comp (hK q hq hqa) (bijective_mapπ₀_of_isIso i)
  let F := mapOver.precomp (pairsAlong s g T) (pairsAlong_hom s g T) W.hom
  let a := restrictMaps s g W T
  let e := pairValues W T (N := N)
  let e' := pairValuesSmall s W T (N₁ := N₁)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero.{u}
  have := hs.innerFibration
  have : SSet.Quasicategory R := SSet.quasicategory_of_innerFibration s
  have hNW := leftFibrations_hom (N := N) hW
  have hNW' := leftFibrations_hom (S := R) (N := N₁)
    (show SSet.leftFibrations ((Over.pullback s).obj W).hom from
      MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hW)
  have := SSet.leftFibrations.kanComplex_mapOver hNW T.hom
  have := SSet.leftFibrations.kanComplex_mapOver hNW' (overSmall s T).hom
  have := SSet.leftFibrations.kanComplex_mapOver hW (pullback.snd T.hom N.hom ≫ N.hom)
  have := SSet.leftFibrations.kanComplex_mapOver hW
    ((pullback.snd (overSmall s T).hom N₁.hom ≫ N₁.hom) ≫ s)
  refine bijective_mapπ₀_of_square
    (l := hoPullback.map (f := x) (g := y) (f' := x ≫ e) (g' := y ≫ e) (𝟙 _) (𝟙 _) e
      (Category.id_comp _).symm (Category.id_comp _).symm)
    (b := hoPullback.map (f := x ≫ e) (g := y ≫ e) (f' := (x ≫ e) ≫ F) (g' := (y ≫ e) ≫ F)
      (𝟙 _) (𝟙 _) F (Category.id_comp _).symm (Category.id_comp _).symm)
    (r := hoPullback.map (f := x ≫ a) (g := y ≫ a) (f' := (x ≫ e) ≫ F) (g' := (y ≫ e) ≫ F)
      (𝟙 _) (𝟙 _) e'
      (((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (restrictMaps_curry s g W T)).trans
        (Category.assoc _ _ _).symm)).trans (Category.id_comp _).symm)
      (((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (restrictMaps_curry s g W T)).trans
        (Category.assoc _ _ _).symm)).trans (Category.id_comp _).symm)) ?_ ?_ ?_ ?_
  · exact map_square a e' e F (restrictMaps_curry s g W T) _ _ _ _ _ _ _ _
  · exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (HigherCat.isWeakEquivalence_id _)
      (HigherCat.isWeakEquivalence_id _) (isWeakEquivalence_pairValues W T hT) _ _).bijective_mapπ₀
  · exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (HigherCat.isWeakEquivalence_id _)
      (HigherCat.isWeakEquivalence_id _)
      (isWeakEquivalence_pairValuesSmall s W T hT) _ _).bijective_mapπ₀
  · exact bijective_mapπ₀_hoPullback_precomp _ _ hW
      (MorphismProperty.comp_mem SSet.leftHornInclusions.{u}.rlp _ _
        (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hT) hN)
      ha hK' _ _

end mappingFibration

end LanglandsSpectral

end
