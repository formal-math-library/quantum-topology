import Canon.Lemmas.LanglandsSpectral.SL.PathsComparison

/-!
# Restriction of lifts to paths along a family

Let `s : R ⟶ B` be discrete, `L` lie over `B` and `κ` map `L` pulled back to `R` to `V` over `R`.
Then paths in `L` times `R` map to paths in `V`; on lifts of a pair of maps this is composition of
the paths of maps with `κ`, so it is bijective on homotopy classes when that is.

## Main definitions and results

* `LanglandsSpectral.familyPaths.evaluate`: restriction of maps, over the base.
* `LanglandsSpectral.familyPaths.bijective_mapπ₀_of_constantPaths`: the comparison on lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open HigherCat SSet.ArrowRetraction DerivedGeometry
open InfinityCat

noncomputable section

namespace LanglandsSpectral.familyPaths

variable {B R : SSet.{u}} {s : R ⟶ B} {L : Over B} {V : Over R}
  (κ : (Over.pullback s).obj L ⟶ V) (T : Over B)

/-- The product of `T` with `R`, over `B`. -/
abbrev timesBase : Over B := (Over.map s).obj ((Over.pullback s).obj T)

/-- The map to `V`, over `B`. -/
abbrev overBase : (Over.map s).obj ((Over.pullback s).obj L) ⟶ (Over.map s).obj V :=
  (Over.map s).map κ

/-- Composition of maps with `κ`, over `R`. -/
def composeMaps : mapOver T.hom L.hom ⟶ mapOver ((Over.pullback s).obj T).hom V.hom :=
  mapOver.precomp (pullback.fst T.hom s) pullback.condition L.hom ≫
    (mapOverIsoOfIsPullback (mappingFibration.isPullback_left s L)
      ((Over.pullback s).obj T).hom).inv ≫
    mapOver.postcomp ((Over.pullback s).obj T).hom κ.left (Over.w κ)

/-- Composition of maps with `κ`, over `B`. -/
def evaluate : mapOver T.hom L.hom ⟶ mapOver (timesBase (s := s) T).hom ((Over.map s).obj V).hom :=
  composeMaps κ T ≫ mapOver.forgetBase (r := s) rfl rfl

/-- The value of composition over `R`. -/
theorem whiskerLeft_composeMaps_ev :
    (((Over.pullback s).obj T).left ◁ composeMaps κ T) ≫ mapOver.ev _ V.hom =
      pullback.lift
          ((pullback.fst T.hom s ▷ _) ≫ mapOver.ev T.hom L.hom)
          (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
          (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
            (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
              (Category.assoc _ _ _).symm)) ≫
        κ.left := by
  let i₁ : mapOver T.hom L.hom ⟶ mapOver (((Over.pullback s).obj T).hom ≫ s) L.hom :=
    mapOver.precomp (pullback.fst T.hom s) pullback.condition L.hom
  let i₂ := (mapOverIsoOfIsPullback (mappingFibration.isPullback_left s L)
    ((Over.pullback s).obj T).hom).inv
  let i₃ := mapOver.postcomp ((Over.pullback s).obj T).hom κ.left (Over.w κ)
  refine Eq.trans (congrArg (· ≫ mapOver.ev _ V.hom)
    ((MonoidalCategory.whiskerLeft_comp _ i₁ (i₂ ≫ i₃)).trans
      (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ i₂ i₃)))) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (mapOver.whiskerLeft_postcomp_ev _ _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ κ.left) ?_))
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _
      ((mappingFibration.isPullback_left s L).lift_snd _ _ _))).trans ?_)
  refine (mappingFibration.isPullback_left s L).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    exact (mapOver.whiskerLeft_precomp_ev _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans ?_)
    exact (whiskerLeft_fst_assoc _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- The value of composition. -/
theorem whiskerLeft_evaluate_ev :
    ((timesBase (s := s) T).left ◁ evaluate κ T) ≫ mapOver.ev _ ((Over.map s).obj V).hom =
      pullback.lift
          ((pullback.fst T.hom s ▷ _) ≫ mapOver.ev T.hom L.hom)
          (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
          (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
            (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
              (Category.assoc _ _ _).symm)) ≫
        (overBase κ).left := by
  refine Eq.trans ?_ (whiskerLeft_composeMaps_ev κ T)
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact mapOver.whiskerLeft_forgetBase_ev (r := s) _ _

/-- Composition evaluated on a family of maps. -/
theorem whiskerLeft_comp_evaluate_ev {Z : SSet.{u}} (x : Z ⟶ mapOver T.hom L.hom)
    (w : pullback T.hom s ⊗ Z ⟶ pullback L.hom s)
    (hw₁ : w ≫ pullback.fst _ _ = (pullback.fst T.hom s ▷ Z) ≫ (T.left ◁ x) ≫ mapOver.ev _ _)
    (hw₂ : w ≫ pullback.snd _ _ = CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _) :
    ((timesBase (s := s) T).left ◁ (x ≫ evaluate κ T)) ≫
        mapOver.ev _ ((Over.map s).obj V).hom = w ≫ (overBase κ).left := by
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerLeft_evaluate_ev κ T)).trans ?_))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (whisker_exchange_assoc _ _ _).trans hw₁.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (whiskerLeft_fst_assoc _ _ _).trans hw₂.symm

variable {κ T} (a b : T.left ⟶ L.left)
  (ha : a ≫ L.hom = T.hom) (hb : b ≫ L.hom = T.hom)
  (a' b' : (timesBase (s := s) T).left ⟶ ((Over.map s).obj ((Over.pullback s).obj L)).left)
  (ha₁ : a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
  (ha₂ : a' ≫ pullback.snd _ _ = pullback.snd _ _)
  (hb₁ : b' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b)
  (hb₂ : b' ≫ pullback.snd _ _ = pullback.snd _ _)

include ha₁ ha₂ in
/-- The image of a point. -/
theorem fstImage_evaluate
    (ha' : a' ≫ ((Over.map s).obj ((Over.pullback s).obj L)).hom = (timesBase (s := s) T).hom) :
    pathFibreProduct.fstImage (𝟙 L) a ha ≫ evaluate κ T =
      pathFibreProduct.fstImage (p := (timesBase (s := s) T).hom) (overBase κ)
        a' ha' := by
  refine mapOver.hom_ext _ _ ?_
  have e : (T.left ◁ pathFibreProduct.fstImage (𝟙 L) a ha) ≫ mapOver.ev _ _ = fst _ _ ≫ a := by
    rw [pathFibreProduct.fstImage, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev, Over.id_left, Category.comp_id,
      mapOver.whiskerLeft_point_ev]
  refine (whiskerLeft_comp_evaluate_ev κ T (pathFibreProduct.fstImage (𝟙 L) a ha)
    (fst _ _ ≫ a') ?_ ?_).trans ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha₁).trans ?_)
    exact ((congrArg (_ ≫ ·) e).trans (whiskerRight_fst_assoc _ _ _)).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ha₂)
  · refine Eq.symm ?_
    rw [pathFibreProduct.fstImage, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev, mapOver.whiskerLeft_point_ev_assoc]
    exact (Category.assoc _ _ _).symm

variable (κ) in
/-- The path of values of a path at a point of the family. -/
abbrev pathValue :
    pullback (pathFibreProduct (𝟙 L) (𝟙 _)).hom s ⊗ Δ[1] ⟶
      ((Over.map s).obj V).left :=
  pullback.lift
      ((pullback.fst _ s ▷ Δ[1]) ≫
        pathFibreProduct.homotopy (𝟙 L) (𝟙 _))
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathFibreProduct.homotopy_hom _ _)).trans
        (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)) ≫
    (overBase κ).left

/-- A map of paths given by a map on points restricts the paths of maps. -/
theorem evaluate_paths {M : SSet.{u}}
    (Φ : M ⟶ mapOver T.hom (pathFibreProduct (𝟙 L) (𝟙 _)).hom)
    (Ψ : M ⟶ mapOver (timesBase (s := s) T).hom
      (pathFibreProduct (overBase κ) (overBase κ)).hom)
    (c : pullback (pathFibreProduct (𝟙 L) (𝟙 _)).hom s ⟶
      (pathFibreProduct (overBase κ) (overBase κ)).left)
    (hc : (c ▷ Δ[1]) ≫ pathFibreProduct.homotopy (overBase κ) (overBase κ) =
      pathValue κ)
    (v : pullback T.hom s ⊗ M ⟶ pullback (pathFibreProduct (𝟙 L) (𝟙 _)).hom s)
    (hv₁ : v ≫ pullback.fst _ _ = (pullback.fst T.hom s ▷ M) ≫ (T.left ◁ Φ) ≫ mapOver.ev _ _)
    (hv₂ : v ≫ pullback.snd _ _ = CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
    (hΨ : (_ ◁ Ψ) ≫ mapOver.ev _ _ = v ≫ c) :
    Δ[1] ◁ Ψ ≫ pathFibreProduct.mapOverPath (overBase κ) (overBase κ) _ =
      Δ[1] ◁ Φ ≫ pathFibreProduct.mapOverPath (𝟙 L) (𝟙 _) T.hom ≫
        evaluate κ T := by
  refine mapOver.hom_ext _ _ ?_
  have e : ∀ {S Z Z' : SSet.{u}} (w : Z ⟶ Z'), (S ◁ Δ[1] ◁ w) ≫ (S ◁ (β_ _ _).hom) ≫
      (α_ _ _ _).inv = (S ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ ((S ◁ w) ▷ Δ[1]) := fun w ↦ by
    ext <;> simp
  have e' : ∀ {S S' Z : SSet.{u}} (π : S' ⟶ S), (π ▷ (Δ[1] ⊗ Z)) ≫ (S ◁ (β_ _ _).hom) ≫
      (α_ _ _ _).inv = (S' ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ ((π ▷ Z) ▷ Δ[1]) := fun π ↦ by
    ext <;> simp
  have hpath : ∀ {S : SSet.{u}} {X' U' W' : Over B} (f : X' ⟶ W') (h : U' ⟶ W') {p : S ⟶ B}
      {Z : SSet.{u}} (w : Z ⟶ mapOver p (pathFibreProduct f h).hom),
      (S ◁ (Δ[1] ◁ w ≫ pathFibreProduct.mapOverPath f h p)) ≫ mapOver.ev p W'.hom =
        (S ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ (((S ◁ w) ≫ mapOver.ev _ _) ▷ Δ[1]) ≫
          pathFibreProduct.homotopy f h := by
    intro S X' U' W' f h p Z w
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      pathFibreProduct.whiskerLeft_mapOverPath_ev, reassoc_of% (e w), comp_whiskerRight,
      Category.assoc]
  let q₀ : pullback T.hom s ⊗ (Δ[1] ⊗ M) ⟶ (pullback T.hom s ⊗ M) ⊗ Δ[1] :=
    (_ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv
  refine (hpath (p := (timesBase (s := s) T).hom) _ _ Ψ).trans ?_
  refine ((congrArg (fun m ↦ _ ≫ _ ≫ (m ▷ _) ≫ _) hΨ).trans ((congrArg (fun m ↦ _ ≫ _ ≫ m)
    ((comp_whiskerRight_assoc v c _ _).trans (congrArg (_ ≫ ·) hc))).trans ?_))
  refine Eq.trans ?_ (congrArg (fun m ↦ (_ ◁ m) ≫ mapOver.ev _ _) (Category.assoc _ _ _))
  refine Eq.trans ?_ (whiskerLeft_comp_evaluate_ev κ T _
    (q₀ ≫ (v ▷ Δ[1]) ≫ pullback.lift
      ((pullback.fst _ s ▷ Δ[1]) ≫ pathFibreProduct.homotopy (𝟙 L) (𝟙 L))
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathFibreProduct.homotopy_hom _ _)).trans
        (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm))) ?_ ?_).symm
  · exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _)))).symm
  · rw [hpath, reassoc_of% (e'), ← comp_whiskerRight_assoc, ← hv₁]
    simp only [q₀, Category.assoc, pullback.lift_fst, comp_whiskerRight]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((whiskerRight_fst_assoc _ _ _).trans
        (congrArg (_ ≫ ·) hv₂))))).trans ?_)
    simp only [q₀, ← Category.assoc]
    refine congrArg (· ≫ pullback.snd T.hom s) ?_
    simp

variable {a b a' b'}

include ha₁ ha₂ hb₁ hb₂ in
/-- **Restriction of lifts to paths is bijective on homotopy classes.** -/
theorem bijective_mapπ₀_of_constantPaths (hd : IsDiscreteLeftFibration s)
    (hκ : ∀ x y : (Δ[0] : SSet.{u}) ⟶ mapOver T.hom L.hom,
      Function.Bijective (SSet.mapπ₀ (hoPullback.map (f := x) (g := y)
        (f' := x ≫ composeMaps κ T) (g' := y ≫ composeMaps κ T) (𝟙 _) (𝟙 _) (composeMaps κ T)
        (Category.id_comp _).symm (Category.id_comp _).symm)))
    (ha' : a' ≫ ((Over.map s).obj ((Over.pullback s).obj L)).hom = (timesBase (s := s) T).hom)
    (hb' : b' ≫ ((Over.map s).obj ((Over.pullback s).obj L)).hom = (timesBase (s := s) T).hom)
    {M M' : SSet.{u}}
    (l : M ⟶ mapOver (pathFibreProduct.pairMap a ha b hb)
      (pathFibreProduct.pairs (𝟙 L) (𝟙 _))) (hl : IsIso l)
    (r : M' ⟶ mapOver
      (pathFibreProduct.pairMap (p := (timesBase (s := s) T).hom) a' ha' b' hb')
      (pathFibreProduct.pairs (overBase κ) (overBase κ))) (hr : IsIso r)
    (Φ : M ⟶ M')
    (c : pullback (pathFibreProduct (𝟙 L) (𝟙 _)).hom s ⟶
      (pathFibreProduct (overBase κ) (overBase κ)).left)
    (hc : (c ▷ Δ[1]) ≫ pathFibreProduct.homotopy (overBase κ) (overBase κ) =
      pathValue κ)
    (v : pullback T.hom s ⊗ M ⟶ pullback (pathFibreProduct (𝟙 L) (𝟙 _)).hom s)
    (hv₁ : v ≫ pullback.fst _ _ = (pullback.fst T.hom s ▷ M) ≫
      (T.left ◁ (l ≫ pathFibreProduct.liftAsMap _ _ a ha b hb)) ≫ mapOver.ev _ _)
    (hv₂ : v ≫ pullback.snd _ _ = CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
    (hΨ : (_ ◁ ((Φ ≫ r) ≫ pathFibreProduct.liftAsMap _ _ a' ha' b' hb')) ≫ mapOver.ev _ _ =
      v ≫ c) :
    Function.Bijective (SSet.mapπ₀ Φ) := by
  have h₀ := fstImage_evaluate (κ := κ) a ha a' ha₁ ha₂ ha'
  have h₁ : pathFibreProduct.sndImage (𝟙 L) b hb ≫ evaluate κ T =
      pathFibreProduct.sndImage (overBase κ) b' hb' :=
    fstImage_evaluate (κ := κ) b hb b' hb₁ hb₂ hb'
  have key := pathFibreProduct.liftsIso_naturality (evaluate κ T) h₀ h₁ l (Φ ≫ r)
    (evaluate_paths _ _ c hc v hv₁ hv₂ hΨ)
  let e₀ := pathFibreProduct.liftsIso (𝟙 L) (𝟙 _) a ha b hb
  let e₁ := pathFibreProduct.liftsIso (overBase κ) (overBase κ)
    (p := (timesBase (s := s) T).hom) a' ha' b' hb'
  refine bijective_mapπ₀_of_square (l := l ≫ e₀.hom) (r := r ≫ e₁.hom)
    (((Category.assoc _ _ _).symm.trans key).trans (Category.assoc _ _ _).symm)
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _) ?_
  let F := composeMaps κ T
  let f := mapOver.forgetBase (t := ((Over.pullback s).obj T).hom) (q := V.hom) (r := s)
    (p := (timesBase (s := s) T).hom) (q' := ((Over.map s).obj V).hom) rfl rfl
  suffices ∀ (x y : (Δ[0] : SSet.{u}) ⟶ mapOver T.hom L.hom)
      (x' y' : (Δ[0] : SSet.{u}) ⟶ mapOver (timesBase (s := s) T).hom
        ((Over.map s).obj V).hom)
      (hx : x ≫ F ≫ f = 𝟙 _ ≫ x') (hy : y ≫ F ≫ f = 𝟙 _ ≫ y'),
      Function.Bijective (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) (F ≫ f) hx hy)) from
    this _ _ _ _ _ _
  intro x y x' y' hx hy
  obtain rfl : x' = (x ≫ F) ≫ f := (Category.id_comp _).symm.trans (hx.symm.trans
    (Category.assoc _ _ _).symm)
  obtain rfl : y' = (y ≫ F) ≫ f := (Category.id_comp _).symm.trans (hy.symm.trans
    (Category.assoc _ _ _).symm)
  have := IsDiscreteLeftFibration.isIso_hoPullback_map_forgetBase (hr := hd)
    (n := ((Over.pullback s).obj T).hom) (q := V.hom)
    (p := (timesBase (s := s) T).hom)
    (q' := ((Over.map s).obj V).hom)
    rfl rfl (x ≫ F) (y ≫ F)
  refine bijective_mapπ₀_of_square
    (l := hoPullback.map (f := x) (g := y) (f' := x ≫ F) (g' := y ≫ F) (𝟙 _) (𝟙 _) F
      (Category.id_comp _).symm (Category.id_comp _).symm)
    (r := 𝟙 _)
    (b := hoPullback.map (f := x ≫ F) (g := y ≫ F) (f' := (x ≫ F) ≫ f) (g' := (y ≫ F) ≫ f)
      (𝟙 _) (𝟙 _) f (Category.id_comp _).symm (Category.id_comp _).symm) ?_
    (hκ x y)
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _)
  refine hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans ((hoPullback.map_path ..).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hoPullback.map_path ..)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hoPullback.map_path ..))))).symm
  exact ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm)

end LanglandsSpectral.familyPaths

end
