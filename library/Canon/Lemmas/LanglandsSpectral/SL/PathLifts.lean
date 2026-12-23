import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# Lifts of a pair of points to the paths between their images

Over a base, a lift of a pair of maps to the fibre product by paths is a path between their
images in the space of maps.  The paths that start over a given map to a discrete left fibration
stay over it.

## Main definitions and results

* `LanglandsSpectral.pathFibreProduct.pairs f g`: the pair of ends of a point of the paths.
* `LanglandsSpectral.mapOver.forgetBase`: maps over a base as maps over a further one.
* `LanglandsSpectral.pathFibreProduct.liftsIso`: lifts of a pair are paths between their images.
* `LanglandsSpectral.IsDiscreteLeftFibration.isIso_hoPullback_map_forgetBase`: rigidity.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {B C S S' : SSet.{u}}

namespace mapOver

open InfinityCat.mapOver

variable {E : SSet.{u}} {p : S ⟶ B} {t : S ⟶ C} {q : E ⟶ C} {q' : E ⟶ B} {r : C ⟶ B}
  (ht : t ≫ r = p) (hq : q ≫ r = q')

/-- A map over `C` as a map over a base of `C`. -/
def forgetBase : mapOver t q ⟶ mapOver p q' :=
  mapOver.curry p q' (mapOver.ev t q) (by
    rw [← hq, ← Category.assoc, mapOver.ev_comp, Category.assoc, ht])

/-- The values do not change. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_forgetBase_ev :
    (S ◁ forgetBase ht hq) ≫ mapOver.ev p q' = mapOver.ev t q :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

instance : Mono (forgetBase ht hq) := by
  refine ⟨fun z z' h ↦ mapOver.hom_ext _ _ ?_⟩
  have h' := congrArg (fun φ ↦ (S ◁ φ) ≫ mapOver.ev p q') h
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_forgetBase_ev] using h'

/-- Along an embedding of bases nothing is forgotten. -/
instance isIso_forgetBase [Mono r] : IsIso (forgetBase ht hq) := by
  have h : mapOver.ev p q' ≫ q = CartesianMonoidalCategory.fst _ _ ≫ t := by
    rw [← cancel_mono r, Category.assoc, hq, mapOver.ev_comp, Category.assoc, ht]
  refine ⟨mapOver.curry t q (mapOver.ev p q') h, ?_, ?_⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      whiskerLeft_forgetBase_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_forgetBase_ev,
      mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The vertex of a map over the base. -/
def point (a : S ⟶ E) (ha : a ≫ q = t) : (Δ[0] : SSet.{u}) ⟶ mapOver t q :=
  mapOver.curry t q (fst _ _ ≫ a) (by rw [Category.assoc, ha])

/-- The value of a vertex. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_point_ev (a : S ⟶ E) (ha : a ≫ q = t) :
    (S ◁ point a ha) ≫ mapOver.ev t q = fst _ _ ≫ a :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- The values of a map seen over two further bases. -/
theorem whiskerLeft_forgetBase_forgetBase_ev {M C' : SSet.{u}} {r' : B ⟶ C'} {p' : S ⟶ C'}
    {q'' : E ⟶ C'} (ht' : p ≫ r' = p') (hq' : q' ≫ r' = q'') (ψ : M ⟶ mapOver t q) :
    (S ◁ ((ψ ≫ forgetBase ht hq) ≫ forgetBase ht' hq')) ≫ mapOver.ev p' q'' =
      (S ◁ ψ) ≫ mapOver.ev t q := by
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, whiskerLeft_forgetBase_ev, whiskerLeft_forgetBase_ev]

end mapOver

/-- A map to a point is unique. -/
theorem hom_point_ext {K : SSet.{u}} (a b : K ⟶ (Δ[0] : SSet.{u})) : a = b :=
  stdSimplex.isTerminalObj₀.hom_ext a b

namespace pathFibreProduct

open InfinityCat.pathFibreProduct

variable {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The pair of ends. -/
def pairs : (pathFibreProduct f g).left ⟶ pullback X.hom U.hom :=
  pullback.fst (imagesOfPair f g) (SSet.VerticalPath.ends V.hom)

/-- The ends lie over the point of the base. -/
theorem pairs_hom :
    pairs f g ≫ pullback.fst X.hom U.hom ≫ X.hom = (pathFibreProduct f g).hom := rfl

/-- The first of the ends. -/
theorem pairs_fst : pairs f g ≫ pullback.fst X.hom U.hom = (fst f g).left := rfl

/-- The second of the ends. -/
theorem pairs_snd : pairs f g ≫ pullback.snd X.hom U.hom = (snd f g).left := rfl

/-- Taking the ends is a left fibration. -/
theorem leftFibrations_pairs (hV : SSet.leftFibrations V.hom) :
    SSet.leftFibrations (pairs f g) :=
  MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends

variable {p : S ⟶ B} (a : S ⟶ X.left) (ha : a ≫ X.hom = p) (b : S ⟶ U.left)
  (hb : b ≫ U.hom = p)

/-- The image of a point of the first factor. -/
abbrev fstImage : (Δ[0] : SSet.{u}) ⟶ mapOver p V.hom :=
  mapOver.point a ha ≫ mapOver.postcomp p f.left (Over.w f)

/-- The image of a point of the second factor. -/
abbrev sndImage : (Δ[0] : SSet.{u}) ⟶ mapOver p V.hom :=
  mapOver.point b hb ≫ mapOver.postcomp p g.left (Over.w g)

/-- The pair of two maps over the base. -/
abbrev pairMap : S ⟶ pullback X.hom U.hom := pullback.lift a b (ha.trans hb.symm)

/-- A lift of the pair as a map over the base. -/
abbrev liftAsMap : mapOver (pairMap a ha b hb) (pairs f g) ⟶
    mapOver p (pathFibreProduct f g).hom :=
  mapOver.forgetBase (r := pullback.fst X.hom U.hom ≫ X.hom)
    ((pullback.lift_fst_assoc _ _ _ _).trans ha) (pairs_hom f g)

/-- A lift of the pair has the first map as first end. -/
theorem liftAsMap_fst :
    liftAsMap f g a ha b hb ≫ mapOver.postcomp p (fst f g).left (Over.w _) =
      stdSimplex.isTerminalObj₀.from _ ≫ mapOver.point a ha := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
    mapOver.whiskerLeft_forgetBase_ev_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_point_ev, whiskerLeft_fst_assoc, ← pairs_fst, ← Category.assoc,
    mapOver.ev_comp, Category.assoc, pairMap, pullback.lift_fst]

/-- A lift of the pair has the second map as second end. -/
theorem liftAsMap_snd :
    liftAsMap f g a ha b hb ≫ mapOver.postcomp p (snd f g).left (Over.w _) =
      stdSimplex.isTerminalObj₀.from _ ≫ mapOver.point b hb := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
    mapOver.whiskerLeft_forgetBase_ev_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_point_ev, whiskerLeft_fst_assoc, ← pairs_snd, ← Category.assoc,
    mapOver.ev_comp, Category.assoc, pairMap, pullback.lift_snd]

/-- The paths between the images among all paths of maps. -/
abbrev pathsInclusion : hoPullback (fstImage f a ha) (sndImage g b hb) ⟶
    hoPullback (mapOver.postcomp p f.left (Over.w f)) (mapOver.postcomp p g.left (Over.w g)) :=
  hoPullback.map (mapOver.point a ha) (mapOver.point b hb) (𝟙 _) (Category.comp_id _)
    (Category.comp_id _)

/-- A lift as a path between the images. -/
def liftsToPaths : mapOver (pairMap a ha b hb) (pairs f g) ⟶
    hoPullback (fstImage f a ha) (sndImage g b hb) :=
  hoPullback.mk (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)
    (liftAsMap f g a ha b hb ≫ toMapOverHoPullback f g p ≫ hoPullback.path _ _)
    (by
      have h := congrArg ((liftAsMap f g a ha b hb ≫ toMapOverHoPullback f g p) ≫ ·)
        (hoPullback.condition₀ (mapOver.postcomp p f.left (Over.w f))
          (mapOver.postcomp p g.left (Over.w g)))
      simp only [Category.assoc, toMapOverHoPullback_fst_assoc] at h
      simp only [Category.assoc]
      rw [← h, fstImage, ← Category.assoc, ← Category.assoc, liftAsMap_fst])
    (by
      have h := congrArg ((liftAsMap f g a ha b hb ≫ toMapOverHoPullback f g p) ≫ ·)
        (hoPullback.condition₁ (mapOver.postcomp p f.left (Over.w f))
          (mapOver.postcomp p g.left (Over.w g)))
      simp only [Category.assoc, toMapOverHoPullback_snd_assoc] at h
      simp only [Category.assoc]
      rw [← h, sndImage, ← Category.assoc, ← Category.assoc, liftAsMap_snd])

/-- The path of a lift among all paths of maps. -/
@[reassoc]
theorem liftsToPaths_inclusion :
    liftsToPaths f g a ha b hb ≫ pathsInclusion f g a ha b hb =
      liftAsMap f g a ha b hb ≫ toMapOverHoPullback f g p := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, hoPullback.map_fst, toMapOverHoPullback_fst,
      liftAsMap_fst, ← Category.assoc, liftsToPaths, hoPullback.mk_fst]
  · rw [Category.assoc, Category.assoc, hoPullback.map_snd, toMapOverHoPullback_snd,
      liftAsMap_snd, ← Category.assoc, liftsToPaths, hoPullback.mk_snd]
  · have e : pathsInclusion f g a ha b hb ≫ hoPullback.path _ _ = hoPullback.path _ _ :=
      (hoPullback.map_path ..).trans (by simp [CategoryTheory.Functor.map_id])
    rw [Category.assoc, e, liftsToPaths, hoPullback.mk_path, Category.assoc]

instance : Mono (pathsInclusion f g a ha b hb) := by
  refine ⟨fun z z' h ↦ hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_⟩
  have h' := congrArg (· ≫ hoPullback.path _ _) h
  simpa [CategoryTheory.Functor.map_id] using h'

/-- The map of a path between the images, over the base. -/
abbrev pathAsMap : hoPullback (fstImage f a ha) (sndImage g b hb) ⟶
    mapOver p (pathFibreProduct f g).hom :=
  pathsInclusion f g a ha b hb ≫ inv (toMapOverHoPullback f g p)

/-- The first end of a path between the images. -/
theorem pathAsMap_fst :
    pathAsMap f g a ha b hb ≫ mapOver.postcomp p (fst f g).left (Over.w _) =
      stdSimplex.isTerminalObj₀.from _ ≫ mapOver.point a ha := by
  rw [Category.assoc, ← toMapOverHoPullback_fst, IsIso.inv_hom_id_assoc, hoPullback.map_fst]
  exact congrArg (· ≫ _) (hom_point_ext _ _)

/-- The second end of a path between the images. -/
theorem pathAsMap_snd :
    pathAsMap f g a ha b hb ≫ mapOver.postcomp p (snd f g).left (Over.w _) =
      stdSimplex.isTerminalObj₀.from _ ≫ mapOver.point b hb := by
  rw [Category.assoc, ← toMapOverHoPullback_snd, IsIso.inv_hom_id_assoc, hoPullback.map_snd]
  exact congrArg (· ≫ _) (hom_point_ext _ _)

/-- A path between the images as a lift. -/
def pathsToLifts : hoPullback (fstImage f a ha) (sndImage g b hb) ⟶
    mapOver (pairMap a ha b hb) (pairs f g) :=
  mapOver.curry _ _ ((S ◁ pathAsMap f g a ha b hb) ≫ mapOver.ev p _) (by
    refine pullback.hom_ext ?_ ?_
    · have h := congrArg (fun φ ↦ (S ◁ φ) ≫ mapOver.ev p X.hom) (pathAsMap_fst f g a ha b hb)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_postcomp_ev, mapOver.whiskerLeft_point_ev, whiskerLeft_fst_assoc] at h
      simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, pairs_fst, pairMap,
        pullback.lift_fst] using h
    · have h := congrArg (fun φ ↦ (S ◁ φ) ≫ mapOver.ev p U.hom) (pathAsMap_snd f g a ha b hb)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_postcomp_ev, mapOver.whiskerLeft_point_ev, whiskerLeft_fst_assoc] at h
      simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, pairs_snd, pairMap,
        pullback.lift_snd] using h)

/-- The map of a path as a lift. -/
@[reassoc]
theorem pathsToLifts_asMap :
    pathsToLifts f g a ha b hb ≫ liftAsMap f g a ha b hb = pathAsMap f g a ha b hb := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_forgetBase_ev,
    pathsToLifts, mapOver.whiskerLeft_curry_ev]

/-- **Lifts of a pair are paths between the images.** -/
def liftsIso : mapOver (pairMap a ha b hb) (pairs f g) ≅
    hoPullback (fstImage f a ha) (sndImage g b hb) where
  hom := liftsToPaths f g a ha b hb
  inv := pathsToLifts f g a ha b hb
  hom_inv_id := by
    rw [← cancel_mono (liftAsMap f g a ha b hb), Category.assoc, pathsToLifts_asMap,
      Category.id_comp, ← Category.assoc, liftsToPaths_inclusion, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_mono (pathsInclusion f g a ha b hb), Category.assoc, liftsToPaths_inclusion,
      pathsToLifts_asMap_assoc, Category.id_comp, IsIso.inv_hom_id, Category.comp_id]

/-- The path of a lift. -/
theorem liftsIso_hom_path :
    (liftsIso f g a ha b hb).hom ≫ hoPullback.path _ _ =
      curry ((Δ[1] ◁ liftAsMap f g a ha b hb) ≫ mapOverPath f g p) := by
  rw [curry_natural_left, ← toMapOverHoPullback_path f g p]
  change liftsToPaths f g a ha b hb ≫ _ = _
  rw [liftsToPaths, hoPullback.mk_path]

variable {B' S₁ : SSet.{u}} {X' U' V' : Over B'} {f' : X' ⟶ V'} {g' : U' ⟶ V'} {p₁ : S₁ ⟶ B'}
  {a' : S₁ ⟶ X'.left} {ha' : a' ≫ X'.hom = p₁} {b' : S₁ ⟶ U'.left} {hb' : b' ≫ U'.hom = p₁}
  {f g a ha b hb}

/-- **Maps of lifts are maps of paths.**  Two maps to lifts correspond by a map `F` of the spaces
of maps as soon as their paths do. -/
theorem liftsIso_naturality (F : mapOver p V.hom ⟶ mapOver p₁ V'.hom)
    (h₀ : fstImage f a ha ≫ F = fstImage f' a' ha')
    (h₁ : sndImage g b hb ≫ F = sndImage g' b' hb') {K : SSet.{u}}
    (φ : K ⟶ mapOver (pairMap a ha b hb) (pairs f g))
    (ψ : K ⟶ mapOver (pairMap a' ha' b' hb') (pairs f' g'))
    (hψ : Δ[1] ◁ (ψ ≫ liftAsMap f' g' a' ha' b' hb') ≫ mapOverPath f' g' p₁ =
      Δ[1] ◁ (φ ≫ liftAsMap f g a ha b hb) ≫ mapOverPath f g p ≫ F) :
    ψ ≫ (liftsIso f' g' a' ha' b' hb').hom =
      φ ≫ (liftsIso f g a ha b hb).hom ≫ hoPullback.map (𝟙 _) (𝟙 _) F
        (h₀.trans (Category.id_comp _).symm) (h₁.trans (Category.id_comp _).symm) := by
  refine hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (liftsIso_hom_path ..)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path ..)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (liftsIso_hom_path ..))))))).symm
  rw [← curry_natural_left, ← curry_natural_right, ← curry_natural_left, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hψ]

end pathFibreProduct

end LanglandsSpectral

namespace LanglandsSpectral.IsDiscreteLeftFibration

open InfinityCat.IsDiscreteLeftFibration

variable {B R S E : SSet.{u}} {r : R ⟶ B} {p : S ⟶ B} {n : S ⟶ R} {q : E ⟶ R} {q' : E ⟶ B}

/-- **Paths of maps keep their parameter in a discrete left fibration.** -/
theorem isIso_hoPullback_map_forgetBase (hr : IsDiscreteLeftFibration r) (hn : n ≫ r = p)
    (hq : q ≫ r = q') (x y : (Δ[0] : SSet.{u}) ⟶ mapOver n q) :
    IsIso (hoPullback.map (f := x) (g := y) (f' := x ≫ mapOver.forgetBase hn hq)
      (g' := y ≫ mapOver.forgetBase hn hq) (𝟙 _) (𝟙 _) (mapOver.forgetBase hn hq)
      (Category.id_comp _).symm (Category.id_comp _).symm) := by
  let x' := x ≫ mapOver.forgetBase hn hq
  let y' := y ≫ mapOver.forgetBase hn hq
  let u := uncurry (hoPullback.path x' y')
  let w := (S ◁ u) ≫ mapOver.ev p q'
  have hw : w ≫ q = fst _ _ ≫ n := by
    let b : (S ⊗ hoPullback x' y') ⊗ Δ[1] ≅ S ⊗ (Δ[1] ⊗ hoPullback x' y') :=
      α_ _ _ _ ≪≫ whiskerLeftIso S (β_ _ _)
    rw [← cancel_epi b.hom]
    refine (hr.eq_fst_comp_of_homotopy (b := fst S (hoPullback x' y') ≫ p) _ ?_).trans ?_
    · simp only [w, Category.assoc, hq, mapOver.ev_comp, b]
      simp
    · have h : ι₀ ≫ b.hom = S ◁ pathSpace.incl _ 0 := by
        rw [pathSpace.incl_zero]
        apply CartesianMonoidalCategory.hom_ext
        · simp [b]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [b]
      rw [reassoc_of% h]
      simp only [w, ← Category.assoc (S ◁ pathSpace.incl _ 0)]
      rw [← MonoidalCategory.whiskerLeft_comp, ← pathSpace.comp_ev, ← hoPullback.condition₀]
      simp only [x', MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [mapOver.whiskerLeft_forgetBase_ev_assoc, mapOver.ev_comp]
      simp only [b, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_fst_assoc]
      exact (congrArg (· ≫ n) (associator_hom_fst _ _ _)).symm.trans (Category.assoc _ _ _)
  let v := mapOver.curry n q w hw
  have hv : v ≫ mapOver.forgetBase hn hq = u := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_forgetBase_ev,
      mapOver.whiskerLeft_curry_ev]
  refine ⟨hoPullback.mk (hoPullback.fst x' y') (hoPullback.snd x' y') (curry v) ?_ ?_, ?_, ?_⟩
  · rw [← cancel_mono (mapOver.forgetBase hn hq), pathSpace.comp_ev, uncurry_curry,
      Category.assoc, Category.assoc, hv, ← pathSpace.comp_ev]
    exact hoPullback.condition₀ x' y'
  · rw [← cancel_mono (mapOver.forgetBase hn hq), pathSpace.comp_ev, uncurry_curry,
      Category.assoc, Category.assoc, hv, ← pathSpace.comp_ev]
    exact hoPullback.condition₁ x' y'
  · let μ := hoPullback.map (f := x) (g := y) (f' := x') (g' := y') (𝟙 _) (𝟙 _)
      (mapOver.forgetBase hn hq) (Category.id_comp _).symm (Category.id_comp _).symm
    have e : (Δ[1] : SSet.{u}) ◁ μ ≫ v = uncurry (hoPullback.path x y) := by
      refine (cancel_mono (mapOver.forgetBase hn hq)).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) hv).trans ((uncurry_natural_left _ _).symm.trans ?_)
      exact (congrArg uncurry (hoPullback.map_path ..)).trans (uncurry_natural_right _ _)
    refine hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.mk_path ..)).trans ?_)
    refine (curry_natural_left _ _).symm.trans ((congrArg curry e).trans ?_)
    exact (curry_uncurry _).trans (Category.id_comp _).symm
  · refine hoPullback.hom_ext (hom_point_ext _ _) (hom_point_ext _ _) ?_
    rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.id_comp,
      ← curry_natural_right, hv, curry_uncurry]

end LanglandsSpectral.IsDiscreteLeftFibration

end
