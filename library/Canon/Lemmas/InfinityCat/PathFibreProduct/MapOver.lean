import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.RelativeFibre

/-!
# Maps over the base into fibre products by paths

Maps over the base from a fixed simplicial set into a fibre product by paths are the homotopy
fibre product of the spaces of maps into the two factors: a path lying over constant paths of the
base is a path of maps over the base.

## Main definitions and results

* `InfinityCat.pathFibreProduct.toMapOverHoPullback`: the comparison, an isomorphism, with both
  projections.
* `InfinityCat.pathFibreProduct.precomp_toMapOverHoPullback`: it is natural in the source.
* `InfinityCat.pathFibreProduct.evalTo_toFibreHoPullback`: at a vertex it is the comparison of
  fibres.
* `InfinityCat.relFibre.mapTo`: maps of relative fibres over a given image of the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B S S' : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) (p : S ⟶ B)

/-- The paths of maps over the base, the interval first. -/
def mapOverPath : Δ[1] ⊗ mapOver p (pathFibreProduct f g).hom ⟶ mapOver p V.hom :=
  mapOver.curry p V.hom
    ((S ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (mapOver.ev p (pathFibreProduct f g).hom ▷ Δ[1]) ≫ homotopy f g)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, homotopy_hom, whiskerRight_fst_assoc,
        mapOver.ev_comp]
      simp only [← Category.assoc]
      congr 1)

/-- The path of a map over the base is the path at each point of its values. -/
theorem whiskerLeft_mapOverPath_ev :
    (S ◁ mapOverPath f g p) ≫ mapOver.ev p V.hom =
      (S ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (mapOver.ev p (pathFibreProduct f g).hom ▷ Δ[1]) ≫ homotopy f g :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- The ends of the paths are the images of the two projections. -/
theorem incl_mapOverPath :
    pathSpace.incl _ 0 ≫ mapOverPath f g p =
        mapOver.postcomp p (fst f g).left (Over.w _) ≫ mapOver.postcomp p f.left (Over.w f) ∧
      pathSpace.incl _ 1 ≫ mapOverPath f g p =
        mapOver.postcomp p (snd f g).left (Over.w _) ≫ mapOver.postcomp p g.left (Over.w g) := by
  constructor <;> refine mapOver.hom_ext _ _ ?_ <;>
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, whiskerLeft_mapOverPath_ev, mapOver.whiskerLeft_postcomp_ev,
      ← Category.assoc (S ◁ mapOver.postcomp _ _ _), mapOver.whiskerLeft_postcomp_ev,
      Category.assoc]
  · rw [← ι₀_homotopy, ← ι₀_comp_assoc, pathSpace.incl_zero]
    simp only [← Category.assoc]
    congr 2
  · rw [← ι₁_homotopy, ← ι₁_comp_assoc, pathSpace.incl_one]
    simp only [← Category.assoc]
    congr 2

/-- **Maps into a fibre product by paths to the homotopy fibre product of maps into the
factors.** -/
def toMapOverHoPullback : mapOver p (pathFibreProduct f g).hom ⟶
    hoPullback (mapOver.postcomp p f.left (Over.w f)) (mapOver.postcomp p g.left (Over.w g)) :=
  hoPullback.mk (mapOver.postcomp p (fst f g).left (Over.w _))
    (mapOver.postcomp p (snd f g).left (Over.w _)) (curry (mapOverPath f g p))
    (by rw [pathSpace.comp_ev, uncurry_curry, (incl_mapOverPath f g p).1])
    (by rw [pathSpace.comp_ev, uncurry_curry, (incl_mapOverPath f g p).2])

/-- The first projection of the comparison. -/
@[reassoc (attr := simp)]
theorem toMapOverHoPullback_fst :
    toMapOverHoPullback f g p ≫ hoPullback.fst _ _ =
      mapOver.postcomp p (fst f g).left (Over.w _) :=
  hoPullback.mk_fst ..

/-- The second projection of the comparison. -/
@[reassoc (attr := simp)]
theorem toMapOverHoPullback_snd :
    toMapOverHoPullback f g p ≫ hoPullback.snd _ _ =
      mapOver.postcomp p (snd f g).left (Over.w _) :=
  hoPullback.mk_snd ..

/-- The path of the comparison. -/
@[reassoc (attr := simp)]
theorem toMapOverHoPullback_path :
    toMapOverHoPullback f g p ≫ hoPullback.path _ _ = curry (mapOverPath f g p) :=
  hoPullback.mk_path ..

/-- A map over the base into the fibre product by paths is determined by its image. -/
instance mono_toMapOverHoPullback : Mono (toMapOverHoPullback f g p) := by
  refine ⟨fun {Z} z z' h ↦ mapOver.hom_ext _ _ (hom_ext ?_ ?_ ?_)⟩
  · have h' := congrArg (fun φ ↦ (S ◁ (φ ≫ hoPullback.fst _ _)) ≫ mapOver.ev p X.hom) h
    simpa only [Category.assoc, toMapOverHoPullback_fst, MonoidalCategory.whiskerLeft_comp,
      mapOver.whiskerLeft_postcomp_ev] using h'
  · have h' := congrArg (fun φ ↦ (S ◁ (φ ≫ hoPullback.snd _ _)) ≫ mapOver.ev p U.hom) h
    simpa only [Category.assoc, toMapOverHoPullback_snd, MonoidalCategory.whiskerLeft_comp,
      mapOver.whiskerLeft_postcomp_ev] using h'
  · have h' := congrArg (fun φ ↦ (α_ _ _ _).hom ≫ (S ◁ (β_ _ _).hom) ≫
      (S ◁ uncurry (φ ≫ hoPullback.path _ _)) ≫ mapOver.ev p V.hom) h
    simp only [Category.assoc, toMapOverHoPullback_path, uncurry_natural_left, uncurry_curry,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_mapOverPath_ev] at h'
    have e : ∀ w : Z ⟶ mapOver p (pathFibreProduct f g).hom,
        (α_ S Z Δ[1]).hom ≫ (S ◁ (β_ Z Δ[1]).hom) ≫ (S ◁ Δ[1] ◁ w) ≫ (S ◁ (β_ _ _).hom) ≫
          (α_ _ _ _).inv = (S ◁ w) ▷ Δ[1] := fun w ↦ by ext <;> simp
    rw [reassoc_of% (e z), reassoc_of% (e z')] at h'
    simpa only [comp_whiskerRight, Category.assoc] using h'

/-- Maps to the factors and a path between their images give a map to maps into the fibre product
by paths. -/
theorem exists_of_mapOverPaths {K : SSet.{u}} (a : K ⟶ mapOver p X.hom)
    (b : K ⟶ mapOver p U.hom) (q : Δ[1] ⊗ K ⟶ mapOver p V.hom)
    (h₀ : pathSpace.incl K 0 ≫ q = a ≫ mapOver.postcomp p f.left (Over.w f))
    (h₁ : pathSpace.incl K 1 ≫ q = b ≫ mapOver.postcomp p g.left (Over.w g)) :
    ∃ ψ : K ⟶ mapOver p (pathFibreProduct f g).hom,
      ψ ≫ mapOver.postcomp p (fst f g).left (Over.w _) = a ∧
        ψ ≫ mapOver.postcomp p (snd f g).left (Over.w _) = b ∧
          Δ[1] ◁ ψ ≫ mapOverPath f g p = q := by
  let T : Over B := Over.mk (CartesianMonoidalCategory.fst S K ≫ p)
  let x : T ⟶ X := Over.homMk ((S ◁ a) ≫ mapOver.ev p X.hom) (by
    simp [T, mapOver.ev_comp])
  let y : T ⟶ U := Over.homMk ((S ◁ b) ≫ mapOver.ev p U.hom) (by
    simp [T, mapOver.ev_comp])
  let G : T.left ⊗ Δ[1] ⟶ V.left :=
    (α_ S K Δ[1]).hom ≫ (S ◁ (β_ K Δ[1]).hom) ≫ (S ◁ q) ≫ mapOver.ev p V.hom
  have hG : G ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ T.hom := by
    simp [G, T, mapOver.ev_comp]
  have hs : ι₀ ≫ G = x.left ≫ f.left := by
    have h := congrArg (fun φ ↦ (S ◁ φ) ≫ mapOver.ev p V.hom) h₀
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev] at h
    change _ = ((S ◁ a) ≫ mapOver.ev p X.hom) ≫ f.left
    rw [Category.assoc, ← h, pathSpace.incl_zero]
    simp only [G, T, ← Category.assoc]
    congr 2
  have ht : ι₁ ≫ G = y.left ≫ g.left := by
    have h := congrArg (fun φ ↦ (S ◁ φ) ≫ mapOver.ev p V.hom) h₁
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev] at h
    change _ = ((S ◁ b) ≫ mapOver.ev p U.hom) ≫ g.left
    rw [Category.assoc, ← h, pathSpace.incl_one]
    simp only [G, T, ← Category.assoc]
    congr 2
  let w := ofPath x y G hG hs ht
  let ψ : K ⟶ mapOver p (pathFibreProduct f g).hom := mapOver.curry p _ w.left (Over.w w)
  have hψ : (S ◁ ψ) ≫ mapOver.ev p (pathFibreProduct f g).hom = w.left :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  refine ⟨ψ, mapOver.hom_ext _ _ ?_, mapOver.hom_ext _ _ ?_, mapOver.hom_ext _ _ ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      reassoc_of% hψ, ← Over.comp_left, ofPath_fst]
    rfl
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      reassoc_of% hψ, ← Over.comp_left, ofPath_snd]
    rfl
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_mapOverPath_ev,
      ← cancel_epi (S ◁ (β_ K Δ[1]).hom), ← cancel_epi (α_ S K Δ[1]).hom]
    have e : (α_ S K Δ[1]).hom ≫ (S ◁ (β_ K Δ[1]).hom) ≫ (S ◁ Δ[1] ◁ ψ) ≫ (S ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv = (S ◁ ψ) ▷ Δ[1] := by ext <;> simp
    rw [reassoc_of% e, ← comp_whiskerRight_assoc, hψ, ofPath_homotopy]

instance isIso_toMapOverHoPullback : IsIso (toMapOverHoPullback f g p) := by
  let a := hoPullback.fst (mapOver.postcomp p f.left (Over.w f))
    (mapOver.postcomp p g.left (Over.w g))
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := exists_of_mapOverPaths f g p a
    (hoPullback.snd (mapOver.postcomp p f.left (Over.w f))
      (mapOver.postcomp p g.left (Over.w g)))
    (uncurry (hoPullback.path (mapOver.postcomp p f.left (Over.w f))
      (mapOver.postcomp p g.left (Over.w g))))
    (by rw [← pathSpace.comp_ev]; exact (hoPullback.condition₀ _ _).symm)
    (by rw [← pathSpace.comp_ev]; exact (hoPullback.condition₁ _ _).symm)
  have hψ : ψ ≫ toMapOverHoPullback f g p = 𝟙 _ := by
    refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
    · rw [Category.assoc, toMapOverHoPullback_fst, hψ₁, Category.id_comp]
    · rw [Category.assoc, toMapOverHoPullback_snd, hψ₂, Category.id_comp]
    · rw [Category.assoc, toMapOverHoPullback_path, uncurry_natural_left, uncurry_curry, hψ₃,
        Category.id_comp]
  exact ⟨ψ, (cancel_mono (toMapOverHoPullback f g p)).1 (by
    rw [Category.assoc, hψ, Category.comp_id, Category.id_comp]), hψ⟩

/-- The comparison commutes with restriction along a map of sources. -/
theorem precomp_toMapOverHoPullback {p' : S' ⟶ B} (j : S' ⟶ S) (hj : j ≫ p = p') :
    mapOver.precomp j hj (pathFibreProduct f g).hom ≫ toMapOverHoPullback f g p' =
      toMapOverHoPullback f g p ≫ hoPullback.map (mapOver.precomp j hj X.hom)
        (mapOver.precomp j hj U.hom) (mapOver.precomp j hj V.hom)
        (mapOver.postcomp_precomp j hj _ _) (mapOver.postcomp_precomp j hj _ _) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [mapOver.postcomp_precomp]
  · simp [mapOver.postcomp_precomp]
  · rw [Category.assoc, toMapOverHoPullback_path, ← curry_natural_left, Category.assoc,
      hoPullback.map_path, toMapOverHoPullback_path_assoc, ← curry_natural_right]
    rfl

/-- At a vertex the comparison is the one of the fibres. -/
theorem evalTo_toFibreHoPullback {b : B _⦋0⦌} {v : S _⦋0⦌} (hv : p.app _ v = b) :
    toMapOverHoPullback f g p ≫ hoPullback.map (mapOver.evalTo X.hom hv)
        (mapOver.evalTo U.hom hv) (mapOver.evalTo V.hom hv)
        (mapOver.postcomp_evalTo _ f.left (Over.w f) hv)
        (mapOver.postcomp_evalTo _ g.left (Over.w g) hv) =
      mapOver.evalTo (pathFibreProduct f g).hom hv ≫ toFibreHoPullback f g b := by
  refine hoPullback.hom_ext ?_ ?_ (uncurry_injective (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  · rw [Category.assoc, hoPullback.map_fst, toMapOverHoPullback_fst_assoc, Category.assoc]
    exact (mapOver.postcomp_evalTo _ (fst f g).left (Over.w _) hv).trans
      (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _).symm)
  · rw [Category.assoc, hoPullback.map_snd, toMapOverHoPullback_snd_assoc, Category.assoc]
    exact (mapOver.postcomp_evalTo _ (snd f g).left (Over.w _) hv).trans
      (congrArg (_ ≫ ·) (hoPullback.mk_snd _ _ _ _ _).symm)
  · have hev : ∀ W : Over B, mapOver.evalTo W.hom hv ≫ pullback.fst _ _ =
        CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ mapOver.ev p W.hom := fun W ↦ by
      simp only [mapOver.evalTo, mapOver.pointIso, Category.assoc, pullback.lift_fst]
      rfl
    rw [Category.assoc, hoPullback.map_path, toMapOverHoPullback_path_assoc,
      ← curry_natural_right, uncurry_curry, Category.assoc, Category.assoc]
    rw [show toFibreHoPullback f g b ≫ hoPullback.path _ _ = curry (fibrePath f g b) from
      hoPullback.mk_path _ _ _ _ _, uncurry_natural_left, uncurry_curry, Category.assoc,
      fibrePath, pullback.lift_fst, hev, BraidedCategory.braiding_naturality_right_assoc,
      ← comp_whiskerRight_assoc, hev]
    have e : mapOverPath f g p ≫ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) =
        CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ (S ◁ mapOverPath f g p) := by
      ext <;> simp
    rw [reassoc_of% e, whiskerLeft_mapOverPath_ev]
    simp only [comp_whiskerRight, ← Category.assoc]
    congr 2

end InfinityCat.pathFibreProduct

namespace InfinityCat.relFibre

variable {B K K' : SSet.{u}} {p : K ⟶ B} {p' : K' ⟶ B} {b : B _⦋0⦌} {v : K _⦋0⦌} {v' : K' _⦋0⦌}
  (hv : p.app _ v = b) {F F' : Over B} {x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)}
  {y : Δ[0] ⟶ pullback F'.hom (SSet.const (X := Δ[0]) b)}

/-- The map of relative fibres of a map of left fibrations, over a given image of the point. -/
def mapTo (f : F ⟶ F') (h : x ≫ overFibreMap f b = y) : relFibre hv F x ⟶ relFibre hv F' y :=
  pullback.map _ _ _ _ (mapOver.postcomp p f.left (Over.w f)) (𝟙 _) (overFibreMap f b)
    (mapOver.postcomp_evalTo _ _ _ hv).symm (by rw [Category.id_comp, h])

/-- The underlying map of the map over a given image. -/
@[reassoc (attr := simp)]
theorem mapTo_fst (f : F ⟶ F') (h : x ≫ overFibreMap f b = y) :
    mapTo hv f h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p f.left (Over.w f) :=
  pullback.lift_fst _ _ _

/-- The map over a given image commutes with restriction. -/
theorem mapTo_restrict (f : F ⟶ F') (h : x ≫ overFibreMap f b = y) (j : K' ⟶ K) (hj : j ≫ p = p')
    (hjv : j.app _ v' = v) (hv' : p'.app _ v' = b) :
    mapTo hv f h ≫ restrict hv y j hj hjv hv' =
      restrict hv x j hj hjv hv' ≫ mapTo hv' f h := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp [mapOver.postcomp_precomp]

end InfinityCat.relFibre

namespace InfinityCat.pathFibreProduct

variable {B S S' : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {p : S ⟶ B} {b : B _⦋0⦌}
  {v : S _⦋0⦌} (hv : p.app _ v = b)
  {x : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)}
  {x₁ : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
  {x₂ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b)}
  {y : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
  (h₁ : x₁ ≫ overFibreMap f b = y) (h₂ : x₂ ≫ overFibreMap g b = y)
  (hx : x ≫ toFibreHoPullback f g b = hoPullback.lift (h₁.trans h₂.symm))

include hx in
/-- The projections and the path of a point with constant path. -/
theorem projections_of_constantPath :
    x ≫ overFibreMap (fst f g) b = x₁ ∧ x ≫ overFibreMap (snd f g) b = x₂ ∧
      (Δ[1] ◁ x) ≫ fibrePath f g b = CartesianMonoidalCategory.snd _ _ ≫ y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [toFibreHoPullback] using congrArg (· ≫ hoPullback.fst _ _) hx
  · simpa [toFibreHoPullback] using congrArg (· ≫ hoPullback.snd _ _) hx
  · have h := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _)) hx
    simp only [toFibreHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
      uncurry_curry, hoPullback.lift_path] at h
    rw [h, pathSpace.const, uncurry_curry, ← h₁]
    simp

/-- The path of maps of a point of a relative fibre is stationary at the vertex. -/
theorem mapOverPath_evalTo :
    mapOverPath f g p ≫ mapOver.evalTo V.hom hv =
      (Δ[1] ◁ mapOver.evalTo (pathFibreProduct f g).hom hv) ≫ fibrePath f g b := by
  have h := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _))
    (evalTo_toFibreHoPullback f g p hv)
  simp only [toFibreHoPullback, Category.assoc, hoPullback.map_path, hoPullback.mk_path,
    toMapOverHoPullback_path_assoc, ← curry_natural_right, uncurry_curry, uncurry_natural_left]
    at h
  exact h

end InfinityCat.pathFibreProduct

end
