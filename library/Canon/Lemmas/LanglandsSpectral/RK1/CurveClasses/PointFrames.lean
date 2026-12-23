import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.FrameTransition
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.UniversalFrames

/-!
# Frames on an affine prestack from a frame at one of its points

Let a map from a corepresented functor of points send the universal point to `x`.  A frame at the
value at `x` gives natural frames on the affine prestack.  Their lifts restrict to those of the
restricted frames, and the element of the pairs of two of them is the transition at `x`.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main definitions and results

* `LanglandsSpectral.FrameTorsor.pointFrames`;
* `frameLift_pointFrames_restrict`, `pairLift_pointFrames_element`.
-/

universe u

open CategoryTheory
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsSpectral.FrameTorsor

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {F P : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k} (hF : F.CorepresentableBy R)
  (f : (ofFunctor P).toBasedCategory ⥤ᵇ X.toBasedCategory) (α : F ⟶ P) (x : P.obj R)
  (hα : α.app R (hF.homEquiv (𝟙 R)) = x)

/-- The point `x` as the image of the universal point. -/
def toUniversalImage :
    (P.elementsMk R x : (ofFunctor P).obj) ⟶ (ofFunctorMap α).obj (universalPoint hF) :=
  CategoryOfElements.homMk (P.elementsMk R x) (P.elementsMk R (α.app R (hF.homEquiv (𝟙 R))))
    (𝟙 R) (by
      change P.map (𝟙 R) x = α.app R (hF.homEquiv (𝟙 R))
      rw [hα]
      exact ConcreteCategory.congr_hom (P.map_id R) x)

/-- Natural frames from a frame at `x`. -/
def pointFrames (φ : Frame G X.toFinal (f.obj (P.elementsMk R x))) (u : (ofFunctor F).obj) :
    Frame G X.toFinal (((ofFunctorMap α).comp f).obj u) :=
  extendFrame hF ((ofFunctorMap α).comp f)
    ((frames G X.toFinal).map (f.map (toUniversalImage hF α x hα)) φ) u

/-- The frames are natural. -/
theorem pointFrames_map (φ : Frame G X.toFinal (f.obj (P.elementsMk R x)))
    {u v : (ofFunctor F).obj} (m : u ⟶ v) :
    (frames G X.toFinal).map (((ofFunctorMap α).comp f).map m) (pointFrames G hF f α x hα φ u) =
      pointFrames G hF f α x hα φ v :=
  extendFrame_map _ _ _ m

/-- Transports of a frame along maps of points with the same map of algebras agree. -/
theorem heq_frames_map {a u u' : (ofFunctor P).obj} (hu : u = u') (m : a ⟶ u) (m' : a ⟶ u')
    (hm : HEq m.1 m'.1) (φ : Frame G X.toFinal (f.obj a)) :
    HEq ((frames G X.toFinal).map (f.map m) φ) ((frames G X.toFinal).map (f.map m') φ) := by
  subst hu
  obtain rfl : m = m' := CategoryOfElements.ext _ _ _ (eq_of_heq hm)
  rfl

/-- **The lift by restricted frames is the restriction of the lift.** -/
theorem frameLift_pointFrames_restrict {F' : CommAlgCat.{u} k ⥤ Type u} {S : CommAlgCat.{u} k}
    (hF' : F'.CorepresentableBy S) (β : F' ⟶ F) (γ : F' ⟶ P) (hγ : β ≫ α = γ) (y : P.obj S)
    (hy : γ.app S (hF'.homEquiv (𝟙 S)) = y) (ρ : R ⟶ S)
    (hρ : β.app S (hF'.homEquiv (𝟙 S)) = hF.homEquiv ρ) (hxy : P.map ρ x = y)
    (φ : Frame G X.toFinal (f.obj (P.elementsMk R x))) :
    ((ofFunctorMap β).comp (frameLift G ((ofFunctorMap α).comp f) (pointFrames G hF f α x hα φ)
        (pointFrames_map G hF f α x hα φ))).toFunctor =
      (frameLift G ((ofFunctorMap γ).comp f)
        (pointFrames G hF' f γ y hy ((frames G X.toFinal).map (f.map
          (CategoryOfElements.homMk (P.elementsMk R x) (P.elementsMk S y) ρ hxy)) φ))
        (pointFrames_map G hF' f γ y hy _)).toFunctor := by
  subst hγ
  have key := frameLift_congr (G := G) hF'
    (f := (ofFunctorMap β).comp ((ofFunctorMap α).comp f))
    (f' := (ofFunctorMap (β ≫ α)).comp f) rfl
    (φ := fun u => pointFrames G hF f α x hα φ ((ofFunctorMap β).obj u))
    (fun {u v} m => pointFrames_map G hF f α x hα φ ((ofFunctorMap β).map m))
    (φ' := pointFrames G hF' f (β ≫ α) y hy ((frames G X.toFinal).map (f.map
      (CategoryOfElements.homMk (P.elementsMk R x) (P.elementsMk S y) ρ hxy)) φ))
    (fun {u v} m => pointFrames_map G hF' f (β ≫ α) y hy _ m) ?_
  · exact congrArg BasedFunctor.toFunctor key
  refine HEq.trans ?_ (heq_of_eq (extendFrame_universalPoint hF' _ _).symm)
  simp only [pointFrames, extendFrame]
  refine (heq_of_eq (Functor.map_comp_apply (frames G X.toFinal) _ _ φ).symm).trans
    (HEq.trans ?_ (heq_of_eq (Functor.map_comp_apply (frames G X.toFinal) _ _ φ)))
  change HEq ((frames G X.toFinal).map (f.map _ ≫ f.map _) φ)
    ((frames G X.toFinal).map (f.map _ ≫ f.map _) φ)
  refine (heq_of_eq (congrArg (fun t => (frames G X.toFinal).map t φ) (f.map_comp _ _).symm)).trans
    (HEq.trans ?_ (heq_of_eq (congrArg (fun t => (frames G X.toFinal).map t φ) (f.map_comp _ _))))
  refine heq_frames_map G f rfl _ _ (heq_of_eq ?_) φ
  change 𝟙 R ≫ hF.homEquiv.symm (β.app S (hF'.homEquiv (𝟙 S))) = ρ ≫ 𝟙 S
  rw [hρ, Equiv.symm_apply_apply, Category.id_comp, Category.comp_id]

variable {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))

/-- **The element of the pairs is the transition at `x`.** -/
theorem pairLift_pointFrames_element (φ ψ : Frame G X.toFinal (f.obj (P.elementsMk R x)))
    (θ : F ⟶ A) (hθ : θ.app R (hF.homEquiv (𝟙 R)) =
      A.map (eqToHom (f.w_obj (P.elementsMk R x)))
        (frameTransition G e he (f.obj (P.elementsMk R x)) φ ψ)) :
    ((pairLift G e he ((ofFunctorMap α).comp f) (pointFrames G hF f α x hα φ)
        (pointFrames_map G hF f α x hα φ) (pointFrames G hF f α x hα ψ)
        (pointFrames_map G hF f α x hα ψ)).comp (pairElement G)).toFunctor =
      (ofFunctorMap θ).toFunctor := by
  refine toFunctor_eq_ofFunctorMap hF _ θ ?_
  rw [hθ]
  let m := toUniversalImage hF α x hα
  let y := f.obj ((ofFunctorMap α).obj (universalPoint hF))
  have key : ∀ (q : X.p.obj y ⟶ R) (φ' ψ' : Frame G X.toFinal y),
      φ' = (frames G X.toFinal).map (f.map m) φ → ψ' = (frames G X.toFinal).map (f.map m) ψ →
      A.map q (frameTransition G e he y φ' ψ') =
        A.map (X.p.map (f.map m) ≫ q) (frameTransition G e he _ φ ψ) := by
    rintro q _ _ rfl rfl
    rw [← frameTransition_map]
    exact (Functor.map_comp_apply A _ _ _).symm
  refine (key _ _ _ (extendFrame_universalPoint hF _ _) (extendFrame_universalPoint hF _ _)).trans
    (congrArg (fun t => A.map t (frameTransition G e he _ φ ψ)) ?_)
  refine (congrArg (· ≫ _) (Functor.congr_hom f.w m)).trans ?_
  have h : ∀ {a b c d : CommAlgCat.{u} k} (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h₄ : a = d),
      (eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ := by
    rintro a b c d rfl rfl rfl h₄
    simp
  exact h _ _ _ _

end LanglandsSpectral.FrameTorsor

end
