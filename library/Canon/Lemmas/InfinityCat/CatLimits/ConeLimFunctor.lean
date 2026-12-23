import Canon.Lemmas.InfinityCat.CatLimits.ConeLifting
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver
import Canon.Lemmas.InfinityCat.CatLimits.UniversalCone

/-!
# The cones as a functor of the shape

The simplicial sets of cones over the pullbacks of a diagram of infinity-categories form a
contravariant functor of the simplicial sets over its shape, and at every dimension it is a sheaf
on simplices.

## Main definitions and results

* `InfinityCat.coneLimMap`: the restriction of cones to a stated diagram.
* `InfinityCat.coneLimFunctor`, `InfinityCat.isSheafOnSimplicesOver_coneLimFunctor`.
* `InfinityCat.CatObj.act_constSimplex`: the values of a constant simplex of maps.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

namespace CatObj

/-- The values of the constant simplex at a map are those of the map. -/
theorem act_constSimplex {X Y : CatObj.{u}} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : X.carrier.obj d) :
    act (constSimplex f d) x = (f : X.carrier ⟶ Y.carrier).app d x :=
  rfl

end CatObj

variable {L L' L'' : SSet.{u}} {P : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ CatInfty.{u}}
  {P' : SSet.uliftFunctor.{u + 1, u}.obj L' ⟶ CatInfty.{u}}

/-- The restriction of cones along a map of shapes over the target. -/
noncomputable def coneLimMap (g : L' ⟶ L) (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ P = P') :
    coneLim P ⟶ coneLim P' :=
  ({ app := fun _ => ↾(ConeData.shapeMap g), naturality := fun _ _ _ => rfl } :
    coneLim P ⟶ coneLim (SSet.uliftFunctor.{u + 1, u}.map g ≫ P)) ≫ eqToHom (by rw [h])

/-- The restriction of cones as a morphism of infinity-categories. -/
noncomputable def coneApexMap (g : L' ⟶ L) (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ P = P') :
    coneApex P ⟶ coneApex P' :=
  coneLimMap g h

/-- The values of a restricted cone. -/
theorem coneLimMap_leg (g : L' ⟶ L) (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ P = P')
    {n : SimplexCategoryᵒᵖ} (c : (coneLim P).obj n) {e : SimplexCategoryᵒᵖ} (σ : L'.obj e)
    (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ} (v : (BotStages e j).obj d)
    (t : (SSet.stdSimplex.obj n.unop).obj d) :
    (⟨_, ((coneLimMap g h).app n c : ConeData P' _).leg σ j v t⟩ :
        Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, (c : ConeData P _).leg (g.app e σ) j v t⟩ := by
  subst h
  rfl

/-- Cones over equal diagrams with the same values are equal. -/
theorem coneLim_ext {n : SimplexCategoryᵒᵖ} {c c' : (coneLim P).obj n}
    (h : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : Idx.{u} e) (d : SimplexCategoryᵒᵖ)
      (v : (BotStages e j).obj d) (t : (SSet.stdSimplex.obj n.unop).obj d),
      (⟨_, (c : ConeData P _).leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
        ⟨_, (c' : ConeData P _).leg σ j v t⟩) : c = c' := by
  refine ConeData.ext ?_
  funext e σ j d v t
  exact CatObj.eq_of_sigma_eq (h e σ j d v t)

/-- The values of the universal strict cone. -/
theorem act_map_coneStrictCone {e : SimplexCategoryᵒᵖ} (σ : L.obj e) (j : Idx.{u} e)
    {d d' : SimplexCategoryᵒᵖ} (s : (Chains (⊥ : WithBot (Idx.{u} e)) ↑j).obj d) (φ : d ⟶ d')
    (x : (coneApex P).carrier.obj d') :
    CatObj.act ((sHom _ _).map φ ((coneStrictCone P).app σ j s)) x =
      (coneUniv P).leg σ j (BotStages.ofChain ((Chains _ _).map φ s)) x := by
  exact CatObj.act_map_simplexOfFamily
    (fun d' φ x => (coneUniv P).leg σ j (BotStages.ofChain ((Chains _ _).map φ s)) x)
    (fun {_ _} θ φ x => by
      rw [Functor.map_comp_apply, BotStages.ofChain_map]
      exact (coneUniv P).leg_map σ j θ _ x)
    (fun x => (coneUniv P).leg_mem_core σ j _ x) φ x

/-- The universal strict cone restricted along a map of shapes is the universal strict cone
composed with the restriction of cones. -/
theorem coneStrictCone_restrict_app (g : L' ⟶ L)
    (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ P = P') {e : SimplexCategoryᵒᵖ} (σ : L'.obj e)
    (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (⊥ : WithBot (Idx.{u} e)) ↑j).obj d) :
    (⟨_, sComp (constSimplex (coneApexMap g h) d)
      ((coneStrictCone P').app σ j s)⟩ : Σ Y : CatObj.{u}, (sHom (coneApex P) Y).obj d) =
      ⟨_, (coneStrictCone P).app (g.app e σ) j s⟩ := by
  subst h
  refine congrArg (Sigma.mk _) (CatObj.ext_act fun d' φ x => ?_)
  refine (congrArg (CatObj.act · x) (sComp_map φ _ _)).trans ?_
  refine (CatObj.act_sComp _ _ _).trans ?_
  rw [map_constSimplex, CatObj.act_constSimplex]
  exact (act_map_coneStrictCone (P := SSet.uliftFunctor.{u + 1, u}.map g ≫ P) σ j s φ _).trans
    (act_map_coneStrictCone (P := P) (g.app e σ) j s φ x).symm

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The pullback of a diagram along a map over the shape. -/
theorem uliftMap_comp_pullDiagram {A B : Over K} (g : B ⟶ A) :
    SSet.uliftFunctor.{u + 1, u}.map g.left ≫ pullDiagram p A.hom = pullDiagram p B.hom := by
  rw [pullDiagram, ← Functor.map_comp_assoc, Over.w]

/-- The cones over the pullbacks of a diagram, as a functor of the simplicial set over the
shape. -/
noncomputable def coneLimFunctor : (Over K)ᵒᵖ ⥤ SSet.{u} where
  obj A := coneLim (pullDiagram p A.unop.hom)
  map {A B} g := coneLimMap g.unop.left (uliftMap_comp_pullDiagram p g.unop)
  map_id A := by
    ext n c
    exact coneLim_ext fun e σ j d v t => coneLimMap_leg _ _ c σ j v t
  map_comp {A B C} g h := by
    ext n c
    refine coneLim_ext fun e σ j d v t => (coneLimMap_leg _ _ c σ j v t).trans ?_
    exact ((coneLimMap_leg h.unop.left (uliftMap_comp_pullDiagram p h.unop)
      ((coneLimMap g.unop.left (uliftMap_comp_pullDiagram p g.unop)).app n c) σ j v t).trans
      (coneLimMap_leg g.unop.left (uliftMap_comp_pullDiagram p g.unop) c _ j v t)).symm

/-- A simplex of cones over a pullback, with the map to the shape. -/
noncomputable abbrev pulledConeOf (A : Over K) {n : SimplexCategoryᵒᵖ}
    (c : ((coneLimFunctor p).obj (op A)).obj n) :
    PulledCone p (SSet.stdSimplex.obj n.unop) A.left :=
  ⟨A.hom, c⟩

/-- At every dimension the cones over the pullbacks form a sheaf on simplices. -/
theorem isSheafOnSimplicesOver_coneLimFunctor (m : ℕ) :
    IsSheafOnSimplicesOver
      (coneLimFunctor p ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)) := by
  intro A x hx
  have hmap : ∀ {B C : Over K} (g : C ⟶ B) (c : ((coneLimFunctor p).obj (op B)).obj (op ⦋m⦌)),
      (coneSheaf p _).map g.left.op (pulledConeOf p B c) =
        pulledConeOf p C (((coneLimFunctor p).map g.op).app _ c) := fun g c =>
    PulledCone.ext_leg (Over.w g) fun e σ j d v t => (coneLimMap_leg g.left (uliftMap_comp_pullDiagram p g) c σ j v t).symm
  obtain ⟨⟨q, c⟩, hc, hc'⟩ := isSheafOnSimplices_coneSheaf p (SSet.stdSimplex.obj ⦋m⦌) A.left
    (fun n t => pulledConeOf p (Over.mk (t ≫ A.hom)) (x n t)) fun k n θ t => by
      refine (hmap (Over.homMk θ : Over.mk ((θ ≫ t) ≫ A.hom) ⟶ Over.mk (t ≫ A.hom))
        (x n t)).trans ?_
      exact congrArg (pulledConeOf p (Over.mk ((θ ≫ t) ≫ A.hom))) (hx k n θ t)
  obtain rfl : q = A.hom :=
    (isSheafOnSimplices_yoneda K).hom_ext fun n t => congrArg PulledCone.base (hc n t)
  refine ⟨c, fun n t => ?_, fun c' hc₁ => ?_⟩
  · exact coneLim_ext fun e σ j d v t' => PulledCone.sigma_leg
      ((hmap (Over.homMk t : Over.mk (t ≫ A.hom) ⟶ A) c).symm.trans (hc n t)) σ j v t'
  · exact coneLim_ext fun e σ j d v t' => PulledCone.sigma_leg
      (hc' (pulledConeOf p A c') fun n t =>
        (hmap (Over.homMk t : Over.mk (t ≫ A.hom) ⟶ A) c').trans
          (congrArg (pulledConeOf p (Over.mk (t ≫ A.hom))) (hc₁ n t))) σ j v t'

end InfinityCat
