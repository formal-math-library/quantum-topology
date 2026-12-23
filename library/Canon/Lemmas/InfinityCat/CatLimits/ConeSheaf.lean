import Canon.Lemmas.InfinityCat.CatLimits.LegCongr
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheaf

/-!
# Cones over the pullbacks of a diagram form a sheaf on simplices

For a diagram `p` on `K` and a simplicial set `D`, the maps to `K` together with a cone with
apex `D` over the pullback of `p` form a sheaf on simplices.

## Main definitions and results

* `InfinityCat.ConeData.pullback`: the cone over a further pullback.
* `InfinityCat.coneSheaf p D`: the functor, with `InfinityCat.coneSheafComap` the change of apex.
* `InfinityCat.isSheafOnSimplices_coneSheaf`: it is a sheaf on simplices.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The pullback of a diagram along a map of shapes. -/
noncomputable abbrev pullDiagram {L : SSet.{u}} (q : L ⟶ K) :
    SSet.uliftFunctor.{u + 1, u}.obj L ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map q ≫ p

variable {p} {D : SSet.{u}}

/-- A cone over the pullback along a composite from one over the pullback along the second
map. -/
noncomputable def ConeData.pullback {L L' : SSet.{u}} (g : L' ⟶ L) {q : L ⟶ K}
    (c : ConeData (pullDiagram p q) D) : ConeData (pullDiagram p (g ≫ q)) D where
  leg {e} σ j {_} v t := c.leg (g.app e σ) j v t
  leg_map {e} σ j {_ _} θ v t := c.leg_map (g.app e σ) j θ v t
  leg_comp {e} σ i j {_} v w t := c.leg_comp (g.app e σ) i j v w t
  leg_push {e _} φ σ j {d} v t :=
    (congrArg (fun x => (⟨_, c.leg x j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d))
      (NatTrans.naturality_apply g φ σ)).trans (c.leg_push φ (g.app e σ) j v t)
  leg_mem_core {e} σ j {_} v t := c.leg_mem_core (g.app e σ) j v t

/-- The cones over the pullbacks of a diagram, with their maps to the shape. -/
@[ext (iff := false)]
structure PulledCone (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (D L : SSet.{u}) :
    Type u where
  /-- The map to the shape. -/
  base : L ⟶ K
  /-- The cone. -/
  cone : ConeData (pullDiagram p base) D

/-- Pulled cones with the same map and the same values are equal. -/
theorem PulledCone.ext_leg {L : SSet.{u}} {x y : PulledCone p D L} (h : x.base = y.base)
    (h' : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : Idx.{u} e) (d : SimplexCategoryᵒᵖ)
      (v : (BotStages e j).obj d) (t : D.obj d),
      (⟨_, x.cone.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
        ⟨_, y.cone.leg σ j v t⟩) : x = y := by
  obtain ⟨q, c⟩ := x
  obtain ⟨q', c'⟩ := y
  obtain rfl : q = q' := h
  congr 1
  refine ConeData.ext ?_
  funext e σ j d v t
  exact CatObj.eq_of_sigma_eq (h' e σ j d v t)

/-- Equal pulled cones have equal values. -/
theorem PulledCone.sigma_leg {L : SSet.{u}} {x y : PulledCone p D L} (h : x = y)
    {e : SimplexCategoryᵒᵖ} (σ : L.obj e) (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages e j).obj d) (t : D.obj d) :
    (⟨_, x.cone.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, y.cone.leg σ j v t⟩ := by
  subst h
  rfl

variable (p) in
/-- The cones over the pullbacks of a diagram, as a contravariant functor of the shape. -/
noncomputable def coneSheaf (D : SSet.{u}) : SSet.{u}ᵒᵖ ⥤ Type u where
  obj L := PulledCone p D L.unop
  map g := ↾fun x => ⟨g.unop ≫ x.base, x.cone.pullback g.unop⟩
  map_id L := by
    apply ConcreteCategory.hom_ext
    intro x
    exact PulledCone.ext_leg (Category.id_comp _) fun _ _ _ _ _ _ => rfl
  map_comp g g' := by
    apply ConcreteCategory.hom_ext
    intro x
    exact PulledCone.ext_leg (Category.assoc _ _ _) fun _ _ _ _ _ _ => rfl

/-- The change of apex of pulled cones. -/
noncomputable def coneSheafComap {D' : SSet.{u}} (f : D' ⟶ D) (L : SSet.{u}ᵒᵖ)
    (x : (coneSheaf p D).obj L) : (coneSheaf p D').obj L :=
  ⟨x.base, x.cone.comap f⟩

theorem coneSheafComap_map {D' : SSet.{u}} (f : D' ⟶ D) {L L' : SSet.{u}ᵒᵖ} (g : L ⟶ L')
    (x : (coneSheaf p D).obj L) :
    coneSheafComap f L' ((coneSheaf p D).map g x) =
      (coneSheaf p D').map g (coneSheafComap f L x) :=
  rfl

variable (p) in
/-- The cones over the pullbacks of a diagram form a sheaf on simplices. -/
theorem isSheafOnSimplices_coneSheaf (D : SSet.{u}) :
    IsSheafOnSimplices (coneSheaf p D) := by
  intro L x hx
  obtain ⟨q, hq, hq'⟩ := isSheafOnSimplices_yoneda K L (fun n s => (x n s).base)
    fun m n θ s => congrArg PulledCone.base (hx m n θ s)
  let at' : ∀ {e : SimplexCategoryᵒᵖ}, L.obj e → PulledCone p D (SSet.stdSimplex.obj e.unop) :=
    fun {e} σ => x e.unop.len (yonedaEquiv.symm σ)
  have hobj : ∀ {e : SimplexCategoryᵒᵖ} (σ : L.obj e) (j : Idx.{u} e),
      (simplexValue (pullDiagram p (at' σ).base) (topSimplex e)).obj ⟨j⟩ =
        (simplexValue (pullDiagram p q) σ).obj ⟨j⟩ := by
    intro e σ j
    refine congrArg (fun z => (simplexValue p z).obj ⟨j⟩) ?_
    refine (congrArg (fun φ : SSet.stdSimplex.obj e.unop ⟶ K => φ.app e (topSimplex e))
      (hq e.unop.len (yonedaEquiv.symm σ)).symm).trans ?_
    exact congrArg (q.app e) (yonedaEquiv.apply_symm_apply σ)
  have hval : ∀ {e : SimplexCategoryᵒᵖ} (σ : L.obj e) {i j : Idx.{u} e}
      {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d),
      chainValue (simplexValue (pullDiagram p (at' σ).base) (topSimplex e)) d ⟨i, j, w⟩ =
        chainValue (simplexValue (pullDiagram p q) σ) d ⟨i, j, w⟩ := by
    intro e σ i j d w
    refine congrArg (fun z => chainValue (simplexValue p z) d ⟨i, j, w⟩) ?_
    refine (congrArg (fun φ : SSet.stdSimplex.obj e.unop ⟶ K => φ.app e (topSimplex e))
      (hq e.unop.len (yonedaEquiv.symm σ)).symm).trans ?_
    exact congrArg (q.app e) (yonedaEquiv.apply_symm_apply σ)
  let c : ConeData (pullDiagram p q) D :=
    { leg := fun {e} σ j {d} v t =>
        CatObj.castPt (hobj σ j) ((at' σ).cone.leg (topSimplex e) j v t)
      leg_map := fun {e} σ j {d d'} θ v t => by
        refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
        rw [ConeData.leg_map]
        exact CatObj.map_congr θ (CatObj.mk_castPt _ _).symm
      leg_comp := fun {e} σ i j {d} v w t => by
        refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
        rw [ConeData.leg_comp]
        exact CatObj.act_congr (hval σ w) (CatObj.mk_castPt _ _).symm
      leg_push := fun {e e'} φ σ j {d} v t => by
        refine (CatObj.mk_castPt _ _).trans (Eq.trans ?_ (CatObj.mk_castPt _ _).symm)
        have h : (coneSheaf p D).map (SSet.stdSimplex.map φ.unop).op (at' σ) =
            at' (L.map φ σ) := by
          refine (hx _ _ (SSet.stdSimplex.map φ.unop) (yonedaEquiv.symm σ)).trans ?_
          exact congrArg (x e'.unop.len) (yonedaEquiv_symm_naturality_left φ.unop σ)
        refine (PulledCone.sigma_leg h (topSimplex e') j v t).symm.trans ?_
        refine Eq.trans ?_ ((at' σ).cone.leg_push φ (topSimplex e) j v t)
        exact (at' σ).cone.leg_congr (stdSimplex_map_topSimplex φ) rfl t
      leg_mem_core := fun {e} σ j {d} v t =>
        CatObj.mem_core_congr (CatObj.mk_castPt _ _).symm ((at' σ).cone.leg_mem_core _ j v t) }
  refine ⟨⟨q, c⟩, fun n s => ?_, fun y hy => ?_⟩
  · refine PulledCone.ext_leg (hq n s) fun e σ j d v t => (CatObj.mk_castPt _ _).trans ?_
    have h : (coneSheaf p D).map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)).op (x n s) =
        at' (s.app e σ) := by
      refine (hx _ _ (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)) s).trans
        (congrArg (x e.unop.len) ?_)
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp]
      refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply _).symm
      exact congrArg (s.app e) ((yonedaEquiv_map _).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply σ))
    refine (PulledCone.sigma_leg h (topSimplex e) j v t).symm.trans
      ((x n s).cone.leg_congr ?_ rfl t)
    exact (yonedaEquiv_map _).trans (SSet.stdSimplex.objEquiv.symm_apply_apply σ)
  · refine PulledCone.ext_leg (hq' _ fun n s => congrArg PulledCone.base (hy n s))
      fun e σ j d v t => Eq.trans ?_ (CatObj.mk_castPt _ _).symm
    refine Eq.trans ?_ (PulledCone.sigma_leg (hy e.unop.len (yonedaEquiv.symm σ))
      (topSimplex e) j v t)
    exact y.cone.leg_congr (yonedaEquiv.apply_symm_apply σ).symm rfl t

end InfinityCat
