import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Hom.WithTopBot

/-!
# Strict cocones in a coherent nerve

A diagram in the homotopy coherent nerve of a simplicial category sends every simplex of its
shape to a simplicial functor on the thickening of the vertices of the simplex.  A strict cocone
with apex an object `a` extends all these functors, compatibly, to a new greatest element that
goes to `a`.

A chain of paths to the new element has, in each of its sets, a last element before the new one.
A simplex of maps out of the apex, restricted along these last elements, composes with a strict
cocone to one with a new apex; this is how the simplices of a mapping space act on cocones.

## Main definitions

* `CoherentNerve.StrictCocone p a`: the strict cocones under `p` with apex `a`.
* `CoherentNerve.Chains.lastIndex`: the last elements before the new one of the sets of a chain.
* `CoherentNerve.StrictCocone.comap`, `CoherentNerve.StrictCocone.postcomp`: restriction of the
  shape, and composition with a family of maps out of the apex.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

namespace Chains

variable {J J' : Type v} [LinearOrder J] [LinearOrder J']

/-- In a path to the new greatest element some element before it is the greatest. -/
theorem exists_isGreatest_coe [Finite J] {i : J}
    (P : SimplicialThickening.mk (↑i : WithTop J) ⟶ SimplicialThickening.mk ⊤) :
    ∃ x, IsGreatest {x : J | (↑x : WithTop J) ∈ P.I} x := by
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image {x : J | (↑x : WithTop J) ∈ P.I} (fun x => x)
    (Set.toFinite _) ⟨i, P.left⟩
  exact ⟨x, hx, hmax⟩

/-- The last element before the new greatest element of a path to it. -/
noncomputable def lastBefore [Finite J] {i : J}
    (P : SimplicialThickening.mk (↑i : WithTop J) ⟶ SimplicialThickening.mk ⊤) : J :=
  (exists_isGreatest_coe P).choose

theorem isGreatest_lastBefore [Finite J] {i : J}
    (P : SimplicialThickening.mk (↑i : WithTop J) ⟶ SimplicialThickening.mk ⊤) :
    IsGreatest {x : J | (↑x : WithTop J) ∈ P.I} (lastBefore P) :=
  (exists_isGreatest_coe P).choose_spec

/-- The last elements before the new greatest element of the sets of a chain of paths to it. -/
noncomputable def lastIndex [Finite J] {i : J} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑i : WithTop J) ⊤).obj d) : Fin (d.unop.len + 1) →o J where
  toFun k := lastBefore (s.obj k)
  monotone' _ _ h := (isGreatest_lastBefore _).2
    ((s.map (homOfLE h)).1.1.1 (isGreatest_lastBefore _).1)

theorem isGreatest_lastIndex [Finite J] {i : J} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑i : WithTop J) ⊤).obj d) (k : Fin (d.unop.len + 1)) :
    IsGreatest {x : J | (↑x : WithTop J) ∈ (s.obj k).I} (lastIndex s k) :=
  isGreatest_lastBefore _

theorem lastIndex_map [Finite J] {i : J} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains (↑i : WithTop J) ⊤).obj d) :
    lastIndex ((Chains _ _).map θ s) = (lastIndex s).comp θ.unop.toOrderHom :=
  OrderHom.ext _ _ (funext fun k =>
    ((isGreatest_lastIndex _ k).unique (isGreatest_lastIndex s (θ.unop.toOrderHom k))))

/-- A path before it does not change the last element. -/
theorem lastIndex_comp [Finite J] {i j : J} {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d)
    (s : (Chains (↑j : WithTop J) ⊤).obj d) :
    lastIndex (comp (push WithTop.coeOrderHom.toOrderHom w) s) = lastIndex s := by
  refine OrderHom.ext _ _ (funext fun k => (isGreatest_lastIndex _ k).unique
    ⟨Or.inr (isGreatest_lastIndex s k).1, fun x hx => ?_⟩)
  rcases hx with ⟨y, hy, hyx⟩ | hx
  · obtain rfl : y = x := WithTop.coe_injective hyx
    exact ((w.obj k).le_right y hy).trans ((isGreatest_lastIndex s k).2 (s.obj k).left)
  · exact (isGreatest_lastIndex s k).2 hx

/-- The last element of the image of a chain is the image of the last element. -/
theorem lastIndex_push [Finite J] [Finite J'] (φ : J' →o J) {i : J'} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑i : WithTop J') ⊤).obj d) :
    lastIndex (i := φ i) (push φ.withTopMap s) = φ.comp (lastIndex s) := by
  refine OrderHom.ext _ _ (funext fun k => (isGreatest_lastIndex _ k).unique
    ⟨⟨_, (isGreatest_lastIndex s k).1, rfl⟩, fun x hx => ?_⟩)
  obtain ⟨y, hy, hyx⟩ := hx
  induction y using WithTop.recTopCoe with
  | top => exact absurd hyx WithTop.top_ne_coe
  | coe y =>
    obtain rfl : φ y = x := WithTop.coe_injective hyx
    exact φ.monotone ((isGreatest_lastIndex s k).2 hy)

end Chains

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K K' : SSet.{v}}

/-- A strict cocone with apex `a` under a diagram `p` in the coherent nerve of `C`: for every
simplex `σ` of the shape and every vertex `j` of it, the values on the chains of paths from `j`
to a new greatest element, as maps into `a`, compatible with the values of `p` and with the
simplicial operators of the shape. -/
@[ext]
structure StrictCocone (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C) (a : C) where
  /-- The value on a chain from the vertex `j`. -/
  app {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    (sHom ((p.app e ⟨σ⟩).obj ⟨j⟩) a).obj d
  app_map {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    app σ j ((Chains _ _).map θ s) = (sHom ((p.app e ⟨σ⟩).obj ⟨j⟩) a).map θ (app σ j s)
  app_comp {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (i j : ULift.{v} (Fin (e.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d)
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    app σ i (Chains.comp (Chains.push WithTop.coeOrderHom.toOrderHom w) s) =
      sComp (((p.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d w) (app σ j s)
  app_push {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e)
    (j : ULift.{v} (Fin (e'.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e'.unop.len + 1)))) ⊤).obj d) :
    (⟨_, app (K.map φ σ) j s⟩ : Σ b : C, (sHom b a).obj d) =
      ⟨_, app σ (φ.unop.toOrderHom.uliftMap j)
        (Chains.push φ.unop.toOrderHom.uliftMap.withTopMap s)⟩

namespace StrictCocone

variable {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a b : C}

/-- The restriction of a strict cocone along a map of shapes. -/
@[simps]
def comap (g : K' ⟶ K) (U : StrictCocone p a) :
    StrictCocone (SSet.uliftFunctor.{u, v}.map g ≫ p) a where
  app {e} σ j {d} s := U.app (g.app e σ) j s
  app_map {e} σ j {d d'} θ s := U.app_map (g.app e σ) j θ s
  app_comp {e} σ i j {d} w s := U.app_comp (g.app e σ) i j w s
  app_push {e e'} φ σ j {d} s := by
    refine Eq.trans ?_ (U.app_push φ (g.app e σ) j s)
    exact congrArg (fun z => (⟨(p.app e' ⟨z⟩).obj ⟨j⟩, U.app z j s⟩ : Σ b : C, (sHom b a).obj d))
      (NatTrans.naturality_apply g φ σ)

/-- The indices of a simplex of `Δ[m]` at the last elements of a chain. -/
noncomputable def lastMap {m : SimplexCategory} {e d : SimplexCategoryᵒᵖ}
    (β : (SSet.stdSimplex.{v}.obj m).obj e) {j : ULift.{v} (Fin (e.unop.len + 1))}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) : d.unop ⟶ m :=
  SimplexCategory.Hom.mk
    ((SSet.stdSimplex.objEquiv β).toOrderHom.comp (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩
      (Chains.lastIndex s)))

/-- The composite of a strict cocone with a simplex of maps out of its apex, which is read at
the last elements of the chains through a map of the shape to the standard simplex. -/
noncomputable def postcomp (U : StrictCocone p a) {m : SimplexCategory}
    (β : K ⟶ SSet.stdSimplex.obj m) (f : (sHom a b).obj (op m)) : StrictCocone p b where
  app {e} σ j {d} s := sComp (U.app σ j s) ((sHom a b).map (lastMap (β.app e σ) s).op f)
  app_map {e} σ j {d d'} θ s := by
    rw [sComp_map, U.app_map, ← Functor.map_comp_apply]
    refine congrArg (fun h : d'.unop ⟶ m => sComp _ ((sHom a b).map h.op f)) ?_
    unfold lastMap
    rw [Chains.lastIndex_map]
    rfl
  app_comp {e} σ i j {d} w s := by
    rw [← sComp_assoc, U.app_comp]
    refine congrArg (fun h : d.unop ⟶ m => sComp _ ((sHom a b).map h.op f)) ?_
    unfold lastMap
    rw [Chains.lastIndex_comp]
  app_push {e e'} φ σ j {d} s := by
    have h : lastMap (β.app e' (K.map φ σ)) s =
        lastMap (β.app e σ) (j := φ.unop.toOrderHom.uliftMap j)
          (Chains.push φ.unop.toOrderHom.uliftMap.withTopMap s) := by
      unfold lastMap
      rw [NatTrans.naturality_apply]
      erw [Chains.lastIndex_push]
      rfl
    rw [h]
    exact congrArg (fun z : Σ c : C, (sHom c a).obj d =>
      (⟨z.1, sComp z.2 ((sHom a b).map _ f)⟩ : Σ c : C, (sHom c b).obj d)) (U.app_push φ σ j s)

/-- The value of a composite with a family of maps. -/
theorem postcomp_app (U : StrictCocone p a) {m : SimplexCategory}
    (β : K ⟶ SSet.stdSimplex.obj m) (f : (sHom a b).obj (op m)) {e : SimplexCategoryᵒᵖ}
    (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    (U.postcomp β f).app σ j s = sComp (U.app σ j s) ((sHom a b).map (lastMap (β.app e σ) s).op f) :=
  rfl

end StrictCocone

end CoherentNerve
