import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatElements.StageChains
import Canon.Lemmas.InfinityCat.CatLimits.LegCongr
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The values of the elements of a diagram of infinity-categories

An element over a simplex gives, at every vertex, values at the chains of stages there in the
infinity-category at that vertex.

## Main definitions and results

* `InfinityCat.catValue`: the values, with `InfinityCat.catValue_map`,
  `InfinityCat.catValue_comp`, `InfinityCat.catValue_push`.
* `InfinityCat.catElement`: the element with given values.
* `InfinityCat.catElements_ext`: elements with the same base and values are equal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {e e' d d' : SimplexCategoryᵒᵖ}

/-- The value of an element at a chain of stages at a vertex of its base simplex. -/
noncomputable def catValue (x : (catElements p).obj e) (j : Idx.{u} e)
    (v : (StageChains j).obj d) : ((simplexValue p x.1).obj ⟨j⟩).carrier.obj d :=
  (x.2.diagram ⟨j⟩).app d v

/-- The values of an element commute with the simplicial operators. -/
theorem catValue_map (x : (catElements p).obj e) (j : Idx.{u} e) (θ : d ⟶ d')
    (v : (StageChains j).obj d) :
    catValue x j ((StageChains j).map θ v) =
      ((simplexValue p x.1).obj ⟨j⟩).carrier.map θ (catValue x j v) :=
  NatTrans.naturality_apply (x.2.diagram ⟨j⟩) θ v

/-- The values of an element are compatible with extension by chains of paths. -/
theorem catValue_comp (x : (catElements p).obj e) {i j : Idx.{u} e}
    (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    catValue x j (StageChains.comp v w) =
      CatObj.act (((simplexValue p x.1).map ⟨i⟩ ⟨j⟩).app d w) (catValue x i v) :=
  congrArg (fun φ : (StageChains i ⊗ Chains i j : SSet.{u}) ⟶
      CatObj.forget.obj ((simplexValue p x.1).obj ⟨j⟩) =>
    φ.app d (show (StageChains i ⊗ Chains i j : SSet.{u}).obj d from (v, w)))
    (x.2.diagram_act ⟨i⟩ ⟨j⟩)

/-- Equal elements over equal functors have equal values. -/
theorem sigma_diagram_congr
    {σ σ' : EnrichedFunctor SSet.{u} (SimplicialThickening (Idx.{u} e)) CatObj.{u}} (h : σ = σ')
    {c : ElementCone CatObj.forget σ} {c' : ElementCone CatObj.forget σ'} (hc : HEq c c')
    (j : Idx.{u} e) (v : (StageChains j).obj d) :
    (⟨σ.obj ⟨j⟩, (c.diagram ⟨j⟩).app d v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨σ'.obj ⟨j⟩, (c'.diagram ⟨j⟩).app d v⟩ := by
  subst h
  obtain rfl := eq_of_heq hc
  rfl

/-- The values of a face or degeneracy of an element. -/
theorem catValue_push (φ : e ⟶ e') (x : (catElements p).obj e) (j : Idx.{u} e')
    (v : (StageChains j).obj d) :
    (⟨_, catValue ((catElements p).map φ x) j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, catValue x (idxMap φ j) (StageChains.push (idxMap φ) v)⟩ :=
  sigma_diagram_congr (c' := x.2.map (idxMap φ)) (simplexValue_map p φ x.1) (eqRec_heq _ _) j v

/-- Equal elements and equal chains have equal values. -/
theorem catValue_congr {x x' : (catElements p).obj e} (hx : x = x') {j j' : Idx.{u} e}
    {v : (StageChains j).obj d} {v' : (StageChains j').obj d}
    (hv : (⟨j, v⟩ : Σ k : Idx.{u} e, (StageChains k).obj d) = ⟨j', v'⟩) :
    (⟨_, catValue x j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, catValue x' j' v'⟩ := by
  subst hx
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hv
  obtain rfl := eq_of_heq h
  rfl

/-- An operator that fixes the support of a chain of stages does not change the value. -/
theorem catValue_map_eq (φ : e ⟶ e) (x : (catElements p).obj e) {j : Idx.{u} e}
    (v : (StageChains j).obj d) (hv : ∀ y ∈ StageChains.support v, idxMap φ y = y) :
    (⟨_, catValue ((catElements p).map φ x) j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, catValue x j v⟩ :=
  (catValue_push φ x j v).trans (catValue_congr rfl (StageChains.sigma_push_eq (idxMap φ) v hv))

/-- Two elements with the same image under an operator that fixes the support of a chain of
stages have the same value on it. -/
theorem catValue_eq_of_map_eq (φ : e ⟶ e) {x x' : (catElements p).obj e}
    (h : (catElements p).map φ x = (catElements p).map φ x') {j : Idx.{u} e}
    (v : (StageChains j).obj d) (hv : ∀ y ∈ StageChains.support v, idxMap φ y = y) :
    (⟨_, catValue x j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, catValue x' j v⟩ :=
  ((catValue_map_eq φ x v hv).symm.trans (catValue_congr h rfl)).trans
    (catValue_map_eq φ x' v hv)

/-- Elements with the same base and the same values are equal. -/
theorem catElements_ext {x x' : (catElements p).obj e} (hb : x.1 = x'.1)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (j : Idx.{u} e) (v : (StageChains j).obj d),
      (⟨_, catValue x j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, catValue x' j v⟩) :
    x = x' := by
  obtain ⟨b, c⟩ := x
  obtain ⟨b', c'⟩ := x'
  obtain rfl : b = b' := hb
  refine congrArg (Sigma.mk b) (Subtype.ext (funext fun j => ?_))
  ext d v
  exact CatObj.eq_of_sigma_eq (h d j.as v)

/-- Over a degeneracy of a vertex the chains of paths act trivially. -/
theorem sigma_act_of_degenerate {x : K.obj e} {s : K _⦋0⦌}
    (hx : x = K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op s) {i j : Idx.{u} e}
    (w : (Chains i j).obj d) (z : ((simplexValue p x).obj ⟨i⟩).carrier.obj d) :
    (⟨_, CatObj.act (((simplexValue p x).map ⟨i⟩ ⟨j⟩).app d w) z⟩ :
      Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, z⟩ := by
  subst hx
  let o : Idx.{u} (op ⦋0⦌) := ⟨(0 : Fin 1)⟩
  have hw : chainValue (simplexValue p (K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op s)) d
      ⟨i, j, w⟩ = chainValue (simplexValue p s) d ⟨o, o, Chains.id o _⟩ :=
    (simplexValue_sigma_push _ s w).trans
      (congrArg (fun q => chainValue (simplexValue p s) d ⟨o, o, q⟩) (Chains.eq_id _))
  have hX : (simplexValue p (K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op s)).obj ⟨i⟩ =
      (simplexValue p s).obj ⟨o⟩ := by
    rw [simplexValue_map]
    rfl
  refine (CatObj.act_congr hw (CatObj.mk_castPt hX z).symm).trans ?_
  rw [map_app_chainsId, CatObj.act_sId, CatObj.mk_castPt]

variable (p) in
/-- The element over a simplex with the given values. -/
noncomputable def catElement (σ : K.obj e)
    (val : ∀ (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ}, (StageChains j).obj d →
      ((simplexValue p σ).obj ⟨j⟩).carrier.obj d)
    (hmap : ∀ (j : Idx.{u} e) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
      (v : (StageChains j).obj d),
      val j ((StageChains j).map θ v) = ((simplexValue p σ).obj ⟨j⟩).carrier.map θ (val j v))
    (hcomp : ∀ (i j : Idx.{u} e) {d : SimplexCategoryᵒᵖ} (v : (StageChains i).obj d)
      (w : (Chains i j).obj d), val j (StageChains.comp v w) =
        CatObj.act (((simplexValue p σ).map ⟨i⟩ ⟨j⟩).app d w) (val i v)) :
    (catElements p).obj e :=
  ⟨σ, ⟨fun j => { app := fun d => ↾(fun v => val j.as v)
                  naturality := fun d d' θ => by
                    ext v
                    exact hmap j.as θ v },
    fun i j => by
      ext d x
      exact hcomp i.as j.as x.1 x.2⟩⟩

end InfinityCat
