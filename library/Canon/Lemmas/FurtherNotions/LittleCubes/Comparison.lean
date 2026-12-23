/-
The infinity-operad of little cubes as an operadic nerve.
-/
import Canon.Lemmas.FoundationalLemmas.LittleCubes.InertLifts
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve
import Canon.Lemmas.FurtherNotions.LittleCubes.RectilinearOperad

/-!
# The infinity-operad of little cubes as an operadic nerve

The infinity-operad of little `k`-cubes is the nerve of the topological category of operators, with
objects `⟨n⟩` and spaces of morphisms `∐_α ∏_j Rect(□^k × α⁻¹{j}, □^k)`.  It is isomorphic, over the
nerve of pointed finite sets, to the operadic nerve of the simplicial operad with one colour whose
operations are the singular simplices of the spaces of rectilinear embeddings.

## Main definitions and results

* `FurtherNotions.LittleCubes.nerveIso k`: the isomorphism, with `nerveIso_hom_comp_proj`.

See more: Lurie, *Higher algebra*, 5.1.0.3.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat
open ColoredOperad.Tensor (fiber)
open FurtherNotions.SimplicialOperad (Operators atDim operadicNerve operadicNerveProj)

noncomputable section

namespace FurtherNotions.LittleCubes

variable {k : ℕ}

/-- The point of the space of morphisms at a point of the standard simplex. -/
def evalAt {X Y : Operators (operad k)} {d : SimplexCategoryᵒᵖ} (φ : atDim X d ⟶ atDim Y d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : Maps k X.len Y.len :=
  ⟨φ.base, fun j => TopCat.toSSetObjEquiv (TopCat.of (Rect k _)) d (φ.mul j) t⟩

/-- The point of the space of morphisms depends continuously on the point of the standard simplex.
-/
theorem continuous_evalAt {X Y : Operators (operad k)} {d : SimplexCategoryᵒᵖ}
    (φ : atDim X d ⟶ atDim Y d) : Continuous (evalAt φ) :=
  continuous_sigmaMk.comp (continuous_pi fun j =>
    (TopCat.toSSetObjEquiv (TopCat.of (Rect k _)) d (φ.mul j)).continuous)

/-- A simplex of the simplicial category of operators as a simplex of the space of morphisms. -/
def toSing {X Y : Operators (operad k)} {d : SimplexCategoryᵒᵖ} (φ : atDim X d ⟶ atDim Y d) :
    (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom k X.len Y.len))).obj d :=
  (TopCat.toSSetObjEquiv _ d).symm ⟨fun t => toHom (evalAt φ t), continuous_toHom.comp
    (continuous_evalAt φ)⟩

/-- At every point of the simplex the identity of the category of operators is the identity of the
little cubes. -/
theorem toHom_one (X : Operators (operad k)) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    toHom (evalAt (𝟙 (atDim X d)) t) = CubeFam.Hom.id k X.len :=
  Subtype.ext (funext fun i => slot_eq_inr (p := evalAt (𝟙 (atDim X d)) t) (j := i) rfl)

/-- At every point of the simplex a composite of maps of operators is the composite of the morphisms
of little cubes. -/
theorem toHom_comp {X Y Z : Operators (operad k)} {d : SimplexCategoryᵒᵖ}
    (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    toHom (evalAt (φ ≫ ψ) t) = (toHom (evalAt φ t)).comp (toHom (evalAt ψ t)) := by
  refine Subtype.ext (funext fun i => ?_)
  change slot (evalAt (φ ≫ ψ) t) i = CubeFam.Slot.comp (slot (evalAt ψ t)) (slot (evalAt φ t) i)
  have hc : (φ ≫ ψ).base.hom.toFun (some i) = ψ.base.hom.toFun (φ.base.hom.toFun (some i)) := rfl
  rcases Option.eq_none_or_eq_some (φ.base.hom.toFun (some i)) with hi | ⟨j, hi⟩
  · rw [hi, ColoredOperad.Tensor.map_none] at hc
    rw [slot_eq_inl (p := evalAt (φ ≫ ψ) t) hc, slot_eq_inl (p := evalAt φ t) hi]
    rfl
  rw [hi] at hc
  rw [slot_eq_inr (p := evalAt φ t) hi]
  rcases Option.eq_none_or_eq_some (ψ.base.hom.toFun (some j)) with hj | ⟨l, hj⟩
  · rw [slot_eq_inl (p := evalAt (φ ≫ ψ) t) (hc.trans hj)]
    exact (CubeFam.Slot.comp_inr_inl _ j _ (slot_eq_inl (p := evalAt ψ t) hj)).symm
  · rw [slot_eq_inr (p := evalAt (φ ≫ ψ) t) (hc.trans hj)]
    refine Eq.trans ?_
      (CubeFam.Slot.comp_inr_inr _ j _ (slot_eq_inr (p := evalAt ψ t) hj)).symm
    have hE : ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base l ⟨i, hc.trans hj⟩ =
        ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ :=
      (Equiv.eq_symm_apply _).1 rfl
    refine congrArg (fun c : RectEmb k => (Sum.inr ⟨l, c⟩ : CubeFam.Slot k Z.len)) ?_
    exact congrArg (fun q : Σ j : fiber ψ.base l, fiber φ.base j.1 =>
      (((evalAt ψ t).2 l).emb q.1).comp (((evalAt φ t).2 q.1.1).emb q.2)) hE

/-- The simplicial category of operators of the simplicial operad is the simplicial category of
operators of the little cubes. -/
def functor (k : ℕ) : EnrichedFunctor SSet.{0} (Operators (operad k)) (CubeFam k) where
  obj X := X.len
  map X Y :=
    { app := fun d => ↾(toSing (X := X) (Y := Y))
      naturality := fun d d' f => by
        ext φ
        rfl }
  map_id X := by
    ext d u
    refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t => ?_)
    exact toHom_one X d t
  map_comp X Y Z := by
    ext d φ
    refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t => ?_)
    exact (toHom_comp φ.1 φ.2 t).trans
      (FoundationalLemmas.LittleCubes.familyOf_sComp (X := X.len) (Y := Y.len) (Z := Z.len)
        (toSing φ.1) (toSing φ.2) t).symm

/-- A morphism of little cubes with the index map `α` is the morphism given by `α` and the
coefficients of its rectilinear embeddings. -/
theorem toHom_eq_of_index_eq {m n : ℕ} {f : CubeFam.Hom k m n} {α : Fin m → Option (Fin n)}
    (h : f.index = α) (hr : ∀ j, Operad.IsRectEmbedding
      fun i : fiber (FinPointed.ofPartial α) j => coeff (f.1 i.1)) :
    toHom ⟨FinPointed.ofPartial α, fun j => ⟨_, hr j⟩⟩ = f := by
  subst h
  exact toHom_ofHom f

/-- The simplices of maps of operators between two objects are the singular simplices of the space
of morphisms of little cubes. -/
theorem bijective_toSing (X Y : Operators (operad k)) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (toSing (X := X) (Y := Y) (d := d)) := by
  have t₀ : stdSimplex ℝ (Fin (d.unop.len + 1)) := stdSimplex.vertex 0
  constructor
  · intro φ ψ h
    have h' : ∀ t, evalAt φ t = evalAt ψ t := fun t => toHom_injective
      (DFunLike.congr_fun ((TopCat.toSSetObjEquiv _ d).symm.injective h) t)
    obtain ⟨α, c⟩ := φ
    obtain ⟨β, c'⟩ := ψ
    obtain rfl : α = β := congrArg Sigma.fst (h' t₀)
    refine congrArg (ColoredOperad.Tensor.Hom.mk α) (funext fun j =>
      (TopCat.toSSetObjEquiv (TopCat.of (Rect k _)) d).injective (ContinuousMap.ext fun t => ?_))
    exact congrFun (eq_of_heq (Sigma.mk.inj (h' t)).2) j
  · intro σ
    let F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), CubeFam.Hom k X.len Y.len) :=
      TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom k X.len Y.len)) d σ
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hα : ∀ t, (F t).index = (F t₀).index := fun t =>
      ((CubeFam.isLocallyConstant_hom_index (k := k) X.len Y.len).comp_continuous
        F.continuous).apply_eq_of_preconnectedSpace t t₀
    have hr : ∀ t j, Operad.IsRectEmbedding
        fun i : fiber (FinPointed.ofPartial (F t₀).index) j => coeff ((F t).1 i.1) := fun t j => by
      have h := isRectEmbedding_coeff (F t) j
      rw [hα t] at h
      exact h
    refine ⟨ColoredOperad.Tensor.Hom.mk (FinPointed.ofPartial (F t₀).index) fun j =>
      (TopCat.toSSetObjEquiv (TopCat.of (Rect k _)) d).symm ⟨fun t => ⟨_, hr t j⟩,
        Continuous.subtype_mk (continuous_pi fun i : fiber (FinPointed.ofPartial (F t₀).index) j =>
          continuous_coeff.comp ((continuous_apply i.1).comp
            (continuous_subtype_val.comp F.continuous))) _⟩, ?_⟩
    refine (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun t => ?_)
    exact toHom_eq_of_index_eq (hα t) (hr t)

/-- The map of the operadic nerve to the infinity-operad of little cubes that composes a simplex
with the functor between the categories of operators. -/
def nerveMap (k : ℕ) : operadicNerve (operad k) ⟶ LittleCubesOperad k :=
  CoherentNerve.mapOfEnriched (functor k)

/-- In every dimension the map from the operadic nerve to the infinity-operad of little cubes is a
bijection. -/
theorem bijective_nerveMap_app (k : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveMap k).app d) := by
  have hmap : ∀ X Y d, Function.Injective (((functor k).map X Y).app d) :=
    fun X Y d => (bijective_toSing X Y d).1
  refine ⟨CoherentNerve.comp_injective (G := functor k) ?_ hmap, fun S => ?_⟩
  · rintro ⟨m, c⟩ ⟨m', c'⟩ h
    obtain rfl : m = m' := h
    exact congrArg (ColoredOperad.Tensor.mk m) (funext fun _ => rfl)
  · exact CoherentNerve.exists_comp_eq hmap S (fun a => ⟨S.obj ⟨a⟩, fun _ => PUnit.unit⟩)
      (fun _ => rfl) fun a b d s => (bijective_toSing _ _ d).2 _

/-- The infinity-operad of little `k`-cubes is the operadic nerve of the simplicial operad of
rectilinear embeddings of `k`-cubes. -/
def nerveIso (k : ℕ) : operadicNerve (operad k) ≅ LittleCubesOperad k :=
  NatIso.ofComponents (fun d => (Equiv.ofBijective _ (bijective_nerveMap_app k d)).toIso)
    fun f => (nerveMap k).naturality f

/-- The comparison of the two categories of operators keeps the map of pointed sets of every
morphism. -/
theorem map_underlying_functor {X Y : Operators (operad k)} (φ : X ⟶ Y) :
    (CubeFam.indexFunctor k).map ((CoherentNerve.underlying (functor k)).map φ) =
      (SimplicialOperad.indexFunctor (operad k)).map φ := by
  funext i
  rw [CoherentNerve.underlying_map, SimplicialOperad.homEquiv'_eq, CubeFam.homEquiv'_symm_eq]
  exact index_toHom (evalAt φ _) i

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem nerveIso_hom_comp_proj (k : ℕ) :
    (nerveIso k).hom ≫ LittleCubesOperad.proj k = operadicNerveProj (operad k) := by
  ext d S
  change CoherentNerve.toNerveApp (CubeFam.isConstantOnEdges_indexFunctor k) d.unop.len
      (EnrichedFunctor.comp SSet S (functor k)) =
    CoherentNerve.toNerveApp SimplicialOperad.isConstantOnEdges_indexFunctor d.unop.len S
  unfold CoherentNerve.toNerveApp
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (CubeFam.indexFunctor k).map
    (CoherentNerve.underlying_comp_map S (functor k) _)).trans ?_
  exact map_underlying_functor _

end FurtherNotions.LittleCubes
