/-
Simplices of an operadic nerve given by cubes of morphisms.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# Simplices of an operadic nerve from cubes of morphisms

For a linear order `J` a path from `i` to `j` in the simplicial thickening is a vertex of the
cube of the functions on the elements strictly between `i` and `j`, and a chain of paths spans
an affine simplex in that cube.  So continuous families of morphisms of families on these cubes
that compose where a coordinate is `1` give simplices of the operadic nerve.

* `FactorizationHomology.Bridge.chainWeight`: the affine simplex of a chain of paths.
* `FactorizationHomology.Bridge.CubeData`: the families of morphisms.
* `CubeData.toFunctor`: the simplicial functor that they give, with
  `CubeData.simplexMap_toFunctor`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {J : Type u} [LinearOrder J]

section Weight

variable {i j : SimplicialThickening J} {m : ℕ}

open Classical in
/-- The coordinate at `v` of the point `s` of the affine simplex of a chain of paths. -/
def chainWeightAt (p : ComposableArrows (i ⟶ j) m) (s : stdSimplex ℝ (Fin (m + 1))) (v : J) :
    ℝ :=
  ∑ l, if v ∈ (p.obj l).I then s l else 0

theorem chainWeightAt_mem (p : ComposableArrows (i ⟶ j) m) (s : stdSimplex ℝ (Fin (m + 1)))
    (v : J) : chainWeightAt p s v ∈ I := by
  classical
  refine ⟨Finset.sum_nonneg fun l _ => ?_, ?_⟩
  · split_ifs
    · exact s.2.1 l
    · exact le_rfl
  · refine le_of_le_of_eq (Finset.sum_le_sum fun l _ => ?_) s.2.2
    split_ifs
    · exact le_rfl
    · exact s.2.1 l

/-- The affine simplex of a chain of paths in the cube. -/
def chainWeight (p : ComposableArrows (i ⟶ j) m) :
    C(stdSimplex ℝ (Fin (m + 1)), J → I) where
  toFun s v := ⟨chainWeightAt p s v, chainWeightAt_mem p s v⟩
  continuous_toFun := by
    classical
    refine continuous_pi fun v => Continuous.subtype_mk (continuous_finsetSum _ fun l _ => ?_) _
    by_cases h : v ∈ (p.obj l).I <;> simp only [h, if_true, if_false]
    · exact (continuous_apply l).comp continuous_subtype_val
    · exact continuous_const

theorem chainWeight_of_forall_mem (p : ComposableArrows (i ⟶ j) m) {v : J}
    (h : ∀ l, v ∈ (p.obj l).I) (s : stdSimplex ℝ (Fin (m + 1))) : chainWeight p s v = 1 := by
  classical
  refine Subtype.ext ?_
  change chainWeightAt p s v = 1
  simp only [chainWeightAt, h, if_true]
  exact s.2.2

theorem chainWeight_of_forall_notMem (p : ComposableArrows (i ⟶ j) m) {v : J}
    (h : ∀ l, v ∉ (p.obj l).I) (s : stdSimplex ℝ (Fin (m + 1))) : chainWeight p s v = 0 := by
  classical
  refine Subtype.ext ?_
  change chainWeightAt p s v = 0
  simp only [chainWeightAt, h, if_false, Finset.sum_const_zero]

theorem chainWeight_congr {i' j' : SimplicialThickening J} (p : ComposableArrows (i ⟶ j) m)
    (p' : ComposableArrows (i' ⟶ j') m) {v : J}
    (h : ∀ l, v ∈ (p.obj l).I ↔ v ∈ (p'.obj l).I) (s : stdSimplex ℝ (Fin (m + 1))) :
    chainWeight p s v = chainWeight p' s v := by
  classical
  refine Subtype.ext ?_
  change chainWeightAt p s v = chainWeightAt p' s v
  exact Finset.sum_congr rfl fun l _ => if_congr (h l) rfl rfl

/-- The affine simplices are compatible with the simplicial operators. -/
theorem chainWeight_map (p : ComposableArrows (i ⟶ j) m) {m' : ℕ} (g : ⦋m'⦌ ⟶ ⦋m⦌)
    (s : stdSimplex ℝ (Fin (m' + 1))) :
    chainWeight ((nerve (i ⟶ j)).map g.op p) s = chainWeight p (stdSimplex.map g s) := by
  classical
  refine funext fun v => Subtype.ext ?_
  change chainWeightAt _ s v = chainWeightAt p _ v
  simp only [chainWeightAt]
  rw [← Finset.sum_fiberwise Finset.univ (⇑g.toOrderHom)]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ∑ l' with g.toOrderHom l' = l, (if v ∈ (p.obj (g.toOrderHom l')).I then s l' else 0) = _
  rw [Finset.sum_congr rfl (g := fun l' => if v ∈ (p.obj l).I then s l' else 0)
    (fun l' hl' => by rw [(Finset.mem_filter.1 hl').2])]
  split_ifs
  · change _ = FunOnFinite.linearMap ℝ ℝ (⇑g.toOrderHom) (⇑s) l
    rw [FunOnFinite.linearMap_apply_apply]
  · exact Finset.sum_const_zero

end Weight

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

variable (J U hC) in
/-- Continuous families of morphisms of families on the cubes of a linear order, each depending
only on the coordinates between its ends and composite where a coordinate is `1`. -/
structure CubeData where
  /-- The family at an element. -/
  obj : J → OperadicNerve.Fam U hC
  /-- The family of morphisms of two elements. -/
  map : ∀ i j : J, i ≤ j → C((J → I), obj i ⟶ obj j)
  map_congr : ∀ {i j : J} (h : i ≤ j) {t t' : J → I},
    (∀ v, i < v → v < j → t v = t' v) → map i j h t = map i j h t'
  map_self : ∀ (i : J) (t : J → I), map i i le_rfl t = 𝟙 (obj i)
  map_comp : ∀ {i j l : J} (h : i ≤ j) (h' : j ≤ l) {t : J → I},
    t j = 1 → map i l (h.trans h') t = map i j h t ≫ map j l h' t

namespace CubeData

variable (H : CubeData J U hC)

/-- The simplex of morphisms of a chain of paths. -/
def simplex {i j : SimplicialThickening J} (d : SimplexCategoryᵒᵖ) (p : (i ⟶[SSet] j).obj d) :
    (sHom (H.obj i.as) (H.obj j.as)).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (H.obj i.as ⟶ H.obj j.as)) d).symm
    ((H.map i.as j.as (SimplicialThickening.Path.le
      ((show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0))).comp
      (chainWeight (show ComposableArrows (i ⟶ j) d.unop.len from p)))

theorem simplexMap_simplex {i j : SimplicialThickening J} (d : SimplexCategoryᵒᵖ)
    (p : (i ⟶[SSet] j).obj d) (s : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    OperadicNerve.Fam.simplexMap (H.simplex d p) s =
      H.map i.as j.as (SimplicialThickening.Path.le
        ((show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0))
        (chainWeight (show ComposableArrows (i ⟶ j) d.unop.len from p) s) := by
  rw [simplex, OperadicNerve.Fam.simplexMap_toSSetObjEquiv_symm]
  rfl

/-- The simplicial functor of the data. -/
def toFunctor : EnrichedFunctor SSet.{u} (SimplicialThickening J) (OperadicNerve.Fam U hC) where
  obj i := H.obj i.as
  map i j :=
    { app := fun d => ↾fun p => H.simplex d p
      naturality := fun d d' g => by
        ext p
        refine OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun s => ?_)
        refine (H.simplexMap_simplex d' _ s).trans ?_
        refine Eq.trans ?_ (H.simplexMap_simplex d p (stdSimplex.map g.unop s)).symm
        exact congrArg (H.map i.as j.as _) (chainWeight_map
          (show ComposableArrows (i ⟶ j) d.unop.len from p) g.unop s) }
  map_id i := by
    ext d ⟨⟩
    refine OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun s => ?_)
    refine (H.simplexMap_simplex d _ s).trans ((H.map_self _ _).trans ?_)
    exact (OperadicNerve.Fam.simplexMap_constSimplex _ d s).symm.trans (congrArg
      (fun x => OperadicNerve.Fam.simplexMap x s) (CoherentNerve.constSimplex_id_eq_eId _ d))
  map_comp i j l := by
    ext d ⟨p, q⟩
    refine OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun s => ?_)
    refine (H.simplexMap_simplex d _ s).trans ?_
    refine Eq.trans ?_ (OperadicNerve.Fam.simplexMap_sComp _ _ s).symm
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (H.simplexMap_simplex d p s).symm
      (H.simplexMap_simplex d q s).symm)
    let p' : ComposableArrows (i ⟶ j) d.unop.len := p
    let q' : ComposableArrows (j ⟶ l) d.unop.len := q
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (p'.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (q'.obj 0)
    refine (H.map_comp hij hjl (chainWeight_of_forall_mem _ (fun a => ?_) s)).trans
      (congrArg₂ (· ≫ ·) (H.map_congr _ fun v _ hv => chainWeight_congr _ _ (fun a => ?_) s)
        (H.map_congr _ fun v hv _ => chainWeight_congr _ _ (fun a => ?_) s))
    · exact (Set.ext_iff.1 (CoherentNerve.eComp_app_obj_I d p q a) j.as).2
        (Or.inl ((p'.obj a).right))
    · exact (Set.ext_iff.1 (CoherentNerve.eComp_app_obj_I d p q a) v).trans
        ⟨fun h => h.elim id fun h' => absurd ((q'.obj a).left_le v h') (not_le.2 hv), Or.inl⟩
    · exact (Set.ext_iff.1 (CoherentNerve.eComp_app_obj_I d p q a) v).trans
        ⟨fun h => h.elim (fun h' => absurd ((p'.obj a).le_right v h') (not_le.2 hv)) id, Or.inr⟩

theorem simplexMap_toFunctor {i j : SimplicialThickening J} (d : SimplexCategoryᵒᵖ)
    (p : (i ⟶[SSet] j).obj d) (s : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    OperadicNerve.Fam.simplexMap ((H.toFunctor.map i j).app d p) s =
      H.map i.as j.as (SimplicialThickening.Path.le
        ((show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0))
        (chainWeight (show ComposableArrows (i ⟶ j) d.unop.len from p) s) :=
  H.simplexMap_simplex d p s

end CubeData

end FactorizationHomology.Bridge

end
