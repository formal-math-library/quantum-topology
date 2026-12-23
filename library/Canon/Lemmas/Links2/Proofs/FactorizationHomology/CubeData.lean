/-
Cubes of morphisms of families are homotopy coherent diagrams.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCube.Faces
import Canon.Published2.CoherentDiagram.SimplicialFunctor

/-!
# Cubes of morphisms of families are homotopy coherent diagrams

The proofs describe a homotopy coherent diagram of shape `J` in the finite families of objects of a
topological category by an object for every element of `J` and, for `i ≤ j`, a family of morphisms
that depends continuously on a function `t : J → [0, 1]`, and only on its values strictly between
`i` and `j` (`FactorizationHomology.Bridge.CubeData`).  The official diagrams are the functors of
topological categories `Published2.CoherentDiagram`.  They are the same, and so are the simplicial
functors that they give and their restrictions along injective monotone maps.

## Main results

* `Published2.Links.FactorizationHomology.coherentDiagramEquiv`: the bijection.
* `Published2.Links.FactorizationHomology.toSimplicialFunctor_coherentDiagramEquiv`: the simplicial
  functors.
* `Published2.Links.FactorizationHomology.coherentDiagramEquiv_comap`: the restrictions.
-/

universe u

open CategoryTheory InfinityCat FactorizationHomology.Bridge Published2.TopologicalThickening
open scoped unitInterval

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {J : Type u} [LinearOrder J]

section Cube

variable {i j k l : J}

/-- The point of the cube from `i` to `j` with given coordinates strictly between `i` and `j`. -/
def cubePoint (h : i ≤ j) (t : J → I) : Cube i j :=
  ⟨fun k => if i < k ∧ k < j then t k else if k = i ∨ k = j then 1 else 0, by simp, by simp,
    fun k hk => by
      by_contra hk'
      refine hk ((if_neg fun h' => hk' ⟨h'.1.le, h'.2.le⟩).trans (if_neg ?_))
      rintro (rfl | rfl)
      exacts [hk' ⟨le_rfl, h⟩, hk' ⟨h, le_rfl⟩]⟩

theorem continuous_cubePoint (h : i ≤ j) : Continuous (cubePoint h) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  split_ifs
  exacts [continuous_apply k, continuous_const, continuous_const]

theorem cubePoint_apply (h : i ≤ j) (t : J → I) (h₁ : i < k) (h₂ : k < j) :
    (cubePoint h t).1 k = t k :=
  if_pos ⟨h₁, h₂⟩

/-- Points of a cube with the same coordinates strictly between the ends are equal. -/
theorem cube_ext {p q : Cube i j} (h : ∀ k, i < k → k < j → p.1 k = q.1 k) : p = q := by
  refine Subtype.ext (funext fun k => ?_)
  rcases lt_trichotomy i k with h₁ | rfl | h₁
  · rcases lt_trichotomy k j with h₂ | rfl | h₂
    · exact h k h₁ h₂
    · exact p.2.2.1.trans q.2.2.1.symm
    · exact (of_not_not fun hp => h₂.not_ge (p.2.2.2 k hp).2).trans
        (of_not_not fun hq => h₂.not_ge (q.2.2.2 k hq).2).symm
  · exact p.2.1.trans q.2.1.symm
  · exact (of_not_not fun hp => h₁.not_ge (p.2.2.2 k hp).1).trans
      (of_not_not fun hq => h₁.not_ge (q.2.2.2 k hq).1).symm

theorem comp_apply_of_lt (p : Cube i j) (q : Cube j k) (h : l < j) : (p.comp q).1 l = p.1 l :=
  max_eq_left ((of_not_not fun hq => h.not_ge (q.2.2.2 l hq).1 : q.1 l = 0).trans_le
    unitInterval.nonneg')

theorem comp_apply_of_gt (p : Cube i j) (q : Cube j k) (h : j < l) : (p.comp q).1 l = q.1 l :=
  max_eq_right ((of_not_not fun hp => h.not_ge (p.2.2.2 l hp).2 : p.1 l = 0).trans_le
    unitInterval.nonneg')

theorem comp_apply_self (p : Cube i j) (q : Cube j k) : (p.comp q).1 j = 1 :=
  (max_eq_left (unitInterval.le_one'.trans_eq p.2.2.1.symm)).trans p.2.2.1

theorem cubePoint_comp (h : i ≤ j) (h' : j ≤ k) {t : J → I} (ht : t j = 1) :
    cubePoint (h.trans h') t = (cubePoint h t).comp (cubePoint h' t) :=
  cube_ext fun l h₁ h₂ => (cubePoint_apply _ t h₁ h₂).trans <| by
    rcases lt_trichotomy l j with hl | rfl | hl
    · exact (cubePoint_apply h t h₁ hl).symm.trans (comp_apply_of_lt _ _ hl).symm
    · exact ht.trans (comp_apply_self _ _).symm
    · exact (cubePoint_apply h' t hl h₂).symm.trans (comp_apply_of_gt _ _ hl).symm

end Cube

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

attribute [local instance] topologicalThickening

/-- **Cubes of morphisms are homotopy coherent diagrams.**  The cubes of morphisms of shape `J` in
the finite families of objects of the topological category `C` are the official homotopy coherent
diagrams of shape `J`: both have the same objects, and the same morphism at every point of a
cube. -/
def coherentDiagramEquiv : CubeData J U hC ≃ CoherentDiagram J (OperadicNerve.Fam U hC) where
  toFun H :=
    { obj := H.obj
      map i j := TopCat.ofHom ⟨fun p : Cube i j => H.map i j p.le p.1, by
        by_cases h : i ≤ j
        · exact (H.map i j h).continuous.comp continuous_subtype_val
        · exact continuous_iff_continuousAt.2 fun p => absurd p.le h⟩
      map_id i := by
        ext
        exact H.map_self i _
      map_comp i j k := by
        ext p
        exact (H.map_comp (Cube.le p.1) (Cube.le p.2) (comp_apply_self p.1 p.2)).trans
          (congrArg₂ (· ≫ ·) (H.map_congr _ fun _ _ h => comp_apply_of_lt p.1 p.2 h)
            (H.map_congr _ fun _ h _ => comp_apply_of_gt p.1 p.2 h)) }
  invFun F :=
    { obj := F.obj
      map i j h := ⟨fun t => F.map i j (cubePoint h t),
        (F.map i j).hom.continuous.comp (continuous_cubePoint h)⟩
      map_congr {i j} h _ _ ht := congrArg (F.map i j) (cube_ext fun k h₁ h₂ =>
        (cubePoint_apply h _ h₁ h₂).trans ((ht k h₁ h₂).trans (cubePoint_apply h _ h₁ h₂).symm))
      map_self i _ := (congrArg (F.map i i) (Cube.eq_id _)).trans
        (ConcreteCategory.congr_hom (F.map_id i) PUnit.unit)
      map_comp {i j k} h h' _ ht := (congrArg (F.map i k) (cubePoint_comp h h' ht)).trans
        (ConcreteCategory.congr_hom (F.map_comp i j k) (cubePoint h _, cubePoint h' _)) }
  left_inv H := by
    obtain ⟨o, m, hm, _, _⟩ := H
    beta_reduce
    congr 1
    funext i j h
    exact ContinuousMap.ext fun t => hm h fun _ => cubePoint_apply h t
  right_inv F := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext p
    exact congrArg (F.map i j) (cube_ext fun _ => cubePoint_apply (Cube.le p) _)

/-- **The simplicial functors agree.**  The simplicial functor that a cube of morphisms gives is the
official simplicial functor of the homotopy coherent diagram. -/
theorem toSimplicialFunctor_coherentDiagramEquiv (H : CubeData J U hC) :
    (coherentDiagramEquiv H).toSimplicialFunctor = H.toFunctor := by
  classical
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d p
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun x => ?_)
  refine Eq.trans ?_ (H.simplexMap_simplex d p x).symm
  refine congrArg (H.map i.as j.as _) (funext fun k => Subtype.ext ?_)
  exact (Cube.coe_ofChain _ x k).trans (Finset.sum_filter _ _)

/-- **The restrictions agree.**  The restriction of a cube of morphisms along an injective monotone
map is the official restriction of the homotopy coherent diagram. -/
theorem coherentDiagramEquiv_comap {J' : Type u} [LinearOrder J'] (H : CubeData J U hC)
    (f : J' →o J) (hf : Function.Injective f) :
    coherentDiagramEquiv (H.comap f hf) =
      (coherentDiagramEquiv H).restrict f fun k => (Set.finite_singleton k).preimage hf.injOn := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext p
  refine congrArg (H.map (f i) (f j) (f.monotone (Cube.le p))) (funext fun k => ?_)
  change extendZero f p.1 k = ((Set.finite_singleton k).preimage hf.injOn).toFinset.sup p.1
  by_cases hk : ∃ l, f l = k
  · obtain ⟨l, rfl⟩ := hk
    have h : ((Set.finite_singleton (f l)).preimage hf.injOn).toFinset = {l} := by
      ext
      simp [hf.eq_iff]
    rw [extendZero, hf.extend_apply, h, Finset.sup_singleton]
  · have h : ((Set.finite_singleton k).preimage hf.injOn).toFinset = ∅ := by
      ext l
      simpa using fun e => hk ⟨l, e⟩
    rw [extendZero, Function.extend_apply' _ _ _ hk, h, Finset.sup_empty]
    rfl

end Published2.Links.FactorizationHomology
