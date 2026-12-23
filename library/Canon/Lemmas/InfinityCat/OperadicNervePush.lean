/-
The push of a family along a map of pointed sets, by disjoint unions, is strictly coCartesian.
-/
import Canon.Lemmas.InfinityCat.DisjointUnion
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# The push of a family of objects along a map of pointed sets

Let `X` be a finite family of objects of a topological category `C` with underlying sets, let
`α` be a map of pointed sets from the index set of `X` to `⟨l⟩`, and for every `j < l` let
`Y j` be a disjoint union of the members `X i` with `α i = j`.  The inclusions make a morphism
of families from `X` to `Y` with index map `α` (`OperadicNerve.Fam.pushHom`), and this morphism
is strictly coCartesian for the functor to pointed finite sets
(`OperadicNerve.Fam.isStrictlyCoCartesian_pushHom`): a continuous family of morphisms out of
`X` whose index maps are `α` followed by a map `β` is the composite of the push and of a unique
continuous family of morphisms out of `Y` with index map `β`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite Set

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

variable (X : Fam U hC) {l : ℕ} (α : Fin X.1 → Option (Fin l)) (Y : Fin l → C)
  (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)

/-- What the push along `α` does with the member `X i`: it is discarded when `α i` is the base
point, and it is included in `Y j` when `α i = j`. -/
def pushComponent (i : Fin X.1) : Component X (ofFn U hC Y) i :=
  match h : α i with
  | none => Sum.inl PUnit.unit
  | some j => Sum.inr ⟨j, inc j ⟨i, h⟩⟩

/-- The push along `α` discards the member `X i` when `α i` is the base point. -/
theorem pushComponent_of_eq_none {i : Fin X.1} (h : α i = none) :
    pushComponent X α Y inc i = Sum.inl PUnit.unit := by
  unfold pushComponent
  split
  · rfl
  · next j hj => exact absurd (h.symm.trans hj) (by simp)

/-- The push along `α` includes the member `X i` in `Y j` by the morphism `inc j` when `α i = j`. -/
theorem pushComponent_of_eq_some {i : Fin X.1} {j : Fin l} (h : α i = some j) :
    pushComponent X α Y inc i = Sum.inr ⟨j, inc j ⟨i, h⟩⟩ := by
  unfold pushComponent
  split
  · next hn => exact absurd (hn.symm.trans h) (by simp)
  · next j' hj' =>
    obtain rfl : j' = j := Option.some_injective _ (hj'.symm.trans h)
    rfl

variable (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j)
  (inc j))

include hY in
/-- The components `pushComponent X α Y inc` of the push along `α` form a morphism of families. -/
theorem isHom_pushComponent : IsHom (pushComponent X α Y inc) := by
  have key : ∀ (i : Fin X.1) (j : Fin l) (f : X.2 i ⟶ Y j),
      pushComponent X α Y inc i = Sum.inr ⟨j, f⟩ → ∃ h : α i = some j, f = inc j ⟨i, h⟩ := by
    intro i j f hf
    rcases Option.eq_none_or_eq_some (α i) with hα | ⟨j', hα⟩
    · rw [pushComponent_of_eq_none X α Y inc hα] at hf
      exact absurd hf (by simp)
    · rw [pushComponent_of_eq_some X α Y inc hα] at hf
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj (Sum.inr.inj hf)
      exact ⟨hα, (eq_of_heq hh).symm⟩
  refine ⟨fun i j f hf => ?_, fun i i' j f f' hii' hf hf' => ?_⟩
  · obtain ⟨h, rfl⟩ := key i j f hf
    exact (hY j).1 ⟨i, h⟩
  · obtain ⟨h, rfl⟩ := key i j f hf
    obtain ⟨h', rfl⟩ := key i' j f' hf'
    exact (hY j).2.1 fun e => hii' (congrArg Subtype.val e)

/-- The push of the family `X` along the map `α` of pointed sets: the morphism of families from
`X` to the family of the disjoint unions `Y j` of the members `X i` with `α i = j`, which
includes these members and discards those that `α` sends to the base point. -/
def pushHom : X ⟶ ofFn U hC Y :=
  ⟨pushComponent X α Y inc, isHom_pushComponent X α Y inc hY⟩

/-- The morphism `pushHom X α Y inc hY` discards the member `X i` when `α i` is the base point. -/
theorem pushHom_apply_of_eq_none {i : Fin X.1} (h : α i = none) :
    (pushHom X α Y inc hY).1 i = Sum.inl PUnit.unit :=
  pushComponent_of_eq_none X α Y inc h

/-- The morphism `pushHom X α Y inc hY` includes the member `X i` in `Y j` by the morphism `inc j`
when `α i = j`. -/
theorem pushHom_apply_of_eq_some {i : Fin X.1} {j : Fin l} (h : α i = some j) :
    (pushHom X α Y inc hY).1 i = Sum.inr ⟨j, inc j ⟨i, h⟩⟩ :=
  pushComponent_of_eq_some X α Y inc h

/-- The index map of the push along `α` is `α`. -/
theorem index_pushHom : Hom.index (pushHom X α Y inc hY) = α := by
  funext i
  rcases hα : α i with _ | j
  · exact Hom.index_of_eq_inl _ (pushHom_apply_of_eq_none X α Y inc hY hα)
  · exact Hom.index_of_eq_inr _ (pushHom_apply_of_eq_some X α Y inc hY hα)

include hY in
/-- A continuous family of morphisms out of the family `X`, whose index maps send the members
over `j` to `b`, restricts on these members to a continuous family of components out of their
disjoint union `Y j`. -/
theorem exists_component_of_pushHom {T : Type*} [TopologicalSpace T] {Z : Fam U hC}
    (w : T → (X ⟶ Z)) (hw : Continuous w) (j : Fin l) (b : Option (Fin Z.1))
    (hwj : ∀ t i, α i = some j → Hom.index (w t) i = b) :
    ∃ c : T → Component (ofFn U hC Y) Z j, Continuous c ∧
      (∀ t, Sum.elim (fun _ => none) (fun p => some p.1) (c t) = b) ∧
      ∀ t i (h : α i = some j),
        (Sum.map id (Sigma.map id fun (m : Fin Z.1) (g : Y j ⟶ Z.2 m) => inc j ⟨i, h⟩ ≫ g)
          (c t) : Component X Z i) = (w t).1 i := by
  rcases b with _ | m
  · refine ⟨fun _ => Sum.inl PUnit.unit, continuous_const, fun _ => rfl, fun t i h => ?_⟩
    exact (Hom.eq_inl_of_index_eq_none (w t) (hwj t i h)).symm
  · have hex : ∀ (i : {i : Fin X.1 // α i = some j}) (t : T),
        ∃ f : X.2 i ⟶ Z.2 m, (w t).1 i = Sum.inr ⟨m, f⟩ :=
      fun i t => Hom.exists_of_index_eq_some (w t) (hwj t i i.2)
    choose f hf using hex
    have hinj : ∀ t i, Function.Injective (U.map (f i t)) := fun t i =>
      (w t).2.1 i m (f i t) (hf i t)
    have hdisj : ∀ t, Pairwise fun i i' =>
        Disjoint (range (U.map (f i t))) (range (U.map (f i' t))) :=
      fun t i i' hii' => (w t).2.2 i i' m (f i t) (f i' t) (fun e => hii' (Subtype.ext e))
        (hf i t) (hf i' t)
    choose g hg using fun t => (hY j).2.2.2.2 (Z.2 m) (fun i => f i t) (hinj t) (hdisj t)
    have hfc : ∀ i, Continuous fun t => f i t := by
      intro i
      have he : Topology.IsEmbedding fun k : X.2 i ⟶ Z.2 m =>
          (Sum.inr ⟨m, k⟩ : Component X Z i) :=
        Topology.IsEmbedding.inr.comp
          (Topology.IsEmbedding.sigmaMk (σ := fun m : Fin Z.1 => (X.2 i ⟶ Z.2 m)) (i := m))
      refine he.continuous_iff.2 ?_
      have h1 : Continuous fun t => (w t).1 i :=
        (continuous_apply i.1).comp (continuous_subtype_val.comp hw)
      have h2 : ((fun k : X.2 i ⟶ Z.2 m => (Sum.inr ⟨m, k⟩ : Component X Z i)) ∘
          fun t => f i t) = fun t => (w t).1 i :=
        funext fun t => (hf i t).symm
      rw [h2]
      exact h1
    have hgc : Continuous g := by
      refine ((hY j).2.2.2.1 (Z.2 m)).continuous_iff.2 (continuous_pi fun i => ?_)
      have h2 : (fun t => inc j i ≫ g t) = fun t => f i t := funext fun t => hg t i
      change Continuous fun t => inc j i ≫ g t
      rw [h2]
      exact hfc i
    refine ⟨fun t => Sum.inr ⟨m, g t⟩, continuous_inr.comp (continuous_sigmaMk.comp hgc),
      fun _ => rfl, fun t i h => ?_⟩
    rw [hf ⟨i, h⟩ t, ← hg t ⟨i, h⟩]
    rfl

/-- A continuous family of morphisms out of the family `X` whose index maps are `α` followed by
`β` is the composite of the push along `α` and of a continuous family of morphisms, with index
map `β`, out of the family of the disjoint unions. -/
theorem exists_pushHom_comp_eq {T : Type*} [TopologicalSpace T] {Z : Fam U hC}
    (w : T → (X ⟶ Z)) (hw : Continuous w) (β : Fin l → Option (Fin Z.1))
    (hwβ : ∀ t i, Hom.index (w t) i = (α i).bind β) :
    ∃ y : T → (ofFn U hC Y ⟶ Z), Continuous y ∧ (∀ t, Hom.index (y t) = β) ∧
      ∀ t, pushHom X α Y inc hY ≫ y t = w t := by
  have hj : ∀ (j : Fin l) (t : T) (i : Fin X.1), α i = some j → Hom.index (w t) i = β j :=
    fun j t i h => by
      rw [hwβ t i, h]
      rfl
  choose c hc₁ hc₂ hc₃ using fun j =>
    exists_component_of_pushHom X α Y inc hY w hw j (β j) (hj j)
  have hmem : ∀ (t : T) (j : Fin l) (m : Fin Z.1) (g : Y j ⟶ Z.2 m), c j t = Sum.inr ⟨m, g⟩ →
      ∀ (i : Fin X.1) (h : α i = some j), (w t).1 i = Sum.inr ⟨m, inc j ⟨i, h⟩ ≫ g⟩ := by
    intro t j m g hg i h
    rw [← hc₃ j t i h, hg]
    rfl
  have hisHom : ∀ t, IsHom (X := ofFn U hC Y) (Y := Z) fun j => c j t := by
    intro t
    refine ⟨fun j m g hg => ?_, fun j j' m g g' hjj' hg hg' => ?_⟩
    · refine IsDisjointUnion.injective_of_comp (hY j).2.2.1 (fun i => ?_) fun i i' hii' => ?_
      · exact (w t).2.1 i m _ (hmem t j m g hg i i.2)
      · exact (w t).2.2 i i' m _ _ (fun e => hii' (Subtype.ext e)) (hmem t j m g hg i i.2)
          (hmem t j m g hg i' i'.2)
    · rw [IsDisjointUnion.range_eq_iUnion (hY j).2.2.1 g,
        IsDisjointUnion.range_eq_iUnion (hY j').2.2.1 g', disjoint_iUnion_left]
      intro i
      rw [disjoint_iUnion_right]
      intro i'
      refine (w t).2.2 i i' m _ _ (fun e => ?_) (hmem t j m g hg i i.2)
        (hmem t j' m g' hg' i' i'.2)
      exact hjj' (Option.some_injective _ (i.2.symm.trans ((congrArg α e).trans i'.2)))
  let y : T → (ofFn U hC Y ⟶ Z) := fun t => ⟨fun j => c j t, hisHom t⟩
  have hy : ∀ t, pushHom X α Y inc hY ≫ y t = w t := fun t => by
    refine Subtype.ext (funext fun i => (comp_apply _ _ i).trans ?_)
    rcases hα : α i with _ | j
    · rw [pushHom_apply_of_eq_none X α Y inc hY hα, compComponent_inl]
      refine (Hom.eq_inl_of_index_eq_none (w t) ?_).symm
      rw [hwβ t i, hα]
      rfl
    · rw [pushHom_apply_of_eq_some X α Y inc hY hα]
      exact hc₃ j t i hα
  exact ⟨y, Continuous.subtype_mk (continuous_pi fun j => hc₁ j) _,
    fun t => funext fun j => hc₂ j t, hy⟩

/-- Two morphisms out of the family of the disjoint unions with the same index map are equal
as soon as their composites with the push are equal. -/
theorem eq_of_pushHom_comp_eq {Z : Fam U hC} {y y' : ofFn U hC Y ⟶ Z}
    (hidx : Hom.index y = Hom.index y')
    (h : pushHom X α Y inc hY ≫ y = pushHom X α Y inc hY ≫ y') : y = y' := by
  refine Subtype.ext (funext fun j => ?_)
  rcases hyj : y.1 j with c | ⟨m, g⟩
  · have h1 : Hom.index y' j = none := by
      rw [← hidx]
      exact Hom.index_of_eq_inl y hyj
    rw [Hom.eq_inl_of_index_eq_none y' h1]
  · have h1 : Hom.index y' j = some m := by
      rw [← hidx]
      exact Hom.index_of_eq_inr y hyj
    obtain ⟨g', hg'⟩ := Hom.exists_of_index_eq_some y' h1
    rw [hg']
    have hgg' : g = g' := (hY j).hom_ext fun i => by
      have e := congrArg (fun F : X ⟶ Z => F.1 i.1) h
      simp only [comp_apply] at e
      rw [pushHom_apply_of_eq_some X α Y inc hY i.2, compComponent_inr_of_eq_inr _ hyj,
        compComponent_inr_of_eq_inr _ hg'] at e
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2
    rw [hgg']

/-- The push of a family along a map of pointed sets is strictly coCartesian for the functor to
pointed finite sets. -/
theorem isStrictlyCoCartesian_pushHom :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor U hC) (pushHom X α Y inc hY) := by
  intro Z β d w hw
  have hidx : ∀ t i, Hom.index (simplexMap w t) i = (α i).bind β := fun t i => by
    have h1 := congrFun ((over_indexFunctor_iff _ w).1 hw t) i
    rw [h1]
    change (Hom.index (pushHom X α Y inc hY) i).bind β = _
    rw [index_pushHom]
  obtain ⟨y, hy, hyβ, hyw⟩ := exists_pushHom_comp_eq X α Y inc hY (fun t => simplexMap w t)
    (simplexMap w).continuous β hidx
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (ofFn U hC Y ⟶ Z)) d).symm ⟨y, hy⟩, ⟨?_, ?_⟩, ?_⟩
  · refine (over_indexFunctor_iff β _).2 fun t => ?_
    rw [simplexMap_toSSetObjEquiv_symm]
    exact hyβ t
  · refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [simplexMap_sComp, simplexMap_constSimplex, simplexMap_toSSetObjEquiv_symm]
    exact hyw t
  · rintro y' ⟨hy'₁, hy'₂⟩
    refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [simplexMap_toSSetObjEquiv_symm]
    refine eq_of_pushHom_comp_eq X α Y inc hY ?_ ?_
    · rw [(over_indexFunctor_iff β y').1 hy'₁ t]
      exact (hyβ t).symm
    · have e := congrArg (fun z => simplexMap z t) hy'₂
      simp only [simplexMap_sComp, simplexMap_constSimplex] at e
      exact e.trans (hyw t).symm

end Fam

end OperadicNerve

end InfinityCat
