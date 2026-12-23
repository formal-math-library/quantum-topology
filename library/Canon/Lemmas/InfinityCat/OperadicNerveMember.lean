/-
The members of a finite family of objects, as retracts of the family in the category of
operators of the operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# The members of a finite family

For a finite family `x` of objects of a topological category and an index `j`, the one-member
family of the member of index `j` is a retract of `x` in the category of families: there is a
morphism from `x` to it that keeps this member and discards the others, and a morphism back
that includes the member.

* `OperadicNerve.Fam.memberHom x j`: the morphism from `x` to the one-member family of its
  member of index `j`, over the map of pointed sets `ρ^j`.
* `OperadicNerve.Fam.memberIncl x j`: the inclusion of this one-member family.
* `OperadicNerve.Fam.memberIncl_comp_memberHom`: the member is a retract.
* `OperadicNerve.Fam.memberHom_comp_memberIncl_comp`: the idempotent of `y` given by the member
  of index `jy` is absorbed by a morphism `f : y ⟶ z` followed by the morphism to the member
  of index `jz` of `z`, when `jy` is the only index that `f` sends to `jz`.
* `OperadicNerve.Fam.hom_ext_memberHom`: a morphism to a family is determined by its
  composites with the morphisms to the members.
* `OperadicNerve.Fam.isStrictlyCoCartesian_memberHom`: the morphism to a member is strictly
  coCartesian for the functor to pointed finite sets.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

variable (U hC) in
/-- The family with the `m` members `X i`. -/
abbrev ofFn {m : ℕ} (X : Fin m → C) : Fam U hC :=
  ⟨m, X⟩

/-- A morphism of families discards the members at which its index map is the base point. -/
theorem Hom.eq_inl_of_index_eq_none {X Y : Fam U hC} (F : X ⟶ Y) {i : Fin X.1}
    (h : Hom.index F i = none) : F.1 i = Sum.inl PUnit.unit := by
  unfold Hom.index at h
  rcases hF : F.1 i with c | p
  · rfl
  · rw [hF] at h
    exact absurd h (by simp)

/-- The components of a composite of morphisms of families. -/
theorem comp_apply {X Y Z : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ Z) (i : Fin X.1) :
    (F ≫ G).1 i = compComponent (F.1 i) G.1 :=
  rfl

/-- A discarded member stays discarded after a morphism of families. -/
theorem compComponent_inl {X Y Z : Fam U hC} {i : Fin X.1} (c : PUnit.{u + 1})
    (G : ∀ j : Fin Y.1, Component Y Z j) :
    compComponent (Sum.inl c : Component X Y i) G = Sum.inl PUnit.unit :=
  rfl

/-- A member sent into a member that is then discarded is discarded. -/
theorem compComponent_inr_of_eq_inl {X Y Z : Fam U hC} {i : Fin X.1} {j : Fin Y.1}
    (f : X.2 i ⟶ Y.2 j) {G : ∀ j : Fin Y.1, Component Y Z j} {c : PUnit.{u + 1}}
    (h : G j = Sum.inl c) :
    compComponent (Sum.inr ⟨j, f⟩ : Component X Y i) G = Sum.inl c := by
  simp [compComponent, h]

/-- A member sent into a member that is then sent into a member is sent into the latter by the
composite. -/
theorem compComponent_inr_of_eq_inr {X Y Z : Fam U hC} {i : Fin X.1} {j : Fin Y.1}
    (f : X.2 i ⟶ Y.2 j) {G : ∀ j : Fin Y.1, Component Y Z j} {m : Fin Z.1} {g : Y.2 j ⟶ Z.2 m}
    (h : G j = Sum.inr ⟨m, g⟩) :
    compComponent (Sum.inr ⟨j, f⟩ : Component X Y i) G = Sum.inr ⟨m, f ≫ g⟩ := by
  simp [compComponent, h, Sigma.map]

/-- Keeping the member of index `j` by the identity and discarding the other members is a
morphism of families to the one-member family of this member. -/
theorem isHom_memberHom (x : Fam U hC) (j : Fin x.1) :
    IsHom (X := x) (Y := singleObj U hC (x.2 j)) fun i =>
      if h : i = j then Sum.inr ⟨0, eqToHom (congrArg x.2 h)⟩ else Sum.inl PUnit.unit := by
  refine ⟨fun i k f h => ?_, fun i i' k f f' hii' h h' => ?_⟩
  · dsimp only at h
    by_cases hi : i = j
    · subst hi
      rw [dif_pos rfl] at h
      obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hf
      intro a b hab
      rwa [eqToHom_refl, U.map_id_apply, U.map_id_apply] at hab
    · rw [dif_neg hi] at h
      exact absurd h (by simp)
  · dsimp only at h h'
    by_cases hi : i = j
    · by_cases hi' : i' = j
      · exact absurd (hi.trans hi'.symm) hii'
      · rw [dif_neg hi'] at h'
        exact absurd h' (by simp)
    · rw [dif_neg hi] at h
      exact absurd h (by simp)

/-- The morphism from a family to the one-member family of its member of index `j`: the
identity on this member, and the other members are discarded. -/
def memberHom (x : Fam U hC) (j : Fin x.1) : x ⟶ singleObj U hC (x.2 j) :=
  ⟨fun i => if h : i = j then Sum.inr ⟨0, eqToHom (congrArg x.2 h)⟩ else Sum.inl PUnit.unit,
    isHom_memberHom x j⟩

/-- The morphism to the member of index `j` keeps this member by the identity. -/
theorem memberHom_apply_self (x : Fam U hC) (j : Fin x.1) :
    (memberHom x j).1 j = Sum.inr ⟨0, 𝟙 _⟩ :=
  dif_pos rfl

/-- The morphism to the member of index `j` discards the other members. -/
theorem memberHom_apply_of_ne (x : Fam U hC) {j i : Fin x.1} (h : i ≠ j) :
    (memberHom x j).1 i = Sum.inl PUnit.unit :=
  dif_neg h

/-- The morphism from the one-member family of the member of index `j` of a family `x` to
`x`: the inclusion of this member. -/
def memberIncl (x : Fam U hC) (j : Fin x.1) : singleObj U hC (x.2 j) ⟶ x :=
  Hom.ofIndexed (X := singleObj U hC (x.2 j)) (Y := x) (fun _ => j) (fun _ => 𝟙 (x.2 j))
    (fun _ a b hab => by rwa [U.map_id_apply, U.map_id_apply] at hab)
    (fun i i' hii' => absurd hii' (by rw [Subsingleton.elim i i']; exact lt_irrefl _))

/-- The inclusion of the member of index `j` sends it into this member by the identity. -/
theorem memberIncl_apply (x : Fam U hC) (j : Fin x.1) (i : Fin 1) :
    (memberIncl x j).1 i = Sum.inr ⟨j, 𝟙 _⟩ :=
  rfl

/-- The index map of the morphism to the member of index `j`: it sends `j` to the one index
and every other index to the base point. -/
theorem index_memberHom (x : Fam U hC) (j i : Fin x.1) :
    Hom.index (memberHom x j) i = if i = j then some 0 else none := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact Hom.index_of_eq_inr _ (memberHom_apply_self x i)
  · rw [if_neg h]
    exact Hom.index_of_eq_inl _ (memberHom_apply_of_ne x h)

/-- The index map of the inclusion of the member of index `j`. -/
theorem index_memberIncl (x : Fam U hC) (j : Fin x.1) (i : Fin 1) :
    Hom.index (memberIncl x j) i = some j :=
  rfl

/-- The member of index `j` is a retract of the family: the inclusion of the member followed by
the morphism to the member is the identity. -/
theorem memberIncl_comp_memberHom (x : Fam U hC) (j : Fin x.1) :
    memberIncl x j ≫ memberHom x j = 𝟙 (singleObj U hC (x.2 j)) := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [comp_apply, memberIncl_apply]
  refine (compComponent_inr_of_eq_inr _ (memberHom_apply_self x j)).trans ?_
  rw [Category.comp_id]
  rfl

/-- The idempotent of a family that keeps the member of index `j` and discards the others, at
the member of index `j`. -/
theorem memberHom_comp_memberIncl_apply_self (x : Fam U hC) (j : Fin x.1) :
    (memberHom x j ≫ memberIncl x j).1 j = Sum.inr ⟨j, 𝟙 _⟩ := by
  rw [comp_apply, memberHom_apply_self]
  refine (compComponent_inr_of_eq_inr _ (memberIncl_apply x j 0)).trans ?_
  rw [Category.comp_id]

/-- The idempotent of a family that keeps the member of index `j` discards the others. -/
theorem memberHom_comp_memberIncl_apply_of_ne (x : Fam U hC) {j i : Fin x.1} (h : i ≠ j) :
    (memberHom x j ≫ memberIncl x j).1 i = Sum.inl PUnit.unit := by
  rw [comp_apply, memberHom_apply_of_ne x h]
  rfl

/-- A morphism of families followed by the morphism to the member of index `j` of its target
discards the members that the morphism does not send into this member. -/
theorem comp_memberHom_apply_of_index_ne {y z : Fam U hC} (f : y ⟶ z) (jz : Fin z.1)
    {i : Fin y.1} (h : Hom.index f i ≠ some jz) :
    (f ≫ memberHom z jz).1 i = Sum.inl PUnit.unit := by
  rw [comp_apply]
  rcases hf : f.1 i with c | ⟨k, g⟩
  · rfl
  · have hk : k ≠ jz := fun hk => h ((Hom.index_of_eq_inr f hf).trans (congrArg some hk))
    exact compComponent_inr_of_eq_inl g (memberHom_apply_of_ne z hk)

/-- Let `f : y ⟶ z` be a morphism of families such that `jy` is the only index of `y` that the
index map of `f` sends to the index `jz` of `z`.  Then `f` followed by the morphism to the
member of index `jz` does not change when it is preceded by the idempotent of `y` that keeps
the member of index `jy` and discards the other members. -/
theorem memberHom_comp_memberIncl_comp {y z : Fam U hC} (f : y ⟶ z) (jy : Fin y.1)
    (jz : Fin z.1) (hf : ∀ i, Hom.index f i = some jz ↔ i = jy) :
    (memberHom y jy ≫ memberIncl y jy) ≫ f ≫ memberHom z jz = f ≫ memberHom z jz := by
  refine Subtype.ext (funext fun i => ?_)
  rw [comp_apply]
  by_cases h : i = jy
  · subst h
    rw [memberHom_comp_memberIncl_apply_self]
    exact compComponent_inr_id _ i
  · rw [memberHom_comp_memberIncl_apply_of_ne y h,
      comp_memberHom_apply_of_index_ne f jz fun hi => h ((hf i).1 hi)]
    rfl

/-- A morphism of families is determined by its composites with the morphisms from its target
to the one-member families of the members of the target. -/
theorem hom_ext_memberHom {x y : Fam U hC} (f g : x ⟶ y)
    (h : ∀ j : Fin y.1, f ≫ memberHom y j = g ≫ memberHom y j) : f = g := by
  refine Subtype.ext (funext fun i => ?_)
  have key : ∀ (a b : x ⟶ y) (k : Fin y.1) (f' : x.2 i ⟶ y.2 k), a.1 i = Sum.inr ⟨k, f'⟩ →
      a ≫ memberHom y k = b ≫ memberHom y k → b.1 i = Sum.inr ⟨k, f'⟩ := by
    intro a b k f' ha hab
    have h1 : (a ≫ memberHom y k).1 i = Sum.inr ⟨0, f' ≫ 𝟙 _⟩ := by
      rw [comp_apply, ha]
      exact compComponent_inr_of_eq_inr f' (memberHom_apply_self y k)
    rw [hab, comp_apply] at h1
    rcases hb : b.1 i with c | ⟨k', g'⟩
    · rw [hb] at h1
      exact absurd h1 (by simp [compComponent])
    · rw [hb] at h1
      by_cases hk : k' = k
      · subst hk
        rw [compComponent_inr_of_eq_inr g' (memberHom_apply_self y k')] at h1
        have h2 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h1)).2
        rw [Category.comp_id, Category.comp_id] at h2
        rw [h2]
      · rw [compComponent_inr_of_eq_inl g' (memberHom_apply_of_ne y hk)] at h1
        exact absurd h1 (by simp)
  rcases hf : f.1 i with c | ⟨k, f'⟩
  · rcases hg : g.1 i with c' | ⟨k, g'⟩
    · rfl
    · have := key g f k g' hg (h k).symm
      rw [hf] at this
      exact absurd this (by simp)
  · exact (key f g k f' hf (h k)).symm

/-- A morphism out of a family that discards all members but the one of index `j` does not
change when it is preceded by the idempotent of the member of index `j`. -/
theorem memberHom_comp_memberIncl_comp_of_index_eq_none {x z : Fam U hC} (f : x ⟶ z)
    (j : Fin x.1) (hf : ∀ i, i ≠ j → Hom.index f i = none) :
    (memberHom x j ≫ memberIncl x j) ≫ f = f := by
  refine Subtype.ext (funext fun i => ?_)
  rw [comp_apply]
  by_cases h : i = j
  · subst h
    rw [memberHom_comp_memberIncl_apply_self]
    exact compComponent_inr_id _ i
  · rw [memberHom_comp_memberIncl_apply_of_ne x h, Hom.eq_inl_of_index_eq_none f (hf i h)]
    rfl

/-- The morphism from a family to the one-member family of its member of index `j` is strictly
coCartesian for the functor to pointed finite sets: a continuous family of morphisms out of
the family that discards all members but the one of index `j` is the composite of this
morphism and a unique continuous family of morphisms out of the member. -/
theorem isStrictlyCoCartesian_memberHom (x : Fam U hC) (j : Fin x.1) :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor U hC) (memberHom x j) := by
  intro Z β d w hw
  have hidx : ∀ t i, Hom.index (simplexMap w t) i =
      (if i = j then some (0 : Fin 1) else none).bind β := fun t i => by
    have h1 := congrFun ((over_indexFunctor_iff _ w).1 hw t) i
    rw [h1]
    change (Hom.index (memberHom x j) i).bind β = _
    rw [index_memberHom]
  refine ⟨CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x j) d) w, ⟨?_, ?_⟩, ?_⟩
  · refine (over_indexFunctor_iff β _).2 fun t => ?_
    rw [simplexMap_sComp, simplexMap_constSimplex]
    funext i
    rw [Hom.index_comp, index_memberIncl, Option.bind_some, hidx t j, if_pos rfl]
    exact congrArg β (Subsingleton.elim (α := Fin 1) _ _)
  · refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [simplexMap_sComp, simplexMap_constSimplex, simplexMap_sComp, simplexMap_constSimplex,
      ← Category.assoc]
    refine memberHom_comp_memberIncl_comp_of_index_eq_none (simplexMap w t) j fun i hi => ?_
    rw [hidx t i, if_neg hi]
    rfl
  · rintro y ⟨-, hy2⟩
    refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [← hy2, simplexMap_sComp, simplexMap_constSimplex, simplexMap_sComp,
      simplexMap_constSimplex, ← Category.assoc, memberIncl_comp_memberHom, Category.id_comp]

/-! ### Continuous families of morphisms -/

/-- The absorption of the idempotent of a member, for a continuous family of morphisms: if `jy`
is the only index that the morphisms of a simplex `w` of a mapping object send to `jz`, then
`w` followed by the morphism to the member of index `jz` does not change when it is preceded
by the idempotent of the member of index `jy`. -/
theorem sComp_memberHom_absorb {y z : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (w : (sHom y z).obj d) (jy : Fin y.1) (jz : Fin z.1)
    (hw : ∀ t i, Hom.index (simplexMap w t) i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom y jy ≫ memberIncl y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d) := by
  refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [simplexMap_sComp, simplexMap_sComp, simplexMap_constSimplex, simplexMap_constSimplex]
  exact memberHom_comp_memberIncl_comp (simplexMap w t) jy jz (hw t)

/-- A simplex of a mapping object of the simplicial category of families is determined by its
composites with the morphisms from the target to its members. -/
theorem sHom_ext_memberHom {x y : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (w w' : (sHom x y).obj d)
    (h : ∀ j : Fin y.1, CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom y j) d) =
      CoherentNerve.sComp w' (CoherentNerve.constSimplex (memberHom y j) d)) : w = w' := by
  refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
  refine hom_ext_memberHom _ _ fun j => ?_
  have h1 := congrArg (fun z => simplexMap z t) (h j)
  simp only [simplexMap_sComp, simplexMap_constSimplex] at h1
  exact h1

end Fam

end OperadicNerve

end InfinityCat
