/-
Morphisms of finite families given by their components in the members of the target.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# Tuples of morphisms of families

Let `X` and `Y` be finite families of objects of a topological category.  Morphisms from `X` to the
one-member families of the members of `Y` that depend on different members of `X` are the
components of one morphism from `X` to `Y`.

* `OperadicNerve.Fam.Hom.tuple f`: the morphism with the components `f j`.
* `OperadicNerve.Fam.Hom.tuple_comp_memberHom`: its components.
* `OperadicNerve.Fam.Hom.continuous_tuple`: it depends continuously on its components;
  `OperadicNerve.Fam.Hom.tuplePath`: the path with given components.
-/

universe u

open CategoryTheory

noncomputable section

namespace InfinityCat.OperadicNerve.Fam

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {X Y : Fam U hC}

/-- What a morphism to a one-member family does with a member, for a family with this member. -/
def toMember {i : Fin X.1} (j : Fin Y.1) :
    Component X (singleObj U hC (Y.2 j)) i → Component X Y i :=
  Sum.map id fun p => ⟨j, p.2⟩

theorem toMember_eq_inr {j j' : Fin Y.1} {i : Fin X.1} {c : Component X (singleObj U hC (Y.2 j)) i}
    {g : X.2 i ⟶ Y.2 j'} (h : toMember j c = Sum.inr ⟨j', g⟩) :
    ∃ e : j' = j, c = Sum.inr ⟨0, g ≫ eqToHom (congrArg Y.2 e)⟩ := by
  rcases c with c | ⟨l, g'⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact ⟨rfl, by rw [eqToHom_refl, Category.comp_id]⟩

/-- The components of a family of morphisms to one-member families along an index map. -/
def tupleComponent (σ : Fin X.1 → Option (Fin Y.1)) (f : ∀ j, X ⟶ singleObj U hC (Y.2 j))
    (i : Fin X.1) : Component X Y i :=
  (σ i).elim (Sum.inl PUnit.unit) fun j => toMember j ((f j).1 i)

theorem tupleComponent_of_some {σ : Fin X.1 → Option (Fin Y.1)}
    (f : ∀ j, X ⟶ singleObj U hC (Y.2 j)) {i : Fin X.1} {j : Fin Y.1} (h : σ i = some j) :
    tupleComponent σ f i = toMember j ((f j).1 i) := by
  rw [tupleComponent, h, Option.elim_some]

theorem tupleComponent_of_none {σ : Fin X.1 → Option (Fin Y.1)}
    (f : ∀ j, X ⟶ singleObj U hC (Y.2 j)) {i : Fin X.1} (h : σ i = none) :
    tupleComponent σ f i = Sum.inl PUnit.unit := by
  rw [tupleComponent, h, Option.elim_none]

theorem tupleComponent_eq_inr {σ : Fin X.1 → Option (Fin Y.1)}
    {f : ∀ j, X ⟶ singleObj U hC (Y.2 j)} {i : Fin X.1} {j : Fin Y.1} {g : X.2 i ⟶ Y.2 j}
    (h : tupleComponent σ f i = Sum.inr ⟨j, g⟩) : (f j).1 i = Sum.inr ⟨0, g⟩ := by
  cases hi : σ i with
  | none => exact (Sum.inl_ne_inr ((tupleComponent_of_none f hi).symm.trans h)).elim
  | some l =>
    obtain ⟨rfl, hc⟩ := toMember_eq_inr ((tupleComponent_of_some f hi).symm.trans h)
    rwa [eqToHom_refl, Category.comp_id] at hc

theorem isHom_tupleComponent (σ : Fin X.1 → Option (Fin Y.1))
    (f : ∀ j, X ⟶ singleObj U hC (Y.2 j)) : IsHom (tupleComponent σ f) :=
  ⟨fun i j _ h => (f j).2.1 i 0 _ (tupleComponent_eq_inr h), fun i i' j _ _ hii' h h' =>
    (f j).2.2 i i' 0 _ _ hii' (tupleComponent_eq_inr h) (tupleComponent_eq_inr h')⟩

/-- The member of the target into which a member goes. -/
def Hom.tupleIndex (f : ∀ j, X ⟶ singleObj U hC (Y.2 j)) (i : Fin X.1) : Option (Fin Y.1) :=
  open Classical in if h : ∃ j, Hom.index (f j) i = some 0 then some h.choose else none

theorem Hom.tupleIndex_eq_some_iff {f : ∀ j, X ⟶ singleObj U hC (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    {i : Fin X.1} {j : Fin Y.1} : Hom.tupleIndex f i = some j ↔ Hom.index (f j) i = some 0 := by
  unfold Hom.tupleIndex
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg some (hf i _ _ h.choose_spec e)⟩
  · exact ⟨fun e => e.elim, fun e => absurd ⟨j, e⟩ h⟩

/-- The morphism of families with given components that depend on different members. -/
def Hom.tuple (f : ∀ j, X ⟶ singleObj U hC (Y.2 j)) : X ⟶ Y :=
  ⟨tupleComponent (Hom.tupleIndex f) f, isHom_tupleComponent _ f⟩

theorem Hom.tuple_comp_memberHom {f : ∀ j, X ⟶ singleObj U hC (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    (j : Fin Y.1) : Hom.tuple f ≫ memberHom Y j = f j := by
  refine Subtype.ext (funext fun i => ?_)
  rw [comp_apply]
  change compComponent (tupleComponent (Hom.tupleIndex f) f i) _ = _
  by_cases hj : Hom.tupleIndex f i = some j
  · rw [tupleComponent_of_some f hj]
    obtain ⟨g, hg⟩ := Hom.exists_of_index_eq_some _ ((Hom.tupleIndex_eq_some_iff hf).1 hj)
    rw [hg]
    refine (compComponent_inr_of_eq_inr (j := j) (G := (memberHom Y j).1) g
      (memberHom_apply_self Y j)).trans ?_
    rw [Category.comp_id]
  · have h0 : (f j).1 i = Sum.inl PUnit.unit := Hom.eq_inl_of_index_eq_none _ <| by
      cases h : Hom.index (f j) i with
      | none => rfl
      | some l =>
        obtain rfl : l = 0 := Subsingleton.elim _ _
        exact absurd ((Hom.tupleIndex_eq_some_iff hf).2 h) hj
    rw [h0]
    cases hi : Hom.tupleIndex f i with
    | none => rw [tupleComponent_of_none f hi, compComponent_inl]
    | some l =>
      rw [tupleComponent_of_some f hi]
      obtain ⟨g, hg⟩ := Hom.exists_of_index_eq_some _ ((Hom.tupleIndex_eq_some_iff hf).1 hi)
      rw [hg]
      have hl : l ≠ j := fun h => hj (hi.trans (congrArg some h))
      exact compComponent_inr_of_eq_inl (j := l) (G := (memberHom Y j).1) g
        (memberHom_apply_of_ne Y hl)

theorem Hom.index_eq_some_iff (f : X ⟶ Y) (i : Fin X.1) (j : Fin Y.1) :
    Hom.index f i = some j ↔ Hom.index (f ≫ memberHom Y j) i = some 0 := by
  rw [Hom.index_comp]
  cases hi : Hom.index f i with
  | none => exact ⟨fun h => (Option.some_ne_none _ h.symm).elim,
      fun h => (Option.some_ne_none _ h.symm).elim⟩
  | some l =>
    rw [Option.bind_some, index_memberHom, Option.some_inj]
    exact ⟨fun h => if_pos h, fun h => by_contra fun hl =>
      Option.some_ne_none _ (h.symm.trans (if_neg hl))⟩

theorem Hom.index_tuple {f : ∀ j, X ⟶ singleObj U hC (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    {i : Fin X.1} {j : Fin Y.1} :
    Hom.index (Hom.tuple f) i = some j ↔ Hom.index (f j) i = some 0 := by
  rw [Hom.index_eq_some_iff, Hom.tuple_comp_memberHom hf]

/-- A morphism of families is the tuple of its components. -/
theorem Hom.eq_tuple {f : ∀ j, X ⟶ singleObj U hC (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    {g : X ⟶ Y} (hg : ∀ j, g ≫ memberHom Y j = f j) : g = Hom.tuple f :=
  hom_ext_memberHom _ _ fun j => (hg j).trans (Hom.tuple_comp_memberHom hf j).symm

theorem Hom.tuple_memberHom (Y : Fam U hC) : Hom.tuple (memberHom Y) = 𝟙 Y := by
  refine (Hom.eq_tuple (fun i j j' hj hj' => ?_) fun j => Category.id_comp _).symm
  rw [index_memberHom] at hj hj'
  split_ifs at hj hj' with h h'
  exact h.symm.trans h'

/-- The tuple of a family of morphisms that depends continuously on a parameter depends
continuously on it, if the index maps do not vary. -/
theorem Hom.continuous_tuple {T : Type*} [TopologicalSpace T]
    {f : T → ∀ j, X ⟶ singleObj U hC (Y.2 j)} (hf : ∀ j, Continuous fun t => f t j)
    (hi : ∀ t t' j, Hom.index (f t j) = Hom.index (f t' j)) :
    Continuous fun t => Hom.tuple (f t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun t => hT.elim t
  have h : ∀ t, Hom.tupleIndex (f t) = Hom.tupleIndex (f t₀) := fun t => by
    funext i
    unfold Hom.tupleIndex
    simp only [hi t t₀]
  simp only [h]
  cases hσ : Hom.tupleIndex (f t₀) i with
  | none =>
    simp only [tupleComponent_of_none _ hσ]
    exact continuous_const
  | some j =>
    simp only [tupleComponent_of_some _ hσ]
    exact (Continuous.sumMap continuous_id (continuous_sigma fun _ =>
      continuous_sigmaMk (σ := fun j => X.2 i ⟶ Y.2 j) (i := j))).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp (hf j)))

/-- The index map does not vary along a path. -/
theorem Hom.index_eq_of_path {f g : X ⟶ Y} (γ : Path f g) (t t' : unitInterval) :
    Hom.index (γ t) = Hom.index (γ t') :=
  ((isLocallyConstant_hom_index X Y).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace t t'

/-- The path of morphisms of families with given components. -/
def Hom.tuplePath {f g : ∀ j, X ⟶ singleObj U hC (Y.2 j)} (γ : ∀ j, Path (f j) (g j)) :
    Path (Hom.tuple f) (Hom.tuple g) where
  toFun t := Hom.tuple fun j => γ j t
  continuous_toFun := Hom.continuous_tuple (fun j => (γ j).continuous)
    fun t t' j => Hom.index_eq_of_path (γ j) t t'
  source' := congrArg Hom.tuple (funext fun j => (γ j).source)
  target' := congrArg Hom.tuple (funext fun j => (γ j).target)

end InfinityCat.OperadicNerve.Fam

end
