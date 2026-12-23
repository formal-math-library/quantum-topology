import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.Decompose
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftCones
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.Criterion

/-!
# Wedges with a pointed finite set

A semi-inert map that forgets no point is the inclusion of a summand of a wedge of pointed sets.
For a functor `γ` to pointed finite sets the inclusions into the wedges with a fixed pointed set
`r` project to the identities and to the null maps to `r`.  So for modules over a commutative
algebra `A` the values at these inclusions are the pairs of a module and the value of `A` at `r`.

## Main definitions and results

* `InfinityCat.FinPtd.wedge`, `InfinityCat.FinPtd.exists_iso_wedge`
* `InfinityCat.SemiInertAlong.wedges`, with its projections to `InfinityCat.SemiInertAlong.units`
  and `InfinityCat.SemiInertAlong.nulls`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace FinPtd

variable {a b c : FinPtd.{u}}

/-- A map followed by a null map is null. -/
theorem comp_null (f : a ⟶ b) : (f ≫ fun _ ↦ none : a ⟶ c) = fun _ ↦ none :=
  funext fun i ↦ by
    change (f i).bind _ = none
    cases f i <;> rfl

/-- The wedge of two pointed finite sets. -/
def wedge (a b : FinPtd.{u}) : FinPtd.{u} := FinPtd.of (a.card + b.card)

/-- The first summand of a wedge. -/
def inl (a b : FinPtd.{u}) : a ⟶ wedge a b := fun i ↦ some (Fin.castAdd b.card i)

/-- The second summand of a wedge. -/
def inr (a b : FinPtd.{u}) : b ⟶ wedge a b := fun i ↦ some (Fin.natAdd a.card i)

/-- The map from a wedge given by maps from its summands. -/
def desc (f : a ⟶ c) (g : b ⟶ c) : wedge a b ⟶ c := Fin.addCases f g

@[reassoc (attr := simp)]
theorem inl_desc (f : a ⟶ c) (g : b ⟶ c) : inl a b ≫ desc f g = f :=
  funext fun i ↦ Fin.addCases_left (motive := fun _ ↦ Option (Fin c.card)) i

@[reassoc (attr := simp)]
theorem inr_desc (f : a ⟶ c) (g : b ⟶ c) : inr a b ≫ desc f g = g :=
  funext fun i ↦ Fin.addCases_right (motive := fun _ ↦ Option (Fin c.card)) i

/-- Maps from a wedge that agree on the summands agree. -/
theorem wedge_hom_ext {f g : wedge a b ⟶ c} (h : inl a b ≫ f = inl a b ≫ g)
    (h' : inr a b ≫ f = inr a b ≫ g) : f = g := by
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun h i
  | right i => exact congrFun h' i

/-- The map of wedges given by a map of the first summand. -/
def wedgeMap (f : a ⟶ b) (r : FinPtd.{u}) : wedge a r ⟶ wedge b r :=
  desc (f ≫ inl b r) (inr b r)

/-- The projection to the first summand. -/
def toFst (a b : FinPtd.{u}) : wedge a b ⟶ a :=
  desc (𝟙 a) fun _ ↦ none

/-- The projection to the second summand. -/
def toSnd (a b : FinPtd.{u}) : wedge a b ⟶ b :=
  desc (fun _ ↦ none) (𝟙 b)

theorem wedgeMap_toFst (f : a ⟶ b) (r : FinPtd.{u}) :
    wedgeMap f r ≫ toFst b r = toFst a r ≫ f := by
  refine wedge_hom_ext ?_ ?_ <;> simp [wedgeMap, toFst]
  rfl

theorem wedgeMap_toSnd (f : a ⟶ b) (r : FinPtd.{u}) :
    wedgeMap f r ≫ toSnd b r = toSnd a r := by
  refine wedge_hom_ext ?_ ?_ <;> simp [wedgeMap, toSnd, comp_null]

/-- The inclusion of a summand is semi-inert. -/
theorem isSemiInert_inl (a b : FinPtd.{u}) : IsSemiInert (inl a b) := fun _ _ h _ ↦
  Fin.castAdd_injective _ _ (Option.some.inj h)

/-- The isomorphism of pointed sets given by a bijection. -/
def isoOfEquiv (e : Fin a.card ≃ Fin b.card) : a ≅ b where
  hom i := some (e i)
  inv i := some (e.symm i)
  hom_inv_id := funext fun i ↦ congrArg some (e.symm_apply_apply i)
  inv_hom_id := funext fun i ↦ congrArg some (e.apply_symm_apply i)

/-- An isomorphism forgets no point. -/
theorem exists_iso_inv_eq (e : a ≅ b) (i : Fin b.card) : ∃ j, e.inv i = some j ∧ e.hom j = some i :=
  Option.bind_eq_some_iff.1 (congrFun e.inv_hom_id i)

/-- The inverse of an isomorphism is inert. -/
theorem isInert_iso_inv (e : a ≅ b) : IsInert e.inv := fun j ↦ by
  obtain ⟨i, hi, hj⟩ := exists_iso_inv_eq e.symm j
  refine ⟨i, hj, fun i' hi' ↦ ?_⟩
  obtain ⟨j', h, h'⟩ := exists_iso_inv_eq e i'
  obtain rfl : j' = j := Option.some.inj (h.symm.trans hi')
  exact Option.some.inj (h'.symm.trans hi)

/-- The projection to the first summand is inert. -/
theorem isInert_toFst (a b : FinPtd.{u}) : IsInert (toFst a b) := fun j ↦ by
  refine ⟨Fin.castAdd b.card j, congrFun (inl_desc (𝟙 a) fun _ ↦ none) j, fun i hi ↦ ?_⟩
  induction i using Fin.addCases with
  | left i =>
    exact congrArg (Fin.castAdd b.card) (Option.some.inj
      ((congrFun (inl_desc (𝟙 a) fun _ ↦ none) i).symm.trans hi))
  | right i => exact absurd ((congrFun (inr_desc (𝟙 a) fun _ ↦ none) i).symm.trans hi) (by simp)

/-- The projection to the second summand is inert. -/
theorem isInert_toSnd (a b : FinPtd.{u}) : IsInert (toSnd a b) := fun j ↦ by
  refine ⟨Fin.natAdd a.card j, congrFun (inr_desc (fun _ ↦ none) (𝟙 b)) j, fun i hi ↦ ?_⟩
  induction i using Fin.addCases with
  | left i => exact absurd ((congrFun (inl_desc (fun _ ↦ none) (𝟙 b)) i).symm.trans hi) (by simp)
  | right i =>
    exact congrArg (Fin.natAdd a.card) (Option.some.inj
      ((congrFun (inr_desc (fun _ ↦ none) (𝟙 b)) i).symm.trans hi))

/-- No point of a wedge is forgotten by both projections. -/
theorem toFst_ne_none_or (z : Fin (wedge a b).card) : toFst a b z ≠ none ∨ toSnd a b z ≠ none := by
  induction z using Fin.addCases with
  | left i => exact Or.inl (ne_of_eq_of_ne (congrFun (inl_desc (𝟙 a) fun _ ↦ none) i) nofun)
  | right i => exact Or.inr (ne_of_eq_of_ne (congrFun (inr_desc (fun _ ↦ none) (𝟙 b)) i) nofun)

/-- **A semi-inert map that forgets no point is the inclusion of a summand of a wedge.** -/
theorem exists_iso_wedge {s : a ⟶ b} (hs : IsSemiInert s) (h : ∀ i, s i ≠ none) :
    ∃ (r : FinPtd.{u}) (e : wedge a r ≅ b), inl a r ≫ e.hom = s := by
  choose t ht using fun i ↦ Option.ne_none_iff_exists'.1 (h i)
  have hinj : Function.Injective t := fun i i' e ↦
    hs i i' ((ht i).trans ((congrArg some e).trans (ht i').symm)) (h i)
  let S : Fin b.card → Prop := fun z ↦ ∀ i, t i ≠ z
  let F : Fin a.card ⊕ Fin (keepObj.{u} S).card → Fin b.card :=
    Sum.elim t fun p ↦ ((keepEquiv S).symm p).1
  have hF : Function.Bijective F := by
    constructor
    · rintro (i | p) (i' | p') e
      · exact congrArg Sum.inl (hinj e)
      · exact absurd e (((keepEquiv S).symm p').2 i)
      · exact absurd e.symm (((keepEquiv S).symm p).2 i')
      · exact congrArg Sum.inr ((keepEquiv S).symm.injective (Subtype.ext e))
    · intro z
      by_cases hz : S z
      · exact ⟨Sum.inr (keepEquiv S ⟨z, hz⟩),
          congrArg Subtype.val ((keepEquiv S).symm_apply_apply ⟨z, hz⟩)⟩
      · obtain ⟨i, hi⟩ := not_forall_not.1 hz
        exact ⟨Sum.inl i, hi⟩
  refine ⟨keepObj S, isoOfEquiv (finSumFinEquiv.symm.trans (Equiv.ofBijective F hF)), ?_⟩
  funext i
  refine Eq.trans ?_ (ht i).symm
  exact congrArg (fun x ↦ some (F x)) (finSumFinEquiv_symm_apply_castAdd i)

end FinPtd

namespace SemiInertAlong

open FinPtd

variable {J : Type u} [Category.{0} J] (γ : J ⥤ FinPtd.{u}) (r : FinPtd.{u})

/-- The identities of the values. -/
def units : J ⥤ SemiInertAlong γ where
  obj x := ⟨{ left := x, right := γ.obj x, hom := 𝟙 (γ.obj x) }, FinPtd.isSemiInert_id _⟩
  map f := ObjectProperty.homMk { left := f, right := γ.map f }
  map_id x := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl (γ.map_id x))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl (γ.map_comp f g))

/-- The null maps to a pointed set. -/
def nulls : J ⥤ SemiInertAlong γ where
  obj x := ⟨{ left := x, right := r, hom := fun _ ↦ none }, FinPtd.IsNull.isSemiInert fun _ ↦ rfl⟩
  map f := ObjectProperty.homMk
    { left := f
      right := 𝟙 r
      w := comp_null (γ.map f) }
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl (Category.id_comp (𝟙 r)).symm)

/-- The inclusions into the wedges with a pointed set. -/
def wedges : J ⥤ SemiInertAlong γ where
  obj x := ⟨{ left := x, right := wedge (γ.obj x) r, hom := inl _ _ }, isSemiInert_inl _ _⟩
  map {x y} f := ObjectProperty.homMk
    { left := f
      right := wedgeMap (γ.map f) r
      w := (inl_desc _ _).symm }
  map_id x := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl
    ((congrArg (wedgeMap · r) (γ.map_id x)).trans (wedge_hom_ext (by simp [wedgeMap])
      (by simp [wedgeMap]))))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext rfl
    ((congrArg (wedgeMap · r) (γ.map_comp f g)).trans (wedge_hom_ext (by simp [wedgeMap])
      (by simp [wedgeMap]))))

/-- The projections to the first summands. -/
def wedgesToUnits : wedges γ r ⟶ units γ where
  app x := ObjectProperty.homMk
    { left := 𝟙 x
      right := toFst (γ.obj x) r
      w := (congrArg (· ≫ 𝟙 (γ.obj x)) (γ.map_id x)).trans
        ((Category.id_comp _).trans (inl_desc (𝟙 (γ.obj x)) fun _ ↦ none).symm) }
  naturality {_ _} f := ObjectProperty.hom_ext _ (CommaMorphism.ext
    ((Category.comp_id f).trans (Category.id_comp f).symm) (wedgeMap_toFst (γ.map f) r))

/-- The projections to the second summands. -/
def wedgesToNulls : wedges γ r ⟶ nulls γ r where
  app x := ObjectProperty.homMk
    { left := 𝟙 x
      right := toSnd (γ.obj x) r
      w := (congrArg (· ≫ fun _ ↦ none) (γ.map_id x)).trans
        ((Category.id_comp _).trans (inl_desc (fun _ ↦ none) (𝟙 r)).symm) }
  naturality {_ _} f := ObjectProperty.hom_ext _ (CommaMorphism.ext
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((wedgeMap_toSnd (γ.map f) r).trans (Category.comp_id _).symm))

end SemiInertAlong

end InfinityCat
