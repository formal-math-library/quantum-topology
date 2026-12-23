/-
Maps of actions in sets.
-/
import Canon.Lemmas.FurtherNotions.SetEndomorphisms.SmallMaps

/-!
# Maps of actions in sets

A functor to sets on the small families and the objects of a category `K` with a first object `k₀`
is an action of a pointed set on the values at the module colour.  If an action `G` has exactly one
element that acts as `w` does, for each element `w` of another action `F` on the same values, there
is exactly one map from `F` to `G` that is the identity on these values.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.IsAction k₀ N F`: `F` is such an action.
* `FurtherNotions.SetEndomorphisms.IsAction.existsUnique_hom`: the map of actions.
-/

universe w v' u' u

open CategoryTheory CategoryTheory.Prod Limits FieldTheoryResults.DefectTriple
  FieldTheoryResults.DefectTriple.SmallFamily

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {K : Type u'} [Category.{v'} K]

/-- The map of the values of a functor of two variables at a morphism of the second one. -/
abbrev onArrow (F : SmallFamily.{u} × K ⥤ Type w) (s : SmallFamily.{u}) {k l : K} (f : k ⟶ l) :
    F.obj (s, k) ⟶ F.obj (s, l) :=
  F.map (𝟙 s ×ₘ f)

/-- The maps at a composite of morphisms of the second variable. -/
theorem onArrow_comp (F : SmallFamily.{u} × K ⥤ Type w) (s : SmallFamily.{u}) {k l m : K}
    (f : k ⟶ l) (g : l ⟶ m) (x : F.obj (s, k)) :
    onArrow F s (f ≫ g) x = onArrow F s g (onArrow F s f x) := by
  have e : 𝟙 s ×ₘ (f ≫ g) = (𝟙 s ×ₘ f) ≫ (𝟙 s ×ₘ g) :=
    Prod.hom_ext (Category.comp_id (𝟙 s)).symm rfl
  exact (congrArg (fun f => F.map f x) e).trans (F.map_comp_apply _ _ x)

/-- The map at an identity. -/
theorem onArrow_id (F : SmallFamily.{u} × K ⥤ Type w) (s : SmallFamily.{u}) {k : K}
    (x : F.obj (s, k)) : onArrow F s (𝟙 k) x = x :=
  F.map_id_apply (s, k) x

/-- Maps at morphisms of the two variables commute. -/
theorem onFamily_onArrow (F : SmallFamily.{u} × K ⥤ Type w) {s t : SmallFamily.{u}} (g : s ⟶ t)
    {k l : K} (f : k ⟶ l) (x : F.obj (s, k)) :
    onFamily F l g (onArrow F s f x) = onArrow F t f (onFamily F k g x) := by
  refine (onFamily_map F (𝟙 s ×ₘ f) g x).trans ?_
  exact congrArg (fun g => onArrow F t f (onFamily F k g x)) (Category.id_comp g)

/-- The map at an isomorphism of the second variable is surjective. -/
theorem surjective_onArrow (F : SmallFamily.{u} × K ⥤ Type w) (s : SmallFamily.{u}) {k l : K}
    (f : k ⟶ l) [IsIso f] : Function.Surjective (onArrow F s f) := fun x =>
  ⟨onArrow F s (inv f) x, by rw [← onArrow_comp, IsIso.inv_hom_id, onArrow_id]⟩

/-- The map at an isomorphism of the second variable is injective. -/
theorem injective_onArrow (F : SmallFamily.{u} × K ⥤ Type w) (s : SmallFamily.{u}) {k l : K}
    (f : k ⟶ l) [IsIso f] : Function.Injective (onArrow F s f) := fun x y h => by
  have h' := congrArg (onArrow F s (inv f)) h
  rwa [← onArrow_comp, ← onArrow_comp, IsIso.hom_inv_id, onArrow_id, onArrow_id] at h'

/-- A functor `F` is an *action* of a pointed set, its value at the algebra colour and the object
`k₀`, on the values at the module colour.  The objects in `N` are those where nothing acts. -/
structure IsAction (k₀ : K) (N : K → Prop) (F : SmallFamily.{u} × K ⥤ Type w) : Prop
    extends IsSplit F where
  /-- The acting set is carried onto the values at the algebra colour. -/
  surjective {k : K} (f : k₀ ⟶ k) : Function.Surjective (onArrow F SmallFamily.algebra f)
  /-- It is carried injectively where something acts. -/
  injective {k : K} (f : k₀ ⟶ k) : ¬N k → Function.Injective (onArrow F SmallFamily.algebra f)
  /-- Elsewhere the values have one element. -/
  null {k : K} : N k → Subsingleton (F.obj (SmallFamily.algebra, k))
  /-- The values at the module colour are determined by those at `k₀` and where nothing acts. -/
  eq_of_parts {k : K} {x y : F.obj (smallModule, k)} : (∀ {l : K} (f : k ⟶ l),
    (N l ∨ ∃ f₀ : k₀ ⟶ l, IsIso f₀) → onArrow F smallModule f x = onArrow F smallModule f y) → x = y

variable {k₀ : K} {N : K → Prop} {F G : SmallFamily.{u} × K ⥤ Type w}

/-- The elements at the pair are determined by their projections. -/
theorem IsSplit.pair_ext (hF : IsSplit F) {k : K} {x y : F.obj (pair, k)}
    (h : onFamily F k toAlgebra x = onFamily F k toAlgebra y)
    (h' : onFamily F k projection x = onFamily F k projection y) : x = y :=
  (hF.bijective k).1 (Prod.ext h h')

/-- The unit acts as the identity. -/
theorem IsSplit.action_of_unit (hF : IsSplit F) {k : K} {x : F.obj (pair, k)}
    {e : F.obj (SmallFamily.empty, k)} (h : onFamily F k toAlgebra x = onFamily F k unit e) :
    onFamily F k action x = onFamily F k projection x := by
  have hx : x = onFamily F k insertUnit (onFamily F k projection x) := by
    refine hF.pair_ext ?_ ?_
    · refine h.trans (Eq.trans ?_ (onFamily_comp F k insertUnit toAlgebra _))
      rw [hom_ext_of_isWithoutAlgebra (fun _ => Set.mem_univ _) (insertUnit ≫ toAlgebra)
        (toEmpty _ ≫ unit), onFamily_comp]
      exact congrArg _ ((hF.subsingleton k).elim _ _)
    · refine Eq.trans ?_ (onFamily_comp F k insertUnit projection _)
      rw [insertUnit_projection, onFamily_id]
  refine (congrArg (onFamily F k action) hx).trans ?_
  rw [← onFamily_comp, hom_ext_of_isWithoutAlgebra (fun _ => Set.mem_univ _) (insertUnit ≫ action)
    (𝟙 _), onFamily_id]

/-- An element of `G` *acts as* an element of `F`, for an identification of the values at the module
colour. -/
def ActsAs (β : F.obj (smallModule, k₀) → G.obj (smallModule, k₀))
    (u : G.obj (SmallFamily.algebra, k₀)) (w : F.obj (SmallFamily.algebra, k₀)) : Prop :=
  ∀ x y, onFamily F k₀ toAlgebra x = w → onFamily G k₀ toAlgebra y = u →
    onFamily G k₀ projection y = β (onFamily F k₀ projection x) →
      onFamily G k₀ action y = β (onFamily F k₀ action x)

/-- A natural map takes an element to one that acts as it does. -/
theorem IsSplit.actsAs_app (hG : IsSplit G) {θ : F ⟶ G}
    {β : F.obj (smallModule, k₀) → G.obj (smallModule, k₀)}
    (h : θ.app (smallModule, k₀) = ↾β) (w) :
    ActsAs β (θ.app (SmallFamily.algebra, k₀) w) w := fun x y hx hy hxy => by
  have hθ {s : SmallFamily.{u}} (g : pair ⟶ s) :
      onFamily G k₀ g (θ.app (pair, k₀) x) = θ.app (s, k₀) (onFamily F k₀ g x) :=
    (NatTrans.naturality_apply θ (g ×ₘ 𝟙 k₀) x).symm
  obtain rfl : y = θ.app (pair, k₀) x := hG.pair_ext (hy.trans (by rw [hθ, hx]))
    (hxy.trans (by rw [hθ, h]; rfl))
  rw [hθ, h]
  rfl

/-- **To an action with exactly one element that acts as any given element of another action there
is exactly one map from the other action.** -/
theorem IsAction.existsUnique_hom (hF : IsAction k₀ N F) (hG : IsAction k₀ N G)
    (ι : ∀ k, k₀ ⟶ k) (hι : ∀ {k} (f : k₀ ⟶ k), f = ι k)
    (β : ∀ k, F.obj (smallModule, k) → G.obj (smallModule, k))
    (hβ : ∀ {k l : K} (f : k ⟶ l) x, β l (onArrow F _ f x) = onArrow G _ f (β k x))
    (h : ∀ w, ∃! u, ActsAs (β k₀) u w) :
    ∃! θ : F ⟶ G, ∀ k, θ.app (smallModule, k) = ↾β k := by
  choose t ht ht' using h
  -- the units correspond
  have hu (x y) : t (onFamily F k₀ unit x) = onFamily G k₀ unit y := by
    refine (ht' _ _ fun x' y' hx' hy' h => ?_).symm
    rw [hG.action_of_unit hy', hF.action_of_unit hx', h]
  have hα {k : K} (w w' : F.obj (SmallFamily.algebra, k₀))
      (hw : onArrow F _ (ι k) w = onArrow F _ (ι k) w') :
      onArrow G _ (ι k) (t w) = onArrow G _ (ι k) (t w') := by
    by_cases hk : N k
    · exact (hG.null hk).elim _ _
    · rw [hF.injective _ hk hw]
  choose r hr using fun k => hF.surjective (ι k)
  have hrw {k : K} (w) : onArrow G _ (ι k) (t (r k (onArrow F _ (ι k) w))) =
      onArrow G _ (ι k) (t w) := hα _ _ (hr k _)
  have hcomp {k l : K} (f : k ⟶ l) : ι l = ι k ≫ f := (hι _).symm
  have hnat {k l : K} (f : k ⟶ l) (x : F.obj (SmallFamily.algebra, k)) :
      onArrow G _ (ι l) (t (r l (onArrow F _ f x))) =
        onArrow G _ f (onArrow G _ (ι k) (t (r k x))) := by
    obtain ⟨w, rfl⟩ := hF.surjective (ι k) x
    rw [← onArrow_comp, ← hcomp, hrw, hrw, ← onArrow_comp, ← hcomp]
  have hunit (k x y) : onArrow G _ (ι k) (t (r k (onFamily F k unit x))) = onFamily G k unit y := by
    obtain ⟨x₀⟩ := hF.nonempty k₀
    obtain ⟨y₀⟩ := hG.nonempty k₀
    obtain rfl := (hF.subsingleton k).elim (onArrow F _ (ι k) x₀) x
    obtain rfl := (hG.subsingleton k).elim (onArrow G _ (ι k) y₀) y
    rw [onFamily_onArrow, onFamily_onArrow, hrw, hu x₀ y₀]
  have hact (k x y) (h₁ : onFamily G k toAlgebra y =
      onArrow G _ (ι k) (t (r k (onFamily F k toAlgebra x))))
      (h₂ : onFamily G k projection y = β k (onFamily F k projection x)) :
      onFamily G k action y = β k (onFamily F k action x) := by
    refine hG.eq_of_parts fun {l} f hl => ?_
    rw [← onFamily_onArrow, ← hβ, ← onFamily_onArrow]
    have h₁' : onFamily G l toAlgebra (onArrow G _ f y) =
        onArrow G _ (ι l) (t (r l (onFamily F l toAlgebra (onArrow F _ f x)))) := by
      rw [onFamily_onArrow, h₁, onFamily_onArrow, hnat]
    have h₂' : onFamily G l projection (onArrow G _ f y) =
        β l (onFamily F l projection (onArrow F _ f x)) := by
      rw [onFamily_onArrow, h₂, onFamily_onArrow, hβ]
    generalize onArrow G _ f y = y' at *
    generalize onArrow F _ f x = x' at *
    obtain hl | ⟨f₀, hf₀⟩ := hl
    · obtain ⟨x₀⟩ := hF.nonempty l
      obtain ⟨y₀⟩ := hG.nonempty l
      rw [hG.action_of_unit ((hG.null hl).elim _ (onFamily G l unit y₀)),
        hF.action_of_unit ((hF.null hl).elim _ (onFamily F l unit x₀)), h₂']
    · obtain rfl := hι f₀
      obtain ⟨x₀, rfl⟩ := surjective_onArrow F pair (ι l) x'
      obtain ⟨y₀, rfl⟩ := surjective_onArrow G pair (ι l) y'
      rw [onFamily_onArrow, onFamily_onArrow, hrw] at h₁'
      rw [onFamily_onArrow, onFamily_onArrow, hβ] at h₂'
      rw [onFamily_onArrow, onFamily_onArrow, hβ, ht _ x₀ y₀ rfl
        (injective_onArrow G _ (ι l) h₁') (injective_onArrow G _ (ι l) h₂')]
  obtain ⟨θ, hθ, hθ'⟩ := hG.toIsSplit.exists_hom (F := F)
    (fun k x => onArrow G _ (ι k) (t (r k x))) β hnat hβ hunit hact
  refine ⟨θ, hθ', fun θ' h' =>
    hG.toIsSplit.hom_ext (fun k => ?_) fun k => (h' k).trans (hθ' k).symm⟩
  have key (θ : F ⟶ G) (h : ∀ k, θ.app (smallModule, k) = ↾β k) (w) :
      θ.app (SmallFamily.algebra, k₀) w = t w :=
    ht' w _ (hG.toIsSplit.actsAs_app (h k₀) w)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨w, rfl⟩ := hF.surjective (ι k) x
  refine (NatTrans.naturality_apply θ' _ w).trans
    (Eq.trans ?_ (NatTrans.naturality_apply θ _ w).symm)
  rw [key θ' h', key θ hθ']

end FurtherNotions.SetEndomorphisms

end
