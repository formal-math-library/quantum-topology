/-
The components of a special Γ-space.
-/
import Canon.HigherCat.SpecialGamma
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteBinaryProduct
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The components of a special Γ-space

A Γ-set is special if an element of the value at `⟨m⟩` is a tuple of `m` elements of the value at
`⟨1⟩`; equivalently, an element of the value at `⟨k + l⟩` is a pair of elements of the values at
`⟨k⟩` and `⟨l⟩`, and the value at `⟨0⟩` is a point. The components of a special Γ-space form a
special Γ-set, so the components of its value at `⟨1⟩` are a commutative monoid.

## Main definition

* `Published2.GammaSpace.componentMonoid hX`: the monoid of components.

## Main results

* `Published2.GammaSpace.bijective_components_iff`
* `Published2.GammaSpace.isSpecialGamma_discrete_iff`
* `Published2.GammaSpace.isSpecialGamma_gammaSet`
* `Published2.GammaSpace.bijective_components`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismGeneral

namespace Published2.GammaSpace

/-! ### Γ-sets -/

/-- Keeping the first `k` elements and then the `i`-th of them keeps the `i`-th element. -/
theorem collapseLeft_segalMorphism (k l : ℕ) (i : Fin k) :
    SegalGamma.collapseLeft k l ≫ SegalGamma.segalMorphism k i =
      SegalGamma.segalMorphism (k + l) (i.castAdd l) := by
  refine SegalGamma.hom_ext fun j => ?_
  change (if (if h : j.val ≤ k then (⟨j.val, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0).val =
    i.succ.val then 1 else 0 : Fin 2) = if j.val = (i.castAdd l).succ.val then 1 else 0
  have := i.2
  congr 1
  split_ifs <;> simp; omega

/-- Keeping the last `l` elements and then the `i`-th of them keeps the element `k + i`. -/
theorem collapseRight_segalMorphism (k l : ℕ) (i : Fin l) :
    SegalGamma.collapseRight k l ≫ SegalGamma.segalMorphism l i =
      SegalGamma.segalMorphism (k + l) (i.natAdd k) := by
  refine SegalGamma.hom_ext fun j => ?_
  change (if (if h : k < j.val then (⟨j.val - k, by omega⟩ : Fin (l + 1)) else 0).val =
    i.succ.val then 1 else 0 : Fin 2) = if j.val = (i.natAdd k).succ.val then 1 else 0
  congr 1
  split_ifs <;> simp <;> omega

variable (S : SegalGamma ⥤ Type u)

/-- The tuple of an element at `⟨k + l⟩` is the tuple of its image at `⟨k⟩` followed by the tuple of
its image at `⟨l⟩`. -/
theorem components_add (k l : ℕ) : GammaSetMonoid.components S (k + l) =
    Fin.appendEquiv k l ∘ Prod.map (GammaSetMonoid.components S k) (GammaSetMonoid.components S l) ∘
      fun x : S.obj (k + l : ℕ) =>
        (S.map (SegalGamma.collapseLeft k l) x, S.map (SegalGamma.collapseRight k l) x) := by
  funext x i
  refine i.addCases (fun i => ?_) fun i => ?_
  · simp [GammaSetMonoid.components, ← collapseLeft_segalMorphism]
  · simp [GammaSetMonoid.components, ← collapseRight_segalMorphism]

/-- The tuple of an element at `⟨1⟩` consists of this element. -/
theorem bijective_components_one : Function.Bijective (GammaSetMonoid.components S 1) := by
  have h : SegalGamma.segalMorphism 1 0 = 𝟙 (show SegalGamma from (1 : ℕ)) :=
    SegalGamma.hom_ext fun j => by revert j; decide
  convert (Equiv.funUnique (Fin 1) (S.obj (1 : ℕ))).symm.bijective
  funext x i
  obtain rfl := Subsingleton.elim 0 i
  exact ConcreteCategory.congr_hom ((congrArg S.map h).trans (S.map_id _)) x

variable {S}

/-- **Special Γ-sets.** The elements at `⟨m⟩` are the tuples of `m` elements at `⟨1⟩` exactly when
those at `⟨k + l⟩` are the pairs of elements at `⟨k⟩` and `⟨l⟩`, and the one at `⟨0⟩` is unique. -/
theorem bijective_components_iff : (∀ m, Function.Bijective (GammaSetMonoid.components S m)) ↔
    (∀ k l : ℕ, Function.Bijective fun x : S.obj (k + l : ℕ) =>
      (S.map (SegalGamma.collapseLeft k l) x, S.map (SegalGamma.collapseRight k l) x)) ∧
    Nonempty (Unique (S.obj (0 : ℕ))) := by
  refine ⟨fun h => ⟨fun k l => ?_, ⟨(Equiv.ofBijective _ (h 0)).unique⟩⟩, fun ⟨h, ⟨h₀⟩⟩ m => ?_⟩
  · rw [← ((h k).prodMap (h l)).of_comp_iff', ← (Fin.appendEquiv k l).bijective.of_comp_iff',
      ← components_add]
    exact h (k + l)
  · induction m with
    | zero => exact ⟨fun a b _ => Subsingleton.elim a b, fun f => ⟨default, Subsingleton.elim _ _⟩⟩
    | succ m ih =>
      rw [components_add]
      exact (Fin.appendEquiv m 1).bijective.comp
        ((ih.prodMap (bijective_components_one S)).comp (h m 1))

/-- A Γ-set is special as a Γ-space with discrete values exactly when the elements at `⟨m⟩` are the
tuples of `m` elements at `⟨1⟩`. -/
theorem isSpecialGamma_discrete_iff :
    IsSpecialGamma (S ⋙ discrete) ↔ ∀ m, Function.Bijective (GammaSetMonoid.components S m) :=
  (and_congr (forall₂_congr fun _ _ => isWeakEquivalence_lift_discrete_map_iff _ _)
    (isWeakEquivalence_toUnit_discrete_iff _)).trans bijective_components_iff.symm

/-- The Γ-set of a commutative monoid, with the `m`-tuples of its elements at `⟨m⟩`, is special. -/
theorem isSpecialGamma_gammaSet (M : Type u) [AddCommMonoid M] :
    IsSpecialGamma (gammaSet.obj (AddCommMonCat.of M) ⋙ discrete) := by
  refine isSpecialGamma_discrete_iff.2 fun m => ?_
  let e : (Fin m → M) ≃ (Fin m → Fin 1 → M) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) M).symm
  have he : GammaSetMonoid.components (gammaSet.obj (AddCommMonCat.of M)) m = e := by
    refine funext fun a : Fin m → M => funext₂ fun i j => ?_
    obtain rfl := Subsingleton.elim 0 j
    change gammaPush (SegalGamma.segalMorphism m i).hom.toFun a 0 = a i
    simp [gammaPush, SegalGamma.segalMorphism, Fin.val_inj]
  exact he ▸ e.bijective

/-! ### The components of a Γ-space -/

/-- The components of a product are the pairs of components. -/
theorem bijective_mapπ₀_prod (A B : SSet.{u}) : Function.Bijective fun c : SSet.π₀ (A ⊗ B) =>
    (SSet.mapπ₀ (fst A B) c, SSet.mapπ₀ (snd A B) c) := by
  constructor
  · intro c d h
    obtain ⟨⟨a, b⟩, rfl⟩ := c.mk_surjective
    obtain ⟨⟨a', b'⟩, rfl⟩ := d.mk_surjective
    exact π₀_mk_prod_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨c, d⟩
    obtain ⟨a, rfl⟩ := c.mk_surjective
    obtain ⟨b, rfl⟩ := d.mk_surjective
    exact ⟨SSet.π₀.mk (X := A ⊗ B) (a, b), rfl⟩

variable {X : SegalGamma ⥤ SSet.{u}}

/-- **The components of a special Γ-space** at `⟨m⟩` are the tuples of `m` components at `⟨1⟩`. -/
theorem bijective_components (hX : IsSpecialGamma X) (m : ℕ) :
    Function.Bijective (GammaSetMonoid.components (X ⋙ SSet.π₀Functor) m) := by
  refine bijective_components_iff.2 ⟨fun k l => ?_, ?_⟩ m
  · have h := (bijective_mapπ₀_prod _ _).comp (hX.1 k l).bijective_mapπ₀
    simp only [Function.comp_def, ← SSet.mapπ₀_comp_apply, lift_fst, lift_snd] at h
    exact h
  · have : Unique (SSet.π₀ (𝟙_ SSet.{u})) :=
      ⟨⟨SSet.π₀.mk (X := 𝟙_ SSet.{u}) PUnit.unit⟩, fun c => by
        obtain ⟨x, rfl⟩ := c.mk_surjective
        rfl⟩
    exact ⟨(Equiv.ofBijective _ hX.2.bijective_mapπ₀).unique⟩

/-- The **monoid of components** of a special Γ-space `X`: the set `π₀(X⟨1⟩)` with the addition
`π₀(X⟨1⟩) × π₀(X⟨1⟩) ≅ π₀(X⟨2⟩) ⟶ π₀(X⟨1⟩)`.  The bijection comes from the two Segal morphisms
`⟨2⟩ ⟶ ⟨1⟩`, and the second map from the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1`.  The
zero is the image of the only component of `X⟨0⟩`. -/
@[implicit_reducible]
noncomputable def componentMonoid (hX : IsSpecialGamma X) :
    AddCommMonoid (SSet.π₀ (X.obj (1 : ℕ))) :=
  GammaSetMonoid.addCommMonoid (bijective_components hX)

end Published2.GammaSpace
