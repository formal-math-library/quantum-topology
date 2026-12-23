import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.FurtherNotions.WittEquivalence.GradedSpaces
import Canon.Lemmas.FurtherNotions.WittEquivalence.Identity
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Central actions that just fail to be Witt equivalences

A Witt equivalence over a symmetric category `E` is a multifusion category `C` with functors `L` and
`R` to its Drinfeld centre, that satisfy several conditions.  This file has actions that satisfy all
of these conditions but one.

## Main results

* `FurtherNotions.WittEquivalence.exists_symmetric`: a symmetric category acts on itself from both
  sides, multifusion or not; `FurtherNotions.WittEquivalence.not_isMultifusion_moduleCat`: the category
  of all vector spaces is not multifusion.
* `FurtherNotions.WittEquivalence.exists_neg`: the negative of an identification of the two functors
  from `E` is natural, and it is not monoidal.
* `FurtherNotions.WittEquivalence.toZero`: every category acts on the zero category.
* `FurtherNotions.WittEquivalence.exists_larger_centralizer`: vector spaces act on graded vector spaces
  from both sides, and there are more objects that centralise both actions.
* `FurtherNotions.WittEquivalence.exists_not_centralize`: the Drinfeld centre of the graded vector
  spaces acts on them from both sides, and these actions do not centralise each other.
* `FurtherNotions.WittEquivalence.exists_integer_graded`: vector spaces are the Müger centre of a
  category that is not multifusion.
-/

universe w v v₁ u u₁

noncomputable section

namespace FurtherNotions.WittEquivalence

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology
  Functor.LaxMonoidal

/-- The identity functor of a category reaches every object. -/
theorem essImage_id (V : Type u) [Category.{v} V] : (𝟭 V).essImage = ⊤ := by
  ext X
  exact ⟨fun _ => trivial, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩

/-- In a symmetric category all objects are transparent. -/
theorem mugerCenter_symmetric (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] : mugerCenter V = ⊤ := by
  ext X
  exact ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry X Y⟩

/-- **A symmetric category acting on itself.**  The two actions of a linear symmetric category on
itself satisfy all conditions on a Witt equivalence over it, except that the category may fail to be
multifusion. -/
theorem exists_symmetric (k : Type w) [Field k] (V : Type u) [Category.{v} V] [Preadditive V]
    [Linear k V] [MonoidalCategory V] [SymmetricCategory V] :
    ∃ α : 𝟭 V ⋙ DrinfeldCenter.ofReverseBraided V ≅ 𝟭 V ⋙ DrinfeldCenter.ofBraided V,
      ((DrinfeldCenter.ofBraided V ⋙ DrinfeldCenter.forget V).Additive ∧
        (DrinfeldCenter.ofBraided V ⋙ DrinfeldCenter.forget V).Linear k) ∧
      ((DrinfeldCenter.ofReverseBraided V ⋙ DrinfeldCenter.forget V).Additive ∧
        (DrinfeldCenter.ofReverseBraided V ⋙ DrinfeldCenter.forget V).Linear k) ∧
      NatTrans.IsMonoidal α.hom ∧
      ((𝟭 V ⋙ DrinfeldCenter.ofBraided V).Full ∧ (𝟭 V ⋙ DrinfeldCenter.ofBraided V).Faithful) ∧
      (𝟭 V ⋙ DrinfeldCenter.ofBraided V).essImage = centralizer
        ((DrinfeldCenter.ofBraided V).essImage ⊔ (DrinfeldCenter.ofReverseBraided V).essImage) :=
  have h := (essImage_id V).trans (mugerCenter_symmetric V).symm
  have := DrinfeldCenter.faithful_ofBraided (C := V)
  have := DrinfeldCenter.full_ofBraided (C := V)
  ⟨selfIso h, ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩, ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩, isMonoidal_selfIso h,
    ⟨inferInstance, inferInstance⟩, essImage_comp_ofBraided h⟩

/-- The category of all vector spaces is not multifusion: its spaces of morphisms need not have
finite dimension. -/
theorem not_isMultifusion_moduleCat (k : Type u) [Field k] :
    ¬ IsMultifusion k (ModuleCat.{u} k) := by
  intro h
  have := h.finite_hom (ModuleCat.of k k) (ModuleCat.of k (ULift.{u} ℕ →₀ k))
  have : Module.Finite k (ULift.{u} ℕ →₀ k) := .equiv
    ((ModuleCat.homLinearEquiv (S := k) (M := .of k k) (N := .of k (ULift.{u} ℕ →₀ k))).trans
      (LinearMap.ringLmapEquivSelf k k _))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ULift.{u} ℕ))
  exact not_finite (ULift.{u} ℕ)

/-- **A rescaled identification.**  For a linear symmetric category acting on itself the negative of
the identification of the two actions is natural.  It is not monoidal, if there `2` is not zero. -/
theorem exists_neg (V : Type u) [Category.{v} V] [Preadditive V] [MonoidalCategory V]
    [MonoidalPreadditive V] [SymmetricCategory V] (h2 : 𝟙 (𝟙_ V) + 𝟙 (𝟙_ V) ≠ 0) :
    ∃ α α' : 𝟭 V ⋙ DrinfeldCenter.ofReverseBraided V ≅ 𝟭 V ⋙ DrinfeldCenter.ofBraided V,
      NatTrans.IsMonoidal α.hom ∧ (∀ X, α'.hom.app X = -α.hom.app X) ∧
        ¬ NatTrans.IsMonoidal α'.hom := by
  have h := (essImage_id V).trans (mugerCenter_symmetric V).symm
  have hn {X Y : DrinfeldCenter V} (i : X ≅ Y) : (-i.hom) ≫ (-i.inv) = 𝟙 X := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact (neg_neg _).trans i.hom_inv_id
  refine ⟨selfIso h, NatIso.ofComponents (fun X => ⟨-((selfIso h).app X).hom,
    -((selfIso h).app X).inv, hn _, hn ((selfIso h).app X).symm⟩) fun f => by simp,
      isMonoidal_selfIso h, fun X => rfl, fun h' => h2 ?_⟩
  let G := 𝟭 V ⋙ DrinfeldCenter.ofBraided V
  have h₁ : ε G = -ε G := h'.unit.symm.trans
    ((Preadditive.comp_neg _ _).trans (congrArg (-·) (isMonoidal_selfIso h).unit))
  have h₃ : 𝟙 (𝟙_ (DrinfeldCenter V)) + 𝟙 (𝟙_ (DrinfeldCenter V)) = 0 := by
    rw [← Functor.Monoidal.ε_η G, ← Preadditive.add_comp, eq_neg_iff_add_eq_zero.mp h₁,
      zero_comp]
  exact congrArg (DrinfeldCenter.forget V).map h₃

/-- All morphisms in the Drinfeld centre of the zero category agree. -/
theorem subsingleton_centre (X Y : DrinfeldCenter ZeroCat.{v, u}) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)⟩

/-- The action of a category on the zero category. -/
def toZero (A : Type u₁) [Category.{v₁} A] : A ⥤ DrinfeldCenter ZeroCat.{v, u} where
  obj _ := 𝟙_ _
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

/-- The action of a braided category on the zero category is braided. -/
instance braidedToZero (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A] :
    (toZero.{v, v₁, u, u₁} A).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ _
      μIso_hom_natural_left := fun _ _ => (subsingleton_centre _ _).elim _ _
      μIso_hom_natural_right := fun _ _ => (subsingleton_centre _ _).elim _ _
      associativity := fun _ _ _ => (subsingleton_centre _ _).elim _ _
      left_unitality := fun _ => (subsingleton_centre _ _).elim _ _
      right_unitality := fun _ => (subsingleton_centre _ _).elim _ _ }
  braided _ _ := (subsingleton_centre _ _).elim _ _

/-- The action on the zero category reaches every object of its Drinfeld centre, if the category
that acts has an object. -/
theorem essImage_toZero (A : Type u₁) [Category.{v₁} A] [Nonempty A] :
    (toZero.{v, v₁, u, u₁} A).essImage = ⊤ := by
  ext X
  exact ⟨fun _ => trivial, fun _ => ⟨Classical.arbitrary A,
    ⟨DrinfeldCenter.homMk PUnit.unit fun _ => Subsingleton.elim _ _,
      DrinfeldCenter.homMk PUnit.unit fun _ => Subsingleton.elim _ _,
        (subsingleton_centre _ _).elim _ _, (subsingleton_centre _ _).elim _ _⟩⟩⟩

section Graded

variable (k : Type u) [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The action of vector spaces on vector spaces graded by an abelian group. -/
abbrev vectorSpaces : VecG.Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  VecG.trivialInclusion ζ ⋙ DrinfeldCenter.ofBraided _

/-- The action of vector spaces is fully faithful. -/
theorem fullyFaithful_vectorSpaces : (vectorSpaces k ζ).Full ∧ (vectorSpaces k ζ).Faithful :=
  have := DrinfeldCenter.faithful_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have := DrinfeldCenter.full_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have : (VecG.trivialInclusion ζ).Full := VecG.pushforward_full_ofSubsingleton _ _
  ⟨inferInstance, inferInstance⟩

/-- The action of vector spaces is identified with the Müger centre of the Drinfeld centre. -/
theorem essImage_vectorSpaces [Finite G] : (vectorSpaces k ζ).essImage =
    mugerCenter (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
  have := Fintype.ofFinite G
  have := DrinfeldCenter.additive_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  (essImage_eq_mugerCenter_iff VecG.exists_unit_sum _).mpr
    (VecG.hasTrivialMugerCenter_drinfeldCenter _)

/-- **A larger centraliser.**  For a nontrivial finite abelian group, the action of vector spaces on
the graded vector spaces, taken from both sides, satisfies all conditions on a Witt equivalence
between vector spaces, except that more objects centralise both actions. -/
theorem exists_larger_centralizer [Finite G] [Nontrivial G] :
    ((vectorSpaces k ζ ⋙ DrinfeldCenter.forget _).Additive ∧
        (vectorSpaces k ζ ⋙ DrinfeldCenter.forget _).Linear k) ∧
      (∀ X Y, μ (vectorSpaces k ζ) X Y ≫ (vectorSpaces k ζ).map (β_ Y X).inv =
        (β_ ((vectorSpaces k ζ).obj X) ((vectorSpaces k ζ).obj Y)).hom ≫
          μ (vectorSpaces k ζ) Y X) ∧
      (∀ X Y, Centralize ((vectorSpaces k ζ).obj X) ((vectorSpaces k ζ).obj Y)) ∧
      (vectorSpaces k ζ).essImage <
        centralizer ((vectorSpaces k ζ).essImage ⊔ (vectorSpaces k ζ).essImage) := by
  have he := essImage_vectorSpaces k ζ
  have := (fullyFaithful_vectorSpaces k ζ).2
  have := DrinfeldCenter.additive_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have hc (X) (Y) (hY : (vectorSpaces k ζ).essImage Y) : Centralize X Y := by
    rw [he] at hY
    exact (hY X trivial).symm
  refine ⟨⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩, braided_reverse_of_essImage_eq he,
    fun X Y => centralize_of_essImage_eq he X _, lt_of_le_of_ne ?_ fun h => ?_⟩
  · intro X hX Y hY
    exact hc X Y (hY.elim id id)
  · obtain ⟨Y, hY⟩ := VecG.exists_not_essImage ζ (vectorSpaces k ζ)
    rw [h] at hY
    exact hY fun X hX => hc Y X (hX.elim id id)

/-- **Actions that do not centralise each other.**  For a nontrivial finite abelian group, let the
Drinfeld centre of the graded vector spaces act on them from both sides by its identity.  Exactly
vector spaces centralise all objects in the image, and the objects in the image do not all
centralise each other. -/
theorem exists_not_centralize [Finite G] [Nontrivial G] :
    (vectorSpaces k ζ).essImage = centralizer
        ((𝟭 (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).essImage ⊔
          (𝟭 (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).essImage) ∧
      ∃ X Y : DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)), ¬ Centralize X Y := by
  have he := essImage_vectorSpaces k ζ
  have := DrinfeldCenter.additive_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  refine ⟨by rw [essImage_id, top_sup_eq]; exact he, ?_⟩
  obtain ⟨Y, hY⟩ := VecG.exists_not_essImage ζ (vectorSpaces k ζ)
  by_contra h
  push Not at h
  exact hY (he ▸ fun X _ => h Y X)

/-- Vector spaces graded by an infinite group are not a multifusion category: there are infinitely
many simple objects. -/
theorem not_isMultifusion_vecG {Γ : Type v} [Group Γ] [Infinite Γ] (ω : mulCocycles₃ Γ kˣ) :
    ¬ IsMultifusion k (VecG k ω) := by
  intro h
  obtain ⟨n, S, -, hS⟩ := h.finite_simples
  choose i hi using fun g : Γ => hS (VecG.single k ω g) inferInstance
  exact not_injective_infinite_finite i fun g g' hg =>
    VecG.single_iso_iff.mp ⟨(hi g).some ≪≫ eqToIso (congrArg S hg) ≪≫ (hi g').some.symm⟩

end Graded

/-- **Graded by the integers.**  Over a field of characteristic zero, let the braiding of lines of
the degrees `m` and `n` be the scalar `2 ^ (m * n)`.  Vector spaces are the Müger centre of this
category of vector spaces graded by the integers, which is not multifusion. -/
theorem exists_integer_graded (k : Type u) [Field k] [CharZero k] :
    ∃ ζ : mulAbelianCocycles₃ (Multiplicative ℤ) kˣ,
      ((VecG.trivialInclusion ζ).Additive ∧ (VecG.trivialInclusion ζ).Linear k) ∧
        ((VecG.trivialInclusion ζ).Full ∧ (VecG.trivialInclusion ζ).Faithful) ∧
        (VecG.trivialInclusion ζ).essImage =
          mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ∧
        ¬ IsMultifusion k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
  let q : kˣ := Units.mk0 2 two_ne_zero
  let ζ : mulAbelianCocycles₃ (Multiplicative ℤ) kˣ :=
    mulAbelianCocycles₃.ofBicharacter (fun m n => q ^ (m.toAdd * n.toAdd))
      (fun a b d => by rw [toAdd_mul, add_mul, zpow_add])
      (fun a b d => by rw [toAdd_mul, mul_add, zpow_add])
  refine ⟨ζ, ⟨inferInstance, inferInstance⟩, ⟨VecG.pushforward_full_ofSubsingleton _ _,
    inferInstance⟩, (VecG.essImage_trivialInclusion_eq_iff ζ).mpr fun g hg => ?_,
      not_isMultifusion_vecG k _⟩
  have h1 : q ^ (g.toAdd * 1) * q ^ (1 * g.toAdd) = 1 := hg (Multiplicative.ofAdd 1)
  rw [← zpow_add, ← pow_natAbs_eq_one] at h1
  have h2 : (2 : k) ^ (g.toAdd * 1 + 1 * g.toAdd).natAbs = 1 := congrArg Units.val h1
  have h3 := Nat.pow_eq_one.mp (by exact_mod_cast h2)
  exact toAdd_eq_zero.mp (by omega)

end FurtherNotions.WittEquivalence
