import Canon.Lemmas.Links3.HigherCategory.OrderedSums
import Canon.Published2.GammaMonoid
import Canon.Published3.HigherCategory.SymmetricMonoidal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Category.Preord

/-!
# The Γ-category of a preordered commutative monoid

A preordered commutative monoid `M` is a symmetric monoidal category.  An `m`-tuple of elements of
`M` gives the sum diagram over `⟨m⟩` of its actual sums, and the pointed maps act on tuples by the
sums over their fibres.  So the powers of `M` map to the Γ-category of `M`, by equivalences of
categories, which are isomorphisms when `M` is partially ordered.

## Main definitions

* `Published3.OrderedSums.powers M`: the powers of `M` as a functor on Segal's category.
* `Published3.OrderedSums.ofPowers`: the map to the Γ-category.
* `Published3.OrderedSums.gammaCategoryIso`: the isomorphism for partial orders.

## Main results

* `Published3.OrderedSums.isEquivalence_ofPowers`: the map consists of equivalences.
-/

universe u

open CategoryTheory MonoidalCategory HigherCat Published2

namespace Published3.OrderedSums

/-- Functors to a category with at most one arrow between two objects are equal when they agree on
objects. -/
theorem functor_ext {D E : Type*} [Category* D] [Category* E] [∀ X Y : E, Subsingleton (X ⟶ Y)]
    {F G : D ⥤ E} (h : ∀ X, F.obj X = G.obj X) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The powers `M ^ m` of a preordered commutative monoid, compared entry by entry, as a functor on
Segal's category `Γ`: a pointed map from `⟨m⟩` to `⟨k⟩` adds up the entries over each of its fibres.
-/
def powers (M : Type u) [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M] :
    SegalGamma ⥤ Preord.{u} where
  obj m := Preord.of (Fin m → M)
  map f := Preord.ofHom
    { toFun := (GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map f
      monotone' := fun a b h j => show (∑ i with f.hom.toFun i.succ = j.succ, a i) ≤
        ∑ i with f.hom.toFun i.succ = j.succ, b i from Finset.sum_le_sum fun i _ => h i }
  map_id m := by
    ext a i
    exact congrFun (congrArg (fun g => g a)
      ((GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map_id m)) i
  map_comp f g := by
    ext a i
    exact congrFun (congrArg (fun g => g a)
      ((GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map_comp f g)) i

/-- The sum of a tuple over the part of a preimage that consists of numbers. -/
theorem finsum_cases {M : Type u} [AddCommMonoid M] {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1))
    (x : Fin m → M) (S : Set (Fin (k + 1))) (hS : (0 : Fin (k + 1)) ∉ S) :
    ∑ᶠ i ∈ g ⁻¹' S, Fin.cases (motive := fun _ => M) 0 x i = ∑ᶠ j ∈ S,
      Fin.cases (motive := fun _ => M) 0 (fun j => ∑ i with g i.succ = j.succ, x i) j := by
  classical
  have h (i : Fin (m + 1) → M) (T : Set (Fin (m + 1))) : ∑ᶠ a ∈ T, i a = ∑ a with a ∈ T, i a := by
    rw [finsum_mem_eq_finite_toFinset_sum _ T.toFinite]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have h' (i : Fin (k + 1) → M) (T : Set (Fin (k + 1))) : ∑ᶠ a ∈ T, i a = ∑ a with a ∈ T, i a := by
    rw [finsum_mem_eq_finite_toFinset_sum _ T.toFinite]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h, h', Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, ite_self, zero_add, Set.mem_preimage,
    Finset.sum_filter]
  have e (j : Fin k) : (if j.succ ∈ S then ∑ i, if g i.succ = j.succ then x i else 0 else 0) =
      ∑ i, if g i.succ = j.succ then if j.succ ∈ S then x i else 0 else 0 := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Fin.eq_zero_or_eq_succ (g i.succ) with h | ⟨t, h⟩
  · simp [h, hS, (Fin.succ_ne_zero _).symm]
  · simp [h, Fin.succ_inj]

/-- Sum diagrams in a preorder are equal when their values at all sets are. -/
theorem ext_obj {M : Type u} [Preorder M] [MonoidalCategory M] [SymmetricCategory M]
    {A : FinitePointed} {X Y : SumDiagram M A} (h : ∀ S, X.obj S = Y.obj S) : X = Y := by
  obtain ⟨X, σ, _, _, _, _⟩ := X
  obtain ⟨Y, τ, _, _, _, _⟩ := Y
  obtain rfl : X = Y := funext h
  have h' : @σ = @τ := by
    funext S T R h hR
    exact Iso.ext (Subsingleton.elim _ _)
  subst h'
  rfl

section Preorder

variable {M : Type u} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
  [MonoidalCategory M] [SymmetricCategory M] (h₀ : 𝟙_ M = 0) (h₁ : ∀ x y : M, x ⊗ y = x + y)

/-- The family with the entries of a tuple, and with zero at the base point. -/
def extend {m : ℕ} (x : Fin m → M) : (pointedSet.obj m).obj.X → M :=
  Fin.cases (motive := fun _ => M) 0 x

/-- The sum diagram of a tuple of elements of a preordered commutative monoid. -/
noncomputable def ofTuple (m : ℕ) : (powers M).obj m ⥤ SumDiagram M (pointedSet.obj m) where
  obj x := sums h₀ h₁ (extend x)
  map {x y} f := (nonempty_hom_iff.2 fun (a : Fin (m + 1)) ha => by
    refine (sums_single (A := pointedSet.obj m) h₀ h₁ _ a ha).trans_le
      (le_of_le_of_eq ?_ (sums_single (A := pointedSet.obj m) h₀ h₁ _ a ha).symm)
    induction a using Fin.cases with
    | zero => exact absurd rfl ha
    | succ j => exact leOfHom f j).some

variable (M) in
/-- The tuple of the values of a sum diagram at the one-element sets. -/
def toTuple (m : ℕ) : SumDiagram M (pointedSet.obj m) ⥤ (powers M).obj m where
  obj X := fun j =>
    X.obj (SumDiagrams.single (A := pointedSet.obj m) (Fin.succ j) (Fin.succ_ne_zero j))
  map f := homOfLE fun j => leOfHom (f.app _)

/-- The values at the one-element sets of the sum diagram of a tuple are its entries. -/
theorem ofTuple_comp_toTuple (m : ℕ) : ofTuple h₀ h₁ m ⋙ toTuple M m = 𝟭 _ :=
  functor_ext (E := (powers M).obj m) fun x => funext fun j =>
    sums_single h₀ h₁ (extend x) (Fin.succ j) (Fin.succ_ne_zero j)

/-- The **map from the powers to the Γ-category** of a preordered commutative monoid: a tuple goes
to the sum diagram of its actual sums. -/
noncomputable def ofPowers : powers M ⋙ preordToCat ⟶ pointedSet ⋙ gammaCategory M where
  app m := (ofTuple h₀ h₁ m).toCatHom
  naturality {_ k} f := Cat.Hom.ext (functor_ext (E := SumDiagram M (pointedSet.obj k)) fun x =>
    ext_obj fun S => (finsum_cases f.hom.toFun x S.1 S.2).symm)

/-- The values of a sum diagram at the one-element sets are those of the sum diagram of its tuple.
-/
theorem value_toTuple {m : ℕ} (X : SumDiagram M (pointedSet.obj m)) (a ha) :
    (sums h₀ h₁ (extend ((toTuple M m).obj X))).obj (SumDiagrams.single a ha) =
      X.obj (SumDiagrams.single a ha) := by
  refine (sums_single (A := pointedSet.obj m) h₀ h₁ _ a ha).trans ?_
  induction a using Fin.cases with
  | zero => exact absurd rfl ha
  | succ j => rfl

/-- **The powers of a preordered commutative monoid form its Γ-category**, up to equivalence. -/
theorem isEquivalence_ofPowers (m : ℕ) : ((ofPowers h₀ h₁).app m).toFunctor.IsEquivalence :=
  let e : toTuple M m ⋙ ofTuple h₀ h₁ m ≅ 𝟭 _ := NatIso.ofComponents (fun X =>
    { hom := (nonempty_hom_iff.2 fun a ha => (value_toTuple h₀ h₁ X a ha).le).some
      inv := (nonempty_hom_iff.2 fun a ha => (value_toTuple h₀ h₁ X a ha).ge).some
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) fun _ => Subsingleton.elim _ _
  (CategoryTheory.Equivalence.mk _ _ (eqToIso (ofTuple_comp_toTuple h₀ h₁ m).symm)
    e).isEquivalence_functor

end Preorder

variable {M : Type u} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  [MonoidalCategory M] [SymmetricCategory M] (h₀ : 𝟙_ M = 0) (h₁ : ∀ x y : M, x ⊗ y = x + y)

/-- The powers of an ordered commutative monoid form its Γ-category: the sum diagrams over `⟨m⟩` are
the `m`-tuples, with the sums over the fibres of the pointed maps. -/
noncomputable def gammaCategoryIso : powers M ⋙ preordToCat ≅ pointedSet ⋙ gammaCategory M :=
  NatIso.ofComponents (fun m =>
    { hom := (ofPowers h₀ h₁).app m
      inv := (toTuple M m).toCatHom
      hom_inv_id := Cat.Hom.ext (ofTuple_comp_toTuple h₀ h₁ m)
      inv_hom_id := Cat.Hom.ext (functor_ext (E := SumDiagram M (pointedSet.obj m)) fun X =>
        ext_single fun a ha => value_toTuple h₀ h₁ X a ha) }) fun f => (ofPowers h₀ h₁).naturality f

end Published3.OrderedSums
