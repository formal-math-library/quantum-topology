import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# The natural numbers with zero morphisms, as a category of operators

The natural numbers under addition form a symmetric monoidal category in which a morphism
`a ⟶ b` is a zero morphism or, when `a = b`, the identity.  Here is its category of operators: a
morphism of tuples is a map of the index sets together with the set of target points at which it
is not zero, at each of which the target is the sum of the sources.

In it every object has a coevaluation and an evaluation with any other one, namely zero, while
their triangle composites are zero.

## Main definitions

* `InfinityCat.Operators.ZeroNat`: the category, with `ZeroNat.index` to pointed finite sets.

## Main statements

* `InfinityCat.Operators.ZeroNat.isStronglyCocartesian`: a morphism that is nowhere zero is
  coCartesian.
* `InfinityCat.Operators.ZeroNat.nonzero_of_isStronglyCocartesian`: conversely.
-/

open CategoryTheory

namespace InfinityCat.Operators

/-- A tuple of natural numbers. -/
structure ZeroNat where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  val : Fin card → ℕ

namespace ZeroNat

/-- The sum of the members over a point of the target. -/
def fibreSum {m k : ℕ} (φ : Fin m → Option (Fin k)) (g : Fin m → ℕ) (j : Fin k) : ℕ :=
  ∑ i, if φ i = some j then g i else 0

theorem fibreSum_comp {m k l : ℕ} (φ : Fin m → Option (Fin k)) (ψ : Fin k → Option (Fin l))
    (g : Fin m → ℕ) (c : Fin l) :
    fibreSum ψ (fibreSum φ g) c = fibreSum (fun i => (φ i).bind ψ) g c := by
  unfold fibreSum
  rw [Finset.sum_congr rfl fun j _ => (show (if ψ j = some c then
    ∑ i, if φ i = some j then g i else 0 else 0) =
      ∑ i, if φ i = some j ∧ ψ j = some c then g i else 0 by
    by_cases h : ψ j = some c <;> simp [h])]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : φ i with _ | a
  · simp [h]
  · simp [h, ite_and, Finset.sum_ite_eq]

/-- A morphism of tuples: a map of the index sets and the points at which it is not zero. -/
@[ext]
structure Hom (X Y : ZeroNat) where
  /-- The map of the index sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The morphism is not zero at these points. -/
  nonzero : Fin Y.card → Prop
  sum_eq : ∀ j, nonzero j → fibreSum index X.val j = Y.val j

instance : Category.{0} ZeroNat where
  Hom := Hom
  id X := ⟨some, fun _ => True, fun j _ => by simp [fibreSum]⟩
  comp {X Y Z} f g := ⟨fun i => (f.index i).bind g.index,
    fun l => g.nonzero l ∧ ∀ j, g.index j = some l → f.nonzero j, fun l hl => by
      rw [← fibreSum_comp, ← g.sum_eq l hl.1]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : g.index j = some l
      · simp only [h, if_true]; exact f.sum_eq j (hl.2 j h)
      · simp [h]⟩
  id_comp f := Hom.ext rfl (funext fun l => propext ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩)
  comp_id f := Hom.ext (funext fun _ => Option.bind_fun_some _) (funext fun l => propext
    ⟨fun h => h.2 l rfl, fun h => ⟨trivial, fun j hj => Option.some.inj hj ▸ h⟩⟩)
  assoc {W X Y Z} f g h := Hom.ext (funext fun _ => Option.bind_assoc _ _ _) (funext fun m =>
    propext
    ⟨fun hl => ⟨⟨hl.1, fun l hlm => (hl.2 l hlm).1⟩, fun j hj => by
      obtain ⟨l, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hj
      exact (hl.2 l h₂).2 j h₁⟩,
    fun hl => ⟨hl.1.1, fun l hlm => ⟨hl.1.2 l hlm, fun j hj => hl.2 j (by
      change (g.index j).bind h.index = some m
      rw [hj]; exact hlm)⟩⟩⟩)

theorem hom_ext {X Y : ZeroNat} {f g : X ⟶ Y} (h₁ : f.index = g.index)
    (h₂ : ∀ j, f.nonzero j ↔ g.nonzero j) : f = g :=
  Hom.ext h₁ (funext fun j => propext (h₂ j))

/-- The index set. -/
def index : ZeroNat ⥤ FinPtd.{0} where
  obj X := FinPtd.of X.card
  map f := f.index

theorem index_eq {X Y : ZeroNat} (f : X ⟶ Y) (g : FinPtd.of.{0} X.card ⟶ FinPtd.of Y.card)
    (h : index.IsHomLift g f) : f.index = g := by
  have : index.IsHomLift (R := index.obj X) (S := index.obj Y) g f := h
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ index X Y g f this).symm

/-- A morphism that is nowhere zero is coCartesian. -/
theorem isStronglyCocartesian {X Y : ZeroNat} (f : X ⟶ Y) (hf : ∀ j, f.nonzero j) :
    index.IsStronglyCocartesian
      (show FinPtd.of X.card ⟶ FinPtd.of Y.card from f.index) f := by
  refine { toIsHomLift := IsHomLift.map index f, universal_property' := fun {Z} g φ hφ => ?_ }
  have h : φ.index = fun i => (f.index i).bind g := index_eq φ _ hφ
  let χ₀ : Y ⟶ Z := ⟨g, φ.nonzero, fun l hl => by
    refine Eq.trans ?_ (φ.sum_eq l hl)
    rw [h]
    refine Eq.trans ?_ (fibreSum_comp f.index g X.val l)
    exact Finset.sum_congr rfl fun j _ => by rw [f.sum_eq j (hf j)]; rfl⟩
  refine ⟨χ₀, ⟨(IsHomLift.map index χ₀ : index.IsHomLift (index.map χ₀) χ₀), ?_⟩, ?_⟩
  · exact hom_ext h.symm fun l => ⟨fun hl => hl.1, fun hl => ⟨hl, fun j _ => hf j⟩⟩
  · rintro χ ⟨hχ, hfac⟩
    refine hom_ext (index_eq χ _ hχ) fun l => ?_
    change χ.nonzero l ↔ φ.nonzero l
    rw [← hfac]
    exact ⟨fun hl => ⟨hl, fun j _ => hf j⟩, fun hl => hl.1⟩

/-- A coCartesian morphism is nowhere zero. -/
theorem nonzero_of_isStronglyCocartesian {X Y : ZeroNat} {R S : FinPtd.{0}} (g : R ⟶ S)
    (f : X ⟶ Y) [index.IsStronglyCocartesian g f] (j : Fin Y.card) : f.nonzero j := by
  subst_hom_lift index g f
  let Y' : ZeroNat := ⟨Y.card, fibreSum f.index X.val⟩
  let φ : X ⟶ Y' := ⟨f.index, fun _ => True, fun _ _ => rfl⟩
  have : index.IsHomLift (index.map f ≫ 𝟙 (index.obj Y)) φ := by
    rw [Category.comp_id]
    exact IsHomLift.map index φ
  obtain ⟨χ, ⟨hχ, hfac⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property index
    (index.map f) f (𝟙 (index.obj Y)) _ rfl φ
  have h : χ.index = some := index_eq χ _ hχ
  have hj : (f ≫ χ).nonzero j := by rw [hfac]; trivial
  exact hj.2 j (congrFun h j)

end ZeroNat

end InfinityCat.Operators
