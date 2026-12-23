import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Families of functions that vanish on the subspace

For a class of functions `X → R` that is stable under precomposition, such as all functions, the
constant ones or the locally constant ones, assign to a pair `(X, A)` in degree zero the functions
of the class that vanish on `A`, and zero in the other degrees, with zero connecting
homomorphisms.  This is the common shape of the witnesses against weakenings of the axioms of
Eilenberg and Steenrod.

## Main definitions and results

* `FunctionClass`: a class of functions stable under precomposition.
* `FunctionClass.H`: the graded family of functors.
* `FunctionClass.exact_zero`, `exact_left`, `exact_mid`, `exact_right`, `isZero_point`,
  `map_excisionMap_injective`, `isIso_excision`: the axioms that hold.
-/

universe u

open CategoryTheory Limits Opposite

namespace FoundationalLemmas.EilenbergSteenrod

open TopPair (incl j ofSubset)
open TopPair.GeneralizedCohomologyTheory (excisionMap)

/-- A submodule of the functions on every space, stable under precomposition with continuous
maps. -/
structure FunctionClass (R : Type u) [Ring R] where
  /-- The functions of the class on `X`. -/
  submodule (X : TopCat.{u}) : Submodule R (X → R)
  /-- The class is stable under precomposition. -/
  comp_mem {X Y : TopCat.{u}} (f : X ⟶ Y) {φ : Y → R} :
    φ ∈ submodule Y → (fun x => φ (f x)) ∈ submodule X

namespace FunctionClass

variable {R : Type u} [Ring R] (C : FunctionClass R)

/-- The functions of the class on `X` that are zero on `A`. -/
def relative (P : TopPair.{u}) : Submodule R (P.fst → R) where
  carrier := {φ | φ ∈ C.submodule P.fst ∧ ∀ a : P.snd, φ (P.map a) = 0}
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' := fun {φ ψ} hφ hψ => ⟨add_mem hφ.1 hψ.1, fun a => by
    change φ (P.map a) + ψ (P.map a) = 0
    rw [hφ.2 a, hψ.2 a, add_zero]⟩
  smul_mem' := fun r φ hφ => ⟨Submodule.smul_mem _ r hφ.1, fun a => by
    change r • φ (P.map a) = 0
    rw [hφ.2 a, smul_zero]⟩

/-- The functor of those functions: maps act by composition. -/
def functor : TopPair.{u}ᵒᵖ ⥤ ModuleCat.{u} R where
  obj P := ModuleCat.of R (C.relative P.unop)
  map f := ModuleCat.ofHom
    { toFun := fun φ => ⟨fun x => φ.1 (TopPair.Hom.fst f.unop x),
        C.comp_mem (TopPair.Hom.fst f.unop) φ.2.1, fun a =>
          (congrArg φ.1 (TopPair.Hom.w_apply f.unop a).symm).trans
            (φ.2.2 (TopPair.Hom.snd f.unop a))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functions of the class in degree zero and zero in the other degrees. -/
def H : ℕ → TopPair.{u}ᵒᵖ ⥤ ModuleCat.{u} R
  | 0 => C.functor
  | _ + 1 => (Functor.const _).obj (ModuleCat.of R PUnit.{u + 1})

/-- In positive degree all the modules are zero. -/
theorem subsingleton_succ (q : ℕ) (P : TopPair.{u}ᵒᵖ) : Subsingleton ((C.H (q + 1)).obj P) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The restriction `H⁰(X, A) → H⁰(X)` is injective. -/
theorem exact_zero (P : TopPair.{u}) : Function.Injective ((C.H 0).map (j P).op).hom :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- Exactness at `H^q(X)`: a function restricts to zero on `A` exactly when it comes from
`(X, A)`. -/
theorem exact_left (q : ℕ) (P : TopPair.{u}) :
    Function.Exact ((C.H q).map (j P).op).hom ((C.H q).map (incl.map P.map).op).hom := by
  cases q with
  | zero =>
    intro φ
    constructor
    · intro h
      exact ⟨⟨φ.1, φ.2.1, fun a => congrFun (congrArg Subtype.val h) a⟩, Subtype.ext rfl⟩
    · rintro ⟨ψ, rfl⟩
      exact Subtype.ext (funext fun a => ψ.2.2 a)
  | succ q =>
    have := C.subsingleton_succ q
    intro φ
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- If every function of the class on the subspace extends, the sequence with zero connecting
homomorphism is exact at `H^q(A)`. -/
theorem exact_mid (q : ℕ) (P : TopPair.{u})
    (hext : ∀ φ ∈ C.submodule P.snd, ∃ ψ ∈ C.submodule P.fst, ∀ a, ψ (P.map a) = φ a) :
    Function.Exact ((C.H q).map (incl.map P.map).op).hom
      (0 : (C.H q).obj (op (incl.obj P.snd)) →ₗ[R] (C.H (q + 1)).obj (op P)) := by
  cases q with
  | zero =>
    intro φ
    obtain ⟨ψ, hψ, h⟩ := hext φ.1 φ.2.1
    exact ⟨fun _ => ⟨⟨ψ, hψ, fun e => e.elim⟩, Subtype.ext (funext h)⟩, fun _ => rfl⟩
  | succ q =>
    have := C.subsingleton_succ q
    intro φ
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩

/-- Exactness at `H^{q+1}(X, A)`, where everything is zero. -/
theorem exact_right (q : ℕ) (P : TopPair.{u}) :
    Function.Exact (0 : (C.H q).obj (op (incl.obj P.snd)) →ₗ[R] (C.H (q + 1)).obj (op P))
      ((C.H (q + 1)).map (j P).op).hom := by
  have := C.subsingleton_succ q
  intro φ
  exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- The dimension axiom. -/
theorem isZero_point (q : ℕ) (hq : q ≠ 0) :
    IsZero ((C.H q).obj (op (incl.obj (TopCat.of PUnit.{u + 1})))) := by
  cases q with
  | zero => exact absurd rfl hq
  | succ q =>
    have := C.subsingleton_succ q (op (incl.obj (TopCat.of PUnit.{u + 1})))
    exact ModuleCat.isZero_of_subsingleton _

/-- Cutting out a part `U` of `A` induces injections. -/
theorem map_excisionMap_injective (q : ℕ) (X : TopCat.{u}) (A U : Set X) (h : U ⊆ A) :
    Function.Injective ((C.H q).map (excisionMap X A U).op).hom := by
  cases q with
  | succ q =>
    have := C.subsingleton_succ q (op (ofSubset A))
    exact Function.injective_of_subsingleton _
  | zero =>
    intro φ ψ e
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ U
    · exact (φ.2.2 ⟨x, h hx⟩).trans (ψ.2.2 ⟨x, h hx⟩).symm
    · exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩

open Classical in
/-- Cutting out a part `U` of `A` induces isomorphisms if extension by zero over `U` stays in the
class. -/
theorem isIso_excision (q : ℕ) (X : TopCat.{u}) (A U : Set X) (h : U ⊆ A)
    (hglue : ∀ ψ ∈ C.relative (ofSubset (X := TopCat.of ↥Uᶜ) {x | x.1 ∈ A}),
      (fun x => if hx : x ∈ U then 0 else ψ ⟨x, hx⟩) ∈ C.submodule X) :
    IsIso ((C.H q).map (excisionMap X A U).op) := by
  cases q with
  | succ q => exact inferInstanceAs (IsIso (𝟙 (ModuleCat.of R PUnit.{u + 1})))
  | zero =>
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨C.map_excisionMap_injective 0 X A U h, fun ψ => ?_⟩
    refine ⟨⟨fun x => if hx : x ∈ U then 0 else ψ.1 ⟨x, hx⟩, hglue ψ.1 ψ.2, ?_⟩,
      Subtype.ext (funext fun x => dif_neg x.2)⟩
    rintro ⟨y, hyA⟩
    change (if hx : y ∈ U then (0 : R) else ψ.1 ⟨y, hx⟩) = 0
    by_cases hy : y ∈ U
    · exact dif_pos hy
    · exact (dif_neg hy).trans (ψ.2.2 ⟨⟨y, hy⟩, hyA⟩)

end FunctionClass

end FoundationalLemmas.EilenbergSteenrod
