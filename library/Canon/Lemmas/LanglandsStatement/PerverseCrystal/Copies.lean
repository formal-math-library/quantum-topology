import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Components

/-!
# Disjoint copies of affine space

The disjoint union of copies of affine `n`-space indexed by a type, with the identity of each copy
as a point of the de Rham prestack, and the shifted structure crystals of some of the copies.

## Main definitions

* `DerivedGeometry.affineCopies k n I` and `DerivedGeometry.affineCopiesChart`;
* `DerivedGeometry.copiesCrystal k n J l`: the structure crystal of the copies in `J`, in degree
  `l`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (n : ℕ) {I : Type u}

variable (I) in
/-- The disjoint union of copies of affine space. -/
def affineCopies : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor
    { obj R := (affineSpaceRing k n ⟶ R) × I
      map f := ↾fun x => (x.1 ≫ f, x.2) }

variable {k n} in
/-- The copy in which a point lies. -/
def copyOf (a : (affineCopies k n I).obj) : I := a.2.2

variable {k n} in
omit [CharZero k] in
/-- A base change of a point lies in the same copy. -/
theorem copyOf_mem_iff (J : Set I) {a b : (affineCopies k n I).obj} (f : a ⟶ b) :
    a ∈ {c | copyOf c ∈ J} ↔ b ∈ {c | copyOf c ∈ J} :=
  iff_of_eq (congrArg (fun x : _ × I => x.2 ∈ J) f.2)

/-- The identity of a copy, as a point. -/
def affineCopiesPoint (i : I) : (affineCopies k n I).obj :=
  ⟨affineSpaceRing k n, (𝟙 _, i)⟩

/-- The identity of a copy, as a point of the de Rham prestack over the polynomial algebra. -/
def affineCopiesChart (i : I) :
    (Prestack.dgPoints (affineCopies k n I).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (affineCopiesPoint k n i),
        (toAnimated k).app _ (affineSpaceAlgebra k n)), ComposableArrows.ext₀ rfl⟩,
      affineSpaceAlgebra k n), rfl⟩

omit [CharZero k] in
/-- The identity of a copy has at most one point over each point. -/
theorem subsingleton_affineCopiesPoint_fibre (i : I) (b : (affineCopies k n I).obj) :
    Subsingleton {f : (affineCopies k n I).p.obj (affineCopiesPoint k n i) ⟶
      (affineCopies k n I).p.obj b //
        ∃ φ : affineCopiesPoint k n i ⟶ b, (affineCopies k n I).p.map φ = f} := by
  refine ⟨?_⟩
  rintro ⟨f, φ, rfl⟩ ⟨g, ψ, rfl⟩
  have h (χ : affineCopiesPoint k n i ⟶ b) : χ.1 = b.2.1 :=
    (Category.id_comp _).symm.trans (congrArg Prod.fst χ.2)
  exact Subtype.ext ((h φ).trans (h ψ).symm)

/-- The structure crystal of the copies in `J`, placed in degree `l`. -/
def copiesCrystal (J : Set I) (l : ℤ) :
    (Prestack.QCoh (affineCopies k n I).deRham : SSet.{u + 1}) _⦋0⦌ :=
  componentCrystal (affineCopies k n I) (copyOf_mem_iff J) l

end DerivedGeometry

end
