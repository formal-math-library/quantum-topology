import Canon.Other.Proofs.QuantumGroup.RootDatum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Dominant weights of a root datum

A `Matrix.RootDatum C X Y` has a lattice of weights `X`, a lattice of coweights `Y` in perfect
duality with it, simple roots in `X` and simple coroots in `Y`. A `Canon.RootDatum D X` has the
simple roots in `X`, and its simple coroots are integral functionals on `X`. Here `C` is a
generalized Cartan matrix, and `D` is such a matrix with a choice of integers that symmetrize it.

If `X` is free of finite rank, the two are the same data: the coweights are the functionals on `X`.
Both call a weight dominant when no simple coroot is negative on it.

## Main definitions

* `toOther`, `ofOther`: the passages between the two kinds of root data.
* `coweightEquiv`: the coweights are the functionals on the weights.

## Main results

* `toOther_ofOther`, `ofOther_toOther`: the passages are inverse to one another.
* `isDominant_toOther`, `isDominant_iff`: they preserve the dominant weights.
* `exists_toOther_eq_iff`: the root data `Canon.RootDatum` that occur are those on free groups of
  finite rank.
* `isDominant_iff_weightLattice`: on every other group, and for finitely many simple roots, a weight
  is dominant when its image in the weight lattice is.
-/

open Module

noncomputable section

namespace Published.Links.DominantWeights

universe u v w

variable {I : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {D : Canon.CartanDatum I}

/-- The matrices of Cartan data are the symmetrizable generalized Cartan matrices. -/
theorem exists_cartanDatum_iff {C : Matrix I I ℤ} :
    (∃ D : Canon.CartanDatum I, Matrix.of D.a = C) ↔ C.IsGeneralizedCartan ∧ C.IsSymmetrizable := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨⟨D.a_self, fun _ _ h => D.a_nonpos h, fun _ _ => ⟨D.a_eq_zero_symm, D.a_eq_zero_symm⟩⟩,
      fun i => D.d i, fun i => Int.natCast_pos.2 (D.d_pos i), D.symmetrizable⟩
  · rintro ⟨hC, d, hd, hdC⟩
    refine ⟨⟨C, fun i => (d i).toNat, fun i => ?_, hC.diag, fun i j h => hC.nonpos i j h,
      fun i j => ?_⟩, rfl⟩
    · have := hd i
      omega
    · rw [Int.toNat_of_nonneg (hd i).le, Int.toNat_of_nonneg (hd j).le]
      exact hdC i j

/-- The simple roots of a root datum, with its simple coroots as functionals on the weights. -/
@[simps]
def toOther (S : (Matrix.of D.a).RootDatum X Y) : Canon.RootDatum D X where
  root := S.simpleRoot
  coroot i := S.pairing (S.simpleCoroot i)
  coroot_root := S.pairing_simpleCoroot_simpleRoot

/-- The simple roots of a root datum are pairwise distinct. -/
theorem root_injective (R : Canon.RootDatum D X) : Function.Injective R.root := by
  intro i j h
  by_contra hij
  have := D.a_nonpos hij
  rw [← R.coroot_root, ← h, R.coroot_root, D.a_self] at this
  omega

/-- The simple coroots of a root datum are pairwise distinct. -/
theorem coroot_injective (R : Canon.RootDatum D X) : Function.Injective R.coroot := by
  intro i j h
  by_contra hij
  have := D.a_nonpos hij
  rw [← R.coroot_root, h, R.coroot_root, D.a_self] at this
  omega

/-- A root datum on a free group `X` of finite rank, with the functionals on `X` as coweights. -/
@[simps]
def ofOther [Free ℤ X] [Module.Finite ℤ X] (R : Canon.RootDatum D X) :
    (Matrix.of D.a).RootDatum X (Dual ℤ X) where
  isGeneralizedCartan := (exists_cartanDatum_iff.1 ⟨D, rfl⟩).1
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := R.root
  simpleCoroot := R.coroot
  injective_simpleRoot := root_injective R
  injective_simpleCoroot := coroot_injective R
  pairing_simpleCoroot_simpleRoot := R.coroot_root

/-- On a free group of finite rank, every `Canon.RootDatum` comes from a `Matrix.RootDatum`. -/
@[simp]
theorem toOther_ofOther [Free ℤ X] [Module.Finite ℤ X] (R : Canon.RootDatum D X) :
    toOther (ofOther R) = R :=
  rfl

/-- The perfect pairing identifies the coweights of a root datum with the functionals on its
weights. -/
def coweightEquiv (S : (Matrix.of D.a).RootDatum X Y) : Y ≃ₗ[ℤ] Dual ℤ X :=
  have := S.isPerfPair
  S.pairing.toPerfPair

/-- The functional of a coweight is the pairing with it. -/
theorem coweightEquiv_apply (S : (Matrix.of D.a).RootDatum X Y) (y : Y) :
    coweightEquiv S y = S.pairing y :=
  rfl

/-- A root datum is isomorphic to the one that `ofOther` makes of its simple roots and of its simple
coroots as functionals: the weights and the simple roots are the same, and `coweightEquiv` carries
the simple coroots and the pairing to those of the latter. -/
theorem ofOther_toOther [Free ℤ X] [Module.Finite ℤ X] (S : (Matrix.of D.a).RootDatum X Y) :
    (ofOther (toOther S)).simpleRoot = S.simpleRoot ∧
      (∀ i, (ofOther (toOther S)).simpleCoroot i = coweightEquiv S (S.simpleCoroot i)) ∧
      ∀ y x, (ofOther (toOther S)).pairing (coweightEquiv S y) x = S.pairing y x :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The root data `Canon.RootDatum` that come from a `Matrix.RootDatum` are those on free groups of
finite rank. -/
theorem exists_toOther_eq_iff (R : Canon.RootDatum D X) :
    (∃ (Y : Type v) (_ : AddCommGroup Y) (S : (Matrix.of D.a).RootDatum X Y), toOther S = R) ↔
      Free ℤ X ∧ Module.Finite ℤ X :=
  ⟨fun ⟨_, _, S, _⟩ => ⟨S.free_X, S.finite_X⟩, fun ⟨_, _⟩ => ⟨_, _, ofOther R, rfl⟩⟩

/-- **Dominant weights.** A weight of a `Matrix.RootDatum` lies in `Matrix.RootDatum.dominantWeights`
exactly when it satisfies `Canon.RootDatum.IsDominant`. -/
theorem isDominant_toOther (S : (Matrix.of D.a).RootDatum X Y) (x : X) :
    (toOther S).IsDominant x ↔ x ∈ S.dominantWeights :=
  Iff.rfl

/-- On a free group of finite rank, a weight satisfies `Canon.RootDatum.IsDominant` exactly when it
lies in `Matrix.RootDatum.dominantWeights`. -/
theorem isDominant_iff [Free ℤ X] [Module.Finite ℤ X] (R : Canon.RootDatum D X) (x : X) :
    R.IsDominant x ↔ x ∈ (ofOther R).dominantWeights :=
  Iff.rfl

/-- On every group, a weight satisfies `Canon.RootDatum.IsDominant` exactly when the tuple of its
values on the finitely many simple coroots is a dominant weight of the weight lattice. -/
theorem isDominant_iff_weightLattice [Finite I] (R : Canon.RootDatum D X) (x : X) :
    R.IsDominant x ↔ (fun i => R.coroot i x) ∈ (ofOther D.weightLattice).dominantWeights :=
  Iff.rfl

end Published.Links.DominantWeights
