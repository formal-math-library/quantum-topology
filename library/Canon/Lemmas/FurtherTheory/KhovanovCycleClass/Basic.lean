/-
Cycles of the Khovanov complex, Mathlib's homology, and chains of least height.
-/
import Canon.Braid.ClosureDiagram
import Canon.Khovanov.NormalizedComplex
import Canon.Khovanov.ShiftedCycles
import Canon.Lemmas.Khovanov.Incidence

/-!
# Classes of cycles against Mathlib's homology, and homology of least height

The homology of a complex of pieces, in the sense of Mathlib, is the quotient of cycles by
boundaries, and the projection of Mathlib corresponds to the class of the quotient.  In the least
height nothing is a boundary, so there the coefficient at an enhanced state descends to homology.

## Main results

* `FurtherTheory.KhovanovCycleClass.ofPiecesHomologyEquiv_homologyπ`: the two projections.
* `FurtherTheory.KhovanovCycleClass.exists_cycles_eq`: every cycle of the pieces is one of
  Mathlib's.
* `FurtherTheory.KhovanovCycleClass.exists_coefficient`: the coefficient functional.
* `FurtherTheory.KhovanovCycleClass.normalizedComplex_homologyπ`: Mathlib's projection onto the
  homology of the normalized complex.
* `FurtherTheory.KhovanovCycleClass.exists_generator`: a single state of least height generates.
-/

open CategoryTheory

namespace FurtherTheory.KhovanovCycleClass

section Pieces

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
  (hd : ∀ i, ∀ x ∈ P i, d (d x) = 0)

/-- Every element of a piece killed by the differential is a cycle of the complex of pieces. -/
theorem exists_cycles_eq (i : ℤ) (y : ↥(LinearMap.ker d ⊓ P i)) :
    ∃ c : (ModuleComplex.ofPieces d P hP hd).cycles i,
      (P i).subtype (((ModuleComplex.ofPieces d P hP hd).iCycles i).hom c) = y.1 := by
  set K := ModuleComplex.ofPieces d P hP hd
  have hy := ((ModuleComplex.ofPiecesCyclesEquiv d P hP i).symm y).2
  refine ⟨((K.cyclesIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).inv).hom
    (((K.sc' (i - 1) i (i + 1)).moduleCatCyclesIso.inv).hom ⟨_, hy⟩), ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (K.cyclesIsoSc'_inv_iCycles (i - 1) i (i + 1) (by simp) (by simp))
    (((K.sc' (i - 1) i (i + 1)).moduleCatCyclesIso.inv).hom ⟨_, hy⟩)
  have h2 := ConcreteCategory.congr_hom
    (K.sc' (i - 1) i (i + 1)).moduleCatCyclesIso_inv_iCycles ⟨_, hy⟩
  exact congrArg (P i).subtype (h1.trans h2)

/-- The value of a composite of linear equivalences, from the value of the first. -/
theorem trans_apply_of_eq {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (e : A ≃ₗ[R] B) (f : B ≃ₗ[R] C) {x : A} {y : B}
    (h : e x = y) : (e.trans f) x = f y :=
  congrArg f h

/-- The projection of Mathlib onto the homology of the complex of pieces goes to the quotient map
under `ModuleComplex.ofPiecesHomologyEquiv`. -/
theorem ofPiecesHomologyEquiv_homologyπ (i : ℤ)
    (c : (ModuleComplex.ofPieces d P hP hd).cycles i)
    (h : (P i).subtype (((ModuleComplex.ofPieces d P hP hd).iCycles i).hom c) ∈
      LinearMap.ker d ⊓ P i) :
    ModuleComplex.ofPiecesHomologyEquiv d P hP hd i
        (((ModuleComplex.ofPieces d P hP hd).homologyπ i).hom c) =
      Submodule.Quotient.mk ⟨_, h⟩ := by
  let K := ModuleComplex.ofPieces d P hP hd
  let S := K.sc' (i - 1) i (i + 1)
  let c' := ((K.cyclesIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).hom).hom c
  have h1 := ConcreteCategory.congr_hom
    (K.π_homologyIsoSc'_hom (i - 1) i (i + 1) (by simp) (by simp)) c
  have h2 := ConcreteCategory.congr_hom S.π_moduleCatCyclesIso_hom c'
  have h3 := ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i c'
  have h4 := ConcreteCategory.congr_hom
    (K.cyclesIsoSc'_hom_iCycles (i - 1) i (i + 1) (by simp) (by simp)) c
  have h5 : S.moduleCatHomologyIso.hom.hom
      ((K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).hom.hom ((K.homologyπ i).hom c)) =
      Submodule.Quotient.mk (S.moduleCatCyclesIso.hom.hom c') :=
    (congrArg S.moduleCatHomologyIso.hom.hom h1).trans h2
  refine (trans_apply_of_eq _ _
    (y := Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)
      (S.moduleCatCyclesIso.hom.hom c')) ?_).trans ?_
  · exact h5
  · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact congrArg (P i).subtype (h3.trans h4)

end Pieces

section Khovanov

universe u

open Diagram KhovanovB

variable (R : Type u) [CommRing R] {D : PD}

/-- No enhanced state has negative height, so the pieces of negative height vanish. -/
theorem eq_zero_of_mem_bracketPiece_neg {y : EnhancedState D → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R D i j) (hi : i < 0) : y = 0 :=
  funext fun S => by
    by_contra hS
    have h1 := (hy S hS).1
    have h2 : (0 : ℤ) ≤ S.height := Int.natCast_nonneg _
    omega

/-- In the least height the coefficient at an enhanced state descends to homology. -/
theorem exists_coefficient (o : D.Orientation) {i j : ℤ}
    (hi : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = 0)
    (S : EnhancedState D) :
    ∃ f : homology R D o i j →ₗ[R] R,
      ∀ z : shiftedCycles R D o i j, f (Submodule.Quotient.mk z) = z.1 S := by
  refine ⟨Submodule.liftQ _
    ((LinearMap.proj S).comp (shiftedCycles R D o i j).subtype) ?_,
      fun z => Submodule.liftQ_apply _ _ _⟩
  rintro z hz
  obtain ⟨y, hy, hdy⟩ := Submodule.mem_map.1 hz
  show z.1 S = 0
  rw [show z.1 = differential R D y from hdy.symm,
    eq_zero_of_mem_bracketPiece_neg R hy (by rw [hi]; decide), map_zero, Pi.zero_apply]

/-- The closure of `σ₁⁻³` on two strands, the left-handed trefoil. -/
abbrev leftTrefoil : PD := Braid.closureDiagram (n := 2) [(0, false), (0, false), (0, false)]

/-- On the left-handed trefoil the resolution by `0` everywhere with `x` on its three circles is a
cycle of bidegree `(-3, -9)`. -/
theorem single_mem_leftTrefoil :
    (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState leftTrefoil → R) ∈
      shiftedCycles R leftTrefoil (Braid.closureOrientation _) (-3) (-9) := by
  refine ⟨?_, fun S hS => ?_⟩
  · show differential R leftTrefoil _ = 0
    funext y
    have hy : ∀ y : EnhancedState leftTrefoil,
        incidence leftTrefoil ⟨fun _ => false, fun _ => true⟩ y = 0 := by
      decide +kernel
    rw [differential_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_mul]), Pi.single_eq_same, one_mul, hy]
    simp
  · obtain rfl : S = ⟨fun _ => false, fun _ => true⟩ := by
      by_contra hne
      exact hS (Pi.single_eq_of_ne hne 1)
    decide +kernel

/-- In homological degree `-3` the left-handed trefoil has its least height. -/
theorem card_negative_leftTrefoil :
    (-3 : ℤ) + (Finset.univ.filter fun c : Fin leftTrefoil.numCrossings =>
      leftTrefoil.sign (Braid.closureOrientation _) c = -1).card = 0 := by
  decide

/-- The pieces of the normalized complex in place `i` and degree `j` are those of the cycles of
that bidegree. -/
theorem ker_inf_bracketPiece_eq_shiftedCycles (o : D.Orientation) (i j : ℤ) :
    LinearMap.ker (differential R D) ⊓ bracketPiece R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card) =
      shiftedCycles R D o i j := by
  rw [add_sub_right_comm]
  rfl

/-- The projection of Mathlib of a cycle of the normalized complex goes to the quotient map at
that chain, when `ModuleComplex.ofPiecesHomologyEquiv` is followed by the identity between two
ways to write the bidegree. -/
theorem normalizedComplex_homologyπ (o : D.Orientation) (i j : ℤ) {B} (hB)
    (z : shiftedCycles R D o i j) (c : (normalizedComplex R D o j).cycles i)
    (hc : (bracketPiece R D (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
          D.sign o c = -1).card)
        (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
          (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)).subtype
        (((normalizedComplex R D o j).iCycles i).hom c) = z.1) :
    (ModuleComplex.ofPiecesHomologyEquiv _ _ _ _ i).trans (Submodule.Quotient.equiv _ B
      (LinearEquiv.ofEq _ _ (ker_inf_bracketPiece_eq_shiftedCycles R o i j)) hB)
        (((normalizedComplex R D o j).homologyπ i).hom c) = Submodule.Quotient.mk z := by
  refine (trans_apply_of_eq _ _ (ofPiecesHomologyEquiv_homologyπ _ _ _ _ i c ?_)).trans ?_
  · erw [hc]
    exact (ker_inf_bracketPiece_eq_shiftedCycles R o i j).ge z.2
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hc)

/-- Every cycle is one of Mathlib's cycles of the normalized complex. -/
theorem exists_normalizedComplex_cycles (o : D.Orientation) (i j : ℤ)
    (z : shiftedCycles R D o i j) :
    ∃ c : (normalizedComplex R D o j).cycles i,
      (bracketPiece R D (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
          D.sign o c = -1).card)
        (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
          (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)).subtype
        (((normalizedComplex R D o j).iCycles i).hom c) = z.1 :=
  exists_cycles_eq (differential R D)
    (fun r => bracketPiece R D
      (r + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card))
    (bracketPiece_condition R D.isPlanar _ _).1 (bracketPiece_condition R D.isPlanar _ _).2 i
    ⟨z.1, (ker_inf_bracketPiece_eq_shiftedCycles R o i j).ge z.2⟩

/-- In the least height, when one enhanced state alone has the height and the degree, its class
generates the homology freely. -/
theorem exists_generator (o : D.Orientation) {i j : ℤ}
    (hi : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = 0)
    {S₀ : EnhancedState D} (h₀ : (Pi.single S₀ 1 : EnhancedState D → R) ∈ shiftedCycles R D o i j)
    (huniq : ∀ S : EnhancedState D, (S.height : ℤ) = 0 →
      S.qDegree = j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card → S = S₀) :
    ∃ e : R ≃ₗ[R] homology R D o i j, e 1 = Submodule.Quotient.mk ⟨_, h₀⟩ := by
  obtain ⟨f, hf⟩ := exists_coefficient R o hi S₀
  let x₀ : homology R D o i j := Submodule.Quotient.mk ⟨_, h₀⟩
  have hfg : ∀ a, f (a • x₀) = a := fun a => by
    refine (f.map_smul a x₀).trans ?_
    erw [hf]
    simp
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ x₀)
    ⟨Function.LeftInverse.injective (g := f) hfg, fun x => ⟨f x, ?_⟩⟩, one_smul R x₀⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  refine (congrArg (· • x₀) (hf z)).trans (congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun S => ?_) :
      (z.1 S₀ • ⟨_, h₀⟩ : shiftedCycles R D o i j) = z))
  show z.1 S₀ * (Pi.single S₀ (1 : R) : EnhancedState D → R) S = z.1 S
  by_cases hS : S = S₀
  · subst hS; simp
  · rw [Pi.single_eq_of_ne hS, mul_zero]
    by_contra hz
    have hp := z.2.2 S (Ne.symm hz)
    exact hS (huniq S (hp.1.trans hi) hp.2)

end Khovanov

end FurtherTheory.KhovanovCycleClass
