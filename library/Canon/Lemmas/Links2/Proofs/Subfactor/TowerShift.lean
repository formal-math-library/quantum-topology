import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Lemmas.Links2.Proofs.Subfactor.OnL2
import Canon.Other.Proofs.Lemmas.Subfactor.StandardPlanar.Shift
import Canon.Published2.LambdaLattice.TwoShift
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# The shift by two of a Jones tower

The levels of a Jones tower of the proofs form an official Jones tower inside their union.  Its
higher relative commutants are an official λ-lattice of commuting squares.  The Jones projections
and the shift by two of the tower are those of the lattice.

## Main definitions and results

* `Published2.Links.Subfactor.commutantLattice T`: the official λ-lattice of the tower `T`.
* `Published2.Links.Subfactor.rowEquiv T j`: its algebras `A 0 j` are the relative commutants in
  the sense of the proofs.
* `Published2.Links.Subfactor.coe_rowEquiv_evenProj`: the Jones projections.
* `Published2.Links.Subfactor.coe_rowEquiv_shift`: the shift by two.
-/

universe u

noncomputable section

namespace Published2.Links.Subfactor

open Canon.Subfactor (self)
open _root_.Subfactor (IsJonesTower relativeCommutant mem_higherRelativeCommutant_iff_toUnion)
open _root_.Subfactor.Tower (relativeCommutantUnion)
open Published2.LambdaLattice

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M} (T : N.JonesTower)

/-- The levels of a Jones tower, inside their union. -/
def levels (j : ℕ) : StarSubalgebra ℂ T.Union :=
  (T.toUnion j).range

/-- The Jones projections of a tower in the union of its levels, counted from `1`. -/
def jonesProjections : ℕ → T.Union
  | 0 => 0
  | n + 1 => T.toUnion (n + 2) (T.proj n)

/-- The levels of a Jones tower of the proofs form an official Jones tower. -/
theorem isJonesTower_levels :
    IsJonesTower (onL2 N) (onL2 (self M)) (levels T) (jonesProjections T) T.unionTr := by
  obtain ⟨U, e, hU, he, h⟩ := _root_.Subfactor.exists_isJonesTower_union (isIIOneFactor_onL2 N)
    (isIIOneFactor_onL2 _) onL2_le_self isTrace_onL2 ((hasFiniteIndex_iff N).1 T.hasFiniteIndex)
    (onL2Equiv M) tr_eq_inner N (fun _ => leftMul_mem_onL2_iff) T
  have hU' : U = levels T := funext fun j => SetLike.ext fun x => hU j x
  have he' : e = jonesProjections T := funext fun
    | 0 => h.isAlgebraic.e_zero
    | n + 1 => he n
  rwa [hU', he'] at h

/-- The official λ-lattice of the higher relative commutants of a Jones tower. -/
def commutantLattice : CommutingSquareLattice (relativeCommutantUnion (levels T)) :=
  _root_.Subfactor.Tower.lattice (isJonesTower_levels T)

/-- The algebras of the lattice are the relative commutants of the levels. -/
theorem mem_commutantLattice_alg {i j : ℕ} {x : relativeCommutantUnion (levels T)} :
    x ∈ (commutantLattice T).alg i j ↔
      (x : T.Union) ∈ relativeCommutant (levels T i) (levels T j) :=
  Iff.rfl

/-- An element of a level commutes with an earlier level exactly when this holds in the union. -/
theorem toUnion_mem_relativeCommutant_iff {i j : ℕ} (hij : i ≤ j) (X : T.obj j) :
    T.toUnion j X ∈ relativeCommutant (levels T i) (levels T j) ↔
      X ∈ T.higherRelativeCommutant hij :=
  (mem_higherRelativeCommutant_iff_toUnion T (fun _ _ => Iff.rfl) hij X).symm

/-- An element of a relative commutant of the tower, in the union of the relative commutants. -/
def rowIncl (j : ℕ) : T.evenRow j →⋆ₐ[ℂ] relativeCommutantUnion (levels T) :=
  ((T.toUnion j).comp (T.higherRelativeCommutant (Nat.zero_le j)).subtype).codRestrict _ fun X =>
    le_iSup (fun j => relativeCommutant (levels T 0) (levels T j)) j
      ((toUnion_mem_relativeCommutant_iff T _ _).2 X.2)

variable {T} {j : ℕ}

theorem coe_rowIncl (X : T.evenRow j) : (rowIncl T j X : T.Union) = T.toUnion j (X : T.obj j) :=
  rfl

theorem rowIncl_mem {i : ℕ} (hij : i ≤ j) {X : T.evenRow j}
    (hX : (X : T.obj j) ∈ T.higherRelativeCommutant hij) :
    rowIncl T j X ∈ (commutantLattice T).alg i j :=
  (mem_commutantLattice_alg T).2 ((toUnion_mem_relativeCommutant_iff T hij _).2 hX)

theorem rowIncl_injective : Function.Injective (rowIncl T j) := fun _ _ h =>
  Subtype.ext (T.toUnion_injective j (congrArg Subtype.val h))

theorem exists_rowIncl_eq {x : relativeCommutantUnion (levels T)}
    (hx : x ∈ (commutantLattice T).alg 0 j) : ∃ X, rowIncl T j X = x := by
  have hx' := (mem_commutantLattice_alg T).1 hx
  obtain ⟨X, hX⟩ := _root_.Subfactor.Tower.mem_of_mem_relativeCommutant hx'
  rw [← hX] at hx'
  exact ⟨⟨X, (toUnion_mem_relativeCommutant_iff T (Nat.zero_le j) X).1 hx'⟩, Subtype.ext hX⟩

variable (T j) in
/-- The relative commutants of the first level, in the sense of the proofs, are the algebras `A 0 j`
of the official λ-lattice. -/
def rowEquiv : T.evenRow j ≃⋆ₐ[ℂ] (commutantLattice T).alg 0 j :=
  StarAlgEquiv.ofBijective
    ((rowIncl T j).codRestrict ((commutantLattice T).alg 0 j) fun X => rowIncl_mem _ X.2)
    ⟨fun _ _ h => rowIncl_injective (congrArg Subtype.val h), fun x =>
      (exists_rowIncl_eq x.2).imp fun _ h => Subtype.ext h⟩

theorem coe_rowEquiv (X : T.evenRow j) :
    (rowEquiv T j X : relativeCommutantUnion (levels T)) = rowIncl T j X :=
  rfl

/-- **The Jones projections of the relative commutants are those of the official λ-lattice.** -/
theorem coe_rowEquiv_evenProj {i : ℕ} (h : i + 2 ≤ j) :
    (rowEquiv T j (T.evenProj h) : relativeCommutantUnion (levels T)) =
      (commutantLattice T).e (i + 1) :=
  Subtype.ext (T.toUnion_inclLE h (T.proj i))

/-- The words in the Jones projections. -/
theorem coe_jonesWord (n : ℕ) :
    ((jonesWord (commutantLattice T) 0 (n + 1) : relativeCommutantUnion (levels T)) : T.Union) =
      T.toUnion (n + 2) (T.projWord n) := by
  induction n with
  | zero =>
    rw [jonesWord_succ le_rfl, jonesWord_self, one_mul]
    rfl
  | succ n ih =>
    rw [jonesWord_succ (Nat.zero_le _), MulMemClass.coe_mul, ih,
      Canon.Subfactor.JonesTower.projWord, map_mul, T.toUnion_incl]
    rfl

/-- The 2-shift of a λ-lattice is determined by its product with the word in the projections. -/
theorem eq_twoShift {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : CommutingSquareLattice 𝔄} {x : L.alg 0 j} {y : 𝔄} (hy : y ∈ L.alg 1 (j + 2))
    (h : y * jonesWord L 0 (j + 1) = jonesWord L 0 (j + 1) * x) :
    y = twoShift L (Nat.zero_le j) x :=
  (slide_eq (Nat.zero_le j) hy h).symm

/-- **The shift by two of a Jones tower is the 2-shift** of the λ-lattice of its higher
relative commutants. -/
theorem coe_rowEquiv_shift (X : T.evenRow j) :
    (rowEquiv T (j + 2) (T.shift j X) : relativeCommutantUnion (levels T)) =
      twoShift (commutantLattice T) (Nat.zero_le j) (rowEquiv T j X) := by
  have h := congrArg (T.toUnion (j + 2)) (Canon.Subfactor.JonesTower.shift_mul_projWord X)
  rw [map_mul, map_mul, Canon.Subfactor.JonesTower.inclTwo_apply, T.toUnion_incl, T.toUnion_incl,
    ← coe_jonesWord] at h
  exact eq_twoShift (y := rowIncl T (j + 2) (T.shift j X))
    (rowIncl_mem (by omega) (T.shiftFun_mem j X)) (Subtype.ext h)

end Published2.Links.Subfactor
