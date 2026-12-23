import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Derivation
import Mathlib.Algebra.RingQuot

/-!
# The Nichols algebra of a diagonal braiding, by derivations

The elements all of whose iterated right derivations have constant term zero form a two-sided
ideal; the quotient of the free algebra by it is the Nichols algebra of the braiding.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.IsNull`: the elements of the ideal.
* `GarsideBaxter.FiniteGeneration.Pointed.NullQuotient`: the quotient.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.IsNull.mul_left`, `IsNull.mul_right`: an ideal.
* `GarsideBaxter.FiniteGeneration.Pointed.IsNull.leftD`: the left derivations preserve the ideal.
* `GarsideBaxter.FiniteGeneration.Pointed.nullMk_eq_zero_iff`: the kernel of the quotient map.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k)

/-- The right derivations along a word, the first letter last. -/
def rightDWord (w : List ι) (u : FreeAlgebra k ι) : FreeAlgebra k ι :=
  w.foldr (fun i v => rightD q i v) u

/-- All iterated right derivations of `u` have constant term zero. -/
def IsNull (u : FreeAlgebra k ι) : Prop :=
  ∀ w : List ι, algebraMapInv (rightDWord q w u) = 0

@[simp] theorem rightDWord_nil (u : FreeAlgebra k ι) : rightDWord q [] u = u := rfl

@[simp] theorem rightDWord_cons (i : ι) (w : List ι) (u : FreeAlgebra k ι) :
    rightDWord q (i :: w) u = rightD q i (rightDWord q w u) := rfl

/-- Iterated derivations of a concatenation. -/
theorem rightDWord_append (v w : List ι) (u : FreeAlgebra k ι) :
    rightDWord q (v ++ w) u = rightDWord q v (rightDWord q w u) :=
  List.foldr_append

/-- Iterated derivations are additive. -/
theorem rightDWord_add (w : List ι) (u v : FreeAlgebra k ι) :
    rightDWord q w (u + v) = rightDWord q w u + rightDWord q w v := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

/-- Iterated derivations commute with scalars. -/
theorem rightDWord_smul (w : List ι) (r : k) (u : FreeAlgebra k ι) :
    rightDWord q w (r • u) = r • rightDWord q w u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

variable {q}

/-- Null elements are closed under addition. -/
theorem IsNull.add {u v : FreeAlgebra k ι} (hu : IsNull q u) (hv : IsNull q v) :
    IsNull q (u + v) := fun w => by rw [rightDWord_add, map_add, hu w, hv w, add_zero]

/-- Null elements are closed under scalars. -/
theorem IsNull.smul {u : FreeAlgebra k ι} (hu : IsNull q u) (r : k) : IsNull q (r • u) :=
  fun w => by rw [rightDWord_smul, map_smul, hu w, smul_zero]

/-- Zero is null. -/
theorem isNull_zero : IsNull q (0 : FreeAlgebra k ι) := fun w => by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h : rightDWord q w (0 : FreeAlgebra k ι) = 0 := by
      simpa using rightDWord_smul q w 0 0
    simp [h]

/-- A derivation of a null element is null. -/
theorem IsNull.rightD {u : FreeAlgebra k ι} (hu : IsNull q u) (i : ι) :
    IsNull q (rightD q i u) := fun w => by simpa [rightDWord_append] using hu (w ++ [i])

/-- A scaling of a null element is null. -/
theorem IsNull.scaleHom {u : FreeAlgebra k ι} (hu : IsNull q u) (c : ι → k) :
    IsNull q (scaleHom c u) := fun w => by
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    have h : (algebraMapInv : FreeAlgebra k ι →ₐ[k] k).comp (Pointed.scaleHom c) =
        algebraMapInv := by
      ext j
      simp [algebraMapInv, Pointed.scaleHom]
    simpa using (DFunLike.congr_fun h u).trans (hu [])
  | append_singleton w i ih =>
    rw [rightDWord_append, rightDWord_cons, rightDWord_nil, rightD_scaleHom, rightDWord_smul,
      map_smul, ih (hu.rightD i), smul_zero]

/-- The null elements form a left ideal. -/
theorem IsNull.mul_left {u : FreeAlgebra k ι} (hu : IsNull q u) (a : FreeAlgebra k ι) :
    IsNull q (a * u) := fun w => by
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    have h := hu []
    rw [rightDWord_nil] at h ⊢
    rw [map_mul, h, mul_zero]
  | append_singleton w i ih =>
    rw [rightDWord_append, rightDWord_cons, rightDWord_nil, rightD_mul, rightDWord_add, map_add,
      ih (hu.scaleHom _), ih (hu.rightD i), add_zero]

/-- The null elements form a right ideal. -/
theorem IsNull.mul_right {u : FreeAlgebra k ι} (hu : IsNull q u) (a : FreeAlgebra k ι) :
    IsNull q (u * a) := fun w => by
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    have h := hu []
    rw [rightDWord_nil] at h ⊢
    rw [map_mul, h, zero_mul]
  | append_singleton w i ih =>
    rw [rightDWord_append, rightDWord_cons, rightDWord_nil, rightD_mul, rightDWord_add, map_add,
      ih (hu.rightD i), ih hu, add_zero]

variable (q)

/-- The relation killing the null elements. -/
def NullRel (u v : FreeAlgebra k ι) : Prop := IsNull q u ∧ v = 0

/-- The free algebra modulo the null elements: the Nichols algebra of the braiding `q`. -/
abbrev NullQuotient : Type _ := RingQuot (NullRel q)

/-- The quotient map. -/
def nullMk : FreeAlgebra k ι →ₐ[k] NullQuotient q := RingQuot.mkAlgHom k _

/-- The projection to the Nichols algebra is onto. -/
theorem nullMk_surjective : Function.Surjective (nullMk q) :=
  RingQuot.mkAlgHom_surjective k _

variable {q}

/-- The kernel of the quotient map is the null ideal. -/
theorem nullMk_eq_zero_iff {u : FreeAlgebra k ι} : nullMk q u = 0 ↔ IsNull q u := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let I : TwoSidedIdeal (FreeAlgebra k ι) :=
      .mk' {u | IsNull q u} isNull_zero (fun hu hv => hu.add hv)
        (fun hu => by simpa using hu.smul (-1 : k)) (fun hu => hu.mul_left _)
        (fun hu => hu.mul_right _)
    let f : NullQuotient q →+* I.ringCon.Quotient :=
      RingQuot.lift ⟨I.ringCon.mk', fun x y hxy => by
        rw [hxy.2, map_zero]
        exact (RingCon.eq _).2 (by
          simpa [I, TwoSidedIdeal.rel_iff] using hxy.1)⟩
    have hf : I.ringCon.mk' u = f (nullMk q u) := by
      simp [f, nullMk, RingQuot.mkAlgHom, RingQuot.lift_mkRingHom_apply]
    rw [h, map_zero] at hf
    simpa [I, TwoSidedIdeal.rel_iff] using (RingCon.eq _).1 hf
  · exact (RingQuot.mkAlgHom_rel k (show NullRel q u 0 from ⟨h, rfl⟩)).trans (map_zero _)

/-- A left and a right derivation at the same index have the same constant term. -/
theorem algebraMapInv_leftD (i : ι) (u : FreeAlgebra k ι) :
    algebraMapInv (Pointed.leftD q i u) = algebraMapInv (Pointed.rightD q i u) := by
  have hs : ∀ (c : ι → k) (v : FreeAlgebra k ι),
      algebraMapInv (Pointed.scaleHom c v) = algebraMapInv v := fun c v => DFunLike.congr_fun
    (show (algebraMapInv : FreeAlgebra k ι →ₐ[k] k).comp (Pointed.scaleHom c) = algebraMapInv by
      ext j
      simp [algebraMapInv, Pointed.scaleHom]) v
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [leftD_algebraMap, rightD_algebraMap]
  | grade1 j => simp only [leftD_ι, rightD_ι]
  | mul a b ha hb => simp only [leftD_mul, rightD_mul, map_add, map_mul, hs, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The left derivations of a null element are null. -/
theorem IsNull.leftD {u : FreeAlgebra k ι} (hu : IsNull q u) (i : ι) :
    IsNull q (leftD q i u) := fun w => by
  have hc : rightDWord q w (Pointed.leftD q i u) = Pointed.leftD q i (rightDWord q w u) := by
    induction w with
    | nil => rfl
    | cons j w ih => simp [ih, leftD_rightD]
  rw [hc, algebraMapInv_leftD]
  simpa using hu (i :: w)

end GarsideBaxter.FiniteGeneration.Pointed
