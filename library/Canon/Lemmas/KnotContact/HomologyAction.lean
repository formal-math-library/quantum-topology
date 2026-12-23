/-
The action of braids on the algebra of cords with meridians respects the braid relations.
-/
import Canon.KnotContact.BraidAction
import Canon.Lemmas.Braid.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

/-!
# The action with homology variables

* `KnotContact.homologyHom_ext`: a map out of `Ã⁰_n` is given by cords and meridians.
* `KnotContact.homologyBraidHom`: the homomorphism `φ` from the braid group to the automorphisms.
* `KnotContact.homologyBraidAction_eq_of_mk_eq`, `KnotContact.homologyMatrices_eq_of_mk_eq`: the
  action and the matrices of a word depend only on its braid.
* `KnotContact.homologyBraidAction_extraStrand`, `KnotContact.homologyBraidAction_cordMatrix`: the
  defining property of `Φ^L`, `Φ^R` and the identity `φ(A) = Φ^L A Φ^R`.
-/

noncomputable section

namespace KnotContact

open Equiv

variable {R : Type*} [CommRing R] {n : ℕ} {S : Type*} [Ring S] [Algebra R S]


/-- Two maps out of `Ã⁰_n` that agree on the cords and the meridians are equal. -/
theorem homologyHom_ext {f g : HomologyCordAlgebra R n →ₐ[R] S}
    (hc : ∀ i j, i ≠ j → f (homologyCord R i j) = g (homologyCord R i j))
    (hm : ∀ i : Fin n, f (meridian R i) = g (meridian R i)) : f = g := by
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  change f (homologyMk R n (FreeAlgebra.ι R x)) = g (homologyMk R n (FreeAlgebra.ι R x))
  rcases x with ⟨⟨i, j⟩, hij⟩ | ⟨i, b⟩
  · simpa [homologyCord, hij] using hc i j hij
  · cases b
    · have hu : Units.map (f : HomologyCordAlgebra R n →* S) (meridian R i) =
          Units.map (g : HomologyCordAlgebra R n →* S) (meridian R i) := Units.ext (hm i)
      simpa [meridian] using congrArg (fun u : Sˣ => ((u⁻¹ : Sˣ) : S)) hu
    · simpa [meridian] using hm i

variable (f : {p : Fin n × Fin n // p.1 ≠ p.2} → S) (u : Fin n → Sˣ)
  (hu : ∀ i j, u i * u j = u j * u i)

/-- The lift on the image of a polynomial in the symbols. -/
theorem homologyLift_mk (x : FreeAlgebra R (HomologySymbol n)) :
    homologyLift (R := R) f u hu (homologyMk R n x) =
      FreeAlgebra.lift R (Sum.elim f fun x => ((if x.2 then u x.1 else (u x.1)⁻¹ : Sˣ) : S)) x :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _

/-- The lift on a cord. -/
theorem homologyLift_cord {i j : Fin n} (h : i ≠ j) :
    homologyLift (R := R) f u hu (homologyCord R i j) = f ⟨(i, j), h⟩ := by
  simp [homologyLift_mk, homologyCord, h]

/-- The lift on a meridian. -/
@[simp]
theorem homologyLift_meridian (i : Fin n) :
    homologyLift (R := R) f u hu (meridian R i) = u i := by
  simp [meridian, homologyLift_mk]

/-- The lift on the inverse of a meridian. -/
@[simp]
theorem homologyLift_meridian_inv (i : Fin n) :
    homologyLift (R := R) f u hu ↑(meridian R i)⁻¹ = ↑(u i)⁻¹ := by
  simp [meridian, homologyLift_mk]

variable {f u hu}

/-- The cord from a strand to itself is zero. -/
@[simp]
theorem homologyCord_self (i : Fin n) : homologyCord R i i = 0 := by simp [homologyCord]

/-- The action of a generator that crosses `k`, `l`. -/
def crossHom (R : Type*) [CommRing R] (k l : Fin n) :
    HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n :=
  homologyLift (fun p => homologyCrossingImage R k l p.1.1 p.1.2)
    (fun i => meridian R (swap k l i)) (fun _ _ => meridian_mul_comm _ _)

/-- The action of the inverse of a generator that crosses `k`, `l`. -/
def crossInvHom (R : Type*) [CommRing R] (k l : Fin n) :
    HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n :=
  homologyLift (fun p => homologyInverseCrossingImage R k l p.1.1 p.1.2)
    (fun i => meridian R (swap k l i)) (fun _ _ => meridian_mul_comm _ _)

/-- A letter acts by one of the two maps of a crossing. -/
theorem homologyLetterAction_eq (k : Fin (n - 1)) :
    homologyLetterAction R n (k, true) = crossHom R (letterFst k) (letterSnd k) ∧
      homologyLetterAction R n (k, false) = crossInvHom R (letterFst k) (letterSnd k) :=
  ⟨rfl, rfl⟩

variable {k l : Fin n}

/-- A strand is one of two neighbours or lies on one side of both. -/
theorem strand_cases (hl : (l : ℕ) = k + 1) (i : Fin n) :
    k = i ∨ l = i ∨ (i ≠ k ∧ i ≠ l ∧ k ≠ i ∧ l ≠ i ∧
      ((i < k ∧ i < l ∧ ¬ k < i ∧ ¬ l < i) ∨ (k < i ∧ l < i ∧ ¬ i < k ∧ ¬ i < l))) := by
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq]
  omega

/-- A generator on a cord. -/
theorem crossHom_cord (i j : Fin n) (h : i ≠ j) :
    crossHom R k l (homologyCord R i j) = homologyCrossingImage R k l i j :=
  homologyLift_cord _ _ _ h

/-- An inverse generator on a cord. -/
theorem crossInvHom_cord (i j : Fin n) (h : i ≠ j) :
    crossInvHom R k l (homologyCord R i j) = homologyInverseCrossingImage R k l i j :=
  homologyLift_cord _ _ _ h

/-- A generator on a meridian. -/
@[simp]
theorem crossHom_meridian (i : Fin n) : crossHom R k l (meridian R i) = meridian R (swap k l i) :=
  homologyLift_meridian _ _ _ _

/-- A generator on the inverse of a meridian. -/
@[simp]
theorem crossHom_meridian_inv (i : Fin n) : crossHom R k l ↑(meridian R i)⁻¹ = ↑(meridian R (swap k l i))⁻¹ :=
  homologyLift_meridian_inv _ _ _ _

/-- An inverse generator on a meridian. -/
@[simp]
theorem crossInvHom_meridian (i : Fin n) : crossInvHom R k l (meridian R i) = meridian R (swap k l i) :=
  homologyLift_meridian _ _ _ _

/-- An inverse generator on the inverse of a meridian. -/
@[simp]
theorem crossInvHom_meridian_inv (i : Fin n) :
    crossInvHom R k l ↑(meridian R i)⁻¹ = ↑(meridian R (swap k l i))⁻¹ :=
  homologyLift_meridian_inv _ _ _ _

/-- A generator and its inverse cancel. -/
theorem crossHom_comp_crossInvHom (hl : (l : ℕ) = k + 1) :
    (crossHom R k l).comp (crossInvHom R k l) = AlgHom.id R _ ∧
      (crossInvHom R k l).comp (crossHom R k l) = AlgHom.id R _ := by
  have hkl : k < l := Fin.lt_def.2 (by omega)
  have h := hkl.ne
  have h' := hkl.ne'
  have h'' := not_lt.2 hkl.le
  have side := strand_cases hl
  constructor <;> refine homologyHom_ext (fun i j hij => ?_) (fun i => by simp) <;>
    rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
    rcases side j with rfl | rfl | ⟨c₁, c₂, d₁, d₂, -⟩ <;>
    (first
      | exact absurd rfl hij
      | simp [crossHom_cord, crossInvHom_cord, homologyCrossingImage,
          homologyInverseCrossingImage, *, mul_assoc,
          neg_mul, mul_neg, sub_add_cancel, sub_neg_eq_add])

/-- Generators of disjoint crossings commute. -/
theorem crossHom_comm {p q : Fin n} (hl : (l : ℕ) = k + 1) (hq : (q : ℕ) = p + 1)
    (hd : (k : ℕ) + 2 ≤ p) :
    (crossHom R k l).comp (crossHom R p q) = (crossHom R p q).comp (crossHom R k l) := by
  have f : k ≠ l ∧ k ≠ p ∧ k ≠ q ∧ l ≠ p ∧ l ≠ q ∧ p ≠ q ∧
      l ≠ k ∧ p ≠ k ∧ q ≠ k ∧ p ≠ l ∧ q ≠ l ∧ q ≠ p ∧
      k < l ∧ k < p ∧ k < q ∧ l < p ∧ l < q ∧ p < q ∧
      ¬ l < k ∧ ¬ p < k ∧ ¬ q < k ∧ ¬ p < l ∧ ¬ q < l ∧ ¬ q < p := by
    simp only [Fin.lt_def, Fin.ext_iff, ne_eq]
    omega
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, g₁, g₂, g₃, g₄, g₅, g₆,
    o₁, o₂, o₃, o₄, o₅, o₆, r₁, r₂, r₃, r₄, r₅, r₆⟩ := f
  have side : ∀ i, k = i ∨ l = i ∨ p = i ∨ q = i ∨
      (i ≠ k ∧ i ≠ l ∧ i ≠ p ∧ i ≠ q ∧ k ≠ i ∧ l ≠ i ∧ p ≠ i ∧ q ≠ i ∧
        ((i < k ∧ i < p ∧ ¬ k < i ∧ ¬ p < i) ∨ (k < i ∧ i < p ∧ ¬ i < k ∧ ¬ p < i) ∨
          (k < i ∧ p < i ∧ ¬ i < k ∧ ¬ i < p))) := by
    intro i
    simp only [Fin.lt_def, Fin.ext_iff, ne_eq]
    omega
  refine homologyHom_ext (fun i j hij => ?_) (fun i => ?_)
  · rcases side i with rfl | rfl | rfl | rfl |
        ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, ⟨c₁, c₂, c₃, c₄⟩ | ⟨c₁, c₂, c₃, c₄⟩ | ⟨c₁, c₂, c₃, c₄⟩⟩ <;>
      rcases side j with rfl | rfl | rfl | rfl | ⟨d₁, d₂, d₃, d₄, e₁, e₂, e₃, e₄, -⟩ <;>
      first
        | exact absurd rfl hij
        | (simp [crossHom_cord, homologyCrossingImage, *, mul_assoc, mul_sub, sub_mul,
            swap_apply_of_ne_of_ne] <;> abel)
  · rcases side i with rfl | rfl | rfl | rfl | ⟨a₁, a₂, a₃, a₄, -⟩ <;>
      simp [*, swap_apply_of_ne_of_ne]

/-- Generators of overlapping crossings satisfy the braid relation. -/
theorem crossHom_braid {m : Fin n} (hl : (l : ℕ) = k + 1) (hm : (m : ℕ) = l + 1) :
    ((crossHom R k l).comp (crossHom R l m)).comp (crossHom R k l) =
      ((crossHom R l m).comp (crossHom R k l)).comp (crossHom R l m) := by
  have f : k ≠ l ∧ k ≠ m ∧ l ≠ m ∧ l ≠ k ∧ m ≠ k ∧ m ≠ l ∧
      k < l ∧ k < m ∧ l < m ∧ ¬ l < k ∧ ¬ m < k ∧ ¬ m < l := by
    simp only [Fin.lt_def, Fin.ext_iff, ne_eq]
    omega
  obtain ⟨f₁, f₂, f₃, g₁, g₂, g₃, o₁, o₂, o₃, r₁, r₂, r₃⟩ := f
  have side : ∀ i, k = i ∨ l = i ∨ m = i ∨
      (i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ k ≠ i ∧ l ≠ i ∧ m ≠ i ∧
        ((i < k ∧ i < l ∧ ¬ k < i ∧ ¬ l < i) ∨ (k < i ∧ l < i ∧ ¬ i < k ∧ ¬ i < l))) := by
    intro i
    simp only [Fin.lt_def, Fin.ext_iff, ne_eq]
    omega
  refine homologyHom_ext (fun i j hij => ?_) (fun i => ?_)
  · rcases side i with rfl | rfl | rfl |
        ⟨a₁, a₂, a₃, b₁, b₂, b₃, ⟨c₁, c₂, c₃, c₄⟩ | ⟨c₁, c₂, c₃, c₄⟩⟩ <;>
      rcases side j with rfl | rfl | rfl | ⟨d₁, d₂, d₃, e₁, e₂, e₃, -⟩ <;>
      first
        | exact absurd rfl hij
        | (simp [crossHom_cord, homologyCrossingImage, *, mul_assoc, mul_sub, sub_mul,
            swap_apply_of_ne_of_ne] <;> (try noncomm_ring))
  · rcases side i with rfl | rfl | rfl | ⟨a₁, a₂, a₃, -⟩ <;>
      simp [*, swap_apply_of_ne_of_ne]

/-- The action of a generator as an automorphism. -/
def crossUnit (R : Type*) [CommRing R] (k : Fin (n - 1)) :
    (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n)ˣ where
  val := crossHom R (letterFst k) (letterSnd k)
  inv := crossInvHom R (letterFst k) (letterSnd k)
  val_inv := (crossHom_comp_crossInvHom (k := letterFst k) (l := letterSnd k) rfl).1
  inv_val := (crossHom_comp_crossInvHom (k := letterFst k) (l := letterSnd k) rfl).2

/-- The homomorphism `φ` from the braid group to the automorphisms of `Ã⁰_n`. -/
def homologyBraidHom (R : Type*) [CommRing R] (n : ℕ) :
    Braid.BraidGroup n →* (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n)ˣ :=
  Braid.BraidGroup.lift (crossUnit R)
    (fun i j h => Units.ext (crossHom_comm (k := letterFst i) (l := letterSnd i)
      (p := letterFst j) (q := letterSnd j) rfl rfl h))
    (fun i j h => Units.ext (by
      have e : letterFst j = letterSnd i := by simp [letterFst, letterSnd, h]
      change ((crossHom R _ _).comp (crossHom R _ _)).comp (crossHom R _ _) =
        ((crossHom R _ _).comp (crossHom R _ _)).comp (crossHom R _ _)
      rw [e]
      exact crossHom_braid rfl (by simp only [letterSnd]; omega)))

/-- The recursion along a word is the homomorphism at its braid. -/
theorem homologyBraidHom_mk (w : List (Fin (n - 1) × Bool)) :
    (homologyBraidHom R n (Braid.BraidGroup.mk n (FreeGroup.mk w))).val =
      homologyBraidAction R n w := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons g w ih =>
    rw [show FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w from rfl, map_mul, map_mul,
      Units.val_mul, ih]
    obtain ⟨k, b⟩ := g
    congr 1
    rw [homologyBraidHom, Braid.BraidGroup.lift_mk]
    cases b <;> simp [FreeGroup.lift_mk] <;> rfl

/-- The action of a word depends only on its braid. -/
theorem homologyBraidAction_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    homologyBraidAction R n w = homologyBraidAction R n w' := by
  rw [← homologyBraidHom_mk, h, homologyBraidHom_mk]

section Block

open Matrix

variable {T : Type*} [Semiring T] {x y z w : T} {k l : Fin n}

/-- The rows of a block matrix times a matrix. -/
theorem blockMatrix_mul_apply (hkl : k ≠ l) (M : Matrix (Fin n) (Fin n) T) (i j : Fin n) :
    (blockMatrix k l x y z w * M) i j =
      if i = k then x * M k j + y * M l j
      else if i = l then z * M k j + w * M l j else M i j := by
  rw [Matrix.mul_apply]
  split_ifs with h h'
  · subst h
    rw [Fintype.sum_eq_add i l hkl fun t ht => by simp [blockMatrix, ht.1, ht.2, Ne.symm ht.1, hkl]]
    simp [blockMatrix, hkl.symm]
  · subst h'
    rw [Fintype.sum_eq_add k i hkl fun t ht => by simp [blockMatrix, ht.1, ht.2, Ne.symm ht.2, h]]
    simp [blockMatrix, h]
  · rw [Fintype.sum_eq_single i fun t ht => by simp [blockMatrix, h, h', Ne.symm ht]]
    simp [blockMatrix, h, h']

/-- The columns of a matrix times a block matrix. -/
theorem mul_blockMatrix_apply (hkl : k ≠ l) (M : Matrix (Fin n) (Fin n) T) (i j : Fin n) :
    (M * blockMatrix k l x y z w) i j =
      if j = k then M i k * x + M i l * z
      else if j = l then M i k * y + M i l * w else M i j := by
  rw [Matrix.mul_apply]
  split_ifs with h h'
  · subst h
    rw [Fintype.sum_eq_add j l hkl fun t ht => by simp [blockMatrix, ht.1, ht.2, hkl]]
    simp [blockMatrix, hkl.symm]
  · subst h'
    rw [Fintype.sum_eq_add k j hkl fun t ht => by simp [blockMatrix, ht.1, ht.2, h]]
    simp [blockMatrix, h]
  · rw [Fintype.sum_eq_single j fun t ht => by simp [blockMatrix, h, h', ht]]
    simp [blockMatrix, h, h']

end Block

/-- `Ã⁰_n` inside `Ã⁰_{n+1}`, on the strands after a new first one. -/
def homologyShift (R : Type*) [CommRing R] (n : ℕ) :
    HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R (n + 1) :=
  homologyLift (fun p => homologyCord R p.1.1.succ p.1.2.succ) (fun i => meridian R i.succ)
    (fun _ _ => meridian_mul_comm _ _)

/-- The shift of a cord. -/
@[simp]
theorem homologyShift_cord (i j : Fin n) :
    homologyShift R n (homologyCord R i j) = homologyCord R i.succ j.succ := by
  by_cases h : i = j
  · simp [h]
  · exact homologyLift_cord _ _ _ h

/-- The shift of a meridian. -/
@[simp]
theorem homologyShift_meridian (i : Fin n) :
    homologyShift R n (meridian R i) = meridian R i.succ :=
  homologyLift_meridian _ _ _ _

/-- The shift of the inverse of a meridian. -/
@[simp]
theorem homologyShift_meridian_inv (i : Fin n) :
    homologyShift R n ↑(meridian R i)⁻¹ = ↑(meridian R i.succ)⁻¹ :=
  homologyLift_meridian_inv _ _ _ _

/-- A letter read after a new first strand. -/
def shiftLetter (g : Fin (n - 1) × Bool) : Fin (n + 1 - 1) × Bool :=
  (⟨g.1.val + 1, by omega⟩, g.2)

/-- A letter read after a new first strand acts on the old strands as the letter. -/
theorem homologyLetterAction_shift (g : Fin (n - 1) × Bool) :
    (homologyLetterAction R (n + 1) (shiftLetter g)).comp (homologyShift R n) =
      (homologyShift R n).comp (homologyLetterAction R n g) := by
  obtain ⟨k, b⟩ := g
  have e : letterFst (shiftLetter (k, b)).1 = (letterFst k).succ ∧
      letterSnd (shiftLetter (k, b)).1 = (letterSnd k).succ := by
    simp [letterFst, letterSnd, shiftLetter]
  simp only [homologyLetterAction, e.1, e.2]
  have f : letterFst k ≠ letterSnd k ∧ letterSnd k ≠ letterFst k := by
    simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
    omega
  refine homologyHom_ext (fun i j hij => ?_) (fun i => ?_)
  · simp only [AlgHom.comp_apply, homologyShift_cord,
      homologyLift_cord _ _ _ ((Fin.succ_injective _).ne hij), homologyLift_cord _ _ _ hij]
    cases b <;>
      simp [shiftLetter, homologyCrossingImage, homologyInverseCrossingImage, apply_ite
        (homologyShift R n)]
  · simp [(Fin.succ_injective _).swap_apply]

/-- The rule of a letter on the cords to and from a new first strand. -/
theorem homologyLetterAction_extraStrand (g : Fin (n - 1) × Bool) (i : Fin n) :
    homologyLetterAction R (n + 1) (shiftLetter g) (homologyCord R i.succ 0) =
        ∑ j, homologyShift R n (homologyLetterLeft R n g i j) * homologyCord R j.succ 0 ∧
      homologyLetterAction R (n + 1) (shiftLetter g) (homologyCord R 0 i.succ) =
        ∑ j, homologyCord R 0 j.succ * homologyShift R n (homologyLetterRight R n g j i) := by
  obtain ⟨k, b⟩ := g
  have e : letterFst (shiftLetter (k, b)).1 = (letterFst k).succ ∧
      letterSnd (shiftLetter (k, b)).1 = (letterSnd k).succ := by
    simp [letterFst, letterSnd, shiftLetter]
  simp only [homologyLetterAction, e.1, e.2, homologyLift_cord _ _ _ (Fin.succ_ne_zero i),
    homologyLift_cord _ _ _ (Fin.succ_ne_zero i).symm]
  have hkl : (letterFst k : Fin n) ≠ letterSnd k := by
    simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
    omega
  rcases strand_cases (k := letterFst k) (l := letterSnd k) rfl i with
    rfl | rfl | ⟨a₁, a₂, b₁, b₂, -⟩ <;> constructor <;> cases b <;>
    first
      | (rw [Fintype.sum_eq_single i fun t ht => by
            simp [homologyLetterLeft, homologyLetterRight, blockMatrix, a₁, a₂, ht, Ne.symm ht]]
         simp [shiftLetter, homologyLetterLeft, homologyLetterRight, blockMatrix,
          homologyCrossingImage, homologyInverseCrossingImage, a₁, a₂,
          (Fin.succ_ne_zero _).symm])
      | (rw [Fintype.sum_eq_add _ _ hkl fun t ht => by
            simp [homologyLetterLeft, homologyLetterRight, blockMatrix, ht.1, ht.2, Ne.symm ht.1,
              Ne.symm ht.2, hkl, hkl.symm]]
         simp [shiftLetter, homologyLetterLeft, homologyLetterRight, blockMatrix,
          homologyCrossingImage, homologyInverseCrossingImage, hkl, hkl.symm,
          (Fin.succ_ne_zero _).symm, Fin.succ_pos, mul_assoc, sub_eq_add_neg, add_comm])

/-- The defining property of the matrices over `Ã⁰_n`: they are the coefficients of the action on
the cords to and from a new first strand that the braid leaves alone. -/
theorem homologyBraidAction_extraStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R i.succ 0) =
        ∑ j, homologyShift R n (homologyLeftMatrix R n w i j) * homologyCord R j.succ 0 ∧
      homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R 0 i.succ) =
        ∑ j, homologyCord R 0 j.succ * homologyShift R n (homologyRightMatrix R n w j i) := by
  induction w generalizing i with
  | nil =>
    simp [homologyBraidAction, homologyLeftMatrix, homologyRightMatrix, Matrix.one_apply,
      apply_ite (homologyShift R n)]
  | cons g w ih =>
    have h : ∀ x, homologyLetterAction R (n + 1) (shiftLetter g) (homologyShift R n x) =
        homologyShift R n (homologyLetterAction R n g x) :=
      DFunLike.congr_fun (homologyLetterAction_shift g)
    simp only [List.map_cons, homologyBraidAction, AlgHom.comp_apply, (ih i).1, (ih i).2, map_sum,
      map_mul, h, (homologyLetterAction_extraStrand g _).1,
      (homologyLetterAction_extraStrand g _).2, homologyLeftMatrix, homologyRightMatrix,
      Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact ⟨Finset.sum_comm, Finset.sum_comm⟩

/-- Scalar matrices, as a map of algebras. -/
def probeScalar (R : Type*) [CommRing R] (n : ℕ) : HomologyCordAlgebra R n →ₐ[R]
    Matrix (Option (Fin n)) (Option (Fin n)) (HomologyCordAlgebra R n) :=
  (Matrix.diagonalAlgHom R).comp (Pi.constAlgHom R (Option (Fin n)) (HomologyCordAlgebra R n))

/-- A map that reads off the coefficients of the cords at a new first strand. -/
def strandProbe (R : Type*) [CommRing R] (n : ℕ) : HomologyCordAlgebra R (n + 1) →ₐ[R]
    Matrix (Option (Fin n)) (Option (Fin n)) (HomologyCordAlgebra R n) :=
  homologyLift
    (fun p => Fin.cases
      (Fin.cases 0 (fun j => Matrix.single none (some j) 1) p.1.2)
      (fun i => Fin.cases (Matrix.single none (some i) 1)
        (fun j => probeScalar R n (homologyCord R i j)) p.1.2) p.1.1)
    (Fin.cases 1 fun i => Units.map (probeScalar R n : _ →* _) (meridian R i))
    (fun i j => by
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp [← map_mul, meridian_mul_comm])

/-- The probe is a scalar matrix on the old strands. -/
theorem strandProbe_shift (x : HomologyCordAlgebra R n) :
    strandProbe R n (homologyShift R n x) = probeScalar R n x := by
  refine DFunLike.congr_fun (f := (strandProbe R n).comp (homologyShift R n))
    (homologyHom_ext (fun i j hij => ?_) (fun i => ?_)) x
  · simp [strandProbe, homologyLift_cord _ _ _ ((Fin.succ_injective _).ne hij)]
  · simp [strandProbe]

/-- A braid read after a new first strand. -/
def shiftBraid (n : ℕ) : Braid.BraidGroup n →* Braid.BraidGroup (n + 1) :=
  Braid.BraidGroup.lift (fun k => Braid.BraidGroup.σ ⟨k.val + 1, by omega⟩)
    (fun _ _ h => Braid.BraidGroup.σ_comm (by simp only; omega))
    (fun _ _ h => Braid.BraidGroup.σ_braid (by simp only; omega))

/-- The braid of a word read after a new first strand. -/
theorem shiftBraid_mk (w : List (Fin (n - 1) × Bool)) :
    shiftBraid n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (w.map shiftLetter)) := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons g w ih =>
    rw [List.map_cons, show FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w from rfl,
      show FreeGroup.mk (shiftLetter g :: w.map shiftLetter) =
        FreeGroup.mk [shiftLetter g] * FreeGroup.mk (w.map shiftLetter) from rfl, map_mul, map_mul,
      map_mul, ih]
    congr 1
    obtain ⟨k, b⟩ := g
    rw [shiftBraid, Braid.BraidGroup.lift_mk]
    cases b <;> simp [FreeGroup.lift_mk, shiftLetter, Braid.BraidGroup.mk_eq_lift]

/-- The matrices over `Ã⁰_n` depend only on the braid of the word. -/
theorem homologyMatrices_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    homologyLeftMatrix R n w = homologyLeftMatrix R n w' ∧
      homologyRightMatrix R n w = homologyRightMatrix R n w' := by
  have e := homologyBraidAction_eq_of_mk_eq (R := R) (show
    Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (w.map shiftLetter)) =
      Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (w'.map shiftLetter)) by
    rw [← shiftBraid_mk, h, shiftBraid_mk])
  have hl : ∀ i : Fin n, strandProbe R n (homologyCord R i.succ 0) = Matrix.single none (some i) 1 :=
    fun i => by simp [strandProbe, homologyLift_cord _ _ _ (Fin.succ_ne_zero i)]
  have hr : ∀ i : Fin n, strandProbe R n (homologyCord R 0 i.succ) = Matrix.single none (some i) 1 :=
    fun i => by simp [strandProbe, homologyLift_cord _ _ _ (Fin.succ_ne_zero i).symm]
  constructor <;> ext i j
  · have e' := (homologyBraidAction_extraStrand w i).1.symm.trans
      ((DFunLike.congr_fun e _).trans (homologyBraidAction_extraStrand w' i).1)
    simpa [strandProbe_shift, hl, probeScalar, Matrix.sum_apply, Matrix.single] using
      congrFun (congrFun (congrArg (strandProbe R n) e') none) (some j)
  · have e' := (homologyBraidAction_extraStrand w j).2.symm.trans
      ((DFunLike.congr_fun e _).trans (homologyBraidAction_extraStrand w' j).2)
    simpa [strandProbe_shift, hr, probeScalar, Matrix.sum_apply, Matrix.single] using
      congrFun (congrFun (congrArg (strandProbe R n) e') none) (some i)

/-- The matrix `A` with the meridians: `a i j` above the diagonal, `a i j * μ̃ j` below it and
`1 + μ̃ i` on it. -/
def homologyCordMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n) := fun i j =>
  if i = j then 1 + meridian R i
  else if i < j then homologyCord R i j else homologyCord R i j * meridian R j

/-- `φ (A) = Φ^L A Φ^R` with the meridians. -/
theorem homologyBraidAction_cordMatrix (w : List (Fin (n - 1) × Bool)) :
    (homologyCordMatrix R n).map (homologyBraidAction R n w) =
      homologyLeftMatrix R n w * homologyCordMatrix R n * homologyRightMatrix R n w := by
  induction w with
  | nil => simp [homologyBraidAction, homologyLeftMatrix, homologyRightMatrix]
  | cons g w ih =>
    suffices h : (homologyCordMatrix R n).map (homologyLetterAction R n g) =
        homologyLetterLeft R n g * homologyCordMatrix R n * homologyLetterRight R n g by
      rw [homologyBraidAction, AlgHom.coe_comp, ← Matrix.map_map, ih, Matrix.map_mul,
        Matrix.map_mul, h, homologyLeftMatrix, homologyRightMatrix]
      simp only [Matrix.mul_assoc]
    obtain ⟨k, b⟩ := g
    have f : letterFst k ≠ letterSnd k ∧ letterSnd k ≠ letterFst k ∧
        (letterFst k : Fin n) < letterSnd k ∧ ¬ (letterSnd k : Fin n) < letterFst k := by
      simp only [letterFst, letterSnd, Fin.ext_iff, Fin.lt_def, ne_eq]
      omega
    obtain ⟨f₁, f₂, f₃, f₄⟩ := f
    have hm : ∀ u v : Fin n, (meridian R u : HomologyCordAlgebra R n) * meridian R v =
        meridian R v * meridian R u := fun u v => congrArg Units.val (meridian_mul_comm u v)
    have side := strand_cases (k := letterFst k) (l := letterSnd k) rfl
    ext i j
    cases b <;>
      simp only [homologyLetterLeft, homologyLetterRight, Matrix.map_apply,
        mul_blockMatrix_apply f₁, blockMatrix_mul_apply f₁, homologyCordMatrix,
        homologyLetterAction] <;>
      rcases eq_or_ne i j with rfl | hij <;> (try by_cases hlt : i < j) <;>
      rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
      (try rcases side j with
        rfl | rfl | ⟨c₁, c₂, d₁, d₂, ⟨c₃, c₄, c₅, c₆⟩ | ⟨c₃, c₄, c₅, c₆⟩⟩) <;>
      first
        | contradiction
        | (simp [homologyLift_cord, homologyCrossingImage, homologyInverseCrossingImage, *,
            Equiv.swap_apply_of_ne_of_ne, mul_assoc, mul_add, add_mul, sub_mul] <;>
            (try noncomm_ring))

end KnotContact
