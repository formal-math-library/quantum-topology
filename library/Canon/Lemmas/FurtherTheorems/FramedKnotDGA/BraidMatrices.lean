/-
The matrices of the framed knot DGA by the action of a braid on the cords to one more strand.
-/
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.KnotContact.AddStrand
import Canon.FurtherTheorems.FramedKnotDGA
import Mathlib.Algebra.DualNumber

/-!
# The matrices `Φ^L` and `Φ^R` of a braid by their defining relations

Ng defines the matrices `Φ^L` and `Φ^R` of a braid by the action of the braid on the cords to and
from one more strand, which the braid leaves alone. The matrices computed along a braid word are the
only ones with his defining relations.

## Main definitions

* `FurtherTheorems.FramedKnotDGA.framedRepresentation R n`: the action of the braid group on the cords.

## Main results

* `FurtherTheorems.FramedKnotDGA.framedRepresentation_σ`: its values at the generators.
* `FurtherTheorems.FramedKnotDGA.ngLeftMatrix_eq_iff`: the defining relation of `Φ^L`.
* `FurtherTheorems.FramedKnotDGA.ngRightMatrix_eq_iff`: the defining relation of `Φ^R`.
-/

noncomputable section

namespace FurtherTheorems.FramedKnotDGA

open KnotContact Braid

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The action on the cords of a generator that crosses the strands `p` and `q`. -/
private def crossing (p q : Fin n) : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n) :=
  FreeAlgebra.lift R fun c => ngCrossingImage R p q c.1.1 c.1.2

private theorem crossing_cord (p q i j : Fin n) :
    crossing R p q (cord R i j) = if i = j then 0 else ngCrossingImage R p q i j := by
  by_cases h : i = j <;> simp [crossing, cord, h]

private theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : CordAlgebra R (Fin n) →ₐ[R] A}
    (h : ∀ i j, i ≠ j → f (cord R i j) = g (cord R i j)) : f = g :=
  FreeAlgebra.hom_ext (funext fun p => by simpa [cord, p.2] using h _ _ p.2)

private theorem crossing_comp {p q : Fin n} (h : p ≠ q) :
    (crossing R p q).comp (crossing R q p) = AlgHom.id R (CordAlgebra R (Fin n)) := by
  refine hom_ext fun i j hij => ?_
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;>
    by_cases hjq : j = q <;> simp_all [crossing_cord, ngCrossingImage, h.symm, eq_comm]

private theorem crossing_braid {p q q' r : Fin n} (e : q = q') (h : p ≠ q) (h' : q' ≠ r)
    (h'' : p ≠ r) :
    ((crossing R p q).comp (crossing R q' r)).comp (crossing R p q) =
      ((crossing R q' r).comp (crossing R p q)).comp (crossing R q' r) := by
  subst e
  refine hom_ext fun i j hij => ?_
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hir : i = r <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hjr : j = r <;>
    simp_all [crossing_cord, ngCrossingImage, h.symm, h'.symm, h''.symm, eq_comm] <;>
    noncomm_ring

private theorem crossing_comm {p q r s : Fin n} (h : p ≠ q) (h' : r ≠ s) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    (crossing R p q).comp (crossing R r s) = (crossing R r s).comp (crossing R p q) := by
  refine hom_ext fun i j hij => ?_
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hir : i = r <;>
    by_cases his : i = s <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
    by_cases hjr : j = r <;> by_cases hjs : j = s <;>
    simp_all [crossing_cord, ngCrossingImage, h.symm, h'.symm, hpr.symm, hps.symm, hqr.symm,
      hqs.symm, eq_comm] <;>
    noncomm_ring

private theorem letter_ne (k : Fin (n - 1)) : (letterFst k : Fin n) ≠ letterSnd k := by
  simp [letterFst, letterSnd, Fin.ext_iff]

variable (R n) in
/-- Ng's representation `φ`, in the signs of his framed knot DGA: a homomorphism from the braid
group on `n` strands to the automorphisms of the algebra of cords. -/
def framedRepresentation : BraidGroup n →* (CordAlgebra R (Fin n) ≃ₐ[R] CordAlgebra R (Fin n)) :=
  BraidGroup.lift
    (fun k => .ofAlgHom (ngLetterAction R n (k, true)) (ngLetterAction R n (k, false))
      (crossing_comp (letter_ne k)) (crossing_comp (letter_ne k).symm))
    (fun i j h => AlgEquiv.ext fun x => DFunLike.congr_fun
      (crossing_comm (letter_ne i) (letter_ne j) (by simp [letterFst, Fin.ext_iff]; omega)
        (by simp [letterFst, letterSnd, Fin.ext_iff]; omega)
        (by simp [letterFst, letterSnd, Fin.ext_iff]; omega)
        (by simp [letterSnd, Fin.ext_iff]; omega)) x)
    (fun i j h => AlgEquiv.ext fun x => DFunLike.congr_fun
      (crossing_braid (Fin.ext h) (letter_ne i) (letter_ne j)
        (by simp [letterFst, letterSnd, Fin.ext_iff]; omega)) x)

/-- The values of the representation at the generator `σ k`, which crosses the strands `p = k` and
`q = k + 1`. -/
theorem framedRepresentation_σ (k : Fin (n - 1)) :
    let f := framedRepresentation R n (.σ k)
    let a := cord R (ι := Fin n)
    let p := letterFst k
    let q := letterSnd k
    f (a p q) = a q p ∧ f (a q p) = a p q ∧ ∀ i, i ≠ p → i ≠ q →
      f (a p i) = -a q i - a q p * a p i ∧ f (a i p) = -a i q - a i p * a p q ∧
      f (a q i) = a p i ∧ f (a i q) = a i p ∧ ∀ j, j ≠ p → j ≠ q → f (a i j) = a i j := by
  intro f a p q
  have h : ∀ i j, f (a i j) = if i = j then 0 else ngCrossingImage R p q i j := fun i j => by
    simp only [f, framedRepresentation, BraidGroup.lift_σ]
    exact crossing_cord p q i j
  have hpq : p ≠ q := letter_ne k
  refine ⟨by simp [h, ngCrossingImage, hpq, a], by simp [h, ngCrossingImage, hpq.symm, a],
    fun i hp hq => ⟨?_, ?_, ?_, ?_, fun j hp' hq' => ?_⟩⟩
  · simp [h, ngCrossingImage, hpq, hp, hq, hp.symm, a]
  · simp [h, ngCrossingImage, hpq, hp, hq, a]
  · simp [h, ngCrossingImage, hpq.symm, hp, hq, hq.symm, a]
  · simp [h, ngCrossingImage, hpq.symm, hp, hq, a]
  · rw [h, ngCrossingImage]
    by_cases hij : i = j <;> simp [hp, hq, hp', hq', hij, a, cord]

private theorem framedRepresentation_letter (g : Fin (n - 1) × Bool) (x : CordAlgebra R (Fin n)) :
    framedRepresentation R n (.mk n (.mk [g])) x = ngLetterAction R n g x := by
  obtain ⟨k, _ | _⟩ := g
  · have h : (FreeGroup.mk [(k, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of k)⁻¹ := rfl
    rw [h, map_inv, map_inv, BraidGroup.mk_of, framedRepresentation, BraidGroup.lift_σ]
    rfl
  · have h : (FreeGroup.mk [(k, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of k := rfl
    rw [h, BraidGroup.mk_of, framedRepresentation, BraidGroup.lift_σ]
    rfl

private theorem inclSucc_letter (k : Fin (n - 1)) (b : Bool) :
    BraidGroup.inclSucc n (.mk n (.mk [(k, b)])) = .mk (n + 1) (.mk [(⟨k, by omega⟩, b)]) := by
  cases b
  · have h (m : ℕ) (k : Fin (m - 1)) :
        (FreeGroup.mk [(k, false)] : FreeGroup (Fin (m - 1))) = (FreeGroup.of k)⁻¹ := rfl
    rw [h, h, map_inv, map_inv, map_inv, BraidGroup.mk_of, BraidGroup.mk_of, BraidGroup.inclSucc_σ]
  · exact BraidGroup.inclSucc_σ n k

private theorem cordEmb_cord (i j : Fin n) :
    cordEmb (cord R i j) = cord R i.castSucc j.castSucc := by
  by_cases h : i = j <;> simp [cord, h]

private theorem cordEmb_ngCrossingImage (p q i j : Fin n) : cordEmb (ngCrossingImage R p q i j) =
    ngCrossingImage R p.castSucc q.castSucc i.castSucc j.castSucc := by
  simp only [ngCrossingImage, Fin.castSucc_inj]
  split_ifs <;> simp [cordEmb_cord]

private theorem sum_blockMatrix {S T : Type*} [Ring S] [Ring T] (F : S →+* T) {p q : Fin n}
    (h : p ≠ q) (x y z w : S) (v : Fin n → T) (i : Fin n) :
    (∑ j, F (blockMatrix p q x y z w i j) * v j =
      if i = p then F x * v p + F y * v q else if i = q then F z * v p + F w * v q else v i) ∧
    ∑ j, v j * F (blockMatrix p q x y z w j i) =
      if i = p then v p * F x + v q * F z else if i = q then v p * F y + v q * F w else v i := by
  by_cases hp : i = p
  · subst hp
    constructor <;> rw [Fintype.sum_eq_add _ _ h] <;>
      simp +contextual [blockMatrix, h, h.symm, eq_comm]
  by_cases hq : i = q
  · subst hq
    constructor <;> rw [Fintype.sum_eq_add _ _ h] <;>
      simp +contextual [blockMatrix, h, h.symm, eq_comm]
  constructor <;> rw [Fintype.sum_eq_single i] <;> simp +contextual [blockMatrix, hp, hq, eq_comm]

private theorem crossing_last {p q : Fin n} (h : p ≠ q) (i : Fin n) :
    crossing R p.castSucc q.castSucc (cord R i.castSucc (.last n)) =
        (if i = p then -cord R q.castSucc (.last n) -
          cord R q.castSucc p.castSucc * cord R p.castSucc (.last n)
        else if i = q then cord R p.castSucc (.last n) else cord R i.castSucc (.last n)) ∧
      crossing R p.castSucc q.castSucc (cord R (.last n) i.castSucc) =
        if i = p then -cord R (.last n) q.castSucc -
          cord R (.last n) p.castSucc * cord R p.castSucc q.castSucc
        else if i = q then cord R (.last n) p.castSucc else cord R (.last n) i.castSucc := by
  have hl (i : Fin n) : i.castSucc ≠ .last n := (Fin.castSucc_lt_last i).ne
  rw [crossing_cord, crossing_cord, if_neg (hl i), if_neg (hl i).symm]
  simp only [ngCrossingImage, Fin.castSucc_inj, (hl p).symm, (hl q).symm, if_false, and_false,
    false_and]
  constructor <;> by_cases hp : i = p <;> by_cases hq : i = q <;> simp_all

/-- A letter acts on the cords between the old strands as before, and on those to and from the new
one through its matrices. -/
private theorem inclSucc_letter_apply (g : Fin (n - 1) × Bool) :
    let f := framedRepresentation R (n + 1) (.inclSucc n (.mk n (.mk [g])))
    (∀ x, f (cordEmb x) = cordEmb (ngLetterAction R n g x)) ∧ ∀ i : Fin n,
      f (cord R i.castSucc (.last n)) =
          ∑ j, cordEmb (ngLetterLeft R n g i j) * cord R j.castSucc (.last n) ∧
        f (cord R (.last n) i.castSucc) =
          ∑ j, cord R (.last n) j.castSucc * cordEmb (ngLetterRight R n g j i) := by
  obtain ⟨k, b⟩ := g
  intro f
  have hf : ∀ x, f x = ngLetterAction R (n + 1) (⟨k, by omega⟩, b) x := fun x => by
    simp only [f, inclSucc_letter, framedRepresentation_letter]
  have h₂ (p q : Fin n) (x : CordAlgebra R (Fin n)) :
      crossing R p.castSucc q.castSucc (cordEmb x) = cordEmb (crossing R p q x) :=
    DFunLike.congr_fun (f := (crossing R p.castSucc q.castSucc).comp cordEmb)
      (g := cordEmb.comp (crossing R p q)) (hom_ext fun i j hij => by
        simp [crossing_cord, cordEmb_cord, hij, cordEmb_ngCrossingImage]) x
  have h := letter_ne k
  have s := sum_blockMatrix (cordEmb (R := R) (n := n)).toRingHom h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at s
  cases b
  · refine ⟨fun x => (hf _).trans (h₂ (letterSnd k) (letterFst k) x), fun i => ?_⟩
    rw [hf, hf, ngLetterLeft, ngLetterRight, (s _ _ _ _ _ _).1, (s _ _ _ _ _ _).2]
    refine ⟨(crossing_last h.symm i).1.trans ?_, (crossing_last h.symm i).2.trans ?_⟩ <;>
      by_cases hp : i = letterFst k <;> by_cases hq : i = letterSnd k <;>
      simp_all [cordEmb_cord] <;> noncomm_ring
  · refine ⟨fun x => (hf _).trans (h₂ (letterFst k) (letterSnd k) x), fun i => ?_⟩
    rw [hf, hf, ngLetterLeft, ngLetterRight, (s _ _ _ _ _ _).1, (s _ _ _ _ _ _).2]
    refine ⟨(crossing_last h i).1.trans ?_, (crossing_last h i).2.trans ?_⟩ <;>
      by_cases hp : i = letterFst k <;> by_cases hq : i = letterSnd k <;>
      simp_all [cordEmb_cord] <;> noncomm_ring

private theorem framedRepresentation_inclSucc (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    let f := framedRepresentation R (n + 1) (.inclSucc n (.mk n (.mk w)))
    f (cord R i.castSucc (.last n)) =
        ∑ j, cordEmb (ngLeftMatrix R n w i j) * cord R j.castSucc (.last n) ∧
      f (cord R (.last n) i.castSucc) =
        ∑ j, cord R (.last n) j.castSucc * cordEmb (ngRightMatrix R n w j i) := by
  induction w generalizing i with
  | nil =>
    have h : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    simp [h, ngLeftMatrix, ngRightMatrix, Matrix.one_apply, apply_ite (cordEmb (R := R) (n := n))]
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := inclSucc_letter_apply (R := R) g
    have h : (FreeGroup.mk (g :: w) : FreeGroup (Fin (n - 1))) = .mk [g] * .mk w := rfl
    simp only [h, map_mul, AlgEquiv.mul_apply, (ih _).1, (ih _).2, map_sum, h₁, h₂, ngLeftMatrix,
      ngRightMatrix, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact ⟨Finset.sum_comm, Finset.sum_comm⟩

/-- A coefficient of a combination of the cords to or from one more strand: an algebra map to the
dual numbers that keeps the old cords and sends the two cords between the strand `i` and the new one
to `ε`, and those between other strands and the new one to `0`. -/
private theorem exists_coefficient (i : Fin n) :
    ∃ F : CordAlgebra R (Fin (n + 1)) →ₐ[R] DualNumber (CordAlgebra R (Fin n)),
      (∀ x, F (cordEmb x) = .inl x) ∧ ∀ j : Fin n,
        F (cord R j.castSucc (.last n)) = (if j = i then .eps else 0) ∧
          F (cord R (.last n) j.castSucc) = if j = i then .eps else 0 := by
  have hl (i : Fin n) : i.castSucc ≠ .last n := (Fin.castSucc_lt_last i).ne
  let F : CordAlgebra R (Fin (n + 1)) →ₐ[R] DualNumber (CordAlgebra R (Fin n)) :=
    FreeAlgebra.lift R fun p => Fin.lastCases
      (Fin.lastCases 0 (fun j => if j = i then .eps else 0) p.1.2)
      (fun j => Fin.lastCases (if j = i then .eps else 0) (fun l => .inl (cord R j l)) p.1.2) p.1.1
  refine ⟨F, fun x => DFunLike.congr_fun (f := F.comp cordEmb)
    (g := TrivSqZeroExt.inlAlgHom R _ _) (hom_ext fun j l h => ?_) x, fun j => ⟨?_, ?_⟩⟩
  · simp [F, cord, h]
  · simp [F, cord, hl]
  · simp [F, cord, (hl j).symm]

/-- **The defining relation of `Φ^L`**: the matrix of a braid word is the only one that gives the
action of the braid on the cords to one more strand, which the braid leaves alone. -/
theorem ngLeftMatrix_eq_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
    ngLeftMatrix R n w = M ↔ ∀ i : Fin n,
      framedRepresentation R (n + 1) (.inclSucc n (.mk n (.mk w))) (cord R i.castSucc (.last n)) =
        ∑ j, cordEmb (M i j) * cord R j.castSucc (.last n) := by
  refine ⟨fun h i => h ▸ (framedRepresentation_inclSucc w i).1, fun h => Matrix.ext fun i j => ?_⟩
  obtain ⟨F, hF, h'⟩ := exists_coefficient (R := R) j
  have e := congrArg (fun x => (F x).snd) ((framedRepresentation_inclSucc w i).1.symm.trans (h i))
  simpa [hF, h'] using e

/-- **The defining relation of `Φ^R`**: the matrix of a braid word is the only one that gives the
action of the braid on the cords from one more strand, which the braid leaves alone. -/
theorem ngRightMatrix_eq_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
    ngRightMatrix R n w = M ↔ ∀ j : Fin n,
      framedRepresentation R (n + 1) (.inclSucc n (.mk n (.mk w))) (cord R (.last n) j.castSucc) =
        ∑ i, cord R (.last n) i.castSucc * cordEmb (M i j) := by
  refine ⟨fun h i => h ▸ (framedRepresentation_inclSucc w i).2, fun h => Matrix.ext fun i j => ?_⟩
  obtain ⟨F, hF, h'⟩ := exists_coefficient (R := R) i
  have e := congrArg (fun x => (F x).snd) ((framedRepresentation_inclSucc w j).2.symm.trans (h j))
  simpa [hF, h'] using e

end FurtherTheorems.FramedKnotDGA
