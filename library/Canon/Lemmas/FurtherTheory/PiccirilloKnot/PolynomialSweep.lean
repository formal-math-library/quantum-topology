/-
The Jones polynomial of a diagram from a sweep with polynomial coefficients.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.StateSweep
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Jones polynomial from a sweep over lists of coefficients

The sweep of `StateSweep.sweep` needs an inverse of `-x - x⁻¹`.  Here its states carry lists of
integer coefficients in `x`, an identification of two separate classes contributing `x` and one
inside a class `-(1 + x ^ 2)`, so that the kernel finds the polynomial itself.

## Main definitions and results

* `FurtherTheory.polySweep`: the sweep on lists of coefficients.
* `FurtherTheory.jones_mul_eq_of_polySweep`: the Jones polynomial times `T + T⁻¹` from it.
-/

namespace FurtherTheory

open StateSweep

/-- The sum of two lists of coefficients. -/
def addPoly : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: r, b :: s => (a + b) :: addPoly r s

/-- The value at `x` of a list of coefficients, the constant term first. -/
def evalPoly {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: r => (a : R) + x * evalPoly x r

/-- A list of coefficients times `-(1 + x ^ 2)`. -/
def mulCircle (a : List ℤ) : List ℤ := (addPoly a (0 :: 0 :: a)).map fun c => -c

/-- The coefficients after a list of identifications: `x` for one that joins two classes and
`-(1 + x ^ 2)` for one inside a class. -/
def mergePoly : (ℕ → ℕ) → List (ℕ × ℕ) → List ℤ → List ℤ
  | _, [], a => a
  | L, p :: r, a =>
    mergePoly (merge L p.1 p.2) r (if L p.1 = L p.2 then mulCircle a else 0 :: a)

/-- A list of coefficients added at a key. -/
def insertPoly (k : List ℕ) (a : List ℤ) : List (List ℕ × List ℤ) → List (List ℕ × List ℤ)
  | [] => [(k, a)]
  | e :: r => if e.1 = k then (k, addPoly e.2 a) :: r else e :: insertPoly k a r

/-- One step on one partial state. -/
def pushPoly (P : List ℕ) (s : Step) (acc : List (List ℕ × List ℤ)) (e : List ℕ × List ℤ) :
    List (List ℕ × List ℤ) :=
  insertPoly (key s.2.2 (mergeAll (1 : ℤ) (ofKey P e.1) s.2.1).2)
    (0 :: mergePoly (ofKey P e.1) s.2.1 e.2)
    (insertPoly (key s.2.2 (mergeAll (1 : ℤ) (ofKey P e.1) s.1).2)
      (mergePoly (ofKey P e.1) s.1 e.2) acc)

/-- The sweep on lists of coefficients. -/
def polySweep : List ℕ → List (List ℕ × List ℤ) → List Step → List ℤ
  | _, st, [] => (st.map Prod.snd).foldr addPoly []
  | P, st, s :: r => polySweep s.2.2 (st.foldl (pushPoly P s) []) r

variable {R : Type*} [CommRing R] {x d e : R}

/-- Evaluation respects sums. -/
theorem evalPoly_addPoly (x : R) :
    ∀ a b, evalPoly x (addPoly a b) = evalPoly x a + evalPoly x b
  | [], b => by simp [addPoly, evalPoly]
  | _ :: _, [] => by simp [addPoly, evalPoly]
  | a :: r, b :: s => by
    simp only [addPoly, evalPoly, Int.cast_add, evalPoly_addPoly x r s]
    ring

/-- Evaluation respects the multiplication by `-(1 + x ^ 2)`. -/
theorem evalPoly_mulCircle (x : R) (a : List ℤ) :
    evalPoly x (mulCircle a) = -(1 + x ^ 2) * evalPoly x a := by
  have hneg : ∀ b : List ℤ, evalPoly x (b.map fun c => -c) = -evalPoly x b := by
    intro b
    induction b with
    | nil => simp [evalPoly]
    | cons c r ih =>
      simp only [List.map_cons, evalPoly, ih, Int.cast_neg]
      ring
  rw [mulCircle, hneg, evalPoly_addPoly]
  simp only [evalPoly, Int.cast_zero, zero_add]
  ring

/-- The labelling after a list of identifications does not depend on the factor. -/
theorem mergeAll_snd {S : Type*} [CommRing S] (c : S) :
    ∀ (L : ℕ → ℕ) ps, (mergeAll d L ps).2 = (mergeAll c L ps).2
  | _, [] => rfl
  | L, p :: r => mergeAll_snd c (merge L p.1 p.2) r

/-- The coefficients after identifications are those of the sweep times powers of `e`. -/
theorem evalPoly_mergePoly (he : e = -(1 + x ^ 2)) (hde : d * e = x) :
    ∀ (L : ℕ → ℕ) ps a, evalPoly x (mergePoly L ps a) =
      evalPoly x a * (mergeAll d L ps).1 * e ^ ps.length
  | _, [], a => by simp [mergePoly, mergeAll]
  | L, p :: r, a => by
    rw [mergePoly, evalPoly_mergePoly he hde, mergeAll, List.length_cons, pow_succ]
    by_cases h : L p.1 = L p.2
    · rw [if_pos h, if_pos h, evalPoly_mulCircle, ← he]
      ring
    · rw [if_neg h, if_neg h]
      simp only [evalPoly, Int.cast_zero, zero_add]
      rw [← hde]
      ring

/-- The states with polynomial coefficients are those of the sweep times `e ^ k`. -/
def Carries (x e : R) (k : ℕ) (st' : List (List ℕ × List ℤ)) (st : List (List ℕ × R)) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ evalPoly x a.2 = b.2 * e ^ k) st' st

/-- An insertion keeps the relation. -/
theorem Carries.insert {k : ℕ} {st' : List (List ℕ × List ℤ)} {st : List (List ℕ × R)}
    (h : Carries x e k st' st) {key : List ℕ} {a' : List ℤ} {a : R}
    (ha : evalPoly x a' = a * e ^ k) :
    Carries x e k (insertPoly key a' st') (insertKey key a st) := by
  induction h with
  | nil => exact List.Forall₂.cons ⟨rfl, ha⟩ List.Forall₂.nil
  | @cons f g r' r hfg hr ih =>
    rw [insertPoly, insertKey, hfg.1]
    split_ifs with hk
    · refine List.Forall₂.cons ⟨rfl, ?_⟩ hr
      rw [evalPoly_addPoly, hfg.2, ha]
      ring
    · exact List.Forall₂.cons hfg ih

/-- The steps identify two pairs of labels in each smoothing. -/
def twoPairs (steps : List Step) : Bool :=
  steps.all fun s => s.1.length == 2 && s.2.1.length == 2

/-- **The two sweeps agree.** -/
theorem evalPoly_polySweep (he : e = -(1 + x ^ 2)) (hde : d * e = x) :
    ∀ (steps : List Step), twoPairs steps = true → ∀ (P : List ℕ) (k : ℕ) st' st,
      Carries x e k st' st → evalPoly x (polySweep P st' steps) =
        sweep x d P st steps * e ^ (k + 2 * steps.length)
  | [], _, P, k, st', st, h => by
    rw [polySweep, sweep]
    induction h with
    | nil => simp [evalPoly]
    | @cons f g r' r hfg hr ih =>
      rw [List.map_cons, List.map_cons, List.foldr_cons, evalPoly_addPoly, ih, List.sum_cons,
        hfg.2]
      simp
      ring
  | s :: r, hs, P, k, st', st, h => by
    simp only [twoPairs, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    rw [polySweep, sweep, List.length_cons, show k + 2 * (r.length + 1) = k + 2 + 2 * r.length by
      ring]
    refine evalPoly_polySweep he hde r hs.2 _ _ _ _ ?_
    have key : ∀ (acc' : List (List ℕ × List ℤ)) (acc : List (List ℕ × R)),
        Carries x e (k + 2) acc' acc →
        Carries x e (k + 2) (st'.foldl (pushPoly P s) acc') (st.foldl (push x d P s) acc) := by
      induction h with
      | nil => exact fun _ _ ha => ha
      | @cons f g r' r hfg hr ih =>
        intro acc' acc ha
        refine ih _ _ ?_
        rw [pushPoly, push, hfg.1, ← mergeAll_snd (d := d) (1 : ℤ) (ofKey P g.1) s.1,
          ← mergeAll_snd (d := d) (1 : ℤ) (ofKey P g.1) s.2.1]
        refine (ha.insert ?_).insert ?_
        · rw [evalPoly_mergePoly he hde, hs.1.1, hfg.2]
          ring
        · simp only [evalPoly, Int.cast_zero, zero_add]
          rw [evalPoly_mergePoly he hde, hs.1.2, hfg.2]
          ring
    exact key [] [] List.Forall₂.nil

/-- The list of coefficients of a sum of monomials, given by exponent and coefficient. -/
def sparsePoly (l : List (ℕ × ℤ)) : List ℤ :=
  (l.map fun p => List.replicate p.1 0 ++ [p.2]).foldr addPoly []

/-- Evaluation of a sum of monomials. -/
theorem evalPoly_sparsePoly (x : R) (l : List (ℕ × ℤ)) :
    evalPoly x (sparsePoly l) = (l.map fun p => (p.2 : R) * x ^ p.1).sum := by
  have hmono : ∀ (n : ℕ) (c : ℤ), evalPoly x (List.replicate n 0 ++ [c]) = (c : R) * x ^ n := by
    intro n c
    induction n with
    | zero => simp [evalPoly]
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, evalPoly, ih, Int.cast_zero, zero_add]
      ring
  induction l with
  | nil => rfl
  | cons p r ih =>
    simp only [sparsePoly, List.map_cons, List.foldr_cons, List.sum_cons, evalPoly_addPoly, hmono]
    rw [← sparsePoly, ih]

open Diagram LaurentPolynomial in
/-- **The Jones polynomial times `-(T + T⁻¹)` from a sweep on lists of coefficients.** -/
theorem jones_mul_eq_of_polySweep (D : PD) (o : D.Orientation) (cs : List D.Crossing)
    (steps : List Step) (hnd : cs.Nodup) (hall : ∀ c, c ∈ cs) (hn : 0 < D.numCrossings)
    (hloops : D.loops = 0)
    (hE : (Finset.univ.image D.sweepEdgeLabel).card = 2 * steps.length)
    (hsteps : cs.map (fun c => (labelPairs D.sweepEdgeLabel (D.smoothPairs c false),
      labelPairs D.sweepEdgeLabel (D.smoothPairs c true))) = steps.map fun s => (s.1, s.2.1))
    (hkeeps : keeps [] steps = true) (htwo : twoPairs steps = true)
    {P : List ℤ} (hP : polySweep [] [([], [1])] steps = P) :
    LinkPoly.jones D o * -(T 1 + T (-1)) * T (2 * steps.length : ℕ) =
      (-1) ^ D.numCrossings * T 1 ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        T (-1) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          evalPoly (T 1) P := by
  let f : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let u : (ℤ[T;T⁻¹])ˣ := (isUnit_T 1).unit
  have hu : ((u⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [IsUnit.unit_spec, ← T_add]
      simp)
  have hT : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    simp at h2
  let x : (FractionRing ℤ[T;T⁻¹])ˣ := Units.map (f : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) u
  have hx : (x : FractionRing ℤ[T;T⁻¹]) = f (T 1) := rfl
  have hx' : ((x⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) = f (T (-1)) :=
    congrArg f hu
  set δ := -(x : FractionRing ℤ[T;T⁻¹]) - ((x⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : _) with hδdef
  have hδ : δ = f (-(T 1 + T (-1))) := by
    rw [hδdef, hx, hx', map_neg, map_add]
    ring
  have hδ0 : δ ≠ 0 := by
    rw [hδ]
    exact (map_ne_zero_iff f hf).2 (neg_ne_zero.2 hT)
  have he : (x : FractionRing ℤ[T;T⁻¹]) * δ = -(1 + (x : FractionRing ℤ[T;T⁻¹]) ^ 2) := by
    rw [hδdef, mul_sub, Units.mul_inv]
    ring
  have hde : δ⁻¹ * ((x : FractionRing ℤ[T;T⁻¹]) * δ) = x := by
    field_simp
  have heval := evalPoly_polySweep he hde steps htwo [] 0 [([], [1])] [([], 1)]
    (List.Forall₂.cons ⟨rfl, by simp [evalPoly]⟩ List.Forall₂.nil)
  rw [hP, zero_add, mul_pow] at heval
  have hj := LinkPoly.jonesAt_eq_of_sweep x D o δ⁻¹ cs steps (2 * steps.length)
    (mul_inv_cancel₀ hδ0) hnd hall hn hE hsteps hkeeps
  rw [hloops, add_zero, ← hδdef] at hj
  have hcast : ∀ l : List ℤ, f (evalPoly (T 1) l) = evalPoly (x : FractionRing ℤ[T;T⁻¹]) l := by
    intro l
    induction l with
    | nil => simp [evalPoly]
    | cons c r ih => simp only [evalPoly, map_add, map_mul, map_intCast, ih, ← hx]
  apply hf
  simp only [map_mul, map_pow, map_neg, map_one]
  have hjm : f (LinkPoly.jones D o) = LinkPoly.jonesAt x D o := LinkPoly.map_jonesAt f u D o
  rw [hjm, hcast, ← hx, ← hx', hj, heval,
    show f (T ((2 * steps.length : ℕ) : ℤ)) = (x : FractionRing ℤ[T;T⁻¹]) ^ (2 * steps.length) by
      rw [hx, ← map_pow, T_pow]; simp,
    ← map_neg, ← hδ]
  field_simp

end FurtherTheory
