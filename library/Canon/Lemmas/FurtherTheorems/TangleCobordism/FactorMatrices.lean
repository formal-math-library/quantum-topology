import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.ReplaceGen
import Canon.Lemmas.FurtherTheorems.TangleCobordism.FactorChanges
import Canon.Lemmas.FurtherTheorems.TangleCobordism.LocalDuality

/-!
# The complex of a marked diagram by changes of one choice
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheorems.TangleCobordism

section link

open KhovanovRozansky LinkMarking

/-- The parity and the cohomological degree of a basis element of a factor, modulo two. -/
def bidegree (n : ℕ) (k : Bool ⊕ (Unit ⊕ Unit)) (a : FactorGen n k) : ZMod 2 × ZMod 2 :=
  (genParity n k a, genHeight n k a)

/-- The order of the factors by their places. -/
def placeOrder {P : Type} {N : ℕ} (e : P ≃ Fin N) (s r : P) : ZMod 2 :=
  if e s < e r then 1 else 0

theorem isOrder_placeOrder {P : Type} {N : ℕ} (e : P ≃ Fin N) : IsOrder (placeOrder e) where
  self r := if_neg (lt_irrefl _)
  add r s h := by
    rcases lt_trichotomy (e r) (e s) with h' | h' | h'
    · rw [placeOrder, placeOrder, if_pos h', if_neg h'.not_gt, add_zero]
    · exact absurd (e.injective h') h
    · rw [placeOrder, placeOrder, if_pos h', if_neg h'.not_gt, zero_add]

theorem paritySign_intCast (z : ℤ) : paritySign (z : ZMod 2) = z.negOnePow := by
  rcases Int.even_or_odd z with h | h
  · rw [Int.negOnePow_even z h, (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).2 h.two_dvd]
    rfl
  · rw [Int.negOnePow_odd z h, (ZMod.intCast_eq_one_iff_odd).2 h]
    rfl

theorem genFinset_eq_univ (n : ℕ) (k : Bool ⊕ (Unit ⊕ Unit)) : genFinset n k = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun g => mem_genFinset n g

theorem fst_sum_placeOrder (n : ℕ) {P : Type} [Fintype P] {N : ℕ} (e : P ≃ Fin N)
    {k : P → Bool ⊕ (Unit ⊕ Unit)} (γ : ∀ r, FactorGen n (k r)) (r : P) :
    (∑ s, placeOrder e s r • bidegree n (k s) (γ s)).1 =
      ∑ s, if e s < e r then genParity n (k s) (γ s) else 0 := by
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [placeOrder]
  split_ifs
  · rw [one_smul]; rfl
  · rw [zero_smul]; rfl

theorem snd_sum_placeOrder (n : ℕ) {P : Type} [Fintype P] {N : ℕ} (e : P ≃ Fin N)
    {k : P → Bool ⊕ (Unit ⊕ Unit)} (γ : ∀ r, FactorGen n (k r)) (r : P) :
    (∑ s, placeOrder e s r • bidegree n (k s) (γ s)).2 =
      ((∑ s, if e s < e r then genHeight n (k s) (γ s) else 0 : ℤ) : ZMod 2) := by
  rw [Prod.snd_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [placeOrder]
  split_ifs
  · rw [one_smul]; rfl
  · rw [zero_smul, Int.cast_zero]; rfl

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

theorem factorDifferential_eq_changeOne (v : m.Chain n) :
    ⇑(m.factorDifferential n v) =
      changeOne (passingSign (placeOrder m.positionEquiv) (fun r => bidegree n (m.kind r)) (1, 0))
        (m.dEntry n) ⇑v := by
  funext γ
  rw [m.factorDifferential_apply, changeOne_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg₂ (· • ·) (congrArg paritySign ?_) ?_
  · rw [koszul, fst_sum_placeOrder]
    simp only [one_mul, zero_mul, add_zero]
  · rw [genFinset_eq_univ]
    exact Finset.sum_congr rfl fun h _ => by congr!

theorem edgeDifferential_eq_changeOne (v : m.Chain n) :
    ⇑(m.edgeDifferential n v) =
      changeOne (passingSign (placeOrder m.positionEquiv) (fun r => bidegree n (m.kind r)) (0, 1))
        (m.eEntry n) ⇑v := by
  funext γ
  rw [m.edgeDifferential_apply, changeOne_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg₂ (· • ·) ?_ ?_
  · rw [← paritySign_intCast]
    refine congrArg paritySign ?_
    rw [koszul, snd_sum_placeOrder]
    simp only [one_mul, zero_mul, zero_add]
  · rw [genFinset_eq_univ]
    exact Finset.sum_congr rfl fun h _ => by congr!

theorem replaceGen_eq_changeOne (r : m.Position) (a b : FactorGen n (m.kind r)) (v : m.Chain n) :
    ⇑(m.replaceGen n r a b v) =
      changeOne (passingSign (placeOrder m.positionEquiv) (fun r => bidegree n (m.kind r))
          (bidegree n (m.kind r) a + bidegree n (m.kind r) b))
        (unitMatrix (A := MvPolynomial m.MarkVar ℚ) r a b) ⇑v := by
  funext γ
  rw [m.replaceGen_apply, changeOne_unitMatrix]
  by_cases h : γ r = b
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h]
  refine congrArg₂ (· • ·) ?_ (by congr!)
  rw [passSign, passingSign, koszul, fst_sum_placeOrder, snd_sum_placeOrder,
    KhovanovRozansky.DiscMatching.paritySign_add, ← paritySign_intCast]
  refine congrArg₂ (· * ·) rfl (congrArg paritySign ?_)
  have h₁ : ∀ x y : ZMod 2, x - y = y + x := by decide
  rw [Int.cast_mul, Int.cast_sub, h₁]
  rfl

end link

section values

open KhovanovRozansky LinkMarking MvPolynomial

/-- The four elements of a ring at which the matrices of a factor are taken, for the list of the
marks at its ends. -/
def endValues {V : Type} : List V → Fin 4 → MvPolynomial V ℚ
  | [x₁, x₂, x₃, x₄] => ![X x₁, X x₂, X x₃, X x₄]
  | [x, y] => ![X y, 0, 0, X x]
  | _ => 0

theorem endValues_map {V W : Type} (f : V → W) : ∀ l : List V,
    endValues (l.map f) = fun i => rename f (endValues l i)
  | [] => funext fun i => (map_zero (rename f)).symm
  | [_] => funext fun i => (map_zero (rename f)).symm
  | [_, _] => funext fun i => by fin_cases i <;> simp [endValues]
  | [_, _, _] => funext fun i => (map_zero (rename f)).symm
  | [_, _, _, _] => funext fun i => by fin_cases i <;> simp [endValues]
  | _ :: _ :: _ :: _ :: _ :: _ => funext fun i => (map_zero (rename f)).symm

theorem endValues_reverse {V : Type} : ∀ l : List V, endValues l.reverse = endValues l ∘ Fin.rev
  | [] => rfl
  | [_] => rfl
  | [_, _] => funext fun i => by fin_cases i <;> rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => funext fun i => by fin_cases i <;> rfl
  | a :: b :: c :: d :: e :: l => by
    have h : ∀ l : List V, 5 ≤ l.length → endValues l = 0
      | _ :: _ :: _ :: _ :: _ :: _, _ => rfl
    rw [h _ (by simp), h _ (by simp)]
    rfl

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

theorem dEntry_eq_factorMatrix : ∀ r : m.Position,
    m.dEntry n r = factorMatrix n (m.kind r) (endValues (m.ends r))
  | .inl c => by
    funext h g
    obtain ⟨b, g⟩ := g
    cases b <;> rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem eEntry_eq_edgeMatrix : ∀ r : m.Position,
    m.eEntry n r = edgeMatrix n (m.kind r) (endValues (m.ends r))
  | .inl c => by
    funext h g
    obtain ⟨b, g⟩ := g
    cases b <;> rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem factorMatrix_cast {A : Type} [CommRing A] {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k')
    (y : Fin 4 → A) (a h : FactorGen n k') :
    factorMatrix n k y ((Equiv.cast (congrArg (FactorGen n) e)).symm a)
        ((Equiv.cast (congrArg (FactorGen n) e)).symm h) = factorMatrix n k' y a h := by
  subst e
  rfl

theorem edgeMatrix_cast {A : Type} [CommRing A] {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k')
    (y : Fin 4 → A) (a h : FactorGen n k') :
    edgeMatrix n k y ((Equiv.cast (congrArg (FactorGen n) e)).symm a)
        ((Equiv.cast (congrArg (FactorGen n) e)).symm h) = edgeMatrix n k' y a h := by
  subst e
  rfl

theorem bidegree_cast {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (a : FactorGen n k) :
    bidegree n k' (Equiv.cast (congrArg (FactorGen n) e) a) = bidegree n k a := by
  subst e
  rfl

end values

section uniform

open KhovanovRozansky LinkMarking

theorem factorMatrix_ne_zero {A : Type} [CommRing A] (n : ℕ) : ∀ (k : Bool ⊕ (Unit ⊕ Unit))
    (y : Fin 4 → A) (a h : FactorGen n k), factorMatrix n k y a h ≠ 0 →
      bidegree n k a + bidegree n k h = (1, 0)
  | .inl s, y, a, h, e => by
    obtain ⟨b, a⟩ := a
    obtain ⟨b', h⟩ := h
    have hb : b = b' := by
      by_contra hb
      exact e (if_neg hb)
    subst hb
    refine Prod.ext ?_ (CharTwo.add_self_eq_zero _)
    rcases a with a | a <;> rcases h with h | h
    · exact absurd (by cases b <;> simp [factorMatrix, resolutionMatrix]) e
    · rfl
    · rfl
    · exact absurd (by cases b <;> simp [factorMatrix, resolutionMatrix]) e
  | .inr (.inl _), y, a, h, e => by
    change Fin 2 at a h
    refine Prod.ext ?_ rfl
    fin_cases a <;> fin_cases h
    · exact absurd (by simp [factorMatrix]) e
    · rfl
    · rfl
    · exact absurd (by simp [factorMatrix]) e
  | .inr (.inr _), _, _, _, e => absurd rfl e

theorem edgeMatrix_ne_zero {A : Type} [CommRing A] (n : ℕ) : ∀ (k : Bool ⊕ (Unit ⊕ Unit))
    (y : Fin 4 → A) (a h : FactorGen n k), edgeMatrix n k y a h ≠ 0 →
      bidegree n k a + bidegree n k h = (0, 1)
  | .inl s, y, a, h, e => by
    obtain ⟨b, a⟩ := a
    obtain ⟨b', h⟩ := h
    have hb : b' = (!s) ∧ b = s := by
      by_contra hb
      exact e (if_neg hb)
    obtain ⟨rfl, rfl⟩ := hb
    have hp : genParity n (.inl b) (b, a) + genParity n (.inl b) (!b, h) = 0 := by
      rcases a with a | a <;> rcases h with h | h
      · rfl
      · exact absurd (by cases b <;> simp [edgeMatrix, chiMatrix]) e
      · exact absurd (by cases b <;> simp [edgeMatrix, chiMatrix]) e
      · rfl
    refine Prod.ext hp ?_
    cases b <;> rfl
  | .inr _, _, _, _, e => absurd rfl e

end uniform

end FurtherTheorems.TangleCobordism
