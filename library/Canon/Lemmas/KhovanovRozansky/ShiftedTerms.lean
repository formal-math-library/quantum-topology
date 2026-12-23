/-
Morphisms and null-homotopic maps of the chains of marked link diagrams, on terms.
-/
import Canon.Lemmas.KhovanovRozansky.ChainTerms
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Morphisms on chains and on terms

A morphism between the complexes of two marked link diagrams, written on chains, is a homomorphism
of every term that commutes with the differentials up to homotopy.  A map of chains is
null-homotopic exactly if its terms are boundaries up to homotopy.  Here both complexes may be
shifted.

## Main definitions

* `KhovanovRozansky.LinkMarking.shiftedComplex`: the complex `C(D)⟨p⟩{q}` for `s = (p, q)`.
* `KhovanovRozansky.LinkMarking.HasTerms`: homomorphisms with the values of a map of chains.

## Main results

* `KhovanovRozansky.LinkMarking.isChainMap_iff_exists_hasTerms`: morphisms.
* `KhovanovRozansky.LinkMarking.isChainMap_iff_exists_hom`: morphisms `C(D) → C(D')⟨p⟩{-q}[h]`.
* `KhovanovRozansky.LinkMarking.isNullHomotopic_iff_exists_homotopic`: null-homotopic maps.
-/

noncomputable section

open CategoryTheory MatrixFactorization GradedFactorization FurtherTheorems.TangleMovie
open FurtherTheorems.TangleCobordism (hmfComplex shiftComplex isGradedMap_shift_left
  isGradedMap_shift_right IsElementOfDegree)

namespace KhovanovRozansky.LinkMarking

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y}
  {m'' : LinkMarking Z} {n : ℕ} {s t r : ZMod 2 × ℤ}

variable (m n s) in
/-- The complex `C(D)⟨s.1⟩{s.2}` of a marked link diagram before it is read in the homotopy
category. -/
abbrev shiftedComplex : CochainComplex
    (GradedFactorization (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)) ℤ :=
  shiftComplex s (m.strictComplex n)

/-- A map of two terms as a map of the modules over the polynomials in all marks. -/
def plain {i k : ℤ} (u : ((m.shiftedComplex n s).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
      ((m'.shiftedComplex n t).X k).carrier) :
    ((m.tensorProduct n).2.X i).carrier →+ ((m'.tensorProduct n).2.X k).carrier :=
  u.toAddMonoidHom

section plain

variable {i j k : ℤ} (u v : ((m.shiftedComplex n s).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
  ((m'.shiftedComplex n t).X k).carrier) (x : ((m.tensorProduct n).2.X i).carrier)

theorem plain_injective : Function.Injective (plain (m := m) (m' := m') (n := n) (s := s) (t := t)
    (i := i) (k := k)) :=
  fun _ _ h => LinearMap.ext fun x => DFunLike.congr_fun h x

theorem plain_comp (w : ((m'.shiftedComplex n t).X k).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
    ((m''.shiftedComplex n r).X j).carrier) : plain (w ∘ₗ u) x = plain w (plain u x) := rfl

theorem plain_add : plain (u + v) x = plain u x + plain v x := rfl

theorem plain_sub : plain (u - v) x = plain u x - plain v x := rfl

theorem plain_zsmul (a : ℤ) : plain (a • u) x = a • plain u x := rfl

theorem plain_d : plain ((m.shiftedComplex n s).X i).d x =
    paritySign s.1 • ((m.tensorProduct n).2.X i).d x := rfl

variable (s t i k) in
/-- A map of chains between two terms of shifted complexes. -/
def shiftedMap (f : m.Chain n →ₗ[ℚ] m'.Chain n) :
    ((m.shiftedComplex n s).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
      ((m'.shiftedComplex n t).X k).carrier :=
  termMap f i k

theorem plain_shiftedMap (f : m.Chain n →ₗ[ℚ] m'.Chain n) :
    plain (shiftedMap s t i k f) x = m'.element n k (f (m.ofTerm n i x)) := rfl

end plain

/-- The maps of the terms have the values of the map of chains. -/
def HasTerms {b : ℤ → ℤ} (u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (b i))
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  ∀ i v, plain (u i).1 (m.element n i v) = m'.element n (b i) (f v)

/-- The degrees of a map between two terms, with the shifts of the complexes. -/
theorem isGradedMap_shifted {i k : ℤ} {e p : ZMod 2} {d q : ℤ}
    {u : ((m.strictComplex n).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
      ((m'.strictComplex n).X k).carrier}
    (hu : IsGradedMap ((m.strictComplex n).X i).basis ((m.strictComplex n).X i).parity
      ((m.strictComplex n).X i).deg ((m'.strictComplex n).X k).basis
      ((m'.strictComplex n).X k).parity ((m'.strictComplex n).X k).deg u p q)
    (hp : p = s.1 + t.1 + e) (hq : q = s.2 - t.2 + d) :
    IsGradedMap ((m.shiftedComplex n s).X i).basis ((m.shiftedComplex n s).X i).parity
      ((m.shiftedComplex n s).X i).deg ((m'.shiftedComplex n t).X k).basis
      ((m'.shiftedComplex n t).X k).parity ((m'.shiftedComplex n t).X k).deg u e d := by
  refine isGradedMap_shift_left s (isGradedMap_shift_right t ?_)
  rw [show e + s.1 + t.1 = p by rw [hp]; ring, show d + s.2 - t.2 = q by rw [hq]; ring]
  exact hu

/-- A map between two terms, without the shifts of the complexes. -/
theorem isElementOfDegree_plain {i k : ℤ} {e : ZMod 2} {d : ℤ}
    {u : ((m.shiftedComplex n s).X i).carrier →ₗ[MvPolynomial (Fin 0 ⊕ Fin 0) ℚ]
      ((m'.shiftedComplex n t).X k).carrier}
    (hu : IsGradedMap ((m.shiftedComplex n s).X i).basis ((m.shiftedComplex n s).X i).parity
      ((m.shiftedComplex n s).X i).deg ((m'.shiftedComplex n t).X k).basis
      ((m'.shiftedComplex n t).X k).parity ((m'.shiftedComplex n t).X k).deg u e d)
    {c : ZMod 2} {j : ℤ} {x : ((m.tensorProduct n).2.X i).carrier}
    (hx : IsElementOfDegree ((m.tensorProduct n).2.X i).basis ((m.tensorProduct n).2.X i).parity
      ((m.tensorProduct n).2.X i).deg c j x) :
    IsElementOfDegree ((m'.tensorProduct n).2.X k).basis ((m'.tensorProduct n).2.X k).parity
      ((m'.tensorProduct n).2.X k).deg (c + (s.1 + t.1 + e)) (j + (s.2 - t.2 + d)) (plain u x) := by
  have hu' : IsGradedMap ((m.strictComplex n).X i).basis ((m.strictComplex n).X i).parity
      ((m.strictComplex n).X i).deg ((m'.strictComplex n).X k).basis
      ((m'.strictComplex n).X k).parity ((m'.strictComplex n).X k).deg u (s.1 + t.1 + e)
      (s.2 - t.2 + d) :=
    fun g h => ⟨fun hne => (hu g h).1 fun he => hne ?_, ?_⟩
  · exact (isElementOfDegree_restrictBasis_iff
      (m'.boundaryMark_injective (linkOrientation Y.1 Y.2))).1
        (IsElementOfDegree.map hu' ((isElementOfDegree_restrictBasis_iff
          (m.boundaryMark_injective (linkOrientation X.1 X.2))).2 hx))
  · have : ((m'.strictComplex n).X k).parity h + t.1 =
      ((m.strictComplex n).X i).parity g + s.1 + e := he
    have h2 : ∀ a b s t e : ZMod 2, a + t = b + s + e → a = b + (s + t + e) := by decide
    exact h2 _ _ _ _ _ this
  · have e₁ : ((m.shiftedComplex n s).X i).deg g + d - ((m'.shiftedComplex n t).X k).deg h =
        ((m.strictComplex n).X i).deg g + (s.2 - t.2 + d) - ((m'.strictComplex n).X k).deg h := by
      show ((m.strictComplex n).X i).deg g + s.2 + d - (((m'.strictComplex n).X k).deg h + t.2) = _
      ring
    have := (hu g h).2
    rwa [e₁] at this

theorem HasTerms.apply_ofTerm {h : ℤ} {b : ℤ → ℤ} (hb : ∀ i, i + h = b i)
    {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (b i)}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hu : HasTerms u f) (i : ℤ)
    (x : ((m.tensorProduct n).2.X i).carrier) :
    f (m.ofTerm n i x) = m'.ofTerm n (b i) (plain (u i).1 x) :=
  ext_element fun k => by
    obtain ⟨k, rfl⟩ : ∃ j, k = b j := ⟨k - h, by rw [← hb, sub_add_cancel]⟩
    refine (hu k _).symm.trans ?_
    by_cases hk : i = k
    · subst hk
      rw [element_ofTerm, element_ofTerm]
    · rw [element_ofTerm_of_ne m n hk, element_ofTerm_of_ne m' n fun e => hk ?_, map_zero]
      rwa [← hb, ← hb, add_left_inj] at e

theorem element_zsmul (k a : ℤ) (v : m.Chain n) : m.element n k (a • v) = a • m.element n k v := by
  rw [← Int.cast_smul_eq_zsmul (MvPolynomial m.MarkVar ℚ), element_smul, Int.cast_smul_eq_zsmul]

/-- Maps of terms that differ by a homotopy on chains are homotopic. -/
theorem homotopic_of_chain {h : ℤ} {K : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hK : HasShifts (s.1 + t.1 + 1) h (s.2 - t.2 - (n + 1)) K) {i k : ℤ} (hk : i + h = k)
    {u v : (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X k}
    (huv : ∀ x, plain u.1 x - plain v.1 x = m'.element n k
      (m'.factorDifferential n (K (m.ofTerm n i x)) + paritySign (s.1 + t.1) •
        K (m.factorDifferential n (m.ofTerm n i x)))) : Homotopic u v := by
  have h₁ : ∀ s t : ZMod 2, paritySign (s + t) = paritySign t * paritySign s := by decide
  refine ⟨paritySign t.1 • shiftedMap s t i k K, Kw.isGradedMap_smul
    (isGradedMap_shifted (isGradedMap_termMap hK hk) rfl (sub_eq_add_neg _ _)) _, plain_injective
      (AddMonoidHom.ext fun x => ?_)⟩
  rw [plain_sub, huv, plain_add, plain_comp, plain_comp, plain_zsmul, plain_zsmul, plain_d, plain_d,
    plain_shiftedMap, plain_shiftedMap, element_add, element_zsmul, element_factorDifferential,
    factorDifferential_ofTerm, map_zsmul, map_zsmul, map_zsmul, element_zsmul, smul_smul, smul_smul,
    paritySign_mul_self, one_smul, h₁, add_comm]

/-- Homotopies of maps of all terms give one on chains. -/
theorem exists_chain_of_homotopic {h : ℤ} {a b : ℤ → ℤ} (ha : Function.Bijective a)
    (hb : ∀ i, a i + h = b i) {u v : ∀ i, (m.shiftedComplex n s).X (a i) ⟶
      (m'.shiftedComplex n t).X (b i)} (huv : ∀ i, Homotopic (u i) (v i)) :
    ∃ K : m.Chain n →ₗ[ℚ] m'.Chain n, HasShifts (s.1 + t.1 + 1) h (s.2 - t.2 - (n + 1)) K ∧
      ∀ i x, m'.factorDifferential n (K (m.ofTerm n (a i) x)) + paritySign (s.1 + t.1) •
        K (m.factorDifferential n (m.ofTerm n (a i) x)) =
          m'.ofTerm n (b i) (plain (u i).1 x - plain (v i).1 x) := by
  choose K hK hK' using huv
  obtain ⟨L, hL⟩ := exists_ofTerm_eq (m := m) (m' := m') (n := n) (b := b) ha fun i =>
    plain (paritySign t.1 • K i)
  have h₁ : ∀ s t : ZMod 2, paritySign (s + t) * paritySign t = paritySign s := by decide
  refine ⟨L, hasShifts_of_ofTerm ha.surjective hb hL fun i e j x hx => by
    rw [sub_eq_add_neg (s.2 - t.2)]
    exact isElementOfDegree_plain (Kw.isGradedMap_smul (hK i) t.1) hx, fun i x => ?_⟩
  rw [factorDifferential_ofTerm, hL, hL, factorDifferential_ofTerm, ← plain_sub, hK', plain_add,
    plain_comp, plain_comp, plain_d, plain_d, plain_zsmul, plain_zsmul, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, smul_smul, h₁, map_add, map_zsmul, map_zsmul, add_comm]

/-- Every chain is a sum of elements of terms. -/
theorem induction_ofTerm {P : m.Chain n → Prop} (v : m.Chain n) (term : ∀ i x, P (m.ofTerm n i x))
    (add : ∀ v w, P v → P w → P (v + w)) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => simpa using term 0 0
  | add v w hv hw => exact add v w hv hw
  | single γ a =>
    obtain ⟨⟨i, x⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
    have := term i (a • ((m.tensorProduct n).2.X i).basis x)
    rwa [map_smul, ofTerm_basis, Finsupp.smul_single_one] at this

/-- The part of a value in a term is the value of the part there. -/
theorem HasShifts.element_ofTerm_element {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : HasShifts p h q f) {i k : ℤ} (hk : i + h = k) (v : m.Chain n) :
    m'.element n k (f (m.ofTerm n i (m.element n i v))) = m'.element n k (f v) := by
  induction v using induction_ofTerm with
  | term j x =>
    by_cases hj : j = i
    · subst hj
      rw [element_ofTerm]
    · rw [element_ofTerm_of_ne m n hj, map_zero, map_zero, element_zero,
        ← hf.ofTerm_element rfl x, element_ofTerm_of_ne m' n fun e => hj ?_]
      rwa [← hk, add_left_inj] at e
  | add v w hv hw => rw [element_add, map_add, map_add, element_add, hv, hw, map_add, element_add]

theorem HasTerms.hasShifts {h : ℤ} {b : ℤ → ℤ} (hb : ∀ i, i + h = b i)
    {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (b i)}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hu : HasTerms u f) :
    HasShifts (s.1 + t.1) h (s.2 - t.2) f :=
  hasShifts_of_ofTerm (a := id) (b := b) (w := fun i x => plain (u i).1 x) Function.surjective_id
    hb (hu.apply_ofTerm hb) fun i e j x hx => by
      have := isElementOfDegree_plain (u i).2.1 hx
      rwa [add_zero, add_zero] at this

theorem plain_d_comm {i k : ℤ} (u : (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X k)
    (x : ((m.tensorProduct n).2.X i).carrier) :
    ((m'.tensorProduct n).2.X k).d (plain u.1 x) =
      paritySign (s.1 + t.1) • plain u.1 (((m.tensorProduct n).2.X i).d x) := by
  have h₀ : ∀ s t : ZMod 2, paritySign (s + t) = paritySign t * paritySign s := by decide
  have e : plain u.1 (plain ((m.shiftedComplex n s).X i).d x) =
      plain ((m'.shiftedComplex n t).X k).d (plain u.1 x) := LinearMap.congr_fun u.2.2 x
  rw [plain_d, plain_d, map_zsmul] at e
  rw [h₀, mul_smul, e, smul_smul, paritySign_mul_self, one_smul]

theorem HasTerms.factorDifferential {h : ℤ} {b : ℤ → ℤ} (hb : ∀ i, i + h = b i)
    {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (b i)}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hu : HasTerms u f) (v : m.Chain n) :
    m'.factorDifferential n (f v) = paritySign (s.1 + t.1) • f (m.factorDifferential n v) := by
  induction v using induction_ofTerm with
  | term i x =>
    rw [hu.apply_ofTerm hb, factorDifferential_ofTerm, factorDifferential_ofTerm,
      hu.apply_ofTerm hb, plain_d_comm, map_zsmul]
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]

/-- The degrees of a map of chains between two terms of shifted complexes. -/
theorem isGradedMap_shiftedMap {e p : ZMod 2} {d h q i k : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : HasShifts p h q f) (hk : i + h = k) (hp : p = s.1 + t.1 + e) (hq : q = s.2 - t.2 + d) :
    IsGradedMap ((m.shiftedComplex n s).X i).basis ((m.shiftedComplex n s).X i).parity
      ((m.shiftedComplex n s).X i).deg ((m'.shiftedComplex n t).X k).basis
      ((m'.shiftedComplex n t).X k).parity ((m'.shiftedComplex n t).X k).deg
      (shiftedMap s t i k f) e d :=
  isGradedMap_shifted (isGradedMap_termMap hf hk) hp hq

/-- A map of chains that takes the differentials of factorizations to each other, between two terms
of shifted complexes. -/
def shiftedHom {h i k : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : HasShifts (s.1 + t.1) h (s.2 - t.2) f) (hd : ∀ v, m'.factorDifferential n (f v) =
      paritySign (s.1 + t.1) • f (m.factorDifferential n v)) (hk : i + h = k) :
    (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X k :=
  ⟨shiftedMap s t i k f, isGradedMap_shiftedMap hf hk (add_zero _).symm (add_zero _).symm,
    plain_injective (AddMonoidHom.ext fun x => by
      have h₀ : ∀ s t : ZMod 2, paritySign t * paritySign (s + t) = paritySign s := by decide
      rw [plain_comp, plain_comp, plain_d, plain_d, map_zsmul, plain_shiftedMap, plain_shiftedMap,
        ← element_factorDifferential, hd, element_zsmul, smul_smul, h₀, factorDifferential_ofTerm])⟩

theorem element_sub (k : ℤ) (v w : m.Chain n) :
    m.element n k (v - w) = m.element n k v - m.element n k w := by
  rw [sub_eq_add_neg, element_add, ← neg_one_smul ℤ, element_zsmul, neg_one_smul, sub_eq_add_neg]

theorem edgeDifferential_ofTerm_of_eq {i k : ℤ} (hk : i + 1 = k)
    (x : ((m.tensorProduct n).2.X i).carrier) :
    m.edgeDifferential n (m.ofTerm n i x) =
      m.ofTerm n k (((m.tensorProduct n).2.d i k).1 x) := by
  subst hk
  exact edgeDifferential_ofTerm i x

/-- Morphisms on chains of cohomological degree `h` are the homomorphisms of the terms that commute
with the differentials up to homotopy and the sign of `h`. -/
private theorem isChainMap_iff_of_add_eq {h : ℤ} {b : ℤ → ℤ} (hb : ∀ i, i + h = b i)
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsChainMap n m' (s.1 + t.1) h (s.2 - t.2) f ↔
      ∃ u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (b i),
        (∀ i, Homotopic (u i ≫ (m'.shiftedComplex n t).d (b i) (b (i + 1)))
          ((h.negOnePow : ℤ) • ((m.shiftedComplex n s).d i (i + 1) ≫ u (i + 1)))) ∧
            HasTerms u f := by
  have hb' : ∀ i, b i + 1 = b (i + 1) := fun i => by rw [← hb, ← hb, add_right_comm]
  constructor
  · rintro ⟨K, h₁, h₂, h₃, h₄⟩
    refine ⟨fun i => shiftedHom h₁ h₃ (hb i), fun i => homotopic_of_chain (h := h + 1) h₂
      (by rw [← add_assoc, hb, hb']) fun x => ?_,
      fun i v => HasShifts.element_ofTerm_element h₁ (hb i) v⟩
    have e : ∀ v, m'.element n (b (i + 1)) (m'.edgeDifferential n v) =
        ((m'.tensorProduct n).2.d (b i) (b (i + 1))).1 (m'.element n (b i) v) := by
      rw [← hb' i]
      exact fun v => element_edgeDifferential m' n _ v
    rw [← h₄, edgeDifferential_ofTerm, element_sub, e, element_zsmul]
    rfl
  · rintro ⟨u, hu, hf⟩
    obtain ⟨K, hK, hK'⟩ := exists_chain_of_homotopic (h := h + 1) (a := id)
      (b := fun i => b (i + 1)) Function.bijective_id
      (fun i => by rw [id, ← add_assoc, hb, hb']) hu
    refine ⟨K, hf.hasShifts hb, hK, hf.factorDifferential hb, fun v => ?_⟩
    induction v using induction_ofTerm with
    | term i x =>
      refine Eq.trans ?_ (hK' i x).symm
      rw [hf.apply_ofTerm hb, edgeDifferential_ofTerm_of_eq (hb' i), edgeDifferential_ofTerm,
        hf.apply_ofTerm hb, ← map_zsmul, ← map_sub]
      rfl
    | add v w hv hw =>
      simp only [map_add, smul_add]
      rw [add_sub_add_comm, hv, hw]
      abel

/-- **Morphisms on chains** are the morphisms of the terms that commute with the differentials up to
homotopy. -/
theorem isChainMap_iff_exists_hasTerms {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsChainMap n m' (s.1 + t.1) 0 (s.2 - t.2) f ↔
      ∃ u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i,
        (∀ i, Homotopic (u i ≫ (m'.shiftedComplex n t).d i (i + 1))
          ((m.shiftedComplex n s).d i (i + 1) ≫ u (i + 1))) ∧ HasTerms u f := by
  simpa only [Int.negOnePow_zero, Units.val_one, one_smul] using
    isChainMap_iff_of_add_eq (s := s) (t := t) (f := f) (b := fun i => i) add_zero

/-- Maps of terms commute with the differentials of a shifted complex exactly if they commute with
those of the complex up to the sign of the shift. -/
private theorem comp_shift_d_eq_iff {C : Type*} [Category* C] [Preadditive C]
    {A B : CochainComplex C ℤ} {h i j : ℤ} (φ : A.X i ⟶ B.X (i + h)) (φ' : A.X j ⟶ B.X (j + h)) :
    φ ≫ (B⟦h⟧).d i j = A.d i j ≫ φ' ↔
      φ ≫ B.d (i + h) (j + h) = (h.negOnePow : ℤ) • (A.d i j ≫ φ') := by
  change φ ≫ (h.negOnePow • B.d (i + h) (j + h)) = A.d i j ≫ φ' ↔
    φ ≫ B.d (i + h) (j + h) = h.negOnePow • (A.d i j ≫ φ')
  rw [Linear.comp_units_smul, smul_eq_iff_eq_inv_smul, Int.units_inv_eq_self]

/-- **Morphisms on chains** of cohomological degree `h` are the morphisms of complexes over the
homotopy category of graded factorizations to the complex shifted by `h`. -/
theorem isChainMap_iff_exists_hom {h : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsChainMap n m' (s.1 + t.1) h (s.2 - t.2) f ↔
      ∃ (ψ : hmfComplex (m.shiftedComplex n s) ⟶ (hmfComplex (m'.shiftedComplex n t))⟦h⟧)
        (u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (i + h)),
          (∀ i, ψ.f i = (toHmfAll _ n _).map (u i)) ∧ HasTerms u f := by
  rw [isChainMap_iff_of_add_eq (s := s) (t := t) (b := (· + h)) fun _ => rfl]
  have hd : ∀ (u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X (i + h)) (i : ℤ),
      Homotopic (u i ≫ (m'.shiftedComplex n t).d (i + h) (i + 1 + h))
        ((h.negOnePow : ℤ) • ((m.shiftedComplex n s).d i (i + 1) ≫ u (i + 1))) ↔
      (toHmfAll _ n _).map (u i) ≫ ((hmfComplex (m'.shiftedComplex n t))⟦h⟧).d i (i + 1) =
        (hmfComplex (m.shiftedComplex n s)).d i (i + 1) ≫ (toHmfAll _ n _).map (u (i + 1)) :=
    fun u i => by
      rw [← toHmfAll_map_eq_iff, Functor.map_comp, Functor.map_zsmul, Functor.map_comp]
      exact (comp_shift_d_eq_iff (A := hmfComplex (m.shiftedComplex n s))
        (B := hmfComplex (m'.shiftedComplex n t)) _ _).symm
  constructor
  · rintro ⟨u, hu, hf⟩
    refine ⟨⟨fun i => (toHmfAll _ n _).map (u i), fun i j r => ?_⟩, u, fun i => rfl, hf⟩
    obtain rfl : i + 1 = j := r
    exact (hd u i).1 (hu i)
  · rintro ⟨ψ, u, hu, hf⟩
    refine ⟨u, fun i => (hd u i).2 ?_, hf⟩
    rw [← hu, ← hu]
    exact ψ.comm i (i + 1)

theorem HasTerms.element_apply {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hu : HasTerms u f) (i : ℤ)
    (x : ((m.tensorProduct n).2.X i).carrier) :
    m'.element n i (f (m.ofTerm n i x)) = plain (u i).1 x := by
  rw [hu.apply_ofTerm add_zero, element_ofTerm]

/-- **Null-homotopic maps of chains** are those whose terms are boundaries up to homotopy. -/
theorem isNullHomotopic_iff_exists_homotopic {f : m.Chain n →ₗ[ℚ] m.Chain n}
    {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m.shiftedComplex n s).X i} (hu : HasTerms u f) :
    m.IsNullHomotopic n f ↔
      ∃ S : ∀ i, (m.shiftedComplex n s).X (i + 1) ⟶ (m.shiftedComplex n s).X i, ∀ i,
        Homotopic (u (i + 1)) ((m.shiftedComplex n s).d (i + 1) (i + 1 + 1) ≫ S (i + 1) +
          S i ≫ (m.shiftedComplex n s).d i (i + 1)) := by
  have hs : s.1 + s.1 = 0 := CharTwo.add_self_eq_zero s.1
  constructor
  · rintro ⟨η, K, h₁, h₂, h₃, h₄⟩
    have h₁' : HasShifts (s.1 + s.1) (-1) (s.2 - s.2) η := fun ε i j v hv => by
      rw [hs, sub_self, add_zero, add_zero, ← sub_eq_add_neg]
      exact h₁ ε i j v hv
    have h₃' : HasShifts (s.1 + s.1 + 1) 0 (s.2 - s.2 - (n + 1)) K := fun ε i j v hv => by
      rw [hs, sub_self, zero_add, add_zero, zero_sub, ← sub_eq_add_neg]
      exact h₃ ε i j v hv
    have h₂' : ∀ v, m.factorDifferential n (η v) =
        paritySign (s.1 + s.1) • η (m.factorDifferential n v) := fun v => by
      rw [h₂, hs, show paritySign 0 = 1 from rfl, one_smul]
    refine ⟨fun i => shiftedHom h₁' h₂' (add_neg_cancel_right i 1), fun i =>
      homotopic_of_chain h₃' (add_zero _) fun x => ?_⟩
    have e : plain ((m.shiftedComplex n s).d (i + 1) (i + 1 + 1) ≫
        shiftedHom h₁' h₂' (add_neg_cancel_right (i + 1) 1) +
          shiftedHom h₁' h₂' (add_neg_cancel_right i 1) ≫
            (m.shiftedComplex n s).d i (i + 1)).1 x =
        m.element n (i + 1) (η (m.ofTerm n (i + 1 + 1)
          (((m.tensorProduct n).2.d (i + 1) (i + 1 + 1)).1 x))) +
        ((m.tensorProduct n).2.d i (i + 1)).1 (m.element n i (η (m.ofTerm n (i + 1) x))) := rfl
    rw [e, ← hu.element_apply, h₄, element_add, element_add, hs, show paritySign 0 = 1 from rfl,
      one_smul, edgeDifferential_ofTerm, element_edgeDifferential]
    abel
  · rintro ⟨S, hS⟩
    obtain ⟨η, hη⟩ : ∃ η : m.Chain n →ₗ[ℚ] m.Chain n, ∀ i x,
        η (m.ofTerm n (i + 1) x) = m.ofTerm n i (plain (S i).1 x) :=
      exists_ofTerm_eq (b := id) (Equiv.addRight (1 : ℤ)).bijective fun i => plain (S i).1
    obtain ⟨K, hK, hK'⟩ := exists_chain_of_homotopic (h := 0) (a := (· + 1)) (b := (· + 1))
      (Equiv.addRight (1 : ℤ)).bijective (fun i => add_zero _) hS
    have hη' : HasShifts (s.1 + s.1 + 0) (-1) (s.2 - s.2 + 0) η := hasShifts_of_ofTerm
      (Equiv.addRight (1 : ℤ)).surjective (fun i => add_neg_cancel_right i 1) hη
        fun i e j x hx => isElementOfDegree_plain (S i).2.1 hx
    refine ⟨η, K, fun ε i j v hv => ?_, fun v => ?_, fun ε i j v hv => ?_, fun v => ?_⟩
    · have := hη' ε i j v hv
      rwa [hs, sub_self, add_zero, add_zero, add_zero, add_zero, ← sub_eq_add_neg] at this
    · induction v using induction_ofTerm with
      | term i x =>
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
        rw [hη, factorDifferential_ofTerm, factorDifferential_ofTerm, hη, plain_d_comm, hs,
          show paritySign 0 = 1 from rfl, one_smul]
      | add v w hv hw => simp only [map_add, hv, hw]
    · have := hK ε i j v hv
      rwa [hs, sub_self, zero_add, add_zero, zero_sub, ← sub_eq_add_neg] at this
    · induction v using induction_ofTerm with
      | term i x =>
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
        have := hK' i x
        rw [hs, show paritySign 0 = 1 from rfl, one_smul] at this
        have e : plain ((m.shiftedComplex n s).d (i + 1) (i + 1 + 1) ≫ S (i + 1) +
            S i ≫ (m.shiftedComplex n s).d i (i + 1)).1 x =
            plain (S (i + 1)).1 (((m.tensorProduct n).2.d (i + 1) (i + 1 + 1)).1 x) +
              ((m.tensorProduct n).2.d i (i + 1)).1 (plain (S i).1 x) := rfl
        rw [this, e, edgeDifferential_ofTerm, hη, hη, edgeDifferential_ofTerm,
          hu.apply_ofTerm add_zero, map_sub, map_add]
        abel
      | add v w hv hw =>
        simp only [map_add, hv, hw]
        abel

end KhovanovRozansky.LinkMarking

end
