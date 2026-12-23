/-
Lauda's Corollary 9.12 from the properties of the candidates: the dictionary with Lusztig's
canonical basis.
-/
import Canon.Lemmas.KacMoody.Lauda.Family
import Canon.Lemmas.QuantumGroup.Sl2Dot.Span

/-!
# From the candidates to the canonical basis

Lusztig's canonical basis of `U̇(sl₂)` is indexed without repetition by the triples `(b, a, n)`:
the element is `E^(a) F^(b) 1_n` when `n ≤ b - a` and `F^(b) E^(a) 1_n` otherwise
(`QuantumGroup.Sl2Dot.canonicalFamily`). The map `KacMoody.Sl2.canonicalObj` sends the element
of index `(b, a, n)`, with a shift `s`, to the candidate `E^(a) F^(b) 1_n {s}` resp.
`F^(b) E^(a) 1_n {s}` of `Canon/Lemmas/KacMoody/Lauda/Family.lean`.

`KacMoody.Sl2.exists_canonicalObj` is the statement of Lauda's Corollary 9.12 for this map,
under the properties of the two families of candidates that the other files of this directory
prove: for `n + m ≤ 0` the candidates `E^(a) F^(b) 1_n {s}` from `n` to `m` are indecomposable,
pairwise non-isomorphic, and every indecomposable object is isomorphic to one of them; the
same for the candidates `F^(b) E^(a) 1_n {s}` when `0 ≤ n + m`; and for `n + m = 0` the two
candidates of one index are isomorphic.
-/

universe w

open CategoryTheory QuantumGroup

noncomputable section

namespace KacMoody.Sl2

attribute [local instance] grading hasBinaryBiproducts

variable {k : Type w} [CommRing k]

/-- The index `(b, a, n)` of an element of the canonical basis in the family
`QuantumGroup.Sl2Dot.canonicalFamily`. -/
def canonicalIdx (x : Sl2Dot.canonicalBasis) : ℕ × ℕ × ℤ :=
  (Sl2Dot.incl_mem_range_canonicalFamily x.2).choose

/-- The index of an element of the canonical basis gives that element back. -/
theorem canonicalFamily_canonicalIdx (x : Sl2Dot.canonicalBasis) :
    Sl2Dot.canonicalFamily (canonicalIdx x) =
      Sl2Dot.Udot.incl ((x : Sl2Dot.integralForm) : Sl2Dot.Udot) :=
  (Sl2Dot.incl_mem_range_canonicalFamily x.2).choose_spec

/-- The index of an element of the canonical basis is the only index that gives it. -/
theorem canonicalIdx_eq {x : Sl2Dot.canonicalBasis} {i : ℕ × ℕ × ℤ}
    (h : Sl2Dot.canonicalFamily i = Sl2Dot.Udot.incl ((x : Sl2Dot.integralForm) : Sl2Dot.Udot)) :
    canonicalIdx x = i :=
  Sl2Dot.linearIndependent_canonicalFamily.injective ((canonicalFamily_canonicalIdx x).trans h.symm)

/-- Two elements of the canonical basis with the same index are equal. -/
theorem canonicalIdx_injective : Function.Injective canonicalIdx := by
  intro x y hxy
  have h : Sl2Dot.Udot.incl ((x : Sl2Dot.integralForm) : Sl2Dot.Udot) =
      Sl2Dot.Udot.incl ((y : Sl2Dot.integralForm) : Sl2Dot.Udot) := by
    rw [← canonicalFamily_canonicalIdx x, ← canonicalFamily_canonicalIdx y, hxy]
  exact Subtype.ext (Subtype.ext (Sl2Dot.Udot.incl_injective h))

/-- The index of `E^(a) F^(b) 1_n` for `n ≤ b - a`. -/
theorem canonicalIdx_divEF {x : Sl2Dot.canonicalBasis} {a b : ℕ} {n : ℤ} (h : n ≤ (b : ℤ) - a)
    (hx : (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n) : canonicalIdx x = (b, a, n) := by
  apply canonicalIdx_eq
  rw [hx, Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.canonicalFamily, if_pos h]

/-- The index of `F^(b) E^(a) 1_n` for `b - a < n`. -/
theorem canonicalIdx_divFE {x : Sl2Dot.canonicalBasis} {a b : ℕ} {n : ℤ} (h : (b : ℤ) - a < n)
    (hx : (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n) : canonicalIdx x = (b, a, n) := by
  apply canonicalIdx_eq
  rw [hx, Sl2Dot.Udot.incl_coe_divFE, Sl2Dot.canonicalFamily, if_neg (not_le.mpr h)]

/-- Every index is the index of an element of the canonical basis. -/
theorem exists_canonicalIdx_eq (i : ℕ × ℕ × ℤ) :
    ∃ x : Sl2Dot.canonicalBasis, canonicalIdx x = i := by
  obtain ⟨x, hx, hxi⟩ := Sl2Dot.exists_mem_canonicalBasis_incl_eq i
  exact ⟨⟨x, hx⟩, canonicalIdx_eq hxi.symm⟩

variable (k) in
/-- The 1-morphism of the index `(b, a, n)` with the shift `s`: `E^(a) F^(b) 1_n {s}` when
`n ≤ b - a` and `F^(b) E^(a) 1_n {s}` otherwise, from `n` to `n + 2 a - 2 b`. -/
def idxObj (i : ℕ × ℕ × ℤ) (s : ℤ) : Σ n m : ℤ, Cat k n m :=
  if i.2.2 ≤ (i.1 : ℤ) - i.2.1 then
    ⟨i.2.2, i.2.2 + 2 * i.2.1 - 2 * i.1, candEF i.2.2 _ ⟨(i.2.1, i.1, s), rfl⟩⟩
  else ⟨i.2.2, i.2.2 + 2 * i.2.1 - 2 * i.1, candFE i.2.2 _ ⟨(i.2.1, i.1, s), rfl⟩⟩

variable (k) in
/-- The 1-morphism of an element of the canonical basis with a grading shift. -/
def canonicalObj (x : Sl2Dot.canonicalBasis) (s : ℤ) : Σ n m : ℤ, Cat k n m :=
  idxObj k (canonicalIdx x) s

/-- The 1-morphism of the index `(b, a, n)` for `n ≤ b - a`: `E^(a) F^(b) 1_n {s}`. -/
theorem idxObj_of_le {a b : ℕ} {n : ℤ} (h : n ≤ (b : ℤ) - a) (s : ℤ) :
    idxObj k (b, a, n) s = ⟨n, n + 2 * a - 2 * b, candEF n _ ⟨(a, b, s), rfl⟩⟩ :=
  if_pos h

/-- The 1-morphism of the index `(b, a, n)` for `b - a < n`: `F^(b) E^(a) 1_n {s}`. -/
theorem idxObj_of_lt {a b : ℕ} {n : ℤ} (h : (b : ℤ) - a < n) (s : ℤ) :
    idxObj k (b, a, n) s = ⟨n, n + 2 * a - 2 * b, candFE n _ ⟨(a, b, s), rfl⟩⟩ :=
  if_neg (not_le.mpr h)

/-- The source of the 1-morphism of an index. -/
theorem idxObj_fst (i : ℕ × ℕ × ℤ) (s : ℤ) : (idxObj k i s).1 = i.2.2 := by
  by_cases h : i.2.2 ≤ (i.1 : ℤ) - i.2.1
  · rw [idxObj, if_pos h]
  · rw [idxObj, if_neg h]

/-- The target of the 1-morphism of an index. -/
theorem idxObj_snd_fst (i : ℕ × ℕ × ℤ) (s : ℤ) :
    (idxObj k i s).2.1 = i.2.2 + 2 * i.2.1 - 2 * i.1 := by
  by_cases h : i.2.2 ≤ (i.1 : ℤ) - i.2.1
  · rw [idxObj, if_pos h]
  · rw [idxObj, if_neg h]

/-- If the 1-morphism of the index `(b, a, n')` goes from `n` to `m` with `n + m ≤ 0`, it is a
candidate `E^(a) F^(b) 1_n {s}`. -/
theorem idxObj_eq_candEF {i : ℕ × ℕ × ℤ} {s n m : ℤ} {R : Cat k n m} (h : idxObj k i s = ⟨n, m, R⟩)
    (hnm : n + m ≤ 0) :
    ∃ hp : n + 2 * (i.2.1 : ℤ) - 2 * (i.1 : ℤ) = m, i.2.2 = n ∧
      R = candEF n m ⟨(i.2.1, i.1, s), hp⟩ := by
  obtain ⟨b, a, n'⟩ := i
  have h1 : n' = n := by
    have := congrArg (fun z : Σ n m : ℤ, Cat k n m => z.1) h
    simpa [idxObj_fst] using this
  have h2 : n' + 2 * (a : ℤ) - 2 * (b : ℤ) = m := by
    have := congrArg (fun z : Σ n m : ℤ, Cat k n m => z.2.1) h
    simpa [idxObj_snd_fst] using this
  subst h1
  subst h2
  have hle : n' ≤ (b : ℤ) - a := by linarith
  rw [idxObj_of_le hle] at h
  exact ⟨rfl, rfl, (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2).symm⟩

/-- If the 1-morphism of the index `(b, a, n')` goes from `n` to `m` with `0 < n + m`, it is a
candidate `F^(b) E^(a) 1_n {s}`. -/
theorem idxObj_eq_candFE {i : ℕ × ℕ × ℤ} {s n m : ℤ} {R : Cat k n m} (h : idxObj k i s = ⟨n, m, R⟩)
    (hnm : 0 < n + m) :
    ∃ hp : n + 2 * (i.2.1 : ℤ) - 2 * (i.1 : ℤ) = m, i.2.2 = n ∧
      R = candFE n m ⟨(i.2.1, i.1, s), hp⟩ := by
  obtain ⟨b, a, n'⟩ := i
  have h1 : n' = n := by
    have := congrArg (fun z : Σ n m : ℤ, Cat k n m => z.1) h
    simpa [idxObj_fst] using this
  have h2 : n' + 2 * (a : ℤ) - 2 * (b : ℤ) = m := by
    have := congrArg (fun z : Σ n m : ℤ, Cat k n m => z.2.1) h
    simpa [idxObj_snd_fst] using this
  subst h1
  subst h2
  have hlt : (b : ℤ) - a < n' := by linarith
  rw [idxObj_of_lt hlt] at h
  exact ⟨rfl, rfl, (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2).symm⟩

/-- **Lauda's Corollary 9.12 from the properties of the candidates.** Suppose that for
`n + m ≤ 0` the candidates `E^(a) F^(b) 1_n {s}` from `n` to `m` are indecomposable, pairwise
non-isomorphic and exhaust the indecomposable objects up to isomorphism, that the same holds
for the candidates `F^(b) E^(a) 1_n {s}` when `0 ≤ n + m`, and that for `n + m = 0` the two
candidates of one index are isomorphic. Then the map `canonicalObj` from the canonical basis
has the five properties of the corollary. -/
theorem exists_canonicalObj
    (hindEF : ∀ n m : ℤ, n + m ≤ 0 → ∀ p : Idx n m, Indecomposable (candEF n m p : Cat k n m))
    (hindFE : ∀ n m : ℤ, 0 ≤ n + m → ∀ p : Idx n m, Indecomposable (candFE n m p : Cat k n m))
    (hexEF : ∀ n m : ℤ, n + m ≤ 0 → ∀ P : Cat k n m, Indecomposable P →
      ∃ p : Idx n m, Nonempty (P ≅ candEF n m p))
    (hexFE : ∀ n m : ℤ, 0 ≤ n + m → ∀ P : Cat k n m, Indecomposable P →
      ∃ p : Idx n m, Nonempty (P ≅ candFE n m p))
    (hunEF : ∀ n m : ℤ, n + m ≤ 0 → ∀ p q : Idx n m,
      Nonempty ((candEF n m p : Cat k n m) ≅ candEF n m q) → p = q)
    (hunFE : ∀ n m : ℤ, 0 ≤ n + m → ∀ p q : Idx n m,
      Nonempty ((candFE n m p : Cat k n m) ≅ candFE n m q) → p = q)
    (hiso : ∀ n m : ℤ, n + m = 0 → ∀ p : Idx n m,
      Nonempty ((candEF n m p : Cat k n m) ≅ candFE n m p)) :
    ∃ f : Sl2Dot.canonicalBasis → ℤ → Σ n m : ℤ, Cat k n m,
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n s : ℤ), n ≤ (b : ℤ) - a →
          (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n →
        f x s = ⟨n, n + 2 * a - 2 * b, candEF n (n + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩⟩) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n s : ℤ), (b : ℤ) - a < n →
          (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n →
        f x s = ⟨n, n + 2 * a - 2 * b, candFE n (n + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩⟩) ∧
      (∀ (a b : ℕ) (s : ℤ),
        Nonempty ((candEF ((b : ℤ) - a) ((b : ℤ) - a + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩ :
            Cat k _ _) ≅
          candFE ((b : ℤ) - a) ((b : ℤ) - a + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩)) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (s : ℤ), Indecomposable (f x s).2.2) ∧
      ∀ (n m : ℤ) (P : Cat k n m),
        Indecomposable P → ∃! x : Sl2Dot.canonicalBasis, ∃ (s : ℤ) (R : _),
          f x s = ⟨n, m, R⟩ ∧ Nonempty (P ≅ R) := by
  refine ⟨canonicalObj k, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b n s h hx
    rw [canonicalObj, canonicalIdx_divEF h hx, idxObj_of_le h]
  · intro x a b n s h hx
    rw [canonicalObj, canonicalIdx_divFE h hx, idxObj_of_lt h]
  · intro a b s
    exact hiso _ _ (by ring) _
  · intro x s
    rcases hi : canonicalIdx x with ⟨b, a, n⟩
    rw [canonicalObj, hi]
    by_cases h : n ≤ (b : ℤ) - a
    · rw [idxObj_of_le h]
      exact hindEF _ _ (by linarith) _
    · rw [idxObj_of_lt (not_le.mp h)]
      exact hindFE _ _ (by linarith [not_le.mp h]) _
  · intro n m P hP
    by_cases hnm : n + m ≤ 0
    · obtain ⟨⟨⟨a, b, s⟩, hp⟩, ⟨e⟩⟩ := hexEF n m hnm P hP
      obtain ⟨x, hx⟩ := exists_canonicalIdx_eq (b, a, n)
      have hp' : n + 2 * (a : ℤ) - 2 * (b : ℤ) = m := hp
      have hle : n ≤ (b : ℤ) - a := by linarith
      refine ⟨x, ⟨s, candEF n m ⟨(a, b, s), hp⟩, ?_, ⟨e⟩⟩, ?_⟩
      · rw [canonicalObj, hx, idxObj_of_le hle]
        subst hp'
        rfl
      · rintro y ⟨s', R', hy, ⟨e'⟩⟩
        obtain ⟨hq, hn, rfl⟩ := idxObj_eq_candEF hy hnm
        have hpq := hunEF n m hnm _ _ ⟨e'.symm ≪≫ e⟩
        have h3 : ((canonicalIdx y).2.1, (canonicalIdx y).1, s') = (a, b, s) :=
          congrArg Subtype.val hpq
        apply canonicalIdx_injective
        rw [hx]
        ext
        · exact (Prod.mk.inj (Prod.mk.inj h3).2).1
        · exact (Prod.mk.inj h3).1
        · exact hn
    · have hnm' : 0 < n + m := not_le.mp hnm
      obtain ⟨⟨⟨a, b, s⟩, hp⟩, ⟨e⟩⟩ := hexFE n m hnm'.le P hP
      obtain ⟨x, hx⟩ := exists_canonicalIdx_eq (b, a, n)
      have hp' : n + 2 * (a : ℤ) - 2 * (b : ℤ) = m := hp
      have hlt : (b : ℤ) - a < n := by linarith
      refine ⟨x, ⟨s, candFE n m ⟨(a, b, s), hp⟩, ?_, ⟨e⟩⟩, ?_⟩
      · rw [canonicalObj, hx, idxObj_of_lt hlt]
        subst hp'
        rfl
      · rintro y ⟨s', R', hy, ⟨e'⟩⟩
        obtain ⟨hq, hn, rfl⟩ := idxObj_eq_candFE hy hnm'
        have hpq := hunFE n m hnm'.le _ _ ⟨e'.symm ≪≫ e⟩
        have h3 : ((canonicalIdx y).2.1, (canonicalIdx y).1, s') = (a, b, s) :=
          congrArg Subtype.val hpq
        apply canonicalIdx_injective
        rw [hx]
        ext
        · exact (Prod.mk.inj (Prod.mk.inj h3).2).1
        · exact (Prod.mk.inj h3).1
        · exact hn

end KacMoody.Sl2

end
