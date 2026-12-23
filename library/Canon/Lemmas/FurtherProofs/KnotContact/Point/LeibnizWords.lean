/-
Products with relations of the modules, from the words of their discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FiniteCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.OfficialTriple

/-!
# Products with relations

By the Leibniz rule the product with a relation of a module is a sum over the discs with two
positive punctures one degree above the lowest one: in the word of such a disc one letter has degree
one, and its differential takes its place.

## Main results

* `KnotContact.LinkChoices.product_mem`: a product of basis elements lies in each subgroup that
  contains the words of its discs.
* `KnotContact.LinkChoices.extendProduct_toKnot_mem`,
  `KnotContact.LinkChoices.extendProduct_fromKnot_mem`: the products with relations lie in each
  subgroup that contains the words with the differential of a letter.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

/-- A product of classes and elements from the parts before and after the element `k`. -/
private theorem substMap_eq_mul {R X : Type} [CommRing R] {k l m : ℕ} (h : k + 1 + l = m)
    (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (v : Fin m → WordAlgebra R X) :
    substMap β v =
      substMap (fun i : Fin (k + 1) => β ⟨i, by omega⟩) (fun i : Fin k => v ⟨i, by omega⟩) *
        v ⟨k, by omega⟩ * substMap (fun i : Fin (l + 1) => β ⟨k + 1 + i, by omega⟩)
          (fun i : Fin l => v ⟨k + 1 + i, by omega⟩) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = l + 1 := by omega
    rw [substMap_succ, substMap_zero, mul_assoc]
    exact congrArg₂ (fun β' v' => _ * (v 0 * substMap β' v'))
      (funext fun i => congrArg β (Fin.ext (Nat.add_comm _ 1)))
      (funext fun i => congrArg v (Fin.ext (Nat.add_comm _ 1)))
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨k + 1 + l, by omega⟩
    rw [substMap_succ, substMap_succ (m := k), ih (by omega)]
    simp only [mul_assoc]
    exact congrArg₂ (fun β' v' => _ * (v 0 * (_ * (v ⟨k + 1, by omega⟩ * substMap β' v'))))
      (funext fun i => congrArg β (Fin.ext (Nat.add_right_comm _ _ 1)))
      (funext fun i => congrArg v (Fin.ext (Nat.add_right_comm _ _ 1)))

/-- The lowest part of a product of classes and letters. -/
private theorem lowestRing_substMap {K : SpaceKnot} {p : Space} {k : ℕ}
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (e : Fin k → PureChord K p 0) :
    lowestRing (substMap β fun i => MonoidAlgebra.of ℤ[T;T⁻¹] _ (chordLetter (e i).1)) =
      wordElement (alternatingWord β e) := by
  rw [substMap_of, substWord_chordLetter, ← pureWords_wordElement, lowestRing_pureWords]

/-- A part of the word of a disc. -/
private theorem LinkDisc.HasKnotWord.part {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} {E : LinkDisc K p J} {N : ℝ → Space}
    {coord : LinkChord K p → Bool → ℝ × ℝ} {n lo k : ℕ} {β : Fin (n + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin n → {c : LinkChord K p // c.IsPure}} (h : E.HasKnotWord N coord 0 β b)
    (hk : lo + k ≤ n) {β' : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b' : Fin k → {c : LinkChord K p // c.IsPure}} (hβ : ∀ i, β' i = β ⟨lo + i, by omega⟩)
    (hb : ∀ i, (b' i).1 = (b ⟨lo + i, by omega⟩).1) : E.HasKnotWord N coord lo β' b' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun i => ?_, fun i => ?_⟩
  · have h4 := h2 ⟨lo + i, by omega⟩
    simp only [zero_add] at h4
    exact ⟨h4.1, h4.2.trans (hb i).symm⟩
  · have h4 := h3 ⟨lo + i, by omega⟩
    simp only [zero_add] at h4
    exact hβ i ▸ h4

namespace LinkChoices

variable {K : SpaceKnot} {D : LinkChoices K} {hD : D.HasFiniteCounts}

/-- The differential of a word in pure chords, one of degree one, in lowest degree. -/
private theorem lowestRing_wordDer_mem
    {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
    {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
    (h : HasValues hD C.toDiscCount.value m)
    (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1)
    {n : ℕ} {β : Fin (n + 1) → Multiplicative (ℤ × ℤ)} {e : Fin n → AnyPureChord K D.point}
    (he : ∑ i, (e i).1.degree = 1) {S : AddSubgroup (ChordAlgebra (PureChord K D.point 0))}
    (hS : ∀ (k l : ℕ) (hkl : k + 1 + l = n) (e₁ : Fin k → PureChord K D.point 0)
      (a : PureChord K D.point 1) (e₂ : Fin l → PureChord K D.point 0),
      (∀ i : Fin k, (e₁ i).1 = (e ⟨i, by omega⟩).1) → (e ⟨k, by omega⟩).1 = a.1 →
      (∀ i : Fin l, (e₂ i).1 = (e ⟨k + 1 + i, by omega⟩).1) →
      wordElement (alternatingWord (fun i : Fin (k + 1) => β ⟨i, by omega⟩) e₁) * dA hD a *
        wordElement (alternatingWord (fun i : Fin (l + 1) => β ⟨k + 1 + i, by omega⟩) e₂) ∈ S) :
    lowestRing (wordDer LinkChord.degree C.toDiscCount.value
      (pureWords (wordElement (alternatingWord β e)))) ∈ S := by
  rw [pureWords_wordElement, wordDer_alternatingWord, map_sum]
  refine S.sum_mem fun j _ => ?_
  rw [lowestRing_smul]
  refine S.zsmul_mem ?_ _
  obtain ⟨k, l, hkl, rfl⟩ : ∃ (k l : ℕ) (h : k + 1 + l = n), j = ⟨k, by omega⟩ :=
    ⟨j, n - j - 1, by omega, rfl⟩
  rw [substMap_eq_mul hkl, map_mul, map_mul, Function.update_self]
  by_cases hj : (e ⟨k, by omega⟩).1.degree = 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, by omega⟩), hj, Nat.add_eq_left,
      Finset.sum_eq_zero_iff] at he
    have h0 (i : Fin n) (hi : (i : ℕ) ≠ k) : (e i).1.degree = 0 :=
      he i (Finset.mem_erase.2 ⟨fun h => hi (congrArg Fin.val h), Finset.mem_univ i⟩)
    have h1 := hS k l hkl (fun i => ⟨(e ⟨i, by omega⟩).1, (e _).2, h0 _ i.isLt.ne⟩)
      ⟨(e ⟨k, by omega⟩).1, (e _).2, hj⟩
      (fun i => ⟨(e ⟨k + 1 + i, by omega⟩).1, (e _).2, h0 _ (by dsimp only; omega)⟩)
      (fun _ => rfl) rfl fun _ => rfl
    rw [← lowestRing_substMap, ← lowestRing_substMap, ← lowestRing_pureWords (dA hD _), ← h.pure]
      at h1
    convert h1 using 7
    · exact Function.update_of_ne (fun h => by simp at h; omega) ..
    · exact Function.update_of_ne (fun h => by simp at h; omega) ..
  · rw [hC.lowestRing_value_eq_zero hj, mul_zero, zero_mul]
    exact S.zero_mem

/-- The degrees of the letters of a disc that the product counts. -/
private theorem sum_degree_eq {b c : LinkChord K D.point} {E : LinkDisc K D.point D.acs}
    (hE : IsProductDisc b c E) {d : ℕ} (hbc : b.degree + c.degree = d + 1) {n : ℕ}
    (hn : n + 1 = E.arity) {β : Fin (n + 1) → Multiplicative (ℤ × ℤ)}
    {e : Fin n → AnyPureChord K D.point} (h : E.HasKnotWord D.normal D.coord 0 β e) :
    ∑ i, (e i).1.degree = d := by
  obtain ⟨⟨-, _, h1, -⟩, rfl, h3, -, h5⟩ := hE
  have h6 (i : Fin n) : E.isPositive (Fin.cast hn i.castSucc) = false ∧
      E.chord (Fin.cast hn i.castSucc) = (e i).1 := by
    have h6 := h.2.1 i
    simp only [zero_add] at h6
    exact h6
  have h7 : (⟨E.arity - 1, by omega⟩ : Fin E.arity) = Fin.cast hn (Fin.last n) :=
    Fin.ext (by simp [← hn])
  have h8 : E.chord (Fin.cast hn (Fin.last n)) = c := h3 _ (by simpa using hn)
  rw [h7] at h1
  rw [LinkDisc.dimension, ← (finCongr hn).sum_comp, Fin.sum_univ_castSucc] at h5
  simp only [finCongr_apply, h6, h1, h8, if_true, Bool.false_eq_true, if_false,
    Finset.sum_neg_distrib, ← Nat.cast_sum] at h5
  omega

/-- **The product** lies in each group that contains the words of its discs. -/
theorem product_mem (b : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1)
    {S : AddSubgroup (ChordAlgebra (PureChord K D.point 0))}
    (hS : ∀ E : LinkDisc K D.point D.acs, IsProductDisc b.1 c.1 E → ∀ (l : ℕ) (_ : l + 1 = E.arity)
      (β : Fin (l + 1) → Multiplicative (ℤ × ℤ)) (e : Fin l → PureChord K D.point 0),
      E.HasKnotWord D.normal D.coord 0 β (fun i => ⟨(e i).1, (e i).2.1⟩) →
      wordElement (alternatingWord β e) ∈ S) : (tripleValues hD).product b c ∈ S := by
  obtain ⟨n, E, σ, w, hE, -, -, hx⟩ :=
    (hD.count_product ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩).exists.choose_spec
  show toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩) ∈ S
  rw [show product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩ = _ from hx, map_sum]
  refine S.sum_mem fun i _ => ?_
  rw [map_zsmul]
  refine S.zsmul_mem ?_ _
  obtain ⟨hP, -, l, hl, β, e, hw, hwe⟩ := hE i
  have h0 := Finset.sum_eq_zero_iff.1 (sum_degree_eq hP (by rw [b.2.2, c.2.2]) hl hw)
  have h1 := hS (E i) hP l hl β (fun i => ⟨(e i).1, (e i).2, h0 i (Finset.mem_univ i)⟩) hw
  rw [← lowestRing_pureWords (wordElement _), pureWords_wordElement] at h1
  rwa [hwe, ← lowestRing_pureWords_eq_toDegreeZero, pureWords_wordElement]

variable (hD) in
/-- The group `S` contains the words of the discs that the product of `b` and `c` counts, with the
differential of a letter in its place. -/
def ContainsWords (b c : LinkChord K D.point)
    (S : AddSubgroup (ChordAlgebra (PureChord K D.point 0))) : Prop :=
  ∀ E : LinkDisc K D.point D.acs, IsProductDisc b c E → ∀ (k l : ℕ) (hkl : k + 1 + l + 1 = E.arity)
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (e : Fin k → PureChord K D.point 0)
    (a : PureChord K D.point 1) (β' : Fin (l + 1) → Multiplicative (ℤ × ℤ))
    (e' : Fin l → PureChord K D.point 0),
    E.HasKnotWord D.normal D.coord 0 β (fun i => ⟨(e i).1, (e i).2.1⟩) →
    E.chord ⟨k, by omega⟩ = a.1 →
    E.HasKnotWord D.normal D.coord (k + 1) β' (fun i => ⟨(e' i).1, (e' i).2.1⟩) →
    wordElement (alternatingWord β e) * (tripleValues hD).pure a *
      wordElement (alternatingWord β' e') ∈ S

/-- The differential of a product of degree one, in lowest degree. -/
private theorem ContainsWords.lowestRing_mem {b : AnyToKnotChord K D.point}
    {c : AnyFromKnotChord K D.point} (hbc : b.1.degree + c.1.degree = 2)
    {S : AddSubgroup (ChordAlgebra (PureChord K D.point 0))} (hS : ContainsWords hD b.1 c.1 S)
    {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
    {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
    (h : HasValues hD C.toDiscCount.value m)
    (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1) :
    lowestRing (wordDer LinkChord.degree C.toDiscCount.value (m (b.1, c.1))) ∈ S := by
  obtain ⟨n, E, σ, w, hE, -, -, hx⟩ := (hD.count_product b c).exists.choose_spec
  rw [h.product, show product hD b c = _ from hx, map_sum, map_sum, map_sum]
  refine S.sum_mem fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul]
  refine S.zsmul_mem ?_ _
  obtain ⟨hP, -, m, hm, β, e, hw, hwe⟩ := hE i
  rw [hwe]
  refine lowestRing_wordDer_mem h hC (sum_degree_eq hP hbc hm hw) fun k l hkl e₁ a e₂ h₁ ha h₂ =>
    hS (E i) hP k l (by omega) _ e₁ a _ e₂ ?_ ?_ ?_
  · exact hw.part (by omega) (fun i => by simp) fun i => by simp [h₁]
  · have h3 := (hw.2.1 ⟨k, by omega⟩).2
    simp only [zero_add] at h3
    exact h3.trans ha
  · exact hw.part (by omega) (fun i => by simp) fun i => by simp [h₂]

variable {S : AddSubgroup (ChordAlgebra (PureChord K D.point 0))}

/-- **The product with a relation of the left module** lies in each group that contains the words of
its discs with the differential of a letter. -/
theorem extendProduct_toKnot_mem (b : ToKnotChord K D.point 1) (c : FromKnotChord K D.point 1)
    (h : ContainsWords hD b.1 c.1 S) :
    extendProduct (tripleValues hD).product ((tripleValues hD).toKnot b) (Finsupp.single c 1) ∈
      S := by
  obtain ⟨_, _, C, P, hval, hC, h1⟩ := D.exists_counts
  have hbc : b.1.degree + c.1.degree = 2 := by rw [b.2.2, c.2.2]
  obtain ⟨κ, κ', h2⟩ := h1 (b.1, c.1) b.2.1 c.2.1 hbc
  exact (extendProduct_dB hval hC h2).symm ▸ S.zsmul_mem
    (h.lowestRing_mem (b := ⟨b.1, b.2.1⟩) (c := ⟨c.1, c.2.1⟩) hbc hval hC) _

/-- **The product with a relation of the right module** lies in each group that contains the words
of its discs with the differential of a letter. -/
theorem extendProduct_fromKnot_mem (b : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 2)
    (h : ContainsWords hD b.1 c.1 S) :
    extendProduct (tripleValues hD).product (Finsupp.single b 1) ((tripleValues hD).fromKnot c) ∈
      S := by
  obtain ⟨_, _, C, P, hval, hC, h1⟩ := D.exists_counts
  have hbc : b.1.degree + c.1.degree = 2 := by rw [b.2.2, c.2.2]
  obtain ⟨κ, κ', h2⟩ := h1 (b.1, c.1) b.2.1 c.2.1 hbc
  exact (extendProduct_dC hval hC h2).symm ▸ S.zsmul_mem
    (h.lowestRing_mem (b := ⟨b.1, b.2.1⟩) (c := ⟨c.1, c.2.1⟩) hbc hval hC) _

end LinkChoices

end KnotContact

end
