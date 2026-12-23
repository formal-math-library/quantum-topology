/-
The triple of enhanced knot contact homology as the homology of the algebra of the link.
-/
import Canon.Lemmas.FurtherNotions.KnotContact.EnhancedTriple

/-!
# The KCH-triple as homology

The Legendrian algebra of the link of a conormal torus and a fibre sphere consists of composable
words: products of chords and of classes of the two components, in which each factor begins on the
component on which the next one ends.  It splits into summands by the components on which words end
and begin.  The differential counts the discs with one positive puncture, in all degrees.

## Main definitions

* `KnotContact.IsComposableWord`, `KnotContact.linkChains`: the words and the summands.
* `KnotContact.EnhancedKCHData.IsLinkDifferential`: the differential.
* `KnotContact.IsSummandHomology`: the homology of a summand in one degree.

## Main results

* `KnotContact.EnhancedKCHData.exists_tripleHomology`: the triple is the homology of three summands
  in their lowest degrees.
-/

open MulOpposite
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

section Definitions

variable (K p) in
/-- The components of the link: the conormal torus for `true` and the fibre sphere for `false`. -/
def linkComponent (s : Bool) : Set Phase :=
  bif s then unitConormal K else unitFibre p

/-- The composable words of the link, with the components on which they end and begin and with
their degrees: products of classes of the components and of chords in which each factor begins on
the component on which the next one ends.  The sphere has only the trivial class.

See more: ens-complete-knot-invariant p.7 -/
inductive IsComposableWord : Bool → Bool → ℕ → ChordWord (LinkChord K p) → Prop
  /-- The classes of the torus. -/
  | torusClass (γ : Multiplicative (ℤ × ℤ)) : IsComposableWord true true 0 (Monoid.Coprod.inl γ)
  /-- The class of the sphere. -/
  | sphereClass : IsComposableWord false false 0 1
  /-- The chords. -/
  | chord {s t : Bool} (c : LinkChord K p) (hs : c.finish ∈ linkComponent K p s)
      (ht : c.start ∈ linkComponent K p t) : IsComposableWord s t c.degree (chordLetter c)
  /-- The products. -/
  | mul {s t u : Bool} {m n : ℕ} {v w : ChordWord (LinkChord K p)} (hv : IsComposableWord s t m v)
      (hw : IsComposableWord t u n w) : IsComposableWord s u (m + n) (v * w)

/-- The part of degree `n` of the summand of the composable algebra that ends on the component `s`
and begins on the component `t`: the combinations of such composable words.

See more: ens-complete-knot-invariant p.7 -/
def linkChains (s t : Bool) (n : ℕ) : AddSubgroup (ChordAlgebra (LinkChord K p)) :=
  AddSubgroup.closure (wordElement '' {w | IsComposableWord s t n w})

/-- The map `f` takes the cycles of degree `n` in the summand that ends on `s` and begins on `t` to
their classes in the homology `M` for the differential `d`: every element is such a class, and the
class of a cycle is zero exactly if it is a boundary. -/
def IsSummandHomology {M : Type} [AddCommGroup M]
    (d : ChordAlgebra (LinkChord K p) →+ ChordAlgebra (LinkChord K p)) (s t : Bool) (n : ℕ)
    (f : ChordAlgebra (LinkChord K p) →+ M) : Prop :=
  (∀ z, ∃ x ∈ linkChains s t n, d x = 0 ∧ f x = z) ∧
    ∀ x ∈ linkChains s t n, d x = 0 → (f x = 0 ↔ ∃ y ∈ linkChains s t (n + 1), d y = x)

/-- The word of a disc with one positive puncture: its negative chords with the classes of the
boundary arcs between them.  Arcs over the point have the trivial class. -/
def LinkDisc.HasLinkWord {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) (N : ℝ → Space)
    (coord : LinkChord K p → Bool → ℝ × ℝ) (w : ChordWord (LinkChord K p)) : Prop :=
  ∃ β : Fin (D.arity + 1) → Multiplicative (ℤ × ℤ), alternatingWord β D.chord = w ∧
    ∀ j, D.HasArcClass N coord j (β j) ∨ (∀ t ∈ D.arc j, (D.toFun t).1 = p) ∧ β j = 1

/-- The map `d` is the differential of the Legendrian algebra of the link for the choices of `D`: it
obeys the signed Leibniz rule, is zero on the classes, and takes each chord to the signed count of
the words of the rigid discs with one positive puncture, at this chord.

See more: ens-complete-knot-invariant p.8 -/
structure EnhancedKCHData.IsLinkDifferential (D : EnhancedKCHData K)
    (d : ChordAlgebra (LinkChord K D.point) →+ ChordAlgebra (LinkChord K D.point)) : Prop where
  /-- The signed Leibniz rule. -/
  leibniz : ∀ x y, d (x * y) = d x * y + wordParity LinkChord.degree x * d y
  /-- The classes are cycles. -/
  inl : ∀ γ, d (wordElement (Monoid.Coprod.inl γ)) = 0
  /-- The values on the chords are counts of discs. -/
  chord : ∀ c x, IsSignedCount D.cap (insertedCocap D.cap D.cocap)
    (IsDifferentialDisc (J := D.acs) c) (fun E w => E.HasLinkWord D.normal D.coord w)
      wordElement x ↔ x = d (wordElement (chordLetter c))

variable (K p) in
/-- Words in pure chords among the words in all chords. -/
def fromPure : ChordAlgebra (AnyPureChord K p) →+* ChordAlgebra (LinkChord K p) :=
  MonoidAlgebra.mapDomainRingHom ℤ
    (Monoid.Coprod.map (MonoidHom.id (Multiplicative (ℤ × ℤ))) (FreeMonoid.map Subtype.val))

end Definitions

section Chains

variable {s t u : Bool} {m n : ℕ} {w : ChordWord (LinkChord K p)}
  {x y : ChordAlgebra (LinkChord K p)}

theorem IsComposableWord.mem_linkChains (h : IsComposableWord s t n w) :
    wordElement w ∈ linkChains s t n :=
  AddSubgroup.subset_closure ⟨w, h, rfl⟩

/-- What holds for composable words holds for chains. -/
private theorem mem_of_mem_linkChains (S : AddSubgroup (ChordAlgebra (LinkChord K p)))
    (h : ∀ w, IsComposableWord s t n w → wordElement w ∈ S) (hx : x ∈ linkChains s t n) : x ∈ S :=
  (AddSubgroup.closure_le S).2 (Set.image_subset_iff.2 h) hx

private theorem wordElement_mul (v w : ChordWord (LinkChord K p)) :
    wordElement (v * w) = wordElement v * wordElement w :=
  map_mul (MonoidAlgebra.of ℤ _) v w

/-- Chains with a common component are multiplied. -/
theorem mul_mem_linkChains (hx : x ∈ linkChains s t m) (hy : y ∈ linkChains t u n) :
    x * y ∈ linkChains s u (m + n) :=
  mem_of_mem_linkChains ((linkChains s u (m + n)).comap (AddMonoidHom.mulRight y))
    (fun v hv => mem_of_mem_linkChains
      ((linkChains s u (m + n)).comap (AddMonoidHom.mulLeft (wordElement v)))
      (fun w hw => by
        have h := (hv.mul hw).mem_linkChains
        rwa [wordElement_mul] at h) hy) hx

end Chains

section Lowest

/-- Words with integers as coefficients among those with coefficients in `ℤ[U^±1]`. -/
private def intWords : ChordAlgebra (LinkChord K p) →+* WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) :=
  (MonoidAlgebra.lift ℤ (WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)) (ChordWord (LinkChord K p))
    (MonoidAlgebra.of ℤ[T;T⁻¹] _)).toRingHom

private theorem intWords_wordElement (w : ChordWord (LinkChord K p)) :
    intWords (wordElement w) = MonoidAlgebra.of _ _ w := by
  simp [intWords, wordElement]

private theorem intWords_injective : Function.Injective (intWords (K := K) (p := p)) := by
  let e := evalWords ((MonoidAlgebra.of ℤ (ChordWord (LinkChord K p))).comp Monoid.Coprod.inl)
    fun x => wordElement (chordLetter x)
  refine Function.LeftInverse.injective (g := e) fun x => ?_
  induction x using WordAlgebra.induction with
  | inl γ => exact (congrArg e (intWords_wordElement _)).trans (evalWords_inl _ _ γ)
  | letter x => exact (congrArg e (intWords_wordElement _)).trans (evalWords_chordLetter _ _ x)
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, ha]

private theorem intWords_fromPure (z : ChordAlgebra (AnyPureChord K p)) :
    intWords (fromPure K p z) = pureWords z := by
  induction z using WordAlgebra.induction with
  | inl γ => simp [fromPure, pureWords, intWords]
  | letter c => simp [fromPure, pureWords, intWords, chordLetter]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

private theorem pureWords_mul_leftWords (z : ChordAlgebra (PureChord K p 0))
    (x : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    pureWords z * leftWords x = leftWords (z • x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [leftWords]
  | add x y hx hy => rw [leftWords_add, mul_add, hx, hy, smul_add, leftWords_add]
  | single b r =>
    rw [Finsupp.smul_single, leftWords_single, leftWords_single, smul_eq_mul, map_mul, mul_assoc]

private theorem rightWords_mul_pureWords (z : ChordAlgebra (PureChord K p 0))
    (y : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    rightWords y * pureWords z = rightWords (op z • y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [rightWords]
  | add x y hx hy =>
    rw [rightWords_add, add_mul, hx, hy, ← rightWords_add]
    exact (congrArg rightWords (smul_add (op z) x y)).symm
  | single b r =>
    rw [Finsupp.smul_single, rightWords_single, rightWords_single, op_smul_eq_mul, map_mul,
      mul_assoc]

variable {s t : Bool} {n : ℕ} {w : ChordWord (LinkChord K p)} {x : ChordAlgebra (LinkChord K p)}

/-- The form of composable words in lowest degree. -/
private def IsLowestWord : Bool → Bool → ℕ → ChordWord (LinkChord K p) → Prop
  | true, true, n, w => n = 0 →
    ∃ z : ChordAlgebra (PureChord K p 0), pureWords z = MonoidAlgebra.of ℤ[T;T⁻¹] _ w
  | true, false, n, w => n = 0 → ∃ x, leftWords x = MonoidAlgebra.of _ _ w
  | false, true, n, w => n ≠ 0 ∧ (n = 1 → ∃ y, rightWords y = MonoidAlgebra.of _ _ w)
  | false, false, n, w => n = 0 → w = 1

/-- In lowest degree composable words have at most one mixed chord. -/
private theorem IsComposableWord.isLowestWord (hp : ∀ s, K 0 s ≠ p)
    (h : IsComposableWord s t n w) : IsLowestWord s t n w := by
  induction h with
  | torusClass γ => exact fun _ => ⟨wordElement (Monoid.Coprod.inl γ), pureWords_inl γ⟩
  | sphereClass => exact fun _ => rfl
  | @chord s t c hs ht =>
    have h0 {x : Phase} (hx : x ∈ unitFibre p) : x ∉ unitConormal K :=
      fun ⟨r, hr, _⟩ => hp r (hr.trans hx.1)
    cases s <;> cases t
    · exact absurd c.start_mem_or_finish_mem (not_or.2 ⟨h0 ht, h0 hs⟩)
    · exact ⟨(LinkChord.degree_pos_of_notMem (h0 hs)).ne', fun h =>
        ⟨Finsupp.single ⟨c, ⟨ht, hs⟩, h⟩ 1, by rw [rightWords_single, map_one, mul_one]⟩⟩
    · exact fun h =>
        ⟨Finsupp.single ⟨c, ⟨ht, hs⟩, h⟩ 1, by rw [leftWords_single, map_one, one_mul]⟩
    · exact fun h => ⟨wordElement (chordLetter ⟨c, ⟨ht, hs⟩, h⟩), pureWords_chordLetter _⟩
  | @mul s t u m n v w _ _ hv hw =>
    cases s <;> cases t <;> cases u
    · exact fun h => by rw [hv (by omega), hw (by omega), mul_one]
    · refine ⟨by have := hw.1; omega, fun h => ?_⟩
      obtain ⟨y, hy⟩ := hw.2 (by have := hw.1; omega)
      exact ⟨y, by rw [hv (by have := hw.1; omega), one_mul, hy]⟩
    · exact fun h => absurd h (by have := hv.1; omega)
    · refine ⟨by have := hv.1; omega, fun h => ?_⟩
      obtain ⟨y, hy⟩ := hv.2 (by have := hv.1; omega)
      obtain ⟨z, hz⟩ := hw (by have := hv.1; omega)
      exact ⟨op z • y, by rw [map_mul, ← hy, ← hz, rightWords_mul_pureWords]⟩
    · intro h
      obtain ⟨x, hx⟩ := hv (by omega)
      exact ⟨x, by rw [hw (by omega), mul_one, hx]⟩
    · exact fun h => absurd h (by have := hw.1; omega)
    · intro h
      obtain ⟨z, hz⟩ := hv (by omega)
      obtain ⟨x, hx⟩ := hw (by omega)
      exact ⟨z • x, by rw [map_mul, ← hx, ← hz, pureWords_mul_leftWords]⟩
    · intro h
      obtain ⟨z, hz⟩ := hv (by omega)
      obtain ⟨z', hz'⟩ := hw (by omega)
      exact ⟨z * z', by rw [map_mul, map_mul, hz, hz']⟩

/-- Chains of degree `0` on the torus are combinations of words in pure chords. -/
private theorem exists_pureWords (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains true true 0) :
    ∃ z : ChordAlgebra (PureChord K p 0), pureWords z = intWords x :=
  mem_of_mem_linkChains ((pureWords (K := K) (p := p)).toAddMonoidHom.range.comap
    intWords.toAddMonoidHom) (fun w hw => (hw.isLowestWord hp rfl).imp fun _ h =>
      h.trans (intWords_wordElement w).symm) hx

/-- Chains of degree `0` that begin on the sphere and end on the torus have one mixed chord, which
is the last letter. -/
private theorem exists_leftWords (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains true false 0) :
    ∃ z, leftWords z = intWords x :=
  mem_of_mem_linkChains ((AddMonoidHom.mk' (leftWords (K := K) (p := p)) leftWords_add).range.comap
    intWords.toAddMonoidHom) (fun w hw => (hw.isLowestWord hp rfl).imp fun _ h =>
      h.trans (intWords_wordElement w).symm) hx

/-- Chains of degree `1` that begin on the torus and end on the sphere have one mixed chord, which
is the first letter. -/
private theorem exists_rightWords (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains false true 1) :
    ∃ z, rightWords z = intWords x :=
  mem_of_mem_linkChains ((AddMonoidHom.mk' (rightWords (K := K) (p := p))
    rightWords_add).range.comap intWords.toAddMonoidHom) (fun w hw =>
      ((hw.isLowestWord hp).2 rfl).imp fun _ h => h.trans (intWords_wordElement w).symm) hx

private theorem letter_mem_linkChains {P : LinkChord K p → Prop}
    (c : {c : LinkChord K p // P c ∧ c.degree = n}) (hs : c.1.finish ∈ linkComponent K p s)
    (ht : c.1.start ∈ linkComponent K p t) : wordElement (chordLetter c.1) ∈ linkChains s t n := by
  have h := (IsComposableWord.chord c.1 hs ht).mem_linkChains
  rwa [c.2.2] at h

/-- Combinations of words in pure chords of degree `0` are chains. -/
private theorem exists_intWords_eq_pureWords (z : ChordAlgebra (PureChord K p 0)) :
    ∃ x ∈ linkChains true true 0, intWords x = pureWords z := by
  induction z using WordAlgebra.induction with
  | inl γ =>
    exact ⟨_, (IsComposableWord.torusClass γ).mem_linkChains,
      (intWords_wordElement _).trans (pureWords_inl γ).symm⟩
  | letter c =>
    exact ⟨_, letter_mem_linkChains c c.2.1.2 c.2.1.1,
      (intWords_wordElement _).trans (pureWords_chordLetter c).symm⟩
  | mul a b ha hb =>
    obtain ⟨x, hx, ha⟩ := ha
    obtain ⟨y, hy, hb⟩ := hb
    have hxy := mul_mem_linkChains hx hy
    exact ⟨_, hxy, by rw [map_mul, map_mul, ha, hb]⟩
  | add a b ha hb =>
    obtain ⟨x, hx, ha⟩ := ha
    obtain ⟨y, hy, hb⟩ := hb
    exact ⟨_, add_mem hx hy, by rw [map_add, map_add, ha, hb]⟩
  | smul r a ha =>
    obtain ⟨x, hx, ha⟩ := ha
    exact ⟨_, zsmul_mem hx r, by rw [map_zsmul, map_zsmul, ha]⟩

private theorem exists_intWords_eq_leftWords
    (z : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    ∃ x ∈ linkChains true false 0, intWords x = leftWords z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp [leftWords]⟩
  | add a b ha hb =>
    obtain ⟨x, hx, ha⟩ := ha
    obtain ⟨y, hy, hb⟩ := hb
    exact ⟨_, add_mem hx hy, by rw [map_add, leftWords_add, ha, hb]⟩
  | single b r =>
    obtain ⟨x, hx, hr⟩ := exists_intWords_eq_pureWords r
    have hxb := mul_mem_linkChains hx
      (letter_mem_linkChains (s := true) (t := false) b b.2.1.2 b.2.1.1)
    exact ⟨_, hxb, by rw [map_mul, hr, intWords_wordElement, leftWords_single]⟩

private theorem exists_intWords_eq_rightWords
    (z : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    ∃ x ∈ linkChains false true 1, intWords x = rightWords z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp [rightWords]⟩
  | add a b ha hb =>
    obtain ⟨x, hx, ha⟩ := ha
    obtain ⟨y, hy, hb⟩ := hb
    exact ⟨_, add_mem hx hy, by rw [map_add, rightWords_add, ha, hb]⟩
  | single b r =>
    obtain ⟨x, hx, hr⟩ := exists_intWords_eq_pureWords r
    have hbx := mul_mem_linkChains
      (letter_mem_linkChains (s := false) (t := true) b b.2.1.2 b.2.1.1) hx
    exact ⟨_, hbx, by rw [map_mul, hr, intWords_wordElement, rightWords_single]⟩

end Lowest

section Derivation

variable {s t : Bool} {n : ℕ} {w : ChordWord (LinkChord K p)} {x : ChordAlgebra (LinkChord K p)}

/-- Words that can be read along a boundary are composable. -/
private theorem isComposableWord_of_isComposable {k : ℕ}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {b : Fin k → LinkChord K p}
    (h : IsComposable (s = true) (t = true) β b) :
    IsComposableWord s t (∑ j, (b j).degree) (alternatingWord β b) := by
  induction k generalizing s with
  | zero =>
    have h1 : (s = true) = (t = true) := congrFun h.1 0
    obtain rfl : s = t := by cases s <;> cases t <;> simp_all
    have h2 : (s = true) ∨ β 0 = 1 := h.2 0
    have h3 : alternatingWord β b = Monoid.Coprod.inl (β 0) := by simp [alternatingWord]
    rw [h3, Finset.univ_eq_empty, Finset.sum_empty]
    cases s
    · rw [h2.resolve_left nofun, map_one]
      exact .sphereClass
    · exact .torusClass _
  | succ k ih =>
    classical
    have h1 (j : Fin (k + 1)) : ((b j).start ∈ unitConormal K) =
        (Fin.snoc (fun i => (b (Fin.succ i)).finish ∈ unitConormal K) (t = true) :
          Fin (k + 1) → Prop) j := by
      refine (congrFun h.1 j.succ).trans ?_
      cases j using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    let r : Bool := decide ((b 0).start ∈ unitConormal K)
    have hr : (r = true) = ((b 0).start ∈ unitConormal K) := propext decide_eq_true_iff
    have h2 : IsComposable (r = true) (t = true) (fun j => β j.succ) fun i => b i.succ := by
      have h3 : (Fin.cons (r = true) fun i => (b (Fin.succ i)).start ∈ unitConormal K :
          Fin (k + 1) → Prop) = fun j => (b j).start ∈ unitConormal K := by
        funext j
        cases j using Fin.cases
        exacts [hr, rfl]
      exact ⟨h3.trans (funext h1), fun j => (congrFun h3 j).symm ▸ h.2 j.succ⟩
    have h3 : (s = true) = ((b 0).finish ∈ unitConormal K) := congrFun h.1 0
    have h4 : alternatingWord β b = Monoid.Coprod.inl (β 0) * chordLetter (b 0) *
        alternatingWord (fun j => β j.succ) fun i => b i.succ := by
      simp [alternatingWord, List.ofFn_succ, chordLetter, mul_assoc]
    have h5 : (b 0).finish ∈ linkComponent K p s := by
      cases s
      · exact (b 0).finish_mem.resolve_left fun h => Bool.false_ne_true (cast h3.symm h)
      · exact h3 ▸ rfl
    have h6 : (b 0).start ∈ linkComponent K p r := by
      cases hr' : r
      · exact (b 0).start_mem.resolve_left fun h =>
          Bool.false_ne_true (hr'.symm.trans (cast hr.symm h))
      · exact hr ▸ hr'
    have h7 : IsComposableWord (K := K) (p := p) s s 0 (Monoid.Coprod.inl (β 0)) := by
      cases s
      · rw [(h.2 0).resolve_left nofun, map_one]
        exact .sphereClass
      · exact .torusClass _
    rw [h4, Fin.sum_univ_succ, ← zero_add (b 0).degree]
    exact (h7.mul (.chord _ h5 h6)).mul (ih h2)

/-- The parity of composable words. -/
private theorem wordParity_wordElement (h : IsComposableWord s t n w) :
    wordParity LinkChord.degree (wordElement w) = (-1 : ℤ) ^ n • wordElement w := by
  induction h with
  | torusClass γ => exact (wordParity_inl _ γ).trans (by rw [pow_zero, one_smul]; rfl)
  | sphereClass =>
    rw [pow_zero, one_smul, wordElement, map_one, map_one]
  | chord c => exact wordParity_chordLetter _ c
  | mul _ _ hv hw => rw [wordElement_mul, map_mul, hv, hw, smul_mul_smul_comm, pow_add]

private theorem wordParity_eq (hx : x ∈ linkChains s t n) :
    wordParity LinkChord.degree x = (-1 : ℤ) ^ n • x :=
  mem_of_mem_linkChains ((wordParity (R := ℤ) LinkChord.degree).toAddMonoidHom.eqLocus
    (DistribSMul.toAddMonoidHom _ ((-1 : ℤ) ^ n))) (fun _ hw => wordParity_wordElement hw) hx

private theorem intWords_wordParity (x : ChordAlgebra (LinkChord K p)) :
    intWords (wordParity LinkChord.degree x) = wordParity LinkChord.degree (intWords x) := by
  induction x using WordAlgebra.induction with
  | inl γ =>
    rw [wordParity_inl]
    exact (intWords_wordElement _).trans
      ((congrArg _ (intWords_wordElement _)).trans (wordParity_inl _ γ)).symm
  | letter x =>
    rw [wordParity_chordLetter, map_zsmul]
    refine ((congrArg _ (intWords_wordElement _)).trans ?_).trans
      ((congrArg _ (intWords_wordElement _)).trans (wordParity_chordLetter _ x)).symm
    rw [← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹]]
    simp
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_zsmul, map_zsmul, map_zsmul, ha]

variable {𝒞 : DiscKind (LinkChord K p) (LinkChord K p)} (C : 𝒞.Count)

/-- The words of the discs at a chord, added up with their signs. -/
private def linkValue (c : LinkChord K p) : ChordAlgebra (LinkChord K p) :=
  ∑ i : C.toDiscCount.disc c, (C.sign i : ℤ) • wordElement (C.toDiscCount.word i)

/-- The derivation that these values give. -/
private def linkDer : ChordAlgebra (LinkChord K p) →+ ChordAlgebra (LinkChord K p) :=
  (wordDer (R := ℤ) LinkChord.degree (linkValue C)).toAddMonoidHom

private theorem linkDer_mul (x y : ChordAlgebra (LinkChord K p)) : linkDer C (x * y) =
    linkDer C x * y + wordParity LinkChord.degree x * linkDer C y :=
  (wordDer_mul _ _ x y).trans (add_comm _ _)

private theorem linkDer_inl (γ : Multiplicative (ℤ × ℤ)) :
    linkDer C (wordElement (Monoid.Coprod.inl γ)) = 0 :=
  wordDer_inl _ _ γ

private theorem linkDer_chordLetter (c : LinkChord K p) :
    linkDer C (wordElement (chordLetter c)) = linkValue C c :=
  wordDer_chordLetter _ _ c

variable {C} (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K)
  (fun a => a.start ∈ unitConormal K) LinkChord.degree 1)

include hC

private theorem intWords_linkValue (c : LinkChord K p) :
    intWords (linkValue C c) = C.toDiscCount.value c := by
  rw [hC.value_eq, linkValue, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, intWords_wordElement]

private theorem intWords_linkDer (x : ChordAlgebra (LinkChord K p)) : intWords (linkDer C x) =
    wordDer LinkChord.degree C.toDiscCount.value (intWords x) := by
  induction x using WordAlgebra.induction with
  | inl γ =>
    refine (congrArg _ (linkDer_inl C γ)).trans ((map_zero _).trans ?_)
    exact ((congrArg _ (intWords_wordElement _)).trans (wordDer_inl _ _ γ)).symm
  | letter c =>
    refine (congrArg _ (linkDer_chordLetter C c)).trans ((intWords_linkValue hC c).trans ?_)
    exact ((congrArg _ (intWords_wordElement _)).trans (wordDer_chordLetter _ _ c)).symm
  | mul a b ha hb =>
    rw [linkDer_mul, map_add, map_mul, map_mul, map_mul, wordDer_mul, ha, hb, intWords_wordParity,
      add_comm]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, ha]

/-- The differential lowers the degree by one and respects the summands. -/
private theorem linkDer_wordElement_mem (hp : ∀ s, K 0 s ≠ p) (h : IsComposableWord s t n w) :
    (n = 0 → linkDer C (wordElement w) = 0) ∧
      ∀ m, n = m + 1 → linkDer C (wordElement w) ∈ linkChains s t m := by
  induction h with
  | torusClass γ => exact ⟨fun _ => linkDer_inl C γ, nofun⟩
  | sphereClass => exact ⟨fun _ => by simpa using linkDer_inl C 1, nofun⟩
  | @chord s t c hs ht =>
    rw [linkDer_chordLetter]
    refine ⟨fun h => Finset.sum_eq_zero fun i _ => ?_, fun m hm => sum_mem fun i _ =>
      zsmul_mem ?_ _⟩
    · have := (hC c i).2.1
      omega
    · obtain ⟨h1, h2, -⟩ := hC c i
      refine IsComposableWord.mem_linkChains ?_
      have h0 {x : Phase} (hx : x ∈ unitFibre p) : x ∉ unitConormal K :=
        fun ⟨r, hr, _⟩ => hp r (hr.trans hx.1)
      have h3 {x : Phase} {s : Bool} (hx : x ∈ linkComponent K p s) :
          (x ∈ unitConormal K) = (s = true) := by
        cases s
        · exact propext (iff_of_false (h0 hx) nofun)
        · exact propext (iff_of_true hx rfl)
      change IsComposable (c.finish ∈ unitConormal K) (c.start ∈ unitConormal K) _ _ at h1
      rw [h3 hs, h3 ht] at h1
      obtain rfl : ∑ j, (𝒞.chord (C.disc i) j).degree = m := by omega
      exact isComposableWord_of_isComposable h1
  | @mul s t u m n v w hv' hw' hv hw =>
    rw [wordElement_mul, linkDer_mul, wordParity_wordElement hv']
    refine ⟨fun h => ?_, fun r hr => add_mem ?_ ?_⟩
    · rw [hv.1 (by omega), hw.1 (by omega), zero_mul, mul_zero, add_zero]
    · obtain _ | m := m
      · rw [hv.1 rfl, zero_mul]
        exact zero_mem _
      · obtain rfl : r = m + n := by omega
        exact mul_mem_linkChains (hv.2 m rfl) hw'.mem_linkChains
    · obtain _ | n := n
      · rw [hw.1 rfl, mul_zero]
        exact zero_mem _
      · obtain rfl : r = m + n := by omega
        rw [smul_mul_assoc]
        exact zsmul_mem (mul_mem_linkChains hv'.mem_linkChains (hw.2 n rfl)) _

private theorem linkDer_eq_zero (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains s t 0) :
    linkDer C x = 0 :=
  mem_of_mem_linkChains (linkDer C).ker
    (fun _ hw => (linkDer_wordElement_mem hC hp hw).1 rfl) hx

private theorem linkDer_mem (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains s t (n + 1)) :
    linkDer C x ∈ linkChains s t n :=
  mem_of_mem_linkChains ((linkChains s t n).comap (linkDer C))
    (fun _ hw => (linkDer_wordElement_mem hC hp hw).2 n rfl) hx

/-- Chains of degree `1` that begin on the torus and end on the sphere are cycles. -/
private theorem linkDer_eq_zero_of_one (hp : ∀ s, K 0 s ≠ p) (hx : x ∈ linkChains false true 1) :
    linkDer C x = 0 := by
  have h : (linkChains false true 0 : AddSubgroup (ChordAlgebra (LinkChord K p))) = ⊥ := by
    refine AddSubgroup.closure_eq_bot_iff.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact absurd rfl (hw.isLowestWord hp).1
  exact AddSubgroup.mem_bot.1 (h ▸ linkDer_mem hC hp hx)

end Derivation

section Kernels

variable {S R P Q : Type} [Ring S] [Ring R] [AddCommGroup P] [Module S P] [AddCommGroup Q]
  [Module R Q] {σ : S →+* R} [RingHomSurjective σ]

/-- An element lies in a submodule that contains the kernel if its image is generated by images of
elements of the submodule. -/
private theorem mem_of_map_mem_span (q : P →ₛₗ[σ] Q) (N : Submodule S P) {T : Set Q}
    (hT : ∀ z ∈ T, ∃ x ∈ N, q x = z) (hq : ∀ x, q x = 0 → x ∈ N) {x : P}
    (hx : q x ∈ Submodule.span R T) : x ∈ N := by
  obtain ⟨y, hy, hyx⟩ := (Submodule.span_le (p := N.map q)).2 (fun z hz => hT z hz) hx
  have h := N.add_mem (hq (x - y) (by rw [map_sub, hyx, sub_self])) hy
  rwa [sub_add_cancel] at h

end Kernels

namespace LinkChoices

section Maps

variable {D : LinkChoices K} (hD : D.HasFiniteCounts) {x y : ChordAlgebra (LinkChord K D.point)}

/-- The classes in the ring of the triple. -/
private def ringMap : ChordAlgebra (LinkChord K D.point) →+* RingKK hD :=
  (toCokernelRing (dA hD)).comp (lowestRing.comp intWords)

/-- The classes in the left module of the triple. -/
private def leftMap : ChordAlgebra (LinkChord K D.point) →+ ModKp hD :=
  (AddMonoidHom.mk' (leftClass (dA hD) (dB hD)) leftClass_add).comp
    (lowestLeft.comp intWords.toAddMonoidHom)

/-- The classes in the right module of the triple. -/
private def rightMap : ChordAlgebra (LinkChord K D.point) →+ ModPK hD :=
  (AddMonoidHom.mk' (rightClass (dA hD) (dC hD)) rightClass_add).comp
    (lowestRight.comp intWords.toAddMonoidHom)

private theorem lowestLeft_leftWords {p : Space}
    (x : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) : lowestLeft (leftWords x) = x := by
  simpa using lowestLeft_mul_leftWords 1 x

private theorem lowestRight_rightWords {p : Space}
    (x : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    lowestRight (rightWords x) = x := by
  have h := lowestRight_rightWords_mul 1 x
  rw [mul_one, map_one, op_one] at h
  exact h.trans (one_smul (ChordAlgebra (PureChord K p 0))ᵐᵒᵖ x)

private theorem leftMap_eq {z} (hz : intWords x = leftWords z) :
    leftMap hD x = leftClass (dA hD) (dB hD) z :=
  congrArg (leftClass (dA hD) (dB hD)) ((congrArg lowestLeft hz).trans (lowestLeft_leftWords z))

private theorem rightMap_eq {z} (hz : intWords x = rightWords z) :
    rightMap hD x = rightClass (dA hD) (dC hD) z :=
  congrArg (rightClass (dA hD) (dC hD))
    ((congrArg lowestRight hz).trans (lowestRight_rightWords z))

private theorem ringMap_eq {z} (hz : intWords x = pureWords z) :
    ringMap hD x = toCokernelRing (dA hD) z :=
  congrArg (toCokernelRing (dA hD)) ((congrArg lowestRing hz).trans (lowestRing_pureWords z))

private theorem leftMap_mul (x : ChordAlgebra (LinkChord K D.point))
    (hy : y ∈ linkChains true false 0) : leftMap hD (x * y) = ringMap hD x • leftMap hD y := by
  obtain ⟨z, hz⟩ := exists_leftWords D.isRegular.notMem hy
  rw [leftMap_eq hD hz.symm]
  refine Eq.trans ?_ (leftClass_smul (lowestRing (intWords x)) z)
  refine congrArg (leftClass (dA hD) (dB hD)) ?_
  refine Eq.trans (congrArg lowestLeft ?_) (lowestLeft_mul_leftWords _ z)
  exact (map_mul intWords x y).trans (congrArg _ hz.symm)

private theorem rightMap_mul (x : ChordAlgebra (LinkChord K D.point))
    (hy : y ∈ linkChains false true 1) :
    rightMap hD (y * x) = op (ringMap hD x) • rightMap hD y := by
  obtain ⟨z, hz⟩ := exists_rightWords D.isRegular.notMem hy
  rw [rightMap_eq hD hz.symm]
  refine Eq.trans ?_ (rightClass_smul (lowestRing (intWords x)) z)
  refine congrArg (rightClass (dA hD) (dC hD)) ?_
  refine Eq.trans (congrArg lowestRight ?_) (lowestRight_rightWords_mul _ z)
  exact (map_mul intWords y x).trans (congrArg (· * _) hz.symm)

end Maps

section Relations

variable {D : LinkChoices K} {hD : D.HasFiniteCounts}
  {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
  {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
  (h : HasValues hD C.toDiscCount.value m)
  (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
    LinkChord.degree 1)
  {s t : Bool} {n : ℕ} {w : ChordWord (LinkChord K D.point)}
  {x y : ChordAlgebra (LinkChord K D.point)}

include h hC

/-- Boundaries are relations of the ring. -/
private theorem ringMap_linkDer (x : ChordAlgebra (LinkChord K D.point)) :
    ringMap hD (linkDer C x) = 0 := by
  refine Eq.trans (congrArg (fun w => toCokernelRing (dA hD) (lowestRing w))
    (intWords_linkDer hC x)) (h.toCokernelRing_wordDer hC _)

variable (hD C) in
omit h hC in
/-- One degree above the lowest one boundaries are relations. -/
private def IsRelation : Bool → Bool → ℕ → ChordWord (LinkChord K D.point) → Prop
  | true, true, _, _ => True
  | true, false, n, w => n = 1 → leftMap hD (linkDer C (wordElement w)) = 0
  | false, true, n, w => n = 2 → rightMap hD (linkDer C (wordElement w)) = 0
  | false, false, n, w => n = 1 → linkDer C (wordElement w) = 0

private theorem isRelation (hw : IsComposableWord s t n w) : IsRelation hD C s t n w := by
  have hp := D.isRegular.notMem
  induction hw with
  | torusClass γ => trivial
  | sphereClass => exact nofun
  | @chord s t c hs ht =>
    cases s <;> cases t
    · refine absurd c.start_mem_or_finish_mem ?_
      rintro (⟨r, hr, -⟩ | ⟨r, hr, -⟩)
      exacts [hp r (hr.trans ht.1), hp r (hr.trans hs.1)]
    · intro hc
      rw [linkDer_chordLetter, rightMap_eq hD ((intWords_linkValue hC c).trans
        (h.fromKnot ⟨c, ⟨ht, hs⟩, hc⟩))]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)
    · intro hc
      rw [linkDer_chordLetter, leftMap_eq hD ((intWords_linkValue hC c).trans
        (h.toKnot ⟨c, ⟨ht, hs⟩, hc⟩))]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)
    · trivial
  | @mul s t u m n v w hv' hw' hv hw =>
    have e : linkDer C (wordElement (v * w)) = linkDer C (wordElement v) * wordElement w +
        (-1 : ℤ) ^ m • (wordElement v * linkDer C (wordElement w)) := by
      rw [wordElement_mul, linkDer_mul, wordParity_wordElement hv', smul_mul_assoc]
    have hv₀ := linkDer_wordElement_mem hC hp hv'
    have hw₀ := linkDer_wordElement_mem hC hp hw'
    have hv₁ := hv'.isLowestWord hp
    have hw₁ := hw'.isLowestWord hp
    cases s <;> cases t <;> cases u
    · intro hmn
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by omega
      · rw [e, hv₀.1 rfl, hw rfl, zero_mul, mul_zero, smul_zero, add_zero]
      · rw [e, hw₀.1 rfl, hv rfl, zero_mul, mul_zero, smul_zero, add_zero]
    · intro hmn
      have := hw₁.1
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) := by omega
      · rw [hv₁ rfl, one_mul]
        exact hw rfl
      · rw [e, hv rfl, linkDer_eq_zero_of_one hC hp hw'.mem_linkChains, zero_mul, mul_zero,
          smul_zero, add_zero, map_zero]
    · intro hmn
      have := hv₁.1
      obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 0 := by omega
      rw [e, hw₀.1 rfl, linkDer_eq_zero_of_one hC hp hv'.mem_linkChains, zero_mul, mul_zero,
        smul_zero, add_zero]
    · intro hmn
      have := hv₁.1
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) := by omega
      · rw [e, linkDer_eq_zero_of_one hC hp hv'.mem_linkChains, zero_mul, zero_add, map_zsmul,
          rightMap_mul hD _ hv'.mem_linkChains, ringMap_linkDer h hC, op_zero, zero_smul, smul_zero]
      · rw [e, hw₀.1 rfl, mul_zero, smul_zero, add_zero, rightMap_mul hD _ (hv₀.2 1 rfl), hv rfl,
          smul_zero]
    · intro hmn
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by omega
      · rw [e, hv₀.1 rfl, hw rfl, zero_mul, mul_zero, smul_zero, add_zero, map_zero]
      · rw [hw₁ rfl, mul_one]
        exact hv rfl
    · trivial
    · intro hmn
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by omega
      · rw [e, hv₀.1 rfl, zero_mul, zero_add, map_zsmul, leftMap_mul hD _ (hw₀.2 0 rfl), hw rfl,
          smul_zero, smul_zero]
      · rw [e, hw₀.1 rfl, mul_zero, smul_zero, add_zero, leftMap_mul hD _ hw'.mem_linkChains,
          ringMap_linkDer h hC, zero_smul]
    · trivial

private theorem leftMap_linkDer (hx : x ∈ linkChains true false 1) :
    leftMap hD (linkDer C x) = 0 :=
  mem_of_mem_linkChains (s := true) (t := false) (n := 1) ((leftMap hD).comp (linkDer C)).ker
    (fun _ hw => isRelation h hC hw rfl) hx

private theorem rightMap_linkDer (hx : x ∈ linkChains false true 2) :
    rightMap hD (linkDer C x) = 0 :=
  mem_of_mem_linkChains (s := false) (t := true) (n := 2) ((rightMap hD).comp (linkDer C)).ker
    (fun _ hw => isRelation h hC hw rfl) hx

end Relations

section Boundaries

variable {D : LinkChoices K} {hD : D.HasFiniteCounts}
  {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
  {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
  (h : HasValues hD C.toDiscCount.value m)
  (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
    LinkChord.degree 1)
  {x : ChordAlgebra (LinkChord K D.point)}

include h hC

/-- Relations of the ring are boundaries. -/
private theorem exists_linkDer_eq_pureWords {z : ChordAlgebra (PureChord K D.point 0)}
    (hz : toCokernelRing (dA hD) z = 0) :
    ∃ y ∈ linkChains true true 1, intWords (linkDer C y) = pureWords z := by
  have hp := D.isRegular.notMem
  obtain ⟨J, hJ⟩ : ∃ J : TwoSidedIdeal (ChordAlgebra (PureChord K D.point 0)), ∀ z, z ∈ J ↔
      ∃ y ∈ linkChains true true 1, intWords (linkDer C y) = pureWords z := by
    refine ⟨.mk' {z | ∃ y ∈ linkChains true true 1, intWords (linkDer C y) = pureWords z}
      ⟨0, zero_mem _, by rw [map_zero, map_zero, map_zero]⟩ ?_ ?_ ?_ ?_, fun z =>
        TwoSidedIdeal.mem_mk' ..⟩
    · rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
      exact ⟨y + y', add_mem hy hy', by rw [map_add, map_add, map_add, ha, hb]⟩
    · rintro a ⟨y, hy, ha⟩
      exact ⟨-y, neg_mem hy, by rw [map_neg, map_neg, map_neg, ha]⟩
    · rintro a b ⟨y, hy, hb⟩
      obtain ⟨x, hx, ha⟩ := exists_intWords_eq_pureWords a
      have hxy := mul_mem_linkChains hx hy
      refine ⟨x * y, hxy, ?_⟩
      rw [linkDer_mul, linkDer_eq_zero hC hp hx, wordParity_eq hx, zero_mul, zero_add, pow_zero,
        one_smul, map_mul, map_mul, ha, hb]
    · rintro a b ⟨y, hy, ha⟩
      obtain ⟨x, hx, hb⟩ := exists_intWords_eq_pureWords b
      have hyx := mul_mem_linkChains hy hx
      refine ⟨y * x, hyx, ?_⟩
      rw [linkDer_mul, linkDer_eq_zero hC hp hx, mul_zero, add_zero, map_mul, map_mul, ha, hb]
  have hJ' (z : ChordAlgebra (PureChord K D.point 0)) : J.ringCon.mk' z = 0 ↔ z ∈ J := by
    rw [← TwoSidedIdeal.mem_ker, J.ker_ringCon_mk']
  obtain ⟨f, hf⟩ := exists_ringHom_cokernel (R := J.ringCon.Quotient) (dA := dA hD)
      (φ := J.ringCon.mk') fun c => by
    have hc := letter_mem_linkChains (s := true) (t := true) c c.2.1.2 c.2.1.1
    exact (hJ' _).2 ((hJ _).2 ⟨_, hc, by rw [linkDer_chordLetter, intWords_linkValue hC, h.pure]⟩)
  exact (hJ z).1 ((hJ' z).1 (by rw [← hf, hz, map_zero]))

/-- Relations of the left module are boundaries. -/
private theorem exists_linkDer_eq_leftWords
    {z : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)}
    (hz : leftClass (dA hD) (dB hD) z = 0) :
    ∃ y ∈ linkChains true false 1, intWords (linkDer C y) = leftWords z := by
  have hp := D.isRegular.notMem
  let N : Submodule (ChordAlgebra (PureChord K D.point 0))
      (ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)) := {
    carrier := {z | ∃ y ∈ linkChains true false 1, intWords (linkDer C y) = leftWords z}
    zero_mem' := ⟨0, zero_mem _, by rw [map_zero, map_zero]; simp [leftWords]⟩
    add_mem' := by
      rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
      exact ⟨y + y', add_mem hy hy', by rw [map_add, map_add, leftWords_add, ha, hb]⟩
    smul_mem' := by
      rintro a b ⟨y, hy, hb⟩
      obtain ⟨x, hx, ha⟩ := exists_intWords_eq_pureWords a
      have hxy := mul_mem_linkChains hx hy
      refine ⟨x * y, hxy, ?_⟩
      rw [linkDer_mul, linkDer_eq_zero hC hp hx, wordParity_eq hx, zero_mul, zero_add, pow_zero,
        one_smul, map_mul, ha, hb, pureWords_mul_leftWords] }
  have : RingHomSurjective (toCokernelRing (dA hD)) := ⟨toCokernelRing_surjective (dA hD)⟩
  let q : (ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
      →ₛₗ[toCokernelRing (dA hD)] (ToKnotChord K D.point 0 →₀ CokernelRing (dA hD)) := {
    toFun := fun z => z.mapRange (toCokernelRing (dA hD)) (map_zero _)
    map_add' := Finsupp.mapRange_add (map_add _)
    map_smul' := fun r z => Finsupp.ext fun b => map_mul (toCokernelRing (dA hD)) r (z b) }
  refine mem_of_map_mem_span q N ?_ (fun x hx => ?_) ((Submodule.Quotient.mk_eq_zero _).1 hz)
  · rintro _ ⟨c, rfl⟩
    have hc := letter_mem_linkChains (s := true) (t := false) c c.2.1.2 c.2.1.1
    exact ⟨dB hD c, ⟨_, hc, by rw [linkDer_chordLetter, intWords_linkValue hC, h.toKnot]⟩, rfl⟩
  · rw [← x.sum_single]
    refine N.sum_mem fun b _ => ?_
    obtain ⟨y, hy, hb⟩ := exists_linkDer_eq_pureWords h hC (DFunLike.congr_fun hx b)
    have hb' := letter_mem_linkChains (s := true) (t := false) b b.2.1.2 b.2.1.1
    have hyb := mul_mem_linkChains hy hb'
    refine ⟨_, hyb, ?_⟩
    rw [linkDer_mul, linkDer_eq_zero hC hp hb', mul_zero, add_zero, map_mul, hb,
      intWords_wordElement, leftWords_single]

/-- Relations of the right module are boundaries. -/
private theorem exists_linkDer_eq_rightWords
    {z : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)}
    (hz : rightClass (dA hD) (dC hD) z = 0) :
    ∃ y ∈ linkChains false true 2, intWords (linkDer C y) = rightWords z := by
  have hp := D.isRegular.notMem
  let N : Submodule (ChordAlgebra (PureChord K D.point 0))ᵐᵒᵖ
      (FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) := {
    carrier := {z | ∃ y ∈ linkChains false true 2, intWords (linkDer C y) = rightWords z}
    zero_mem' := ⟨0, zero_mem _, by rw [map_zero, map_zero]; simp [rightWords]⟩
    add_mem' := by
      rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
      exact ⟨y + y', add_mem hy hy', by rw [map_add, map_add, rightWords_add, ha, hb]⟩
    smul_mem' := by
      rintro a b ⟨y, hy, hb⟩
      obtain ⟨x, hx, ha⟩ := exists_intWords_eq_pureWords a.unop
      have hyx := mul_mem_linkChains hy hx
      refine ⟨y * x, hyx, ?_⟩
      rw [linkDer_mul, linkDer_eq_zero hC hp hx, mul_zero, add_zero, map_mul, ha, hb,
        rightWords_mul_pureWords, op_unop] }
  have : RingHomSurjective (toCokernelRing (dA hD)).op :=
    ⟨fun r => (toCokernelRing_surjective (dA hD) r.unop).imp' op fun _ h => congrArg op h⟩
  let q : (FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0))
      →ₛₗ[(toCokernelRing (dA hD)).op] (FromKnotChord K D.point 1 →₀ CokernelRing (dA hD)) := {
    toFun := fun z => z.mapRange (toCokernelRing (dA hD)) (map_zero _)
    map_add' := Finsupp.mapRange_add (map_add _)
    map_smul' := fun r z => Finsupp.ext fun b => map_mul (toCokernelRing (dA hD)) (z b) r.unop }
  refine mem_of_map_mem_span q N ?_ (fun x hx => ?_) ((Submodule.Quotient.mk_eq_zero _).1 hz)
  · rintro _ ⟨c, rfl⟩
    have hc := letter_mem_linkChains (s := false) (t := true) c c.2.1.2 c.2.1.1
    exact ⟨dC hD c, ⟨_, hc, by rw [linkDer_chordLetter, intWords_linkValue hC, h.fromKnot]⟩, rfl⟩
  · rw [← x.sum_single]
    refine N.sum_mem fun b _ => ?_
    obtain ⟨y, hy, hb⟩ := exists_linkDer_eq_pureWords h hC (DFunLike.congr_fun hx b)
    have hb' := letter_mem_linkChains (s := false) (t := true) b b.2.1.2 b.2.1.1
    have hby := mul_mem_linkChains hb' hy
    refine ⟨-(wordElement (chordLetter b.1) * y), neg_mem hby, ?_⟩
    rw [map_neg, linkDer_mul, linkDer_eq_zero_of_one hC hp hb', zero_mul, zero_add,
      wordParity_eq hb', pow_one, neg_smul, one_smul, neg_mul, neg_neg, map_mul, hb,
      intWords_wordElement, rightWords_single]

end Boundaries

end LinkChoices

namespace LinkDisc

variable {J : Phase → Phase →L[ℝ] Phase} {D E : LinkDisc K p J} {N : ℝ → Space}
  {coord : LinkChord K p → Bool → ℝ × ℝ} {w w' : ChordWord (LinkChord K p)}

private theorem hasKnotWord_iff {j : Fin (D.arity + 1)} {γ : Multiplicative (ℤ × ℤ)} :
    D.HasKnotWord N coord j (m := 0) (fun _ => γ) Fin.elim0 ↔ D.HasArcClass N coord j γ :=
  ⟨fun h => h.choose_spec.2 0, fun h =>
    ⟨Nat.le_of_lt_succ j.isLt, fun i => i.elim0, Fin.forall_fin_one.2 h⟩⟩

/-- Equal discs have equal words. -/
private theorem IsSame.hasLinkWord (h : D.IsSame E) (hD : D.HasLinkWord N coord w) :
    E.HasLinkWord N coord w := by
  obtain ⟨β, rfl, hβ⟩ := hD
  have key (j : Fin (D.arity + 1)) (γ) (hj : D.HasArcClass N coord j γ) :=
    h.hasKnotWord (hasKnotWord_iff.2 hj)
  obtain ⟨k, x, hx, σ, u, top, chord, h0, h1, h2, h3, h4, h5, h6, h7⟩ := E
  obtain ⟨r, hr, t, c, hc, e, ht, hi, hE⟩ := h
  dsimp only at e ht hi hE
  subst e ht
  obtain rfl : chord = D.chord := funext fun i => (hi i).1
  refine ⟨β, rfl, fun j => (hβ j).imp (fun h => hasKnotWord_iff.1 (key j _ h)) fun h =>
    ⟨fun s hs => ?_, h.2⟩⟩
  have hs' : r * s + t ∈ D.arc j := fun i => by
    rw [show D.puncture i = r * x i + t from (hi i).2.2]
    exact ⟨fun h => by linarith [mul_lt_mul_of_pos_left ((hs i).1 h) hr],
      fun h => by linarith [mul_lt_mul_of_pos_left ((hs i).2 h) hr]⟩
  have h8 : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => by
    have h := Complex.ofReal_injective h
    obtain h' | h' := lt_or_ge (i : ℕ) j
    exacts [((hs i).1 h').ne' h, ((hs i).2 h').ne h]⟩
  have h9 := h.1 _ hs'
  push_cast at h9
  exact (congrArg Prod.fst (hE s h8)).trans h9

/-- A disc has one word. -/
private theorem HasLinkWord.eq (hp : ∀ s, K 0 s ≠ p) (h : D.HasLinkWord N coord w)
    (h' : D.HasLinkWord N coord w') : w = w' := by
  obtain ⟨β, rfl, hβ⟩ := h
  obtain ⟨β', rfl, hβ'⟩ := h'
  have key (j : Fin (D.arity + 1)) (γ) (h1 : D.HasArcClass N coord j γ)
      (h2 : ∀ t ∈ D.arc j, (D.toFun t).1 = p) : False := by
    have := D.arcBegin_neBot j
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (D.arc_mem_arcBegin j)
    obtain ⟨-, -, f, -, hf, -⟩ := h1
    exact hp _ ((congrArg Prod.fst (hf t ht)).trans (h2 t ht))
  refine congrArg (alternatingWord · _) (funext fun j => ?_)
  obtain h1 | h1 := hβ j <;> obtain h2 | h2 := hβ' j
  · exact congrFun ((hasKnotWord_iff.2 h1).eq (hasKnotWord_iff.2 h2)).1 0
  · exact (key j _ h1 h2.1).elim
  · exact (key j _ h2 h1.1).elim
  · rw [h1.2, h2.2]

end LinkDisc

namespace LinkChoices

variable {D : LinkChoices K} {M : CountData K D.point (LinkChord K D.point)}

/-- The discs that are counted have their words. -/
private theorem hasLinkWord_disc (h : D.IsChoice M) (C : (M.kind D.acs).Count)
    {c : LinkChord K D.point} (i : C.index c) :
    (C.disc i).1.HasLinkWord D.normal D.coord (C.toDiscCount.word i) := by
  have hc : IsEndCoordinates K M.coordinates.normal D.point D.coord :=
    h.normal_eq ▸ D.isEndCoordinates
  obtain ⟨A, hA, hβ, -⟩ := C.hasArcs i
  have e : (C.disc i).1.chord = (C.disc i).2.1.2 := funext fun j => ((h.chord_eq _).2 j).2
  refine ⟨fun j => Multiplicative.ofAdd (A j 0, A j 1), ?_, fun j => ?_⟩
  · rw [e]
    exact congrArg (alternatingWord · _) hβ.symm
  · obtain h1 | h1 := (C.disc i).1.forall_mem_range_or M.coordinates.ne j
    · refine .inl (h.normal_eq ▸ (C.disc i).1.hasArcClass_of_hasClasses hc h.framing hA j ?_)
      intro t ht htp
      obtain ⟨s, hs⟩ := h1 t ht
      exact M.coordinates.ne s (hs.trans htp)
    · have := (C.disc i).1.arcBegin_neBot j
      obtain ⟨t, ht⟩ := Filter.nonempty_of_mem ((C.disc i).1.arc_mem_arcBegin j)
      refine .inr ⟨h1, ?_⟩
      exact congrArg (fun a : Fin 3 → ℤ => Multiplicative.ofAdd (a 0, a 1))
        ((C.disc i).1.eq_zero_of_hasClasses h.framing hA j ht (h1 t ht))

/-- The values of the differential are the signed counts of discs. -/
private theorem isSignedCount_iff_linkValue (h : D.IsChoice M) (C : (M.kind D.acs).Count)
    (c : LinkChord K D.point) (x : ChordAlgebra (LinkChord K D.point)) :
    IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc (J := D.acs) c)
      (fun E w => E.HasLinkWord D.normal D.coord w) wordElement x ↔ x = linkValue C c := by
  have hp := M.coordinates.ne
  have hP (i : C.index c) : IsDifferentialDisc c (C.disc i).1 :=
    ⟨fun j => ((h.chord_eq _).2 j).1, (h.chord_eq _).1.trans (C.top_eq i),
      (h.isRigid_kind _).1 (C.isRigid i)⟩
  refine isSignedCount_iff (D := fun i : C.toDiscCount.disc c => (C.disc i).1)
    (σ := fun i => C.sign i) (w := fun i => C.toDiscCount.word i)
    (fun h h' => LinkDisc.isSame_iff hp (.inl ⟨h.1, h'.1⟩)) hP
    (fun i j hij => C.injective i j ((LinkDisc.isSame_iff hp (.inl ⟨(hP i).1, (hP j).1⟩)).1 hij))
    (fun E hE => ?_) (fun i E _ hE σ' => ?_) (fun i E _ hE w' => ?_) x
  · obtain ⟨h1, rfl, h2⟩ := hE
    let t : (M.kind D.acs).Disc := ⟨E, (E.top, E.chord), (h.isGeneric.chord_eq _).symm,
      fun i => ⟨h1 i, (h.isGeneric.chord_eq _).symm⟩⟩
    obtain ⟨i, hi⟩ := C.exists_isSame t ((h.isRigid_kind t).2 h2)
    exact ⟨i, (LinkDisc.isSame_iff hp (.inl ⟨(hP i).1, h1⟩)).2 hi⟩
  · obtain ⟨σ, hσ⟩ := D.exists_hasSign_iff _ (.inl (hP i).1) (hP i).2.2
    have hi : (C.disc i).1.IsSame (C.disc i).1 :=
      ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, rfl, by simp⟩, fun z _ => by simp⟩
    rw [hσ E hE, ← (hσ _ hi _).1 (h.hasSign_kind _ (C.hasSign i))]
  · have h1 := hE.hasLinkWord (hasLinkWord_disc h C i)
    exact ⟨fun h2 => h2.eq hp h1, fun h2 => h2 ▸ h1⟩

variable {D : LinkChoices K}

/-- The differential squares to zero. -/
private theorem linkDer_linkDer {M : CountData K D.point (LinkChord K D.point)} (h : D.IsChoice M)
    (C : (M.kind D.acs).Count) (x : ChordAlgebra (LinkChord K D.point)) :
    linkDer C (linkDer C x) = 0 := by
  have hC := h.isGeneric.hasPathWords h.exponent_eq C
  have hdeg : M.degree = LinkChord.degree :=
    funext fun c => congrArg LinkChord.degree (h.isGeneric.chord_eq c)
  refine wordDer_wordDer (fun c => ?_) (fun c => ?_) x
  · obtain ⟨s, hs⟩ : ∃ s, c.finish ∈ linkComponent K D.point s :=
      c.finish_mem.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    obtain ⟨t, ht⟩ : ∃ t, c.start ∈ linkComponent K D.point t :=
      c.start_mem.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    have h1 := linkDer_wordElement_mem hC D.isRegular.notMem (.chord c hs ht)
    rw [linkDer_chordLetter] at h1
    obtain hn | hn := eq_or_ne c.degree 0
    · rw [h1.1 hn, map_zero, smul_zero, neg_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [wordParity_eq (h1.2 m hm), hm, pow_succ, mul_neg_one, neg_smul, neg_neg]
  · refine intWords_injective ((intWords_linkDer hC _).trans ?_)
    rw [intWords_linkValue hC, map_zero, ← hdeg]
    exact h.isGeneric.wordDer_value_eq_zero c

/-- The product of the triple is that of chains. -/
private theorem product_eq (hD : D.HasFiniteCounts) {x y : ChordAlgebra (LinkChord K D.point)}
    {r s : ChordAlgebra (PureChord K D.point 0)} (hx : intWords x = pureWords r)
    (hy : intWords y = pureWords s) {a : AnyToKnotChord K D.point} {c : AnyFromKnotChord K D.point}
    (ha : a.1.degree = 0) (hc : c.1.degree = 1) :
    D.existsUnique_classProduct.exists.choose (leftMap hD (x * wordElement (chordLetter a.1)))
      (rightMap hD (wordElement (chordLetter c.1) * y)) =
        ringMap hD (x * fromPure K D.point (product hD a c) * y) := by
  have h1 : intWords (x * wordElement (chordLetter a.1)) =
      leftWords (Finsupp.single ⟨a.1, a.2, ha⟩ r) := by
    rw [map_mul, hx, intWords_wordElement, leftWords_single]
  have h2 : intWords (wordElement (chordLetter c.1) * y) =
      rightWords (Finsupp.single ⟨c.1, c.2, hc⟩ s) := by
    rw [map_mul, hy, intWords_wordElement, rightWords_single]
  rw [leftMap_eq hD h1, rightMap_eq hD h2]
  refine (D.existsUnique_classProduct.exists.choose_spec _ _).trans ((lowestProduct_eq ..).trans ?_)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_mul, map_mul,
    ringMap_eq hD hx, ringMap_eq hD hy]
  refine congrArg (toCokernelRing (dA hD) r * · * toCokernelRing (dA hD) s) ?_
  refine congrArg (toCokernelRing (dA hD)) ((lowestRing_pureWords_eq_toDegreeZero _).symm.trans ?_)
  exact congrArg lowestRing (intWords_fromPure _).symm

end LinkChoices

/-- **The KCH-triple is the homology of the Legendrian algebra of the link.**  This algebra has one
differential, which squares to zero, lowers the degree by one and respects the summands.  The ring
and the modules of the triple are the homology `H₀(𝒜_KK)`, `H₀(𝒜_Kp)` and `H₁(𝒜_pK)` of three
summands, with the products of words and the classes of the torus, and the product of the triple is
that of chains, which counts discs with two positive punctures. -/
theorem EnhancedKCHData.exists_tripleHomology (D : EnhancedKCHData K) :
    ∃ d : ChordAlgebra (LinkChord K D.point) →+ ChordAlgebra (LinkChord K D.point),
      (∀ d', D.IsLinkDifferential d' ↔ d' = d) ∧ (∀ x, d (d x) = 0) ∧
      (∀ s t n, ∀ x ∈ linkChains s t (n + 1), d x ∈ linkChains s t n) ∧
      ∃ (f : ChordAlgebra (LinkChord K D.point) →+* D.RingKK)
        (g : ChordAlgebra (LinkChord K D.point) →+ D.ModKp)
        (h : ChordAlgebra (LinkChord K D.point) →+ D.ModPK),
        IsSummandHomology d true true 0 f.toAddMonoidHom ∧ IsSummandHomology d true false 0 g ∧
        IsSummandHomology d false true 1 h ∧
        (∀ γ, f (wordElement (Monoid.Coprod.inl γ)) = D.torus (MonoidAlgebra.of ℤ _ γ)) ∧
        (∀ x, ∀ y ∈ linkChains true false 0, g (x * y) = f x • g y) ∧
        (∀ x, ∀ y ∈ linkChains false true 1, h (y * x) = op (f x) • h y) ∧
        ∃ μ ∈ D.product, ∀ (a : AnyToKnotChord K D.point) (c : AnyFromKnotChord K D.point),
          a.1.degree = 0 → c.1.degree = 1 → ∀ x ∈ linkChains true true 0,
            ∀ y ∈ linkChains true true 0, μ (g (x * wordElement (chordLetter a.1)))
              (h (wordElement (chordLetter c.1) * y)) =
                f (x * fromPure K D.point (D.chordProduct a c) * y) := by
  obtain ⟨D, rfl⟩ := D.exists_enhanced_eq
  have hp := D.isRegular.notMem
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  obtain ⟨P⟩ := hM.isGeneric.nonempty_productCount
  obtain ⟨hD, hv⟩ := hM.exists_hasValues C P D.exists_hasSign_iff
  have hC := hM.isGeneric.hasPathWords hM.exponent_eq C
  refine ⟨linkDer C, fun d => ⟨fun hd => AddMonoidHom.ext fun x => ?_, ?_⟩, fun x => ?_,
    fun s t n x hx => linkDer_mem hC hp hx, LinkChoices.ringMap hD, LinkChoices.leftMap hD,
    LinkChoices.rightMap hD, ⟨fun z => ?_, fun x hx _ => ⟨fun h0 => ?_, ?_⟩⟩,
    ⟨fun z => ?_, fun x hx _ => ⟨fun h0 => ?_, ?_⟩⟩,
    ⟨fun z => ?_, fun x hx _ => ⟨fun h0 => ?_, ?_⟩⟩, fun γ => ?_,
    fun x y hy => LinkChoices.leftMap_mul hD x hy,
    fun x y hy => LinkChoices.rightMap_mul hD x hy, _, rfl, fun a c ha hc x hx y hy => ?_⟩
  · induction x using WordAlgebra.induction with
    | inl γ => exact (hd.inl γ).trans (linkDer_inl C γ).symm
    | letter c =>
      exact ((LinkChoices.isSignedCount_iff_linkValue hM C c _).1 ((hd.chord c _).2 rfl)).trans
        (linkDer_chordLetter C c).symm
    | mul a b ha hb =>
      exact (hd.leibniz a b).trans ((congrArg₂ (· * b + wordParity LinkChord.degree a * ·) ha
        hb).trans (linkDer_mul C a b).symm)
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r a ha => rw [map_zsmul, map_zsmul, ha]
  · rintro rfl
    exact ⟨linkDer_mul C, linkDer_inl C, fun c x =>
      (LinkChoices.isSignedCount_iff_linkValue hM C c x).trans
        (iff_of_eq (congrArg (x = ·) (linkDer_chordLetter C c).symm))⟩
  · exact LinkChoices.linkDer_linkDer hM C x
  · obtain ⟨r, rfl⟩ := toCokernelRing_surjective _ z
    obtain ⟨x, hx, hr⟩ := exists_intWords_eq_pureWords r
    exact ⟨x, hx, linkDer_eq_zero hC hp hx, LinkChoices.ringMap_eq hD hr⟩
  · obtain ⟨z, hz⟩ := exists_pureWords hp hx
    obtain ⟨y, hy, hyz⟩ := LinkChoices.exists_linkDer_eq_pureWords hv hC
      ((LinkChoices.ringMap_eq hD hz.symm).symm.trans h0)
    exact ⟨y, hy, intWords_injective (hyz.trans hz)⟩
  · rintro ⟨y, -, rfl⟩
    exact LinkChoices.ringMap_linkDer hv hC y
  · obtain ⟨r, rfl⟩ := leftClass_surjective _ _ z
    obtain ⟨x, hx, hr⟩ := exists_intWords_eq_leftWords r
    exact ⟨x, hx, linkDer_eq_zero hC hp hx, LinkChoices.leftMap_eq hD hr⟩
  · obtain ⟨z, hz⟩ := exists_leftWords hp hx
    obtain ⟨y, hy, hyz⟩ := LinkChoices.exists_linkDer_eq_leftWords hv hC
      ((LinkChoices.leftMap_eq hD hz.symm).symm.trans h0)
    exact ⟨y, hy, intWords_injective (hyz.trans hz)⟩
  · rintro ⟨y, hy, rfl⟩
    exact LinkChoices.leftMap_linkDer hv hC hy
  · obtain ⟨r, rfl⟩ := rightClass_surjective _ _ z
    obtain ⟨x, hx, hr⟩ := exists_intWords_eq_rightWords r
    exact ⟨x, hx, linkDer_eq_zero_of_one hC hp hx, LinkChoices.rightMap_eq hD hr⟩
  · obtain ⟨z, hz⟩ := exists_rightWords hp hx
    obtain ⟨y, hy, hyz⟩ := LinkChoices.exists_linkDer_eq_rightWords hv hC
      ((LinkChoices.rightMap_eq hD hz.symm).symm.trans h0)
    exact ⟨y, hy, intWords_injective (hyz.trans hz)⟩
  · rintro ⟨y, hy, rfl⟩
    exact LinkChoices.rightMap_linkDer hv hC hy
  · exact (LinkChoices.ringMap_eq hD ((intWords_wordElement _).trans (pureWords_inl γ).symm)).trans
      (D.enhanced.torus_of γ).symm
  · obtain ⟨r, hr⟩ := exists_pureWords hp hx
    obtain ⟨s, hs⟩ := exists_pureWords hp hy
    exact LinkChoices.product_eq hD hr.symm hs.symm ha hc

end KnotContact

end
