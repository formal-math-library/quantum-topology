/-
Cobordisms give maps of the triples of enhanced knot contact homology.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ProductRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.InducedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestCounts

/-!
# Cobordisms and triples

The counts of discs of a cobordism respect the differentials, and the products up to a homotopy.
Their lowest parts are values on the chords of lowest degree that carry the relations of the ring
and of the modules to relations, and the product to the product.

## Main results

* `KnotContact.DiscKind.Count.joinedValue_eq_sum`: the buildings with three discs.
* `KnotContact.LinkChoices.exists_isTripleMap`: the map of the triples.
-/

open MulOpposite
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

namespace DiscKind.Count

variable {X Y : Type} {𝒟 : DiscKind X Y} {𝒟₀ : DiscKind (Y × Y) Y}

/-- The sum over the buildings with three discs, when the last letters of the discs on the left and
the first letters of those on the right are given. -/
theorem joinedValue_eq_sum (F : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X)
    {k : ∀ i : F.toDiscCount.disc a.1, Fin (F.toDiscCount.arity i)}
    {l : ∀ j : F.toDiscCount.disc a.2, Fin (F.toDiscCount.arity j)}
    (hk : ∀ i, (k i : ℕ) + 1 = F.toDiscCount.arity i) (hl : ∀ j, (l j : ℕ) = 0) :
    joinedValue F P a = ∑ i, ∑ j, (F.toDiscCount.coeff i * F.toDiscCount.coeff j) •
      (MonoidAlgebra.of ℤ[T;T⁻¹] _ (F.toDiscCount.wordBefore i (k i)) *
        P.toDiscCount.value (F.toDiscCount.chord i (k i), F.toDiscCount.chord j (l j)) *
          MonoidAlgebra.of ℤ[T;T⁻¹] _ (F.toDiscCount.wordAfter j (l j))) := by
  let e (x : Σ (i : F.toDiscCount.disc a.1) (j : F.toDiscCount.disc a.2), P.toDiscCount.disc
      (F.toDiscCount.chord i (k i), F.toDiscCount.chord j (l j))) : Join F P a :=
    ⟨x.1, x.2.1, k x.1, l x.2.1, x.2.2, hk _, hl _⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨i, j, c⟩ ⟨i', j', c'⟩ h
      cases h
      rfl
    · rintro ⟨i, j, k', l', c, hk', hl'⟩
      obtain rfl : k' = k i := Fin.ext (Nat.succ_injective (hk'.trans (hk i).symm))
      obtain rfl : l' = l j := Fin.ext (hl'.trans (hl j).symm)
      exact ⟨⟨i, j, c⟩, rfl⟩
  rw [joinedValue, ← finsum_eq_of_bijective e he fun _ => rfl, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DiscCount.value, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← map_mul, ← map_mul]
  refine congrArg (· • _) ?_
  simp only [toDiscCount, Join.sign, Join.fibre, e, LaurentPolynomial.T_add, zsmul_eq_mul,
    Int.cast_mul]
  ring

end DiscKind.Count

namespace LinkChoices

open DiscKind.Count

section Maps

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
  (φ : LinkChord K₁ p₁ → WordAlgebra ℤ[T;T⁻¹] (LinkChord K₀ p₀))

/-- The lowest part of a map of algebras of words. -/
private theorem lowestRing_wordHom {P : LinkChord K₁ p₁ → Prop} (z : ChordAlgebra {c // P c}) :
    lowestRing (wordHom φ (pureWords z)) = wordHom (fun c => lowestRing (φ c.1)) z := by
  induction z using WordAlgebra.induction with
  | inl γ =>
    refine (congrArg (fun w => lowestRing (wordHom φ w)) (pureWords_inl γ)).trans ?_
    rw [wordHom_inl, wordHom_inl, lowestRing_inl]
    rfl
  | letter c =>
    refine (congrArg (fun w => lowestRing (wordHom φ w)) (pureWords_chordLetter c)).trans ?_
    rw [wordHom_chordLetter, wordHom_chordLetter]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_zsmul, ha]

/-- Values that are zero in positive degree. -/
private theorem wordHom_toDegreeZero {A : Type} {f : LinkChord K₁ p₁ → ChordAlgebra A}
    (h : ∀ c, c.degree ≠ 0 → f c = 0) (z : ChordAlgebra (AnyPureChord K₁ p₁)) :
    wordHom (fun a : PureChord K₁ p₁ 0 => f a.1) (toDegreeZero z) = wordHom (fun c => f c.1) z := by
  induction z using WordAlgebra.induction with
  | inl γ => simp [toDegreeZero, wordHom]
  | letter c =>
    by_cases h1 : c.1.degree = 0
    · simp [toDegreeZero, chordLetter, h1, wordHom, wordElement]
    · simp [toDegreeZero, chordLetter, h1, wordHom, h]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_zsmul, ha]

/-- The lowest part on the left module. -/
private theorem lowestLeft_wordHom
    (h : ∀ b : ToKnotChord K₁ p₁ 0, leftWords (lowestLeft (φ b.1)) = φ b.1)
    (x : ToKnotChord K₁ p₁ 0 →₀ ChordAlgebra (PureChord K₁ p₁ 0)) :
    lowestLeft (wordHom φ (leftWords x)) =
      x.sum fun b r => wordHom (fun c => lowestRing (φ c.1)) r • lowestLeft (φ b.1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [leftWords]
  | add x y hx hy =>
    rw [leftWords_add, map_add, map_add, hx, hy,
      Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
  | single b r =>
    rw [leftWords_single, map_mul, wordHom_chordLetter, ← h, lowestLeft_mul_leftWords,
      lowestRing_wordHom, Finsupp.sum_single_index (by simp)]

/-- The lowest part on the right module. -/
private theorem lowestRight_wordHom
    (h : ∀ c : FromKnotChord K₁ p₁ 1, rightWords (lowestRight (φ c.1)) = φ c.1)
    (y : FromKnotChord K₁ p₁ 1 →₀ ChordAlgebra (PureChord K₁ p₁ 0)) :
    lowestRight (wordHom φ (rightWords y)) =
      y.sum fun c s => op (wordHom (fun c => lowestRing (φ c.1)) s) • lowestRight (φ c.1) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [rightWords]
  | add x y hx hy =>
    rw [rightWords_add, map_add, map_add, hx, hy,
      Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
  | single c s =>
    rw [rightWords_single, map_mul, wordHom_chordLetter, ← h, lowestRight_rightWords_mul,
      lowestRing_wordHom, Finsupp.sum_single_index (by simp)]

end Maps

section Relations

variable {K : SpaceKnot} {D : LinkChoices K} {hD : D.HasFiniteCounts}
  {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
  {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
  (h : HasValues hD C.toDiscCount.value m)
  (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
    LinkChord.degree 1)

include h hC

/-- The differential of a word with a chord to the torus at the end is a relation. -/
private theorem leftClass_wordDer (w : WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point))
    {b : LinkChord K D.point} (hb : b.start ∉ unitConormal K) (hd : b.degree ≤ 1) :
    leftClass (dA hD) (dB hD) (lowestLeft (wordDer LinkChord.degree C.toDiscCount.value
      (w * MonoidAlgebra.of _ _ (chordLetter b)))) = 0 := by
  have h1 := LinkChord.isToKnot_of_notMem hb
  rw [wordDer_mul, wordDer_chordLetter, map_add, leftClass_add]
  obtain h2 | h2 : b.degree = 0 ∨ b.degree = 1 := by omega
  · have h3 : C.toDiscCount.value b = 0 :=
      Finset.sum_eq_zero fun i _ => absurd (hC b i).2.1 (by omega)
    rw [h3, mul_zero, map_zero, leftClass_zero, zero_add]
    refine (congrArg _ (lowestLeft_mul_chordLetter _ ⟨b, h1, h2⟩)).trans ?_
    rw [← mul_one (lowestRing _), ← smul_eq_mul, ← Finsupp.smul_single, leftClass_smul,
      h.toCokernelRing_wordDer hC, zero_smul]
  · have h3 : leftClass (dA hD) (dB hD) (dB hD ⟨b, h1, h2⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)
    rw [lowestLeft_mul_chordLetter_eq_zero _ fun h4 => by omega, leftClass_zero, add_zero,
      h.toKnot ⟨b, h1, h2⟩, lowestLeft_mul_leftWords, leftClass_smul, h3, smul_zero]

/-- The differential of a word with a chord from the torus at the beginning is a relation. -/
private theorem rightClass_wordDer (w : WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point))
    {c : LinkChord K D.point} (hc : c.finish ∉ unitConormal K) (hd : c.degree ≤ 2) :
    rightClass (dA hD) (dC hD) (lowestRight (wordDer LinkChord.degree C.toDiscCount.value
      (MonoidAlgebra.of _ _ (chordLetter c) * w))) = 0 := by
  have h1 := LinkChord.isFromKnot_of_notMem hc
  have h4 := LinkChord.degree_pos_of_notMem hc
  rw [wordDer_mul, wordDer_chordLetter, map_add, rightClass_add, wordParity_chordLetter,
    smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  obtain h2 | h2 : c.degree = 1 ∨ c.degree = 2 := by omega
  · have h3 : C.toDiscCount.value c = 0 := Finset.sum_eq_zero fun i _ => by
      obtain ⟨k, -, h5, -⟩ := (hC c i).1.exists_first hc h1.1
      have h6 := LinkChord.degree_pos_of_notMem h5
      have h7 := Finset.single_le_sum (f := fun j => (𝒞.chord (C.disc i) j).degree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h8 := (hC c i).2.1
      omega
    rw [h3, zero_mul, map_zero, rightClass_zero, add_zero]
    refine (congrArg _ (lowestRight_chordLetter_mul _ ⟨c, h1, h2⟩)).trans ?_
    rw [← one_mul (lowestRing _), ← op_smul_eq_mul, ← Finsupp.smul_single, rightClass_smul,
      h.toCokernelRing_wordDer hC, op_zero, zero_smul]
  · have h3 : rightClass (dA hD) (dC hD) (dC hD ⟨c, h1, h2⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)
    rw [lowestRight_chordLetter_mul_eq_zero _ fun h5 => by omega, rightClass_zero, zero_add,
      h.fromKnot ⟨c, h1, h2⟩, lowestRight_rightWords_mul, rightClass_smul, h3, smul_zero]

end Relations

section Cobordism

variable {K₀ K₁ : SpaceKnot} {D₁ : LinkChoices K₁} {D₀ : LinkChoices K₀}
  {hD₀ : D₀.HasFiniteCounts}
  {𝒞₀ : DiscKind (LinkChord K₀ D₀.point) (LinkChord K₀ D₀.point)}
  {𝒫₀ : DiscKind (LinkChord K₀ D₀.point × LinkChord K₀ D₀.point) (LinkChord K₀ D₀.point)}
  {ℱ : DiscKind (LinkChord K₁ D₁.point) (LinkChord K₀ D₀.point)}
  {C₀ : 𝒞₀.Count} {P₀ : 𝒫₀.Count} {F : ℱ.Count}

section Values

variable (h₀ : HasValues hD₀ C₀.toDiscCount.value P₀.toDiscCount.value)
  (hF : F.HasPathWords (fun a => a.finish ∈ unitConormal K₁) (fun a => a.start ∈ unitConormal K₁)
    LinkChord.degree 0)

include hF

/-- The letters of the value of a chord have at most its degree. -/
private theorem degree_chord_le {a : LinkChord K₁ D₁.point} (i : F.toDiscCount.disc a)
    (k : Fin (F.toDiscCount.arity i)) : (F.toDiscCount.chord i k).degree ≤ a.degree :=
  (Finset.single_le_sum (f := fun k => (F.toDiscCount.chord i k).degree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_eq (hF a i).2.1

include h₀

section Relations

variable (hC₀ : C₀.HasPathWords (fun a => a.finish ∈ unitConormal K₀)
  (fun a => a.start ∈ unitConormal K₀) LinkChord.degree 1)

include hC₀

/-- The differential of the value of a chord to the torus is a relation. -/
private theorem leftClass_wordDer_value {b : LinkChord K₁ D₁.point}
    (hb : b.finish ∈ unitConormal K₁) (hb' : b.start ∉ unitConormal K₁) (hd : b.degree = 1) :
    leftClass (dA hD₀) (dB hD₀) (lowestLeft (wordDer LinkChord.degree C₀.toDiscCount.value
      (F.toDiscCount.value b))) = 0 := by
  let L := (AddMonoidHom.mk' (leftClass (dA hD₀) (dB hD₀)) leftClass_add).comp
    (lowestLeft.comp (wordDer LinkChord.degree C₀.toDiscCount.value).toAddMonoidHom)
  change L _ = 0
  rw [hF.value_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨k, -, h3, h4⟩ := hF.exists_last hb hb' i
  rw [map_zsmul, h4, map_mul]
  exact (congrArg _ (leftClass_wordDer h₀ hC₀ _ h3 ((degree_chord_le hF i k).trans_eq hd))).trans
    (smul_zero _)

/-- The differential of the value of a chord from the torus is a relation. -/
private theorem rightClass_wordDer_value {c : LinkChord K₁ D₁.point}
    (hc : c.finish ∉ unitConormal K₁) (hc' : c.start ∈ unitConormal K₁) (hd : c.degree = 2) :
    rightClass (dA hD₀) (dC hD₀) (lowestRight (wordDer LinkChord.degree C₀.toDiscCount.value
      (F.toDiscCount.value c))) = 0 := by
  let L := (AddMonoidHom.mk' (rightClass (dA hD₀) (dC hD₀)) rightClass_add).comp
    (lowestRight.comp (wordDer LinkChord.degree C₀.toDiscCount.value).toAddMonoidHom)
  change L _ = 0
  rw [hF.value_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨k, -, h3, h4⟩ := hF.exists_first hc hc' i
  rw [map_zsmul, h4, map_mul]
  exact (congrArg _ (rightClass_wordDer h₀ hC₀ _ h3 ((degree_chord_le hF i k).trans_eq hd))).trans
    (smul_zero _)

end Relations

/-- The product of the lowest parts of the values of a cobordism. -/
private theorem lowestRing_joinedValue {b c : LinkChord K₁ D₁.point}
    (hb : b.finish ∈ unitConormal K₁) (hb' : b.start ∉ unitConormal K₁) (hbd : b.degree = 0)
    (hc : c.finish ∉ unitConormal K₁) (hc' : c.start ∈ unitConormal K₁) (hcd : c.degree = 1) :
    toCokernelRing (dA hD₀) (lowestRing (joinedValue F P₀ (b, c))) =
      lowestProduct hD₀ (lowestLeft (F.toDiscCount.value b))
        (lowestRight (F.toDiscCount.value c)) := by
  choose k b' hk hkb hw _ using hF.exists_toKnot hb hb' hbd
  choose l c' hl hlc hw' _ using hF.exists_fromKnot hc hc' hcd
  let L y := AddMonoidHom.mk' (fun x => lowestProduct hD₀ x y) fun x x' =>
    lowestProduct_add_left hD₀ x x' y
  let R x := AddMonoidHom.mk' (fun y => lowestProduct hD₀ x y) fun y y' =>
    lowestProduct_add_right hD₀ x y y'
  change _ = L _ _
  rw [joinedValue_eq_sum F P₀ (b, c) hk hl, map_sum, map_sum, hF.value_eq b, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  change _ = _ • R _ _
  rw [hF.value_eq c, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 {a} (i : F.toDiscCount.disc a) :
      F.toDiscCount.coeff i = ((F.sign i : ℤ) : ℤ[T;T⁻¹]) := by
    change (F.sign i : ℤ) • LaurentPolynomial.T (F.fibre i) = _
    rw [(hF a i).2.2, LaurentPolynomial.T_zero, zsmul_one]
  rw [h1, h1, map_zsmul, map_zsmul, smul_smul, ← Int.cast_mul, Int.cast_smul_eq_zsmul, map_zsmul,
    map_zsmul]
  refine congrArg _ ?_
  change _ = lowestProduct _ (lowestLeft (MonoidAlgebra.of _ _ (F.toDiscCount.word i)))
    (lowestRight (MonoidAlgebra.of _ _ (F.toDiscCount.word j)))
  rw [hkb, hlc, h₀.product ⟨_, (b' i).2.1⟩ ⟨_, (c' j).2.1⟩, hw, hw']
  simp only [map_mul]
  rw [lowestLeft_mul_chordLetter, lowestRight_chordLetter_mul, lowestProduct_eq,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    lowestRing_pureWords_eq_toDegreeZero]

end Values

variable {hD₁ : D₁.HasFiniteCounts}
  {𝒞₁ : DiscKind (LinkChord K₁ D₁.point) (LinkChord K₁ D₁.point)}
  {𝒫₁ : DiscKind (LinkChord K₁ D₁.point × LinkChord K₁ D₁.point) (LinkChord K₁ D₁.point)}
  {𝒢 : DiscKind (LinkChord K₁ D₁.point × LinkChord K₁ D₁.point) (LinkChord K₀ D₀.point)}

/-- **A cobordism gives a map of the triples.** -/
theorem exists_isTripleMap {C₁ : 𝒞₁.Count} {P₁ : 𝒫₁.Count}
    (h₁ : HasValues hD₁ C₁.toDiscCount.value P₁.toDiscCount.value)
    (h₀ : HasValues hD₀ C₀.toDiscCount.value P₀.toDiscCount.value)
    (hC₀ : C₀.HasPathWords (fun a => a.finish ∈ unitConormal K₀)
      (fun a => a.start ∈ unitConormal K₀) LinkChord.degree 1)
    (hF : F.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 0) {G : 𝒢.Count}
    (hchain : ∀ c, wordHom F.toDiscCount.value (C₁.toDiscCount.value c) =
      wordDer LinkChord.degree C₀.toDiscCount.value (F.toDiscCount.value c)) {κ : ℤˣ}
    (hprod : ∀ (b : ToKnotChord K₁ D₁.point 0) (c : FromKnotChord K₁ D₁.point 1),
      wordHom F.toDiscCount.value (P₁.toDiscCount.value (b.1, c.1)) =
        wordDer LinkChord.degree C₀.toDiscCount.value (G.toDiscCount.value (b.1, c.1)) +
          (κ : ℤ) • joinedValue F P₀ (b.1, c.1)) :
    ∃ V : LowestValues D₁ D₀, V.IsReadFrom κ F.toDiscCount.value ∧ V.IsTripleMap hD₁ hD₀ := by
  have hp {b : LinkChord K₁ D₁.point} (hb : b.IsToKnot) : b.start ∉ unitConormal K₁ :=
    fun ⟨s, hs, _⟩ => D₁.isRegular.notMem s (hs.trans hb.1.1)
  have hp' {c : LinkChord K₁ D₁.point} (hc : c.IsFromKnot) : c.finish ∉ unitConormal K₁ :=
    fun ⟨s, hs, _⟩ => D₁.isRegular.notMem s (hs.trans hc.2.1)
  have hb (b : ToKnotChord K₁ D₁.point 0) := hF.leftWords_lowestLeft b.2.1.2 (hp b.2.1) b.2.2
  have hc (c : FromKnotChord K₁ D₁.point 1) :=
    hF.rightWords_lowestRight (hp' c.2.1) c.2.1.1 c.2.2
  let V : LowestValues D₁ D₀ :=
    { pure a := lowestRing (F.toDiscCount.value a.1)
      toKnot b := lowestLeft (F.toDiscCount.value b.1)
      fromKnot c := (κ : ℤ) • lowestRight (F.toDiscCount.value c.1) }
  refine ⟨V, ⟨fun a => (hF.pureWords_lowestRing a.2.1.1 a.2.2).symm, fun b => (hb b).symm,
    fun c => ?_⟩, ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun b c => ?_⟩⟩
  · refine Eq.trans ?_ (congrArg ((κ : ℤ) • ·)
      (map_zsmul (AddMonoidHom.mk' (rightWords (K := K₀) (p := D₀.point)) rightWords_add) _ _).symm)
    change _ = (κ : ℤ) • (κ : ℤ) • rightWords _
    rw [hc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  · have h2 := lowestRing_wordHom F.toDiscCount.value (dA hD₁ c)
    rw [← h₁.pure, hchain] at h2
    exact (congrArg _ h2).symm.trans (h₀.toCokernelRing_wordDer hC₀ _)
  · have h2 := lowestLeft_wordHom F.toDiscCount.value hb (dB hD₁ c)
    rw [← h₁.toKnot, hchain] at h2
    exact (congrArg _ h2).symm.trans (leftClass_wordDer_value h₀ hF hC₀ c.2.1.2 (hp c.2.1) c.2.2)
  · have h2 := lowestRight_wordHom F.toDiscCount.value hc (dC hD₁ c)
    rw [← h₁.fromKnot, hchain] at h2
    have h3 : V.right (dC hD₁ c) = (κ : ℤ) • (dC hD₁ c).sum fun c s =>
        op (wordHom (fun c => lowestRing (F.toDiscCount.value c.1)) s) •
          lowestRight (F.toDiscCount.value c.1) := by
      rw [Finsupp.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [h3, ← h2]
    refine (map_zsmul (AddMonoidHom.mk' (rightClass (dA hD₀) (dC hD₀)) rightClass_add) _ _).trans
      ((congrArg _ ?_).trans (smul_zero _))
    exact rightClass_wordDer_value h₀ hF hC₀ (hp' c.2.1) c.2.1.1 c.2.2
  · have h2 := lowestRing_wordHom F.toDiscCount.value (product hD₁ ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)
    rw [← h₁.product, hprod, map_add] at h2
    refine (congrArg _ (wordHom_toDegreeZero (fun c => hF.lowestRing_value_eq_zero) _)).trans ?_
    rw [← h2, map_add, h₀.toCokernelRing_wordDer hC₀, zero_add, map_zsmul, map_zsmul,
      lowestRing_joinedValue h₀ hF b.2.1.2 (hp b.2.1) b.2.2 (hp' c.2.1) c.2.1.1 c.2.2]
    exact (map_zsmul (AddMonoidHom.mk' (lowestProduct hD₀ (lowestLeft (F.toDiscCount.value b.1)))
      (lowestProduct_add_right hD₀ _)) _ _).symm

end Cobordism

end LinkChoices

end KnotContact

end
