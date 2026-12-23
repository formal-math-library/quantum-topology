/-
The triple of official data of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepsExist
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LeibnizWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LongLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ShortRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Point.StripUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Point.UnitStrips

/-!
# The triple of a thin knot round the origin

The product with a relation of a module is a sum over discs with two positive punctures, where the
relation of a pure chord takes the place of this chord.  Next to a slice all these chords are near,
and next to the opposite slice there is one long chord alone, or a shorter one with short chords.
So official data have the triple of a thin knot and a point of its axis.

## Main result

* `KnotContact.Thin.AxisKnot.exists_isAxisTriple`
-/

open Filter Set Topology Braid Multiplicative

noncomputable section

namespace KnotContact.Thin

open NgDGA

section Algebra

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type}

/-- There is a letter in a word that is not a class. -/
private theorem exists_letter {k : ℕ} (hk : k ≠ 0) (γ : Fin (k + 1) → Multiplicative (ℤ × ℤ))
    (e : Fin k → A₀) : ∃ (a : A₀) (u v : ChordAlgebra A₀),
      wordElement (alternatingWord γ e) = u * wordElement (chordLetter a) * v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨e 0, wordElement (.inl (γ 0)), wordElement (.inl (γ 1) * (List.ofFn fun i : Fin k =>
    chordLetter (e i.succ) * .inl (γ i.succ.succ)).prod), ?_⟩
  rw [alternatingWord, List.ofFn_succ, List.prod_cons]
  simp only [wordElement, map_mul, mul_assoc]
  rfl

/-- The number of the words with one letter at a chord. -/
private def letterCount (a : B₀) (x : A₀) : (B₀ →₀ ChordAlgebra A₀) →+ ℤ where
  toFun y := (forgetClasses (y a)).coeff (.of x)
  map_zero' := by simp
  map_add' y z := by simp

private theorem forgetClasses_classElement (γ : Multiplicative (ℤ × ℤ)) :
    forgetClasses (classElement γ : ChordAlgebra A₀) = 1 := by
  simp [forgetClasses, classElement, wordElement, MonoidAlgebra.one_def]

/-- A chord from the origin bounds its neighbours alone, or also a word with a short chord. -/
private theorem HasMixedRelations.eq_or_exists {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
    {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
    (h : HasMixedRelations N C β q T) {s : ZMod (2 * m)} {g : Fin (n - 1) × Bool}
    (hg : β.letter q s = some g) :
    (∃ x : ℤˣ, T.toKnot (N.toWide (s, outer g)) = (x : ℤ) • (N.toAt C β q s (outer g) false -
      (C.sign s (outer g) : ℤ) • N.toAt C β q s (outer g) true)) ∨
    ∃ (v w : Bool) (o : ZMod (2 * m) × OffDiag (Fin n)),
      SlicedChord.a o.1 o.2 = β.short q s (outward g, v) ∧
        letterCount (N.toNarrow (β.placeAt q s (inner g) w)) (N.short o)
          (T.toKnot (N.toWide (s, outer g))) ≠ 0 := by
  classical
  obtain ⟨x, ν, hx⟩ := h.toKnot_outer s g hg
  by_cases hν : ν = 0
  · exact .inl ⟨x, by simp [hx, hν]⟩
  obtain ⟨v, w, hvw⟩ : ∃ v w, ν v w ≠ 0 := by
    by_contra! h1
    exact hν (funext fun v => funext (h1 v))
  obtain ⟨o, ho⟩ := β.exists_eq_short q s (outward g, v)
  refine .inr ⟨v, w, o, ho, ne_of_eq_of_ne ?_ hvw⟩
  have : Nontrivial (ZMod (2 * m)) := ZMod.nontrivial_iff.2 (by omega)
  have h1 (i v') : letterCount (N.toNarrow (β.placeAt q s (inner g) w)) (N.short o)
      (N.toAt C β q s i v') = 0 := by
    rw [AxisNames.toAt_eq]
    simp only [letterCount, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply]
    split_ifs <;> simp [forgetClasses_classElement, MonoidAlgebra.one_def]
  have h2 (v' w') : letterCount (N.toNarrow (β.placeAt q s (inner g) w)) (N.short o)
      ((N.shortAt C β q s (outward g) v' * C.turnAt β q s (outward g) v') •
        N.toAt C β q s (inner g) w') = if v' = v then if w' = w then 1 else 0 else 0 := by
    obtain ⟨o', ho'⟩ := β.exists_eq_short q s (outward g, v')
    have h3 : o' = o ↔ v' = v := by
      have h4 : SlicedChord.a o'.1 o'.2 = SlicedChord.a o.1 o.2 ↔ v' = v := by
        rw [ho, ho']
        cases v <;> cases v' <;> simp [Blocks.short]
      simpa [Prod.ext_iff] using h4
    have h4 : β.placeAt q s (inner g) w' = β.placeAt q s (inner g) w ↔ w' = w := by
      cases w <;> cases w' <;> simp [Blocks.placeAt]
    have h5 : forgetClasses (C.turnAt β q s (outward g) v' : ChordAlgebra A₀) = 1 := by
      cases v' <;> exact forgetClasses_classElement _
    have h6 (x : A₀) : forgetClasses (wordElement (chordLetter x)) =
        MonoidAlgebra.single (.of x) 1 := by simp [forgetClasses, wordElement, chordLetter]
    rw [AxisNames.toAt_eq, AxisNames.shortAt_eq ho', Finsupp.smul_single]
    simp only [letterCount, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply,
      N.toNarrow.apply_eq_iff_eq, h4, smul_eq_mul]
    split_ifs <;> simp_all [forgetClasses_classElement, FreeMonoid.of_injective.eq_iff]
  rw [hx]
  simp only [map_add, map_sum, map_zsmul, map_sub, h1, h2]
  simp

end Algebra

/-- No slice is next to the opposite one. -/
private theorem ne_opposite {m : ℕ} (hm : 2 ≤ m) (s : ZMod (2 * m)) :
    ¬ (s = opposite s ∨ s + 1 = opposite s) := by
  have h1 {k : ℕ} (h0 : 0 < k) (hk : k < 2 * m) : (k : ZMod (2 * m)) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt h0 hk ((ZMod.natCast_eq_zero_iff _ _).1 h)
  rw [opposite]
  rintro (h | h)
  · exact h1 (k := m) (by omega) (by omega) (by linear_combination -h)
  · exact h1 (k := m - 1) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linear_combination -h)

namespace AxisKnot

variable {n m q : ℕ} {A : AxisKnot n m} {β : Blocks n} {δ b c ε : ℝ} (hA : A.IsThin β q δ b c ε)
  {J : Phase → Phase →L[ℝ] Phase} {hJ : IsRegularLinkStructure A.knot 0 J} {C : LinkCaps A.knot 0 J}
  (hD : (hA.data hJ C).HasFiniteCounts)

/-- An ideal contains the words of discs if it contains the relations of their letters. -/
private theorem containsWords {b c : LinkChord A.knot 0}
    {I : TwoSidedIdeal (ChordAlgebra (PureChord A.knot 0 0))}
    (h : ∀ E : LinkDisc A.knot 0 J, IsProductDisc b c E → ∀ i x, E.chord i = (hA.names.pure x).1 →
      (LinkChoices.tripleValues hD).pure (hA.names.pure x) ∈ I) :
    LinkChoices.ContainsWords hD b c (.ofClass I) := fun E hE k l hkl γ e a γ' e' _ ha _ => by
  obtain ⟨a, rfl⟩ := hA.names.pure.surjective a
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ (h E hE _ a ha))

/-- The lengths of the chords in a relation. -/
private theorem length_add_le {b : ToKnotChord A.knot 0 1} {a : ToKnotChord A.knot 0 0}
    {x : PureChord A.knot 0 0}
    (h : letterCount a x ((LinkChoices.tripleValues hD).toKnot b) ≠ 0) :
    x.1.length + a.1.length ≤ b.1.length := by
  classical
  obtain ⟨E, ⟨a', w⟩, hE, ⟨k, hk, γ, e, ⟨_, he, -⟩, hw, ha⟩, h1⟩ :
      ∃ (E : LinkDisc A.knot 0 J) (w : _), IsDifferentialDisc b.1 E ∧
      HasToKnotWord A.coordinates.normal A.coord E w ∧ letterCount a x (mixedElement w) ≠ 0 := by
    by_contra! h1
    exact h (LinkChoices.dB_mem hD (S := (letterCount a x).ker) fun E w hE hw => h1 E w hE hw)
  obtain ⟨rfl, h2⟩ : a' = a ∧ Monoid.Coprod.snd w = .of x := by
    simp only [letterCount, mixedElement, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finsupp.single_apply] at h1
    split_ifs at h1 with h2
    · refine ⟨h2, ?_⟩
      by_contra h3
      simp [forgetClasses, wordElement, h3] at h1
    · simp at h1
  rw [show w = _ from hw, snd_alternatingWord, prod_ofFn_of] at h2
  obtain rfl : k = 1 := by simpa using congrArg (fun l => l.toList.length) h2
  obtain rfl : e 0 = x := FreeMonoid.of_injective (by simpa using h2)
  have h3 := hJ.sum_length_le hE.1
  rw [hE.2.1] at h3
  refine le_trans ?_ h3
  have h4 := (he 0).2
  rw [← h4, ← show _ = a'.1 from ha]
  exact Finset.add_le_sum (fun i _ => (E.chord i).length_pos.le) (Finset.mem_univ _)
    (Finset.mem_univ _) (by simp)

/-- **The triple from the words of products**, if the relations of the chords are known. -/
private theorem isAxisTriple {σ : ZMod (2 * m) → Fin n → ℤˣ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hq : 3 ≤ q) (hm : β.length * q = m) (hm2 : 2 ≤ m) (hb : |b| < m) (hε : 0 < ε)
    (hw : A.HasProductWords β q J)
    (hlength : ∀ s (p : OffDiag (Fin n)) (v w : Bool), (A.name (β.short q s (p, v))).length +
        (A.axisName (β.toNarrow q s p.1.2 w)).length ≤ (A.axisName (.toWide s p.1.1)).length →
      ∀ j, (A.name (.c (opposite s) p.1.2 j)).length < (A.name (.c (opposite s) p.1.1 j)).length ∧
        (A.name (.c (opposite (s + 1)) (β.renumber q s p.1.2) j)).length <
          (A.name (.c (opposite (s + 1)) (β.renumber q s p.1.1) j)).length)
    (h : HasShortRelations hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD))
    (h' : HasMixedRelations hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD)) :
    IsAxisTriple hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD) where
  toHasShortRelations := h
  toHasMixedRelations := h'
  down_eq _ p hs := hA.isAxisFraming.down_axisChoice hA.hasAngle hA.isEndCoordinates
    hA.isChordFraming hδ hq hm (by omega) hb hε hA.isNaming σ hs p
  prod_passage := prod_passage_axisChoice β A.angle _ σ (by omega) hA.pos
  near_left s i j := by
    refine LinkChoices.extendProduct_toKnot_mem _ _ (containsWords hA hD
      (I := (LinkChoices.tripleValues hD).nearIdeal hA.names q s) ?_)
    rintro E hE a (⟨s', p⟩ | ⟨s', x, y⟩) ha
    · obtain ⟨d, hd, rfl⟩ := hw.near_left E s i j hE a s' p ha
      exact TwoSidedIdeal.subset_span ⟨d, p, by omega, rfl⟩
    · exact absurd (hw.far E s s i j hE a s' x y ha) (ne_opposite hm2 s)
  near_right s i j := by
    refine LinkChoices.extendProduct_fromKnot_mem _ _ (containsWords hA hD
      (I := (LinkChoices.tripleValues hD).nearIdeal hA.names q s) ?_)
    rintro E hE a (⟨s', p⟩ | ⟨s', x, y⟩) ha
    · obtain ⟨d, hd, rfl⟩ := (hw.near_right E s i j hE a).2 s' p ha
      exact TwoSidedIdeal.subset_span ⟨d, p, by omega, rfl⟩
    · exact absurd ha ((hw.near_right E s i j hE a).1 s' x y)
  far s t i j hs hs' := by
    refine LinkChoices.extendProduct_toKnot_mem _ _ (containsWords hA hD (I := .span
      (range fun p => (LinkChoices.tripleValues hD).pure (hA.names.pure (.inl p)))) ?_)
    rintro E hE a (p | ⟨s', x, y⟩) ha
    · exact TwoSidedIdeal.subset_span ⟨p, rfl⟩
    · exact absurd (hw.far E s t i j hE a s' x y ha) (by simp [hs, hs'])
  long := by
    have := hJ.nondegenerate.hasMorseLinkChords.finite_linkChord
    let rank (x : ZMod (2 * m) × Fin n × Fin n) : ℕ :=
      ((A.name (.c x.1 x.2.1 x.2.2)).toLinkChord 0).rank
    refine ⟨rank, fun s g j hg => ?_, fun s i j => ?_⟩
    · refine (h'.eq_or_exists hg).imp_right fun ⟨v, w, o, ho, h1⟩ => ?_
      exact (hlength s (outward g) v w (ho ▸ length_add_le hA hD h1) j).imp LinkChord.rank_lt
        LinkChord.rank_lt
    let I := (LinkChoices.tripleValues hD).lowerIdeal hA.names rank
      (rank (opposite (s + 1), β.renumber q s i, j))
    have key (w : Bool) : ∃ κ : ℤ, extendProduct (LinkChoices.tripleValues hD).product
        ((LinkChoices.tripleValues hD).toKnot
          (hA.names.toWide (bif w then (s + 1, β.renumber q s i) else (s, i))))
          (Finsupp.single (hA.names.fromNarrow (opposite (s + 1), j)) 1) -
        κ • (classElement (bif w then 1 else (A.choice β σ).passage s i) *
          (LinkChoices.tripleValues hD).pure
            (hA.names.pure (.inr (opposite (s + 1), β.renumber q s i, j)))) ∈ I := by
      let x₀ := classElement (bif w then 1 else (A.choice β σ).passage s i) *
        (LinkChoices.tripleValues hD).pure
          (hA.names.pure (.inr (opposite (s + 1), β.renumber q s i, j)))
      have h1 := LinkChoices.extendProduct_toKnot_mem (hD := hD)
        (S := .zmultiples x₀ ⊔ .ofClass I)
        (hA.names.toWide (bif w then (s + 1, β.renumber q s i) else (s, i)))
        (hA.names.fromNarrow (opposite (s + 1), j)) fun E hE k l hkl γ e a γ' e' h0 ha h0' => ?_
      · obtain ⟨_, ⟨κ, rfl⟩, z, hz, h1⟩ := AddSubgroup.mem_sup.1 h1
        refine ⟨κ, ?_⟩
        rw [← h1]
        exact (add_sub_cancel_left (κ • x₀) z).symm ▸ hz
      obtain ⟨a, rfl⟩ := hA.names.pure.surjective a
      obtain p | ⟨s', x, y⟩ := a
      · exact AddSubgroup.mem_sup_right (TwoSidedIdeal.mul_mem_right _ _ _
          (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (.inl ⟨p, rfl⟩))))
      obtain ⟨h2, h3⟩ | ⟨h2, rfl, rfl, rfl, h3⟩ := hw.long E s i j w (by cases w <;> exact hE)
        ⟨k, by omega⟩ s' x y ha
      · refine AddSubgroup.mem_sup_right ?_
        have h4 : rank (s', x, y) < rank (opposite (s + 1), β.renumber q s i, j) :=
          LinkChord.rank_lt h3
        obtain hk | hl : k ≠ 0 ∨ l ≠ 0 := by omega
        · obtain ⟨a, u, v, h5⟩ := exists_letter hk γ e
          refine TwoSidedIdeal.mul_mem_right _ _ _ ?_
          rw [h5, mul_assoc, mul_assoc, ← mul_assoc (wordElement _)]
          exact TwoSidedIdeal.mul_mem_left _ _ _
            (TwoSidedIdeal.subset_span (.inr ⟨_, a, v, h4, .inl rfl⟩))
        · obtain ⟨a, u, v, h5⟩ := exists_letter hl γ' e'
          rw [h5, mul_assoc]
          refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
          rw [← mul_assoc, ← mul_assoc]
          exact TwoSidedIdeal.mul_mem_right _ _ _
            (TwoSidedIdeal.subset_span (.inr ⟨_, a, u, h4, .inr rfl⟩))
      · refine AddSubgroup.mem_sup_left ?_
        obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
        have he (f : Fin 0 → {c : LinkChord A.knot 0 // c.IsPure}) : f = Fin.elim0 :=
          Subsingleton.elim _ _
        obtain ⟨h4, h5⟩ := h3 γ γ' (he _ ▸ h0) (he _ ▸ h0')
        refine ⟨1, (one_zsmul x₀).trans ?_⟩
        have h6 : (wordElement 1 : ChordAlgebra (PureChord A.knot 0 0)) = 1 := map_one _
        simp only [alternatingWord, List.ofFn_zero, List.prod_nil, mul_one, h4, h5, map_one]
        exact ((congrArg _ h6).trans (mul_one _)).symm
    obtain ⟨κ, hκ⟩ := key false
    obtain ⟨κ', hκ'⟩ := key true
    refine ⟨κ, κ', 1, 1, ?_⟩
    simp only [cond_true, classElement_one, one_mul, mul_one] at hκ' ⊢
    exact ⟨hκ, hκ'⟩

/-- **The triple of a thin knot round the origin**: the values of official data are those of a thin
knot along a braid word and a point of its axis. -/
theorem exists_isAxisTriple {n M : ℕ} (hn : 2 ≤ n) (hM : n < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (c : ℝ) : ∃ b₀ : ℝ,
      ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set SpaceKnot, S.Finite ∧
      (∀ K ∈ S, HasMorseLinkChords K 0 ∧ HasSimpleLines (unitConormal K ∪ unitFibre 0) ∧
        ∀ s, ‖K 0 s‖ < 2) ∧
      ∀ T : KnotFamily n M q, T.IsThin δ b ε → T.IsGeneral → ∀ β : Blocks n, β.IsClosed M →
      ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε), HasMorseLinkChords A.knot 0 →
      (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, ∀ K ∈ S, IsRegularLinkStructure K 0 (J j)) →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts), ∃ σ,
        IsAxisTriple hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD) := by
  have hM0 : 0 < M := by omega
  obtain ⟨b₀, h0⟩ := KnotFamily.exists_hasUnitStrips n hM hδ
  refine ⟨b₀, fun b hb => ?_⟩
  filter_upwards [h0 b hb, eventually_hasProductWords n hM0 hδ b c,
    eventually_hasShortRelations n hM0 hδ b c, eventually_exists_mixedRelations n hM0 hδ b c,
    eventually_length_lt n hM0 hδ b c, eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop |b|] with q h0 h1 h2 h3 h4 hq hbq
  have hqM : q ≤ M * q := Nat.le_mul_of_pos_left q hM0
  filter_upwards [h0, h1, h2, h3, h4, self_mem_nhdsWithin] with ε h0 h1 h2 ⟨S, hS, hS', h3⟩ h4 hε
  refine ⟨S, hS, hS', fun T hT hg β hβ A hA hp hR J hJ hJS hJr => ?_⟩
  filter_upwards [h1 β hβ A hA hp hR J hJ fun j => (hJr j).cylindrical,
    h2 β hβ T hT (h0 T hT hg β hβ) A hA hp hR J hJ hJr,
    h3 β hβ A hA hp hR J hJ hJS hJr] with j h1 h2 h3 C hD
  obtain ⟨σ, h3⟩ := h3 C hD
  exact ⟨σ, isAxisTriple hA hD hδ hq (by rw [hβ.length_eq]) (by omega)
    (hbq.trans_le (Nat.cast_le.2 hqM)) hε h1 (h4 β hβ A hA) (h2 C hD σ) h3⟩

end AxisKnot

end KnotContact.Thin

end
