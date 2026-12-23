/-
The relations of the chords between a thin knot and the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSolve
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Point.OfficialTriple

/-!
# The relations of the mixed chords

The differential of a chord between a thin knot and the origin is a sum of the words of discs.  For
structures near the model they are known.  So the differential is a combination of the neighbours of
the chord, and of multiples of those of the inner strand of a letter, if the chord is at the outer
one.

## Main results

* `KnotContact.LinkDisc.HasKnotWord.reverse`: the word of a disc backwards.
* `KnotContact.Thin.AxisKnot.eventually_toKnot_mem`: the relations of the chords from the origin.
* `KnotContact.Thin.AxisKnot.eventually_fromKnot_mem`: those of the chords to the origin.
-/

open Filter Multiplicative Set Topology

noncomputable section

namespace KnotContact

/-- The differential of a chord to the knot is a combination of the words of discs. -/
theorem LinkChoices.dB_mem {K : SpaceKnot} {D : LinkChoices K} (hD : D.HasFiniteCounts)
    {c : ToKnotChord K D.point 1}
    {S : AddSubgroup (ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))}
    (h : ∀ (E : LinkDisc K D.point D.acs) w, IsDifferentialDisc c.1 E →
      HasToKnotWord D.normal D.coord E w → mixedElement w ∈ S) : dB hD c ∈ S := by
  obtain ⟨k, E, σ, v, h1, -, -, h2⟩ := (hD.count_dB c).exists.choose_spec
  rw [dB, h2]
  exact sum_mem fun i _ => zsmul_mem (h _ _ (h1 i).1 (h1 i).2.2) _

/-- The differential of a chord from the knot is a combination of the words of discs. -/
theorem LinkChoices.dC_mem {K : SpaceKnot} {D : LinkChoices K} (hD : D.HasFiniteCounts)
    {c : FromKnotChord K D.point 2}
    {S : AddSubgroup (FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0))}
    (h : ∀ (E : LinkDisc K D.point D.acs) w, IsDifferentialDisc c.1 E →
      HasFromKnotWord D.normal D.coord E w → mixedElement w ∈ S) : dC hD c ∈ S := by
  obtain ⟨k, E, σ, v, h1, -, -, h2⟩ := (hD.count_dC c).exists.choose_spec
  rw [dC, h2]
  exact sum_mem fun i _ => zsmul_mem (h _ _ (h1 i).1 (h1 i).2.2) _

/-- The word of a disc backwards. -/
theorem LinkDisc.HasKnotWord.reverse {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {D : LinkDisc K p J} {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ} {lo lo' l : ℕ}
    {γ : Fin (l + 1) → Multiplicative (ℤ × ℤ)} {b : Fin l → {c : LinkChord K p // c.IsPure}}
    (h : D.HasKnotWord N coord lo γ b) (hlo : lo' + lo + l = D.arity)
    (hD : D.IsDifferentialShape) :
    (D.reverse hD).HasKnotWord N (reverseCoordinates coord) lo' (fun j => (γ j.rev)⁻¹)
      fun i => ⟨(b i.rev).1.reverse, (b i.rev).2.reverse⟩ := by
  obtain ⟨hle, h1, h2⟩ := h
  refine ⟨(by omega : lo' + l ≤ D.arity), fun i => ?_, fun i => ?_⟩
  · have e : (⟨lo' + i, by omega⟩ : Fin D.arity).rev = ⟨lo + i.rev, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    exact ⟨(congrArg D.isPositive e).trans (h1 _).1,
      congrArg LinkChord.reverse ((congrArg D.chord e).trans (h1 _).2)⟩
  · have e : (⟨lo + i.rev, by omega⟩ : Fin (D.arity + 1)).rev = ⟨lo' + i, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    exact e ▸ (h2 i.rev).reverse hD

namespace Thin

open NgDGA

variable {n m M q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {s : ZMod (2 * m)}

/-- A short chord beside a step has a name. -/
theorem Blocks.exists_eq_short (β : Blocks n) (q : ℕ) (s : ZMod (2 * m))
    (o : OffDiag (Fin n) × Bool) : ∃ p : ZMod (2 * m) × OffDiag (Fin n),
      SlicedChord.a p.1 p.2 = β.short q s o := by
  obtain ⟨p, v⟩ := o
  cases v
  exacts [⟨(s, p), rfl⟩, ⟨(s + 1, pairMap (β.renumber q s) p), rfl⟩]

/-- The neighbours of a chord to the knot, from their classes. -/
theorem AxisNames.toAt_eq (i : Fin n) (v : Bool) : N.toAt C β q s i v =
    Finsupp.single (N.toNarrow (β.placeAt q s i v)) (classElement (C.passageAt s i v)) := by
  cases v
  exacts [congrArg (Finsupp.single _) classElement_one.symm, rfl]

/-- The neighbours of a chord from the knot, from their classes. -/
theorem AxisNames.fromAt_eq (i : Fin n) (v : Bool) : N.fromAt C β q s i v =
    Finsupp.single (N.fromNarrow (β.placeAt q s i v)) (classElement (C.passageAt s i v)⁻¹) := by
  cases v
  exacts [congrArg (Finsupp.single _) (by simp only [AxisChoice.passageAt, inv_one,
    classElement_one]), rfl]

/-- A short chord beside a step. -/
theorem AxisNames.shortAt_eq {p : OffDiag (Fin n)} {v : Bool} {o : ZMod (2 * m) × OffDiag (Fin n)}
    (h : SlicedChord.a o.1 o.2 = β.short q s (p, v)) :
    N.shortAt C β q s p v = classElement (C.passageAt s p.1.1 v) *
      wordElement (chordLetter (N.short o)) * classElement (C.passageAt s p.1.2 v)⁻¹ := by
  cases v with
  | false =>
    obtain rfl : o = (s, p) := by simpa [Blocks.short, Prod.ext_iff] using h
    simp only [shortAt, AxisChoice.passageAt, inv_one, classElement_one, one_mul, mul_one]
  | true =>
    obtain rfl : o = (s + 1, pairMap (β.renumber q s) p) := by
      simpa [Blocks.short, Prod.ext_iff] using h
    rfl

/-- The terms of a chord to the outer strand of a letter: its neighbours, and multiples of those of
the inner one. -/
def AxisNames.toOuter (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m) (β : Blocks n)
    (q : ℕ) (s : ZMod (2 * m)) (f : Fin (n - 1) × Bool) :
    Bool ⊕ Bool × Bool → B₀ →₀ ChordAlgebra A₀ :=
  Sum.elim (N.toAt C β q s (outer f)) fun v =>
    (N.shortAt C β q s (outward f) v.1 * C.turnAt β q s (outward f) v.1) •
      N.toAt C β q s (inner f) v.2

/-- The terms of a chord from the outer strand of a letter: its neighbours, and multiples of those
of the inner one. -/
def AxisNames.fromOuter (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m) (β : Blocks n)
    (q : ℕ) (s : ZMod (2 * m)) (f : Fin (n - 1) × Bool) :
    Bool ⊕ Bool × Bool → C₁ →₀ ChordAlgebra A₀ :=
  Sum.elim (N.fromAt C β q s (outer f)) fun v =>
    MulOpposite.op (C.turnAt β q s (inward f) v.1 * N.shortAt C β q s (inward f) v.1) •
      N.fromAt C β q s (inner f) v.2

namespace AxisKnot

variable {A : AxisKnot n m} {δ b c ε : ℝ}

theorem IsThin.toAt_eq (hA : A.IsThin β q δ b c ε) {i : Fin n} {v : Bool}
    {a : ToKnotChord A.knot 0 0} (h : a.1 = A.axisName (β.toNarrow q s i v)) :
    hA.names.toAt C β q s i v = Finsupp.single a (classElement (C.passageAt s i v)) := by
  obtain rfl : a = hA.names.toNarrow (β.placeAt q s i v) := Subtype.ext h
  exact AxisNames.toAt_eq i v

theorem IsThin.fromAt_eq (hA : A.IsThin β q δ b c ε) {i : Fin n} {v : Bool}
    {a : FromKnotChord A.knot 0 1} (h : a.1.reverse = A.axisName (β.toNarrow q s i v)) :
    hA.names.fromAt C β q s i v = Finsupp.single a (classElement (C.passageAt s i v)⁻¹) := by
  obtain rfl : a = hA.names.fromNarrow (β.placeAt q s i v) := Subtype.ext <| by
    rw [← LinkChord.reverse_reverse a.1, h]
    exact hA.reverse_axisName _
  exact AxisNames.fromAt_eq i v

/-- The turns of the chords of a thin knot that go down. -/
theorem turnAt_choice {σ} (p : OffDiag (Fin n)) (v : Bool) :
    ((A.choice β σ).turnAt β q s p v : ChordAlgebra A₀) =
      classElement (ofAdd (0, -A.down (β.short q s (p, v)))) := by
  cases v <;> rfl

/-- **The relations of the chords to a thin knot from the origin**, up to integers. -/
theorem eventually_toKnot_mem (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β : Blocks n, β.IsClosed M →
      ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts) σ s i,
      let x := (LinkChoices.tripleValues hD).toKnot (hA.names.toWide (s, i))
      ((∀ f, β.letter q s = some f → i ≠ outer f) →
        x ∈ Submodule.span ℤ (range (hA.names.toAt (A.choice β σ) β q s i))) ∧
      ∀ f, β.letter q s = some f → i = outer f →
        x ∈ Submodule.span ℤ (range (hA.names.toOuter (A.choice β σ) β q s f)) := by
  filter_upwards [eventually_mixed_words n hM hδ b c] with q hq
  filter_upwards [hq, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) β hβ A hA hnd hR J hJ hreg
  filter_upwards [hε β hβ A hA hnd hR _ _ _ (hA.isFramedBy hε0) J hJ fun j => (hreg j).cylindrical]
    with j hj C hD σ s i x
  have key (E : LinkDisc A.knot 0 (J j))
      (w : ToKnotChord A.knot 0 0 × ChordWord (PureChord A.knot 0 0))
      (hE : IsDifferentialDisc (hA.names.toWide (s, i)).1 E)
      (hw : HasToKnotWord A.coordinates.normal A.coord E w) :
      (∃ v, mixedElement w = hA.names.toAt (A.choice β σ) β q s i v) ∨
        ∃ f, β.letter q s = some f ∧ i = outer f ∧ ∃ v,
          mixedElement w = hA.names.toOuter (A.choice β σ) β q s f (.inr v) := by
    obtain ⟨a, w⟩ := w
    obtain ⟨l, hl, γ, y, hw, rfl, h2⟩ := hw
    have h3 : E.chord ⟨l, by omega⟩ = a := h2
    obtain ⟨rfl, v, h4, h5⟩ | ⟨rfl, f, hf, hi, v, v', h4, h5, h6, h7⟩ := hj E hE.1 s i hE.2.1 l hl γ
      (fun k => ⟨(y k).1, (y k).2.1⟩) hw (fun k => (y k).2.2) (h3 ▸ a.2.1) (h3 ▸ a.2.2) σ
    · refine .inl ⟨v, ?_⟩
      rw [hA.toAt_eq (h3.symm.trans h4), ← h5]
      simp [mixedElement, alternatingWord, classElement]
    · refine .inr ⟨f, hf, hi, (v, v'), ?_⟩
      obtain ⟨o, ho⟩ := β.exists_eq_short q s (outward f, v)
      have h8 : y 0 = hA.names.short o := Subtype.ext ((h4 0).trans (ho ▸ rfl))
      rw [AxisNames.toOuter, Sum.elim_inr, hA.toAt_eq (h3.symm.trans h5), AxisNames.shortAt_eq ho,
        turnAt_choice, Finsupp.smul_single, smul_eq_mul]
      subst hi
      have h9 : γ (Fin.succ 0) = _ := h7
      simp only [mixedElement, alternatingWord, List.ofFn_succ, List.ofFn_zero, h6, h8, h9,
        List.prod_cons, List.prod_nil, mul_one, wordElement, map_mul, classElement, chordLetter,
        mul_assoc]
      rfl
  refine ⟨fun h => LinkChoices.dB_mem hD (S := (Submodule.span ℤ _).toAddSubgroup)
      fun E w hE hw => Submodule.subset_span ?_,
    fun f hf hi => LinkChoices.dB_mem hD (S := (Submodule.span ℤ _).toAddSubgroup)
      fun E w hE hw => Submodule.subset_span ?_⟩
  · obtain ⟨v, hv⟩ | ⟨f, hf, hi, -⟩ := key E w hE hw
    · exact ⟨v, hv.symm⟩
    · exact absurd hi (h f hf)
  · obtain ⟨v, hv⟩ | ⟨f', hf', -, v, hv⟩ := key E w hE hw
    · exact ⟨.inl v, (hi ▸ hv).symm⟩
    · obtain rfl : f' = f := Option.some.inj (hf'.symm.trans hf)
      exact ⟨.inr v, hv.symm⟩

/-- **The relations of the chords from a thin knot to the origin**, up to integers. -/
theorem eventually_fromKnot_mem (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β : Blocks n, β.IsClosed M →
      ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts) σ s i,
      let x := (LinkChoices.tripleValues hD).fromKnot (hA.names.fromWide (s, i))
      ((∀ f, β.letter q s = some f → i ≠ outer f) →
        x ∈ Submodule.span ℤ (range (hA.names.fromAt (A.choice β σ) β q s i))) ∧
      ∀ f, β.letter q s = some f → i = outer f →
        x ∈ Submodule.span ℤ (range (hA.names.fromOuter (A.choice β σ) β q s f)) := by
  filter_upwards [eventually_mixed_words n hM hδ b c] with q hq
  filter_upwards [hq, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) β hβ A hA hnd hR J hJ hreg
  obtain ⟨F, hF⟩ := hA.exists_isFramedBy_reverse hε0
  have hJ' : StructureTendsto 3 (fun j => reverseStructure (J j)) modelStructure := by
    have h := hJ.reverse
    rwa [modelStructure, reverseStructure_quadricStructure] at h
  filter_upwards [hε β hβ A hA hnd hR _ _ _ hF _ hJ' fun j => (hreg j).cylindrical.reverse]
    with j hj C hD σ s i x
  have key (E : LinkDisc A.knot 0 (J j))
      (w : FromKnotChord A.knot 0 1 × ChordWord (PureChord A.knot 0 0))
      (hE : IsDifferentialDisc (hA.names.fromWide (s, i)).1 E)
      (hw : HasFromKnotWord A.coordinates.normal A.coord E w) :
      (∃ v, mixedElement w = hA.names.fromAt (A.choice β σ) β q s i v) ∨
        ∃ f, β.letter q s = some f ∧ i = outer f ∧ ∃ v,
          mixedElement w = hA.names.fromOuter (A.choice β σ) β q s f (.inr v) := by
    obtain ⟨a, w⟩ := w
    obtain ⟨l, hl, γ, y, hw, rfl, h2⟩ := hw
    have e : (⟨l, by omega⟩ : Fin E.arity).rev = ⟨0, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    have h3 : (E.reverse hE.1).chord ⟨l, (by omega : l < E.arity)⟩ = a.1.reverse :=
      congrArg LinkChord.reverse ((congrArg E.chord e).trans h2)
    have hy (k : Fin l) : (y k).1.reverse.degree = 0 := by
      obtain ⟨o, ho⟩ := hA.names.short.surjective (y k)
      have h4 : (y k).1.reverse = (hA.names.short (o.1, ⟨o.2.1.swap, o.2.2.symm⟩)).1 := by
        rw [← ho]
        exact hA.reverse_name (x := .a o.1 o.2) id
      rw [h4]
      exact (hA.names.short _).2.2
    have ha : a.1.reverse.degree = 0 := by
      obtain ⟨o, ho⟩ := hA.names.fromNarrow.surjective a
      have h4 : a.1.reverse = (hA.names.toNarrow o).1 := by
        rw [← ho]
        exact hA.reverse_axisName (.fromNarrow o.1 o.2)
      rw [h4]
      exact (hA.names.toNarrow o).2.2
    obtain ⟨rfl, v, h4, h5⟩ | ⟨rfl, f, hf, hi, v, v', h4, h5, h6, h7⟩ := hj (E.reverse hE.1)
      (fun k => hE.1 k.rev) s i ((congrArg LinkChord.reverse hE.2.1).trans
        (hA.reverse_axisName (.fromWide s i))) l hl _ _ (hw.reverse (by omega) hE.1)
      (fun k => hy k.rev) (h3 ▸ a.2.1.reverse) (h3 ▸ ha) σ
    · refine .inl ⟨v, ?_⟩
      rw [hA.fromAt_eq (h3.symm.trans h4), ← h5]
      simp [mixedElement, alternatingWord, classElement]
    · refine .inr ⟨f, hf, hi, (v, v'), ?_⟩
      obtain ⟨o, ho⟩ := β.exists_eq_short q s (inward f, v)
      have hf' : (β.short q s (outward f, v)).reverse = β.short q s (inward f, v) := by
        cases v <;> rfl
      have h8 : y 0 = hA.names.short o := Subtype.ext <| by
        rw [← (y 0).1.reverse_reverse, show (y 0).1.reverse = _ from h4 0,
          hA.reverse_name (by cases v <;> exact id), hf', ← ho]
        rfl
      rw [AxisNames.fromOuter, Sum.elim_inr, hA.fromAt_eq (h3.symm.trans h5),
        AxisNames.shortAt_eq ho, turnAt_choice, Finsupp.smul_single, op_smul_eq_mul]
      subst hi
      have h9 : γ (Fin.succ 0) = _ := inv_eq_iff_eq_inv.1 h6
      have h10 : γ 0 = _ := inv_eq_iff_eq_inv.1 h7
      simp only [mixedElement, alternatingWord, List.ofFn_succ, List.ofFn_zero, h8, h9, h10,
        List.prod_cons, List.prod_nil, mul_one, wordElement, map_mul, classElement, chordLetter,
        mul_assoc, mul_inv_rev, inv_inv, neg_neg, ← ofAdd_neg, Prod.neg_mk, neg_zero, hf']
      rfl
  refine ⟨fun h => LinkChoices.dC_mem hD (S := (Submodule.span ℤ _).toAddSubgroup)
      fun E w hE hw => Submodule.subset_span ?_,
    fun f hf hi => LinkChoices.dC_mem hD (S := (Submodule.span ℤ _).toAddSubgroup)
      fun E w hE hw => Submodule.subset_span ?_⟩
  · obtain ⟨v, hv⟩ | ⟨f, hf, hi, -⟩ := key E w hE hw
    · exact ⟨v, hv.symm⟩
    · exact absurd hi (h f hf)
  · obtain ⟨v, hv⟩ | ⟨f', hf', -, v, hv⟩ := key E w hE hw
    · exact ⟨.inl v, (hi ▸ hv).symm⟩
    · obtain rfl : f' = f := Option.some.inj (hf'.symm.trans hf)
      exact ⟨.inr v, hv.symm⟩

end AxisKnot

end Thin

end KnotContact

end
