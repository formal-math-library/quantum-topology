/-
The counts of enhanced data.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Classes
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameWords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PathWords

/-!
# The counts of enhanced data

In lowest degree the words of the discs of a link are made of pure chords, with one mixed chord at
the end or at the beginning where the disc has a mixed chord at infinity.  So the counts of discs by
words give the counts of enhanced data.

## Main results

* `KnotContact.LinkDisc.hasKnotWord`: the classes of a disc give its word.
* `KnotContact.LinkChoices.IsChoice.exists_hasValues`: enhanced data have their counts.
-/

open Set ContactCurves.ConormalDGA
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- **The count of listed discs.**  If every disc that is counted is the same as one disc of a
finite list, with its sign and its word, then the signed count is the sum over the list. -/
theorem isSignedCount_iff {cap cocap : LinkChord K p → EndOperator} {P : LinkDisc K p J → Prop}
    {V : Type} {W : LinkDisc K p J → V → Prop} {A : Type} [AddCommGroup A] {single : V → A}
    {ι : Type} [Fintype ι] {D : ι → LinkDisc K p J} {σ : ι → ℤˣ} {w : ι → V}
    (hsame : ∀ {E E'}, P E → P E' →
      (E.IsSame E' ↔ HalfMap.IsMoved (Units.posSubgroup ℝ) E.isDisc.halfMap E'.isDisc.halfMap))
    (hP : ∀ i, P (D i)) (hinj : ∀ i j, (D i).IsSame (D j) → i = j)
    (hall : ∀ E, P E → ∃ i, (D i).IsSame E)
    (hσ : ∀ i E, P E → (D i).IsSame E → ∀ σ', E.HasSign cap cocap σ' ↔ σ' = σ i)
    (hw : ∀ i E, P E → (D i).IsSame E → ∀ w', W E w' ↔ w' = w i) (x : A) :
    IsSignedCount cap cocap P W single x ↔ x = ∑ i, (σ i : ℤ) • single (w i) := by
  let S (E E' : LinkDisc K p J) : Prop :=
    HalfMap.IsMoved (Units.posSubgroup ℝ) E.isDisc.halfMap E'.isDisc.halfMap
  let e := Fintype.equivFin ι
  have hrefl (i : ι) : (D i).IsSame (D i) :=
    (hsame (hP i) (hP i)).2 ((HalfMap.isMoved_equivalence _).refl _)
  constructor
  · rintro ⟨n, D', σ', w', h1, h2, h3, rfl⟩
    have h := sum_classes_eq (counted := P) (same := S)
      (value := fun E (v : ℤˣ × V) => P E ∧ E.HasSign cap cocap v.1 ∧ W E v.2)
      (fun h h' => (HalfMap.isMoved_equivalence _).trans h h') (fun {E v v'} h h' => by
        obtain ⟨i, hi⟩ := hall E h.1
        exact Prod.ext (((hσ i E h.1 hi _).1 h.2.1).trans ((hσ i E h.1 hi _).1 h'.2.1).symm)
          (((hw i E h.1 hi _).1 h.2.2).trans ((hw i E h.1 hi _).1 h'.2.2).symm))
      (fun v _ => (v.1 : ℤ) • single v.2) (fun _ _ => rfl) (D := D') (D' := D ∘ e.symm)
      (v := fun i => (σ' i, w' i)) (v' := fun i => (σ (e.symm i), w (e.symm i)))
      (fun i => ⟨(h1 i).1, h1 i⟩) (fun _ => hP _)
      (fun i j h => h2 i j ((hsame (h1 i).1 (h1 j).1).2 h))
      (fun i j h => e.symm.injective (hinj _ _ ((hsame (hP _) (hP _)).2 h)))
      (fun E hE => by
        obtain ⟨i, hi, h⟩ := h3 E hE
        exact ⟨i, (hsame (h1 i).1 hE).1 hi, hE, h⟩)
      fun E hE => by
        obtain ⟨i, hi⟩ := hall E hE
        refine ⟨e i, ?_⟩
        simp only [Function.comp_apply, e.symm_apply_apply]
        exact ⟨(hsame (hP i) hE).1 hi, hE, (hσ i E hE hi _).2 rfl, (hw i E hE hi _).2 rfl⟩
    exact h.trans (e.symm.sum_comp fun i => (σ i : ℤ) • single (w i))
  · rintro rfl
    refine ⟨_, D ∘ e.symm, σ ∘ e.symm, w ∘ e.symm, fun i => ⟨hP _,
      (hσ _ _ (hP _) (hrefl _) _).2 rfl, (hw _ _ (hP _) (hrefl _) _).2 rfl⟩,
      fun i j h => e.symm.injective (hinj _ _ h),
      fun E hE => ?_, (e.symm.sum_comp fun i => (σ i : ℤ) • single (w i)).symm⟩
    obtain ⟨i, hi⟩ := hall E hE
    refine ⟨e i, ?_⟩
    simp only [Function.comp_apply, e.symm_apply_apply]
    exact ⟨hi, (hσ i E hE hi _).2 rfl, (hw i E hE hi _).2 rfl⟩

section Words

variable {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ} {D E : LinkDisc K p J}

/-- Pure chords of degree zero are determined as pure chords. -/
private theorem pure_injective {m : ℕ} {b b' : Fin m → PureChord K p 0}
    (h : (fun i => (⟨(b i).1, (b i).2.1⟩ : {c : LinkChord K p // c.IsPure})) =
      fun i => ⟨(b' i).1, (b' i).2.1⟩) : b = b' :=
  funext fun i => Subtype.ext (by simpa using congrFun h i)

/-- Equal discs have the same word in pure chords. -/
private theorem hasPureWord_iff (h : D.IsSame E) {w : ChordWord (PureChord K p 0)}
    (hw : HasPureWord N coord D w) (w' : ChordWord (PureChord K p 0)) :
    HasPureWord N coord E w' ↔ w' = w := by
  have key (D : LinkDisc K p J) (w) : HasPureWord N coord D w ↔
      ∃ (m : ℕ) (_ : m = D.arity) (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
        (b : Fin m → PureChord K p 0), D.HasKnotWord N coord 0 β (fun i => ⟨(b i).1, (b i).2.1⟩) ∧
          w = alternatingWord β b :=
    ⟨fun ⟨β, b, h⟩ => ⟨_, rfl, β, b, h⟩, fun ⟨m, hm, h⟩ => by subst hm; exact h⟩
  rw [key] at hw ⊢
  obtain ⟨m, hm, β, b, h1, rfl⟩ := hw
  have h2 := h.hasKnotWord h1
  obtain ⟨-, -, -, -, -, e, -⟩ := h
  constructor
  · rintro ⟨m', hm', β', b', h3, rfl⟩
    obtain rfl : m' = m := hm'.trans (e.symm.trans hm.symm)
    obtain ⟨rfl, hb⟩ := h2.eq h3
    rw [pure_injective hb]
  · rintro rfl
    exact ⟨m, hm.trans e, β, b, h2, rfl⟩

/-- Equal discs have the same word that ends in a chord to the knot. -/
private theorem hasToKnotWord_iff (h : D.IsSame E)
    {w : ToKnotChord K p 0 × ChordWord (PureChord K p 0)} (hw : HasToKnotWord N coord D w)
    (w' : ToKnotChord K p 0 × ChordWord (PureChord K p 0)) :
    HasToKnotWord N coord E w' ↔ w' = w := by
  obtain ⟨m, hm, β, b, h1, h4, h5⟩ := hw
  have h2 := h.hasKnotWord h1
  obtain ⟨_, _, _, _, _, e, _, hi, _⟩ := h
  constructor
  · rintro ⟨m', hm', β', b', h3, h6, h7⟩
    obtain rfl : m' = m := by omega
    obtain ⟨rfl, hb⟩ := h2.eq h3
    obtain rfl := pure_injective hb
    refine Prod.ext (Subtype.ext ?_) (h6.trans h4.symm)
    rw [← h7, ← h5]
    exact (hi ⟨m', by omega⟩).1
  · rintro rfl
    refine ⟨m, hm.trans e, β, b, h2, h4, ?_⟩
    rw [← h5]
    exact (hi ⟨m, by omega⟩).1

/-- Equal discs have the same word that begins with a chord from the knot. -/
private theorem hasFromKnotWord_iff (h : D.IsSame E)
    {w : FromKnotChord K p 1 × ChordWord (PureChord K p 0)} (hw : HasFromKnotWord N coord D w)
    (w' : FromKnotChord K p 1 × ChordWord (PureChord K p 0)) :
    HasFromKnotWord N coord E w' ↔ w' = w := by
  obtain ⟨m, hm, β, b, h1, h4, h5⟩ := hw
  have h2 := h.hasKnotWord h1
  obtain ⟨_, _, _, _, _, e, _, hi, _⟩ := h
  constructor
  · rintro ⟨m', hm', β', b', h3, h6, h7⟩
    obtain rfl : m' = m := by omega
    obtain ⟨rfl, hb⟩ := h2.eq h3
    obtain rfl := pure_injective hb
    refine Prod.ext (Subtype.ext ?_) (h6.trans h4.symm)
    rw [← h7, ← h5]
    exact (hi ⟨0, by omega⟩).1
  · rintro rfl
    refine ⟨m, hm.trans e, β, b, h2, h4, ?_⟩
    rw [← h5]
    exact (hi ⟨0, by omega⟩).1

/-- Equal discs have the same word between the two positive punctures. -/
private theorem hasProductWord_iff (h : D.IsSame E) {w : ChordWord (AnyPureChord K p)}
    (hw : HasProductWord N coord D w) (w' : ChordWord (AnyPureChord K p)) :
    HasProductWord N coord E w' ↔ w' = w := by
  obtain ⟨m, hm, β, b, h1, rfl⟩ := hw
  have h2 := h.hasKnotWord h1
  obtain ⟨-, -, -, -, -, e, -⟩ := h
  constructor
  · rintro ⟨m', hm', β', b', h3, rfl⟩
    obtain rfl : m' = m := by omega
    obtain ⟨rfl, rfl⟩ := h2.eq h3
    rfl
  · rintro rfl
    exact ⟨m, hm.trans e, β, b, h2, rfl⟩

end Words

section Letters

variable {X Y : Type} {k m : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ))

theorem alternatingWord_map (f : X → Y) (b : Fin k → X) :
    Monoid.Coprod.map (MonoidHom.id _) (FreeMonoid.map f) (alternatingWord β b) =
      alternatingWord β fun i => f (b i) := by
  simp [alternatingWord, map_list_prod, List.map_ofFn, Function.comp_def]

/-- A word without its last letter. -/
theorem alternatingWord_last (h : m + 1 = k) (b : Fin k → X) : alternatingWord β b =
    alternatingWord (fun j : Fin (m + 1) => β ⟨j, by omega⟩) (fun j : Fin m => b ⟨j, by omega⟩) *
      (chordLetter (b ⟨m, by omega⟩) * Monoid.Coprod.inl (β (Fin.last k))) := by
  subst h
  simp only [alternatingWord, List.ofFn_succ', List.concat_eq_append, List.prod_append, mul_assoc,
    List.prod_singleton]
  rfl

/-- A word without its first letter. -/
theorem alternatingWord_first (h : m + 1 = k) (b : Fin k → X) : alternatingWord β b =
    Monoid.Coprod.inl (β 0) * chordLetter (b ⟨0, by omega⟩) *
      alternatingWord (fun j : Fin (m + 1) => β ⟨1 + j, by omega⟩)
        (fun j : Fin m => b ⟨1 + j, by omega⟩) := by
  subst h
  simp only [alternatingWord, List.ofFn_succ, List.prod_cons, mul_assoc, add_comm 1]
  rfl

end Letters

section Arcs

variable {S : LinkCoordinates K p} {coord : LinkChord K p → Bool → ℝ × ℝ}
  {F : LinkChord K p → S.FramedChord} (D : LinkDisc K p J)

/-- An arc that begins on the torus stays there. -/
private theorem forall_arc_ne (hF : S.IsChordFraming coord F) {j : Fin (D.arity + 1)}
    (hj : (D.arcSource j).1.endAt (D.arcSource j).2 ∈ unitConormal K) {t : ℝ} (ht : t ∈ D.arc j) :
    (D.toFun t).1 ≠ p := fun htp => by
  have hu := D.isFramedDisc hF
  have h1 := D.tendsto_arcBegin (F := F) (g := Prod.fst) (f := fun t => unitCovector (D.toFun t))
    hu.tendsto_atBot_atTop.1 (fun i => (hu.tendsto_left_right i).2) j
  rw [(hF _).2.1.endAt_fst] at h1
  have := D.arcBegin_neBot j
  have h2 := D.fst_mem_of_tendsto (D.arc_mem_arcBegin j) h1 isClosed_singleton
    ((D.forall_mem_range_or S.ne j).resolve_left fun h => by
      obtain ⟨s, hs⟩ := h t ht
      exact S.ne s (hs.trans htp))
  obtain ⟨s, hs, -⟩ := hj
  exact S.ne s (hs.trans h2)

/-- **The word of a part of the boundary** that begins on the torus and has pure chords. -/
theorem LinkDisc.hasKnotWord (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A) {lo m : ℕ}
    (h : lo + m ≤ D.arity) {b : Fin m → {c : LinkChord K p // c.IsPure}}
    (hb : ∀ i : Fin m, D.isPositive ⟨lo + i, by omega⟩ = false ∧ D.chord ⟨lo + i, by omega⟩ = b i)
    (h0 : (D.arcSource ⟨lo, by omega⟩).1.endAt (D.arcSource ⟨lo, by omega⟩).2 ∈ unitConormal K) :
    D.HasKnotWord S.normal coord lo
      (fun j => Multiplicative.ofAdd (A ⟨lo + j, by omega⟩ 0, A ⟨lo + j, by omega⟩ 1)) b := by
  refine ⟨h, hb, fun j => D.hasArcClass_of_hasClasses hc hF hA _ fun t ht =>
    forall_arc_ne D hF ?_ ht⟩
  cases j using Fin.cases with
  | zero => exact h0
  | succ i =>
    have h1 : D.arcSource ⟨lo + (i.succ : Fin (m + 1)), by omega⟩ =
        ((b i : LinkChord K p), false) := by
      rw [LinkDisc.arcSource, dif_pos (by simp), ← (hb i).1, ← (hb i).2]
      rfl
    rw [h1]
    exact (b i).2.1

/-- The word of pure chords as a word in all chords. -/
theorem pureWords_wordElement {P : LinkChord K p → Prop} {k : ℕ}
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (b : Fin k → {c : LinkChord K p // P c}) :
    pureWords (wordElement (alternatingWord β b)) =
      MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord β fun i => (b i : LinkChord K p)) := by
  rw [← alternatingWord_map β Subtype.val b]
  simp [pureWords, wordElement]

/-- The word of a disc at a chord to the knot as a word in all chords. -/
private theorem leftWords_alternatingWord {k m : ℕ} (h : m + 1 = k)
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {b : Fin k → LinkChord K p}
    {b' : Fin m → PureChord K p 0} {c : ToKnotChord K p 0}
    (h₁ : ∀ i : Fin m, (b' i : LinkChord K p) = b ⟨i, by omega⟩)
    (h₂ : (c : LinkChord K p) = b ⟨m, by omega⟩) (h₃ : β (Fin.last k) = 1) :
    leftWords (mixedElement (c, alternatingWord (fun j : Fin (m + 1) => β ⟨j, by omega⟩) b')) =
      MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord β b) := by
  rw [mixedElement, leftWords_single, pureWords_wordElement, ← map_mul, alternatingWord_last β h,
    h₃, map_one, mul_one, h₂]
  simp only [h₁]

/-- The word of a disc at a chord from the knot as a word in all chords. -/
private theorem rightWords_alternatingWord {k m : ℕ} (h : m + 1 = k)
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {b : Fin k → LinkChord K p}
    {b' : Fin m → PureChord K p 0} {c : FromKnotChord K p 1}
    (h₁ : ∀ i : Fin m, (b' i : LinkChord K p) = b ⟨1 + i, by omega⟩)
    (h₂ : (c : LinkChord K p) = b ⟨0, by omega⟩) (h₃ : β 0 = 1) :
    rightWords (mixedElement (c, alternatingWord (fun j : Fin (m + 1) => β ⟨1 + j, by omega⟩) b')) =
      MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord β b) := by
  rw [mixedElement, rightWords_single, pureWords_wordElement, ← map_mul, alternatingWord_first β h,
    h₃, map_one, one_mul, h₂]
  simp only [h₁]

variable {A : Fin (D.arity + 1) → Fin 3 → ℤ} {b : Fin D.arity → LinkChord K p}

/-- The word of a disc at a pure chord whose chords have degree zero. -/
private theorem exists_pureWord (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F)
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A)
    (hb : ∀ i, D.isPositive i = false ∧ D.chord i = b i)
    (h : IsComposable (D.top.finish ∈ unitConormal K) (D.top.start ∈ unitConormal K)
      (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) (hdeg : ∀ i, (b i).degree = 0)
    (ht : D.top.IsPure) : ∃ w, HasPureWord S.normal coord D w ∧
      pureWords (wordElement w) = MonoidAlgebra.of ℤ[T;T⁻¹] _
        (alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) := by
  have h2 (i) : (b i).IsPure := h.isPure (hdeg i) (fun j _ => hdeg j) fun _ => ht.1
  refine ⟨_, ⟨_, fun i => ⟨b i, h2 i, hdeg i⟩, ?_, rfl⟩, pureWords_wordElement _ _⟩
  have h3 := D.hasKnotWord hc hF hA (lo := 0) (m := D.arity) (by simp)
    (b := fun i => ⟨b i, h2 i⟩) (fun i => by simpa using hb i) ht.2
  simpa using h3

/-- The word of a disc at a chord to the knot whose chords have degree zero. -/
private theorem exists_toKnotWord (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F)
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A)
    (hb : ∀ i, D.isPositive i = false ∧ D.chord i = b i)
    (h : IsComposable (D.top.finish ∈ unitConormal K) (D.top.start ∈ unitConormal K)
      (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) (hdeg : ∀ i, (b i).degree = 0)
    (ht : D.top.IsToKnot) : ∃ w, HasToKnotWord S.normal coord D w ∧
      leftWords (mixedElement w) = MonoidAlgebra.of ℤ[T;T⁻¹] _
        (alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) := by
  obtain ⟨⟨m, _⟩, hm : m + 1 = D.arity, h1, h2⟩ :=
    h.exists_last ht.2 fun ⟨s, hs, _⟩ => S.ne s (hs.trans ht.1.1)
  have h3 (i : Fin m) : (b ⟨i, by omega⟩).IsPure :=
    h.isPure (hdeg _) (fun _ _ => hdeg _) fun h => by dsimp only at h; omega
  have h4 := D.hasKnotWord hc hF hA (lo := 0) (m := m) (by omega)
    (b := fun i => ⟨b ⟨i, by omega⟩, h3 i⟩) (fun i => by simpa using hb ⟨i, by omega⟩) ht.2
  rw [show Fin.succ (⟨m, by omega⟩ : Fin D.arity) = Fin.last _ from Fin.ext hm] at h2
  simp only [zero_add] at h4
  exact ⟨_, ⟨m, hm, _, fun i => ⟨b ⟨i, by omega⟩, h3 i, hdeg _⟩, h4, rfl, (hb _).2⟩,
    leftWords_alternatingWord (c := ⟨_, LinkChord.isToKnot_of_notMem h1, hdeg _⟩) hm (fun _ => rfl)
      rfl h2⟩

/-- The word of a disc at a chord from the knot of degree two. -/
private theorem exists_fromKnotWord (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F)
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A)
    (hb : ∀ i, D.isPositive i = false ∧ D.chord i = b i)
    (h : IsComposable (D.top.finish ∈ unitConormal K) (D.top.start ∈ unitConormal K)
      (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) (hdeg : ∑ i, (b i).degree = 1)
    (ht : D.top.IsFromKnot) : ∃ w, HasFromKnotWord S.normal coord D w ∧
      rightWords (mixedElement w) = MonoidAlgebra.of ℤ[T;T⁻¹] _
        (alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b) := by
  obtain ⟨⟨_, h0⟩, rfl, h1, h2⟩ :=
    h.exists_first (fun ⟨s, hs, _⟩ => S.ne s (hs.trans ht.2.1)) ht.1
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = D.arity := ⟨D.arity - 1, by omega⟩
  -- the first chord has the whole degree
  have h3 := LinkChord.degree_pos_of_notMem h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, h0⟩)] at hdeg
  have h4 (i : Fin D.arity) (hi : 0 < (i : ℕ)) : (b i).degree = 0 := Finset.sum_eq_zero_iff.1
    (by omega : ∑ j ∈ Finset.univ.erase ⟨0, h0⟩, (b j).degree = 0) i (by simp [Fin.ext_iff, hi.ne'])
  have h5 (i : Fin m) : (b ⟨1 + i, by omega⟩).IsPure :=
    h.isPure (h4 _ (by simp)) (fun j hj => h4 j (by omega)) fun _ => ht.1
  have h6 := LinkChord.isFromKnot_of_notMem h1
  have h7 := D.hasKnotWord hc hF hA (lo := 1) (m := m) (by omega)
    (b := fun i => ⟨b ⟨1 + i, by omega⟩, h5 i⟩) (fun i => hb _) (by
      rw [LinkDisc.arcSource, dif_pos one_pos]
      change (D.chord ⟨0, _⟩).endAt (D.isPositive ⟨0, _⟩) ∈ _
      rw [(hb _).1, (hb _).2]
      exact h6.1)
  exact ⟨_, ⟨m, hm, _, fun i => ⟨b ⟨1 + i, by omega⟩, h5 i, h4 _ (by simp)⟩, h7, rfl, (hb _).2⟩,
    rightWords_alternatingWord (c := ⟨b ⟨0, h0⟩, h6, by omega⟩) hm (fun _ => rfl) rfl h2⟩

/-- The word of a disc with two positive punctures whose other chords are pure. -/
private theorem exists_productWord (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F)
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A) {n : ℕ}
    (h : n + 1 = D.arity) {b : Fin n → LinkChord K p}
    (hb : ∀ i : Fin n, D.isPositive (Fin.cast h i.castSucc) = false ∧
      D.chord (Fin.cast h i.castSucc) = b i) (hpure : ∀ i, (b i).IsPure) (ht : D.top.IsToKnot) :
    ∃ w, HasProductWord S.normal coord D w ∧ pureWords (wordElement w) =
      MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord (fun j : Fin (n + 1) =>
        (fun j => Multiplicative.ofAdd (A j 0, A j 1))
          (Fin.cast (congrArg (· + 1) h) j.castSucc)) b) := by
  have h1 := D.hasKnotWord hc hF hA (lo := 0) (m := n) (by omega) (b := fun i => ⟨b i, hpure i⟩)
    (fun i => by simp only [zero_add]; exact hb i) ht.2
  simp only [zero_add] at h1
  exact ⟨_, ⟨n, h, _, _, h1, rfl⟩, pureWords_wordElement _ _⟩

end Arcs

/-- Counts of listed discs exist, and their values are sums over the list. -/
private theorem exists_count {cap cocap : LinkChord K p → EndOperator} {P : LinkDisc K p J → Prop}
    {V : Type} {W : LinkDisc K p J → V → Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {single : V → A} (T : A →+ B) {ι : Type} [Fintype ι] {D : ι → LinkDisc K p J} {σ : ι → ℤˣ}
    {v : ι → B}
    (hsame : ∀ {E E'}, P E → P E' →
      (E.IsSame E' ↔ HalfMap.IsMoved (Units.posSubgroup ℝ) E.isDisc.halfMap E'.isDisc.halfMap))
    (hP : ∀ i, P (D i)) (hinj : ∀ i j, (D i).IsSame (D j) → i = j)
    (hall : ∀ E, P E → ∃ i, (D i).IsSame E)
    (hσ : ∀ i E, P E → (D i).IsSame E → ∀ σ', E.HasSign cap cocap σ' ↔ σ' = σ i)
    (hW : ∀ i, ∃ w, W (D i) w ∧ T (single w) = v i)
    (hiff : ∀ {D E w}, D.IsSame E → W D w → ∀ w', W E w' ↔ w' = w) :
    (∃! x, IsSignedCount cap cocap P W single x) ∧
      ∀ x, IsSignedCount cap cocap P W single x → T x = ∑ i, (σ i : ℤ) • v i := by
  choose w hw hv using hW
  have h (x) := isSignedCount_iff (single := single) hsame hP hinj hall hσ
    (fun i E _ hE => hiff hE (hw i)) x
  refine ⟨⟨_, (h _).2 rfl, fun x hx => (h x).1 hx⟩, fun x hx => ?_⟩
  rw [(h x).1 hx, map_sum]
  simp only [map_zsmul, hv]

namespace LinkChoices

variable {D : LinkChoices K} {M : CountData K D.point (LinkChord K D.point)}

/-- The operators of the data are inserted. -/
private theorem hasCappingOperators (E : LinkDisc K D.point D.acs)
    (hE : ∀ i, E.isPositive i = true → (E.chord i).IsFromKnot) :
    E.HasCappingOperators D.cap (insertedCocap D.cap D.cocap) := by
  refine ⟨D.isCapping _, fun i => ⟨D.isCapping _, fun hi => ?_⟩⟩
  rw [insertedCocap, dif_pos (hE i hi)]
  exact D.isCocapping ⟨_, hE i hi⟩

/-- The chords of a disc are its letters. -/
theorem IsChoice.chord_eq (h : D.IsChoice M) (t : (M.kind D.acs).Disc) :
    t.1.top = t.2.1.1 ∧ ∀ i, t.1.isPositive i = false ∧ t.1.chord i = t.2.1.2 i :=
  ⟨t.2.2.1.trans (h.isGeneric.chord_eq _), fun i =>
    ⟨(t.2.2.2 i).1, (t.2.2.2 i).2.trans (h.isGeneric.chord_eq _)⟩⟩

/-- The signs of the discs of a link with one positive puncture. -/
theorem IsChoice.hasSign_kind (h : D.IsChoice M) (t : (M.kind D.acs).Disc) {σ : ℤˣ}
    (ht : (M.kind D.acs).HasSign t σ) :
    t.1.HasSign D.cap (insertedCocap D.cap D.cocap) σ := by
  refine (t.1.hasSign_iff _ _ _).2 ⟨hasCappingOperators _ fun i hi => ?_, ?_⟩
  · rw [(h.chord_eq t).2 i |>.1] at hi
    exact absurd hi (by simp)
  · have h1 : D.cap t.1.top = M.cap t.2.1.1 :=
      (congrArg D.cap (h.chord_eq t).1).trans (congrFun h.cap_eq _).symm
    have h2 : t.1.insertedAt D.cap (insertedCocap D.cap D.cocap) = fun i => M.cap (t.2.1.2 i) :=
      funext fun i => by
        rw [LinkDisc.insertedAt, ((h.chord_eq t).2 i).1, cond_false]
        exact (congrArg D.cap ((h.chord_eq t).2 i).2).trans (congrFun h.cap_eq _).symm
    rw [h1, h2]
    exact ht

/-- Discs are rigid when they have dimension one. -/
theorem IsChoice.isRigid_kind (h : D.IsChoice M) (t : (M.kind D.acs).Disc) :
    (M.kind D.acs).IsRigid t ↔ t.1.dimension = 1 := by
  have h1 : t.1.dimension = (t.2.1.1.degree : ℤ) - ∑ i, ((t.2.1.2 i).degree : ℤ) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (congrArg (fun c => (c.degree : ℤ)) (h.chord_eq t).1)
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [((h.chord_eq t).2 i).1, ((h.chord_eq t).2 i).2, if_neg (by simp)]
  rw [h1]
  change (M.chord t.2.1.1).degree = ∑ i, (M.chord (t.2.1.2 i)).degree + 1 ↔ _
  simp only [h.isGeneric.chord_eq]
  rw [sub_eq_iff_eq_add', ← Nat.cast_sum]
  norm_cast

/-- Discs are the same as themselves. -/
private theorem isSame_refl (E : LinkDisc K p J) : E.IsSame E :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, rfl, by simp⟩, fun z _ => by simp⟩

/-- **The count of the discs at a chord** is one for the data. -/
private theorem count_differential (h : D.IsChoice M) (C : (M.kind D.acs).Count)
    (hsign : ∀ E : LinkDisc K D.point D.acs, E.IsDifferentialShape ∨ E.IsProductShape →
      E.dimension = 1 → ∃ σ : ℤˣ, ∀ E', E.IsSame E' → ∀ σ' : ℤˣ,
        E'.HasSign D.cap (insertedCocap D.cap D.cocap) σ' ↔ σ' = σ)
    {V : Type} {W : LinkDisc K D.point D.acs → V → Prop} {A : Type} [AddCommGroup A]
    {single : V → A} (T : A →+ WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point))
    (c : LinkChord K D.point)
    (hW : ∀ i : C.index c, ∃ w, W (C.disc i).1 w ∧
      T (single w) = MonoidAlgebra.of _ _ (C.toDiscCount.word i))
    (hiff : ∀ {D E w}, D.IsSame E → W D w → ∀ w', W E w' ↔ w' = w) :
    (∃! x, IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc c) W single x) ∧
      ∀ x, IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc c) W single x →
        C.toDiscCount.value c = T x := by
  have hp := M.coordinates.ne
  have hP (i : C.index c) : IsDifferentialDisc c (C.disc i).1 :=
    ⟨fun j => ((h.chord_eq _).2 j).1, (h.chord_eq _).1.trans (C.top_eq i),
      (h.isRigid_kind _).1 (C.isRigid i)⟩
  obtain ⟨h1, h2⟩ := exists_count (cap := D.cap) (cocap := insertedCocap D.cap D.cocap) T
    (P := IsDifferentialDisc c) (D := fun i : C.toDiscCount.disc c => (C.disc i).1)
    (σ := fun i => C.sign i) (fun h h' => LinkDisc.isSame_iff hp (.inl ⟨h.1, h'.1⟩)) hP
    (fun i j hij => C.injective i j ((LinkDisc.isSame_iff hp (.inl ⟨(hP i).1, (hP j).1⟩)).1 hij))
    (fun E hE => by
      obtain ⟨h1, rfl, h2⟩ := hE
      let t : (M.kind D.acs).Disc := ⟨E, (E.top, E.chord), (h.isGeneric.chord_eq _).symm,
        fun i => ⟨h1 i, (h.isGeneric.chord_eq _).symm⟩⟩
      obtain ⟨i, hi⟩ := C.exists_isSame t ((h.isRigid_kind t).2 h2)
      exact ⟨i, (LinkDisc.isSame_iff hp (.inl ⟨(hP i).1, h1⟩)).2 hi⟩)
    (fun i E _ hE σ' => by
      obtain ⟨σ, hσ⟩ := hsign _ (.inl (hP i).1) (hP i).2.2
      rw [hσ E hE, ← (hσ _ (isSame_refl _) _).1 (h.hasSign_kind _ (C.hasSign i))]) hW hiff
  exact ⟨h1, fun x hx =>
    ((h.isGeneric.hasPathWords h.exponent_eq C).value_eq c).trans (h2 x hx).symm⟩

/-- The signs of the discs of a link with two positive punctures. -/
private theorem hasSign_productKind (h : D.IsChoice M)
    (t : (M.productKind (insertedCocap D.cap D.cocap) D.acs).Disc) {σ : ℤˣ}
    (ht : (M.productKind (insertedCocap D.cap D.cocap) D.acs).HasSign t σ) :
    t.1.HasSign D.cap (insertedCocap D.cap D.cocap) σ := by
  refine (t.1.hasSign_iff _ _ _).2 ⟨hasCappingOperators _ fun i hi => ?_, ?_⟩
  · obtain ⟨hn, ⟨-, ha, -⟩, ⟨-, hl⟩, hb⟩ := t.2.2.2
    obtain ⟨i, rfl⟩ : ∃ j, Fin.cast hn j = i := ⟨Fin.cast hn.symm i, rfl⟩
    induction i using Fin.lastCases with
    | last => rwa [hl]
    | cast i => exact absurd hi (by simp [(hb i).1])
  · have key (cap) (hc : M.cap = cap) : (linkTarget K D.point D.acs).HasSign t.1.puncture t.1.toFun
        (t.1.top.radial D.acs) ((linkTarget K D.point D.acs).symmetryFields t.1.puncture t.1.toFun)
        (cap t.1.top) (t.1.insertedAt cap (insertedCocap D.cap D.cocap)) σ := by
      subst hc
      exact ht
    exact key _ h.cap_eq

/-- Discs with two positive punctures are rigid when they have dimension one. -/
private theorem isRigid_productKind (t : (M.productKind (insertedCocap D.cap D.cocap) D.acs).Disc) :
    (M.productKind (insertedCocap D.cap D.cocap) D.acs).IsRigid t ↔ t.1.dimension = 1 := by
  obtain ⟨E, n, ⟨a, b⟩, hn, ht, ⟨hp, hl⟩, hb⟩ := t
  have h1 : E.dimension = ((E.top.degree : ℤ) + a.degree) - ∑ i, ((b i).degree : ℤ) := by
    rw [LinkDisc.dimension, ← (finCongr hn).sum_comp, Fin.sum_univ_castSucc]
    simp only [finCongr_apply, hb, hp, hl]
    simp
    ring
  change E.top.degree + a.degree = ∑ i, (b i).degree + 1 ↔ E.dimension = 1
  rw [h1, sub_eq_iff_eq_add', ← Nat.cast_sum]
  norm_cast

/-- The discs with two positive punctures have the shape that the product counts. -/
private theorem isProductShape (t : (M.productKind (insertedCocap D.cap D.cocap) D.acs).Disc) :
    t.1.IsProductShape := by
  obtain ⟨E, n, ⟨a, b⟩, hn, ht, ⟨hp, hl⟩, hb⟩ := t
  have h1 : (⟨E.arity - 1, by omega⟩ : Fin E.arity) = Fin.cast hn (Fin.last n) :=
    Fin.ext (by simp [← hn])
  change E.IsProductShape
  refine ⟨ht.1, by omega, by rwa [h1], by rw [h1, hl]; exact ht.2.1, fun i hi => ?_⟩
  exact (hb ⟨i, by omega⟩).1

/-- **The count of the discs at two chords** is one for the data. -/
private theorem count_product (h : D.IsChoice M)
    (P : (M.productKind (insertedCocap D.cap D.cocap) D.acs).Count)
    (hsign : ∀ E : LinkDisc K D.point D.acs, E.IsDifferentialShape ∨ E.IsProductShape →
      E.dimension = 1 → ∃ σ : ℤˣ, ∀ E', E.IsSame E' → ∀ σ' : ℤˣ,
        E'.HasSign D.cap (insertedCocap D.cap D.cocap) σ' ↔ σ' = σ)
    {a c : LinkChord K D.point} (ha : a.IsToKnot) (hc : c.IsFromKnot) :
    (∃! x, IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsProductDisc (J := D.acs) a c)
      (HasProductWord D.normal D.coord) wordElement x) ∧
      ∀ x, IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsProductDisc (J := D.acs) a c)
        (HasProductWord D.normal D.coord) wordElement x →
          P.toDiscCount.value (a, c) = pureWords x := by
  have hp := M.coordinates.ne
  let 𝒟 := M.productKind (insertedCocap D.cap D.cocap) D.acs
  let ι := P.toDiscCount.disc (a, c)
  have hP (i : ι) : IsProductDisc a c (P.disc i).1 := by
    have h1 := Prod.ext_iff.1 (P.top_eq i)
    obtain ⟨hn, ⟨-, -, h3⟩, ⟨-, hl⟩, hb⟩ := (P.disc i).2.2.2
    refine ⟨isProductShape _, h1.1, fun j hj => ?_, fun j hj => ?_,
      (isRigid_productKind _).1 (P.isRigid i)⟩
    · rw [show j = Fin.cast hn (Fin.last _) from Fin.ext (by simp; omega), hl]
      exact h1.2
    · have hj' : (j : ℕ) < (P.disc i).2.1 := by omega
      have h2 := (hb ⟨j, hj'⟩).2
      exact h2 ▸ h3 ⟨j, hj'⟩
  classical
  obtain ⟨h1, h2⟩ := exists_count (cap := D.cap) (cocap := insertedCocap D.cap D.cocap)
    (pureWords (K := K) (p := D.point) (P := LinkChord.IsPure)).toAddMonoidHom
    (P := IsProductDisc a c) (D := fun i : ι => (P.disc i).1)
    (W := HasProductWord D.normal D.coord) (single := wordElement)
    (v := fun i => MonoidAlgebra.of _ _ (P.toDiscCount.word i))
    (σ := fun i => P.sign i) (fun h h' => LinkDisc.isSame_iff hp (.inr ⟨h.1, h'.1⟩)) hP
    (fun i j hij => P.injective i j
      ((LinkDisc.isSame_iff hp (.inr ⟨(hP i).1, (hP j).1⟩)).1 hij))
    (fun E hE => by
      obtain ⟨h1, rfl, h3, h4, h5⟩ := hE
      obtain ⟨n, hn⟩ : ∃ n, n + 1 = E.arity := ⟨E.arity - 1, by have := h1.2.1; omega⟩
      have h6 : (⟨E.arity - 1, by omega⟩ : Fin E.arity) = Fin.cast hn (Fin.last n) :=
        Fin.ext (by simp [← hn])
      obtain rfl : E.chord (Fin.cast hn (Fin.last n)) = c := h3 _ (by simpa using hn)
      let t : 𝒟.Disc := ⟨E, n, (_, fun i => E.chord (Fin.cast hn i.castSucc)), hn,
        ⟨ha, hc, fun i => h4 _ (by simp; omega)⟩, ⟨h6 ▸ h1.2.2.1, rfl⟩,
          fun i => ⟨h1.2.2.2.2 _ (by simp; omega), rfl⟩⟩
      obtain ⟨i, hi⟩ := P.exists_isSame t ((isRigid_productKind t).2 h5)
      exact ⟨i, (LinkDisc.isSame_iff hp (.inr ⟨isProductShape _, h1⟩)).2 hi⟩)
    (fun i E _ hE σ' => by
      obtain ⟨σ, hσ⟩ := hsign _ (.inr (hP i).1) (hP i).2.2.2.2
      rw [hσ E hE, ← (hσ _ (isSame_refl _) _).1 (hasSign_productKind h _ (P.hasSign i))])
    (fun i => by
      obtain ⟨β, ⟨A, hA, rfl, -⟩, hβ⟩ := P.hasArcs i
      obtain ⟨hn, ht, -, hb⟩ := (P.disc i).2.2.2
      rw [← h.normal_eq]
      obtain ⟨w, h1, h2⟩ := exists_productWord (P.disc i).1 (h.normal_eq ▸ D.isEndCoordinates)
        h.framing hA hn hb ht.2.2 ht.1
      exact ⟨w, h1, h2.trans
        (congrArg (fun β => MonoidAlgebra.of _ _ (alternatingWord β _)) hβ.symm)⟩)
    fun h hw => hasProductWord_iff h hw
  exact ⟨h1, fun x hx =>
    ((h.isGeneric.hasPathWords_product h.exponent_eq P).value_eq (a, c)).trans (h2 x hx).symm⟩

/-- The arcs and chords of a disc with one positive puncture. -/
private theorem exists_classes (h : D.IsChoice M) (C : (M.kind D.acs).Count)
    {c : LinkChord K D.point} (i : C.index c) :
    let E := (C.disc i).1
    ∃ A : Fin (E.arity + 1) → Fin 3 → ℤ, M.coordinates.HasClasses E.toFun E.puncture
      (E.framedEnd M.framing) (M.framing E.top) A ∧ E.top = c ∧
        IsComposable (E.top.finish ∈ unitConormal K) (E.top.start ∈ unitConormal K)
          (fun j => Multiplicative.ofAdd (A j 0, A j 1)) (C.disc i).2.1.2 ∧
        ∑ j, ((C.disc i).2.1.2 j).degree + 1 = c.degree ∧ C.toDiscCount.word i =
          alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) (C.disc i).2.1.2 := by
  intro E
  obtain ⟨A, hA, hβ, -⟩ := C.hasArcs i
  obtain ⟨h1, h2, -⟩ := h.isGeneric.hasPathWords h.exponent_eq C c i
  have h3 : E.top = c := (h.chord_eq _).1.trans (C.top_eq i)
  rw [hβ] at h1
  exact ⟨A, hA, h3, (congrArg (fun d : LinkChord K D.point => IsComposable
    (d.finish ∈ unitConormal K) (d.start ∈ unitConormal K) _ _) h3).mpr h1, h2,
      congrArg (alternatingWord · _) hβ⟩

/-- **The counts of enhanced data**, when equal discs have one sign. -/
theorem IsChoice.exists_hasValues (h : D.IsChoice M) (C : (M.kind D.acs).Count)
    (P : (M.productKind (insertedCocap D.cap D.cocap) D.acs).Count)
    (hsign : ∀ E : LinkDisc K D.point D.acs, E.IsDifferentialShape ∨ E.IsProductShape →
      E.dimension = 1 → ∃ σ : ℤˣ, ∀ E', E.IsSame E' → ∀ σ' : ℤˣ,
        E'.HasSign D.cap (insertedCocap D.cap D.cocap) σ' ↔ σ' = σ) :
    ∃ hD : D.HasFiniteCounts, HasValues hD C.toDiscCount.value P.toDiscCount.value := by
  have hc : IsEndCoordinates K M.coordinates.normal D.point D.coord :=
    h.normal_eq ▸ D.isEndCoordinates
  have hA (c : PureChord K D.point 1) := count_differential h C hsign
    (W := HasPureWord D.normal D.coord) (single := wordElement) pureWords.toAddMonoidHom c.1
    (fun i => by
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_classes h C i
      rw [← h.normal_eq, h5]
      exact exists_pureWord _ hc h.framing h1 (h.chord_eq _).2 h3 (fun j => by
        have := Finset.single_le_sum (f := fun j => ((C.disc i).2.1.2 j).degree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have := c.2.2
        omega) (h2.symm ▸ c.2.1)) fun h hw => hasPureWord_iff h hw
  have hB (c : ToKnotChord K D.point 1) := count_differential h C hsign
    (W := HasToKnotWord D.normal D.coord) (single := mixedElement)
    (AddMonoidHom.mk' leftWords leftWords_add) c.1
    (fun i => by
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_classes h C i
      rw [← h.normal_eq, h5]
      exact exists_toKnotWord _ hc h.framing h1 (h.chord_eq _).2 h3 (fun j => by
        have := Finset.single_le_sum (f := fun j => ((C.disc i).2.1.2 j).degree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have := c.2.2
        omega) (h2.symm ▸ c.2.1)) fun h hw => hasToKnotWord_iff h hw
  have hC (c : FromKnotChord K D.point 2) := count_differential h C hsign
    (W := HasFromKnotWord D.normal D.coord) (single := mixedElement)
    (AddMonoidHom.mk' rightWords rightWords_add) c.1
    (fun i => by
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_classes h C i
      rw [← h.normal_eq, h5]
      exact exists_fromKnotWord _ hc h.framing h1 (h.chord_eq _).2 h3
        (by have := c.2.2; omega) (h2.symm ▸ c.2.1)) fun h hw => hasFromKnotWord_iff h hw
  have hP (a : AnyToKnotChord K D.point) (c : AnyFromKnotChord K D.point) :=
    count_product h P hsign a.2 c.2
  have hD : D.HasFiniteCounts := ⟨fun c => (hA c).1, fun c => (hB c).1, fun c => (hC c).1,
    fun a c => (hP a c).1⟩
  refine ⟨hD, fun c => (hA c).2 _ (hD.count_dA c).exists.choose_spec,
    fun c => (hB c).2 _ (hD.count_dB c).exists.choose_spec,
    fun c => (hC c).2 _ (hD.count_dC c).exists.choose_spec,
    fun b c => (hP b c).2 _ (hD.count_product b c).exists.choose_spec⟩

end LinkChoices

end KnotContact
