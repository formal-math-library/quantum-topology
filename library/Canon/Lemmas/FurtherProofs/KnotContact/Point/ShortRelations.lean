/-
The relations of the short chords of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PureCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ShortWords

/-!
# The relations of the short chords

The differential of a short chord at a wide slice counts discs whose words are known.  If the strips
to the narrow slices beside it have units as their numbers, then these are the relations of the
short chords in the triple of a thin knot and a point of its axis.

## Main results

* `KnotContact.Thin.hasShortRelations_of_words`: the relations from the words.
* `KnotContact.Thin.AxisKnot.eventually_hasShortRelations`: the relations of official data.
-/

open Filter Multiplicative Set Topology

noncomputable section

namespace KnotContact

section Words

variable {A : Type} {σ : Type*} [SetLike σ (ChordAlgebra A)]
  [AddSubgroupClass σ (ChordAlgebra A)] {S : σ} {x : ChordAlgebra A}

/-- An element is the sum of its words. -/
private theorem sum_wordElement (x : ChordAlgebra A) :
    x.coeff.sum (fun w k => k • wordElement w) = x := by
  refine Eq.trans (Finsupp.sum_congr fun w _ => ?_) x.sum_coeff_single
  rw [wordElement, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- An element whose words are in `S`. -/
private theorem mem_of_words (h : ∀ w, x.coeff w ≠ 0 → wordElement w ∈ S) : x ∈ S := by
  rw [← sum_wordElement x]
  exact sum_mem fun w hw => zsmul_mem (h w (Finsupp.mem_support_iff.1 hw)) _

/-- An element whose words are in `S` but for two of them. -/
private theorem sub_sum_mem {u : Bool → ChordWord A} (hu : u false ≠ u true)
    (h : ∀ w, x.coeff w ≠ 0 → (∃ v, w = u v) ∨ wordElement w ∈ S) :
    x - ∑ v, x.coeff (u v) • wordElement (u v) ∈ S := by
  classical
  refine mem_of_words fun w hw => ?_
  simp only [Fintype.sum_bool, wordElement, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply] at hw
  obtain ⟨v, rfl⟩ | h1 := em (∃ v, w = u v)
  · cases v <;> simp [hu, hu.symm] at hw
  · push Not at h1
    exact (h w (by simpa [(h1 _).symm] using hw)).resolve_left fun ⟨v, hv⟩ => h1 v hv

/-- The number of a word with one letter, if it has no other classes. -/
private theorem coeff_forgetClasses {w : ChordWord A}
    (h : ∀ w', x.coeff w' ≠ 0 → Monoid.Coprod.snd w' = Monoid.Coprod.snd w → w' = w) :
    (forgetClasses x).coeff (Monoid.Coprod.snd w) = x.coeff w := by
  classical
  conv_lhs => rw [← x.sum_coeff_single, Finsupp.sum, map_sum]
  simp only [forgetClasses, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · exact fun w' hw' hne => if_neg fun h1 => hne (h w' (Finsupp.mem_support_iff.1 hw') h1)
  · simp

end Words

/-- The word of a disc with pure chords is that of its classes. -/
private theorem exists_hasClasses {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {S : LinkCoordinates K p} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {F : LinkChord K p → S.FramedChord} (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {D : LinkDisc K p J} (ht : D.top.IsPure)
    {w : ChordWord (PureChord K p 0)} (h : HasPureWord S.normal coord D w) :
    ∃ (A : Fin (D.arity + 1) → Fin 3 → ℤ) (b : Fin D.arity → PureChord K p 0),
      S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A ∧
        (∀ i, D.chord i = (b i : LinkChord K p)) ∧
          w = alternatingWord (fun j => ofAdd (A j 0, A j 1)) b := by
  obtain ⟨β, b, hb, rfl⟩ := h
  obtain ⟨A, hA⟩ := (D.isFramedDisc hF).exists_hasClasses D.puncture_strictMono
  have h1 (i) : D.isPositive i = false ∧ D.chord i = b i := by simpa using hb.2.1 i
  have h2 := D.hasKnotWord hc hF hA (lo := 0) (m := D.arity) (by simp)
    (b := fun i => ⟨b i, (b i).2.1⟩) (fun i => by simpa using h1 i) ht.2
  refine ⟨A, b, hA, fun i => (h1 i).2, ?_⟩
  rw [(hb.eq h2).1]
  simp

namespace Thin

open NgDGA

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type}

variable {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂} {C : AxisChoice n m} {β : Blocks n}
  {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

private theorem wordElement_mul {A : Type} (w w' : ChordWord A) :
    wordElement (w * w') = wordElement w * wordElement w' :=
  map_mul _ _ _

private theorem wordElement_shortWord (s : ZMod (2 * m)) (p : OffDiag (Fin n)) (v : Bool) :
    wordElement (N.shortWord C β q s p v) = N.shortAt C β q s p v := by
  cases v with
  | false => rfl
  | true => simp only [AxisNames.shortWord, wordElement_mul, AxisNames.shortAt, classElement]

/-- The letter of the word of a short chord beside a step. -/
private theorem snd_shortWord {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {v : Bool}
    {o : ZMod (2 * m) × OffDiag (Fin n)} (h : SlicedChord.a o.1 o.2 = β.short q s (p, v)) :
    Monoid.Coprod.snd (N.shortWord C β q s p v) = FreeMonoid.of (N.short o) := by
  cases v with
  | false =>
    obtain rfl : o = (s, p) := by simpa [Blocks.short, Prod.ext_iff] using h
    simp [AxisNames.shortWord, chordLetter]
  | true =>
    obtain rfl : o = (s + 1, pairMap (β.renumber q s) p) := by
      simpa [Blocks.short, Prod.ext_iff] using h
    simp [AxisNames.shortWord, chordLetter]

private theorem classElement_mul {A : Type} (γ γ' : Multiplicative (ℤ × ℤ)) :
    (classElement (γ * γ') : ChordAlgebra A) = classElement γ * classElement γ' := by
  rw [classElement, map_mul, wordElement_mul]
  rfl

private theorem classElement_one {A : Type} : (classElement 1 : ChordAlgebra A) = 1 := by
  rw [classElement, map_one]
  exact map_one _

/-- The turns of the chords that go down. -/
private theorem turnAt_eq {down : SlicedChord n m → ℤ} (hdown : ∀ s p, C.down s p = down (.a s p))
    (s : ZMod (2 * m)) (p : OffDiag (Fin n)) (v : Bool) : (C.turnAt β q s p v : ChordAlgebra A₀) =
      classElement (ofAdd (0, -down (β.short q s (p, v)))) := by
  cases v <;> simp only [AxisChoice.turnAt, hdown, Blocks.short]

/-- A word whose letters and classes are in a ring. -/
private theorem wordElement_alternatingWord_mem {A : Type} {S : Subring (ChordAlgebra A)}
    (hS : ∀ γ, classElement γ ∈ S) {k : ℕ} {a : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → A} (h : ∀ i, wordElement (chordLetter (b i)) ∈ S) :
    wordElement (alternatingWord a b) ∈ S := by
  rw [alternatingWord, wordElement_mul]
  refine mul_mem (hS _) ?_
  rw [wordElement, map_list_prod]
  refine list_prod_mem fun y hy => ?_
  obtain ⟨_, hw, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
  rw [map_mul]
  exact mul_mem (h i) (hS _)

/-- The letter of a short chord beside a step, from the chord in the numbers before the step. -/
private theorem wordElement_chordLetter {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {v : Bool}
    {o : ZMod (2 * m) × OffDiag (Fin n)} (h : SlicedChord.a o.1 o.2 = β.short q s (p, v)) :
    wordElement (chordLetter (N.short o)) = classElement (bif v then (C.passage s p.1.1)⁻¹ else 1) *
      N.shortAt C β q s p v * classElement (bif v then C.passage s p.1.2 else 1) := by
  cases v with
  | false =>
    obtain rfl : o = (s, p) := by simpa [Blocks.short, Prod.ext_iff] using h
    simp [AxisNames.shortAt, classElement_one]
  | true =>
    obtain rfl : o = (s + 1, pairMap (β.renumber q s) p) := by
      simpa [Blocks.short, Prod.ext_iff] using h
    simp only [AxisNames.shortAt, cond_true, mul_assoc]
    rw [← classElement_mul, inv_mul_cancel, ← mul_assoc, ← classElement_mul, inv_mul_cancel,
      classElement_one, one_mul, mul_one]

/-- **The relations of the short chords from the words** of their differentials: those of strips,
with units as their numbers, and words with at least two shorter chords. -/
theorem hasShortRelations_of_words {down : SlicedChord n m → ℤ}
    (hdown : ∀ s p, C.down s p = down (.a s p)) {length : SlicedChord n m → ℝ}
    (h : ∀ s p, ∃ d : Bool → ℤ, (∀ g, β.letter q s = some g → p = outward g → d = 0) ∧
      (∀ g, β.letter q s = some g → p = inward g →
        ∀ v, d v = down (.b s p) - down (β.short q s (p, v))) ∧
      ∀ w, (T.pure (N.pure (.inl (s, p)))).coeff w ≠ 0 →
        (∃ v, w = .inl (ofAdd (0, d v)) * N.shortWord C β q s p v *
          .inl (ofAdd (0, down (.b s p) - down (β.short q s (p, v)) - d v))) ∨
        (∀ g, β.letter q s = some g → p ≠ outward g ∧ p ≠ inward g) ∧
          ∃ (k : ℕ) (a : Fin (k + 1) → Multiplicative (ℤ × ℤ))
            (o : Fin k → ZMod (2 * m) × OffDiag (Fin n)), 2 ≤ k ∧
            w = alternatingWord a (fun i => N.short (o i)) ∧ ∀ i, ∃ o' v,
              length (.b s o') < length (.b s p) ∧
                SlicedChord.a (o i).1 (o i).2 = β.short q s (o', v))
    (hunit : ∀ s p v o, SlicedChord.a o.1 o.2 = β.short q s (p, v) →
      IsUnit ((forgetClasses (T.pure (N.pure (.inl (s, p))))).coeff (.of (N.short o)))) :
    HasShortRelations N C β q T := by
  have hs (s : ZMod (2 * m)) : s ≠ s + 1 := by
    have : Nontrivial (ZMod (2 * m)) := ZMod.nontrivial_iff.2 (by omega)
    simp
  choose d hd0 hd1 hd using h
  let u s p v : ChordWord A₀ := .inl (ofAdd (0, d s p v)) * N.shortWord C β q s p v *
    .inl (ofAdd (0, down (.b s p) - down (β.short q s (p, v)) - d s p v))
  have hu s p v : wordElement (u s p v) = classElement (ofAdd (0, d s p v)) *
      N.shortAt C β q s p v *
        classElement (ofAdd (0, down (.b s p) - down (β.short q s (p, v)) - d s p v)) := by
    simp only [u, wordElement_mul, wordElement_shortWord, classElement]
  have ho s p v : ∃ o : ZMod (2 * m) × OffDiag (Fin n),
      SlicedChord.a o.1 o.2 = β.short q s (p, v) := by
    cases v
    exacts [⟨(s, p), rfl⟩, ⟨(s + 1, pairMap (β.renumber q s) p), rfl⟩]
  choose o ho using ho
  have ho' s p : o s p false ≠ o s p true := fun h => by
    have h1 := (ho s p false).symm.trans ((congrArg (fun o => SlicedChord.a o.1 o.2) h).trans
      (ho s p true))
    exact hs s (SlicedChord.a.inj h1).1
  have hsnd s p v : Monoid.Coprod.snd (u s p v) = .of (N.short (o s p v)) := by
    simp [u, snd_shortWord (ho s p v)]
  have hinj s p v v' (h : Monoid.Coprod.snd (u s p v) = Monoid.Coprod.snd (u s p v')) : v = v' := by
    rw [hsnd, hsnd, FreeMonoid.of_injective.eq_iff, N.short.apply_eq_iff_eq] at h
    cases v <;> cases v'
    exacts [rfl, absurd h (ho' s p), absurd h.symm (ho' s p), rfl]
  have hx s p v : IsUnit ((T.pure (N.pure (.inl (s, p)))).coeff (u s p v)) := by
    rw [← coeff_forgetClasses, hsnd]
    · exact hunit s p v _ (ho s p v)
    · intro w hw h1
      obtain ⟨v', rfl⟩ | ⟨-, k, a, l, hk, rfl, -⟩ := hd s p w hw
      · rw [hinj s p _ _ h1]
      · rw [hsnd, snd_alternatingWord, prod_ofFn_of] at h1
        have h2 := congrArg (fun w => w.toList.length) h1
        simp at h2
        omega
  choose x hx using hx
  have hsum s p {σ : Type} [SetLike σ (ChordAlgebra A₀)] [AddSubgroupClass σ (ChordAlgebra A₀)]
      (S : σ) (hS : ∀ w, (T.pure (N.pure (.inl (s, p)))).coeff w ≠ 0 →
        (∃ v, w = u s p v) ∨ wordElement w ∈ S) :
      T.pure (N.pure (.inl (s, p))) - ∑ v, (x s p v : ℤ) • wordElement (u s p v) ∈ S := by
    simp only [hx]
    exact sub_sum_mem (fun h => by simpa using hinj s p _ _ (congrArg _ h)) hS
  have h0 : (classElement (ofAdd (0, 0)) : ChordAlgebra A₀) = 1 := classElement_one
  refine ⟨fun s => ?_, fun s p => ?_, fun s g hg => ?_, fun s g hg => ?_⟩
  · classical
    refine ⟨fun p => ({r | length (.b s r) < length (.b s p)} : Finset _).card, fun p =>
      ⟨x s p, fun v => ofAdd (0, d s p v),
        fun v => ofAdd (0, down (.b s p) - down (β.short q s (p, v)) - d s p v), ?_⟩⟩
    simp only [← hu]
    refine hsum s p _ fun w hw => (hd s p w hw).imp_right ?_
    rintro ⟨-, k, a, l, -, rfl, hl⟩
    refine wordElement_alternatingWord_mem (fun γ => Subring.subset_closure (.inl ⟨γ, rfl⟩))
      fun i => ?_
    obtain ⟨r, v, hr, hv⟩ := hl i
    rw [wordElement_chordLetter (C := C) hv]
    refine mul_mem (mul_mem (Subring.subset_closure (.inl ⟨_, rfl⟩)) (Subring.subset_closure
      (.inr ⟨r, v, Finset.card_lt_card ?_, rfl⟩))) (Subring.subset_closure (.inl ⟨_, rfl⟩))
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun r' hr' => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter_univ] at hr' ⊢
      exact hr'.trans hr
    · have h1 : r ∈ ({r' | length (.b s r') < length (.b s r)} : Finset _) := by
        rw [h]
        simpa using hr
      simp at h1
  · refine mem_of_words fun w hw => ?_
    obtain ⟨v, rfl⟩ | ⟨-, k, a, l, hk, rfl, -⟩ := hd s p w hw
    · refine (hu s p v).symm ▸ TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ ?_)
      cases v with
      | false => exact TwoSidedIdeal.subset_span ⟨_, rfl⟩
      | true => exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
          (TwoSidedIdeal.subset_span ⟨_, rfl⟩))
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [alternatingWord, List.ofFn_succ, List.prod_cons, wordElement_mul, wordElement_mul,
        wordElement_mul]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨_, rfl⟩)))
  · have h1 := hsum s (outward g) (⊥ : AddSubgroup _) fun w hw =>
      .inl ((hd s _ w hw).resolve_right fun h => (h.1 g hg).1 rfl)
    rw [AddSubgroup.mem_bot, sub_eq_zero] at h1
    refine ⟨x s (outward g), ofAdd (0, down (.b s (outward g))), h1.trans ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : ((0, down (.b s (outward g)) - down (β.short q s (outward g, v)) - 0) : ℤ × ℤ) =
        (0, -down (β.short q s (outward g, v))) + (0, down (.b s (outward g))) :=
      Prod.ext rfl (by simp only [Prod.snd_add]; ring)
    rw [hu, smul_mul_assoc, turnAt_eq hdown, mul_assoc (N.shortAt ..), ← classElement_mul,
      ← ofAdd_add, hd0 s _ g hg rfl, Pi.zero_apply, h2, h0, one_mul]
  · have h1 := hsum s (inward g) (⊥ : AddSubgroup _) fun w hw =>
      .inl ((hd s _ w hw).resolve_right fun h => (h.1 g hg).2 rfl)
    rw [AddSubgroup.mem_bot, sub_eq_zero] at h1
    refine ⟨x s (inward g), ofAdd (0, down (.b s (inward g))), h1.trans ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : ((0, down (.b s (inward g)) - down (β.short q s (inward g, v))) : ℤ × ℤ) =
        (0, down (.b s (inward g))) + (0, -down (β.short q s (inward g, v))) :=
      Prod.ext rfl (sub_eq_add_neg _ _)
    rw [hu, mul_smul_comm, turnAt_eq hdown, ← mul_assoc, ← classElement_mul, ← ofAdd_add,
      hd1 s _ g hg rfl v, sub_self, h2, h0, mul_one]

namespace AxisKnot

/-- **The relations of the short chords** of a thin knot round the origin, if the strips over short
chords have unit numbers for the knot before it is moved along the axis. -/
theorem eventually_hasShortRelations (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ T : KnotFamily n M q, T.IsThin δ b ε → T.HasUnitStrips β →
      ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts) σ,
        HasShortRelations hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD) := by
  filter_upwards [eventually_shortWord n hM hδ b c, eventually_gt_atTop 0] with q hq hq0
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β hβ => hq β hβ, (eventually_all_finite hfin).2
    fun β _ => eventually_imp_distrib_left.2 (eventually_isUnit_wordTotal (Nat.mul_pos hM hq0) δ b c
      (β := β))] with ε hε hunit β hβ T hT hT' A hA hp hR J hJ hreg
  filter_upwards [hJ.eventually_isBuildingWord_linkDisc (fun j => (hreg j).cylindrical)
    isCylindrical_modelStructure (fun x hx h => modelStructure_apply hx h.le)
    (fun s => (hR s).le.trans (by norm_num)) hp.pure fun c => (hA.isChordFraming c).2.1,
    hunit β hβ.length_eq hβ A hA T hT hT' J hJ fun j => (hreg j).isRegularStructure]
    with j hj hunit C hD σ
  obtain ⟨d₀, hd₀, hd⟩ := LinkChoices.exists_wordTotal_eq hD
  refine hasShortRelations_of_words (down := A.down) (fun s p => rfl)
    (length := fun x => (A.name x).length) (fun s p => ?_) fun s p v o ho => ?_
  · obtain ⟨d, h0, h1, h2⟩ := hε β hβ.length_eq A hA hβ σ s p
    refine ⟨d, h0, h1, fun w hw => ?_⟩
    obtain ⟨E, ⟨hE, hE', -⟩, hw⟩ := LinkChoices.exists_disc_of_coeff_ne_zero hD hw
    obtain ⟨a, l, ha, hl, rfl⟩ := exists_hasClasses hA.isEndCoordinates hA.isChordFraming
      (hE' ▸ (A.name (.b s p)).isPure_toLinkChord) hw
    obtain ⟨o, rfl⟩ : ∃ o, l = fun i => hA.names.short (o i) :=
      ⟨fun i => hA.names.short.symm (l i), by simp⟩
    exact (h2 _ o a (hj E a (A.name (.b s p)) (fun i => A.name (.a (o i).1 (o i).2)) hE hE' hl
      ha)).imp_right fun ⟨h4, h5, h6⟩ => ⟨h4, _, _, o, h5, rfl, h6⟩
  · have h1 := hunit d₀ hd₀ s p v
    rw [← ho] at h1
    exact (hd (hA.names.pure (.inl (s, p))) [hA.names.short o]).symm ▸ h1

end AxisKnot

end Thin

end KnotContact

end
