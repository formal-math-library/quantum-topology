/-
The number of strips between two chords of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PureCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WindowCocycles
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Strip
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths

/-!
# Numbers of strips

The values of enhanced data on the chords between a knot and a point count, among other discs, the
strips from one of these chords to another one.  If the knot can be moved so that the chords with
lengths in a window cancel, and these are two chords in each direction, then the number of strips
between the two is a unit.  This number is the same for all knots that agree near the strips.

## Main definition

* `KnotContact.IsStripNumber`: a number of strips.

## Main results

* `KnotContact.LinkChoices.isStripNumber_dB`, `KnotContact.LinkChoices.isStripNumber_dC`:
  the numbers of strips in the values of enhanced data.
* `KnotContact.LinkChoices.isUnit_of_agreesOver`: they are units if some knot that agrees with
  the given one near the strips has such a window.
-/

open Set
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

open Compactness

/-- The integer `N` counts the rigid strips from the chord `b` to the chord `a`. -/
def IsStripNumber {K : SpaceKnot} {p : Space} (J : Phase → Phase →L[ℝ] Phase)
    (cap cocap : LinkChord K p → EndOperator) (b a : LinkChord K p) (N : ℤ) : Prop :=
  IsSignedCount (J := J) cap cocap (fun D => D.IsStrip b a ∧ D.dimension = 1)
    (fun _ (_ : Unit) => True) (fun _ => (1 : ℤ)) N

/-- **Lengths at the ends of a disc** for a regular structure. -/
theorem IsRegularLinkStructure.sum_length_le {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (hJ : IsRegularLinkStructure K p J) {D : LinkDisc K p J}
    (hD : D.IsDifferentialShape) : ∑ i, (D.chord i).length ≤ D.top.length := by
  obtain ⟨R, hR⟩ := exists_norm_fst_le K p
  obtain ⟨R', hR'⟩ := hJ.standard_at_infinity
  have h1 := D.isDisc
  simp only [hD _] at h1
  exact h1.sum_length_le_of_standard (c := .ofLinkChord D.top)
    (e := fun i => .ofLinkChord (D.chord i)) (isLagrangianCone_union hJ.notMem)
    (R := max 0 (max R R')) (fun y hy => (hR y hy).trans (by simp)) (le_max_left _ _)
    (finite_chord_union hJ.nondegenerate.hasMorseLinkChords)
    (Chord.isNondegenerate_union hJ.nondegenerate.hasMorseLinkChords) hJ.cylindrical
    fun y hy hyR => hR' y hy ((by simp : R' ≤ max 0 (max R R')).trans hyR.le)

section Words

variable {K : SpaceKnot} {p : Space}

/-- The words without letters, with all classes set to one. -/
private theorem fst_linearWords_pureWords {A : Type} [CommRing A] (φ : LinkChord K p → A)
    {P : LinkChord K p → Prop} (r : ChordAlgebra {c // P c}) :
    (linearWords φ (pureWords r)).fst = ((forgetClasses r).coeff 1 : ℤ) := by
  classical
  let χ : FreeMonoid {c // P c} →* A := FreeMonoid.lift fun _ => 0
  have hχ (w : FreeMonoid {c // P c}) : χ w = if w = 1 then 1 else 0 := by
    cases w using FreeMonoid.casesOn with
    | one => simp
    | of_mul x w => rw [map_mul, FreeMonoid.lift_eval_of, zero_mul, if_neg (by simp)]
  have h : ((TrivSqZeroExt.fstHom A A A : DualNumber A →* A).comp
      ((linearWords φ).comp (pureWords (P := P))).toMonoidHom).comp (MonoidAlgebra.of ℤ _) =
        χ.comp Monoid.Coprod.snd := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun γ => ?_) (FreeMonoid.hom_eq fun c => ?_)
    · simp [pureWords, linearWords, evalWords]
    · simp [pureWords, linearWords, evalWords, χ]
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w n =>
    have h1 := (DFunLike.congr_fun h w).trans (hχ _)
    have h2 : MonoidAlgebra.single w n = n • MonoidAlgebra.of ℤ _ w := by simp
    rw [h2, map_zsmul, map_zsmul, map_zsmul, TrivSqZeroExt.fst_smul]
    refine (congrArg (n • ·) h1).trans ?_
    simp [forgetClasses, Finsupp.single_apply]

open Classical in
/-- The words whose one letter is a given chord, in a combination of chords. -/
private theorem snd_linearWords_sum {P Q : LinkChord K p → Prop}
    (y : {c // P c} →₀ ChordAlgebra {c // Q c}) (a : {c // P c})
    {g : {c // P c} → ChordAlgebra {c // Q c} → WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)}
    (hg : ∀ b r, g b r = pureWords r * MonoidAlgebra.of _ _ (chordLetter b.1) ∨
      g b r = MonoidAlgebra.of _ _ (chordLetter b.1) * pureWords r) :
    (linearWords (Pi.single a.1 (1 : ℤ)) (y.sum g)).snd = (forgetClasses (y a)).coeff 1 := by
  let φ : LinkChord K p → ℤ := Pi.single a.1 1
  have h1 (b r) : (linearWords φ (g b r)).snd = if b = a then (forgetClasses r).coeff 1 else 0 := by
    have h2 : linearWords φ (g b r) =
        linearWords φ (pureWords r) * TrivSqZeroExt.inr (φ b.1) := by
      have h3 : linearWords φ (MonoidAlgebra.of _ _ (chordLetter b.1)) = _ :=
        evalWords_chordLetter _ _ _
      obtain h | h := hg b r <;> rw [h, map_mul, h3]
      exact mul_comm _ _
    rw [h2, DualNumber.snd_mul, TrivSqZeroExt.fst_inr, mul_zero, add_zero,
      fst_linearWords_pureWords, TrivSqZeroExt.snd_inr]
    simp [φ, Pi.single_apply, Subtype.ext_iff]
  rw [map_finsuppSum]
  refine (map_finsuppSum (TrivSqZeroExt.sndHom ℤ ℤ) _ _).trans
    ((Finset.sum_congr rfl fun b _ => h1 b _).trans ?_)
  rw [Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun h => by simp [Finsupp.notMem_support_iff.1 h]

end Words

namespace LinkChoices

variable {K : SpaceKnot} {D : LinkChoices K} {M : CountData K D.point (LinkChord K D.point)}
  {b a : LinkChord K D.point}

open Classical in
/-- The strips from `b` to `a` give the words with the letter `a` alone in the count at `b`. -/
private theorem IsChoice.isStripNumber_iff (h : D.IsChoice M) (C : (M.kind D.acs).Count) {N : ℤ} :
    IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b a N ↔
      N = (linearWords (Pi.single a (1 : ℤ)) (C.toDiscCount.value b)).snd := by
  have hp := M.coordinates.ne
  have hP (i : C.toDiscCount.disc b) (hi : (C.disc i).1.arity = 1 ∧ ∀ j, (C.disc i).1.chord j = a) :
      (C.disc i).1.IsStrip b a ∧ (C.disc i).1.dimension = 1 :=
    ⟨⟨(h.chord_eq _).1.trans (C.top_eq i), hi.1, fun j => ⟨hi.2 j, ((h.chord_eq _).2 j).1⟩⟩,
      (h.isRigid_kind _).1 (C.isRigid i)⟩
  have hrefl (E : LinkDisc K D.point D.acs) (hE : E.IsDifferentialShape) : E.IsSame E :=
    (LinkDisc.isSame_iff hp (.inl ⟨hE, hE⟩)).2 ((HalfMap.isMoved_equivalence _).refl _)
  rw [IsStripNumber, isSignedCount_iff
    (ι := {i : C.toDiscCount.disc b // (C.disc i).1.arity = 1 ∧ ∀ j, (C.disc i).1.chord j = a})
    (D := fun i => (C.disc i.1).1) (σ := fun i => C.sign i.1) (w := fun _ => ())
    (fun h h' => LinkDisc.isSame_iff hp (.inl ⟨fun j => (h.1.2.2 j).2, fun j => (h'.1.2.2 j).2⟩))
    (fun i => hP i.1 i.2) ?_ ?_ ?_ (by simp)]
  · rw [DiscKind.Count.snd_linearWords_value, ← Finset.sum_subtype {i : C.toDiscCount.disc b |
      (C.disc i).1.arity = 1 ∧ ∀ j, (C.disc i).1.chord j = a} (by simp)
      fun i => (C.sign i : ℤ) • (1 : ℤ), Finset.sum_filter]
    refine Eq.congr_right (Finset.sum_congr rfl fun i _ => ?_)
    have h1 (j) : (M.kind D.acs).chord (C.disc i) j = (C.disc i).1.chord j :=
      ((h.chord_eq _).2 j).2.symm
    change _ = _ • (if h : (C.disc i).1.arity = 1 then _ else _)
    by_cases h2 : (C.disc i).1.arity = 1
    · have h3 : (∀ j, (C.disc i).1.chord j = a) ↔ (C.disc i).1.chord ⟨0, by omega⟩ = a :=
        ⟨fun h => h _, fun h j => by rwa [show j = ⟨0, by omega⟩ from Fin.ext (by simp; omega)]⟩
      rw [dif_pos h2, h1, Pi.single_apply, smul_ite, smul_zero]
      exact if_congr ((and_iff_right h2).trans h3) rfl rfl
    · rw [dif_neg h2, if_neg fun h => h2 h.1, smul_zero]
  · exact fun i j hij => Subtype.ext (C.injective i.1 j.1 ((LinkDisc.isSame_iff hp
      (.inl ⟨fun k => ((h.chord_eq _).2 k).1, fun k => ((h.chord_eq _).2 k).1⟩)).1 hij))
  · rintro E ⟨⟨rfl, h1, h2⟩, h3⟩
    let t : (M.kind D.acs).Disc := ⟨E, (E.top, E.chord), (h.isGeneric.chord_eq _).symm,
      fun i => ⟨(h2 i).2, (h.isGeneric.chord_eq _).symm⟩⟩
    obtain ⟨i, hi⟩ := C.exists_isSame t ((h.isRigid_kind t).2 h3)
    have h4 : (C.disc i).1.IsSame E := (LinkDisc.isSame_iff hp
      (.inl ⟨fun k => ((h.chord_eq _).2 k).1, fun k => (h2 k).2⟩)).2 hi
    refine ⟨⟨i, ?_⟩, h4⟩
    obtain ⟨_, _, _, _, _, e, _, h5, _⟩ := h4
    exact ⟨e.trans h1, fun j => (h5 j).1.symm.trans (h2 _).1⟩
  · intro i E _ hE σ'
    obtain ⟨σ, hσ⟩ := D.exists_hasSign_iff _ (.inl fun k => ((h.chord_eq _).2 k).1) (hP i.1 i.2).2
    rw [hσ E hE, ← (hσ _ (hrefl _ fun k => ((h.chord_eq _).2 k).1) _).1
      (h.hasSign_kind _ (C.hasSign i.1))]

/-- **The strips between chords to the knot** are counted by the words without other letters. -/
theorem isStripNumber_dB (hD : D.HasFiniteCounts) (b : ToKnotChord K D.point 1)
    (a : ToKnotChord K D.point 0) :
    IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b.1 a.1
      ((forgetClasses (dB hD b a)).coeff 1) := by
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  obtain ⟨P⟩ := hM.isGeneric.nonempty_productCount
  rw [hM.isStripNumber_iff C, (hM.exists_hasValues C P D.exists_hasSign_iff).2.toKnot, leftWords,
    snd_linearWords_sum _ _ fun _ _ => .inl rfl]

/-- **The strips between chords from the knot** are counted by the words without other letters. -/
theorem isStripNumber_dC (hD : D.HasFiniteCounts) (b : FromKnotChord K D.point 2)
    (a : FromKnotChord K D.point 1) :
    IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b.1 a.1
      ((forgetClasses (dC hD b a)).coeff 1) := by
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  obtain ⟨P⟩ := hM.isGeneric.nonempty_productCount
  rw [hM.isStripNumber_iff C, (hM.exists_hasValues C P D.exists_hasSign_iff).2.fromKnot, rightWords,
    snd_linearWords_sum _ _ fun _ _ => .inr rfl]

/-- If the chords in a window cancel, then the number of strips from `b` to `a` is a unit, if `b` is
the only chord in the window that can bound strips to `a`. -/
private theorem IsWindowTrivial.isUnit {L₁ L₂ : ℝ} (h : ∀ N : ℕ, D.IsWindowTrivial (ZMod N) L₁ L₂)
    (ha : a.IsLowest) (ha' : a.length ∈ Ico L₁ L₂)
    (hb : ∀ c : LinkChord K D.point, ¬ c.IsPure → c.length ∈ Ico L₁ L₂ → c.degree = a.degree + 1 →
      (c.start ∈ unitConormal K ↔ a.start ∈ unitConormal K) → c = b) {N : ℤ}
    (hN : IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b a N) : IsUnit N := by
  classical
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  have hpath := hM.isGeneric.hasPathWords hM.exponent_eq C
  have hne {x : Phase} (hx : x ∈ unitFibre D.point) : x ∉ unitConormal K := fun ⟨s, hs, _⟩ =>
    D.isRegular.notMem s (hs.trans hx.1)
  have hpure : ¬ a.IsPure := fun h1 =>
    ha.elim (fun h2 => hne h2.1.1 h1.1) fun h2 => hne h2.1.2 h1.2
  have h1 := h N.natAbs M hM C (Pi.single a 1) ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h2 := congrFun h1 a
    rw [Pi.single_eq_same, Pi.zero_apply, ← Nat.cast_one, CharP.cast_eq_zero_iff _ N.natAbs] at h2
    exact Int.isUnit_iff_natAbs_eq.2 (Nat.dvd_one.1 h2)
  · obtain rfl : c = a := by
      by_contra h2
      exact hc (Pi.single_eq_of_ne h2 _)
    exact ⟨ha, ⟨hpure, ha'.2⟩, fun h2 => h2.2.not_ge ha'.1⟩
  · refine TrivSqZeroExt.ext (DiscCount.fst_linearWords_value (hpath.arity_pos fun h2 =>
      hc.1 (LinkChord.isPure_iff_of_mem_iff.2 h2))) ?_
    by_contra h2
    obtain ⟨i, hi, hi'⟩ := DiscCount.exists_of_snd_linearWords_value h2
    have hi₀ : 0 < (M.kind D.acs).arity (C.disc i) := one_pos.trans_eq hi.symm
    have h3 : (M.kind D.acs).chord (C.disc i) ⟨0, hi₀⟩ = a := by
      by_contra h3
      exact hi' ⟨0, hi₀⟩ (Pi.single_eq_of_ne h3 _)
    obtain ⟨-, h4, h5⟩ := hpath.of_arity_eq_one hi ⟨0, hi₀⟩
    rw [h3] at h4 h5
    -- the chord `c` is not shorter, so it is `b`
    have h6 : a.length ≤ c.length := calc
      a.length = ((C.disc i).1.chord ⟨0, hi₀⟩).length :=
        congrArg _ (h3.symm.trans ((hM.chord_eq _).2 _).2.symm)
      _ ≤ (C.disc i).1.top.length := (Finset.single_le_sum
        (f := fun j => ((C.disc i).1.chord j).length) (fun j _ => (LinkChord.length_pos _).le)
          (Finset.mem_univ _)).trans (D.isRegular.sum_length_le fun j => ((hM.chord_eq _).2 j).1)
      _ = c.length := congrArg _ ((hM.chord_eq _).1.trans (C.top_eq i))
    obtain rfl := hb c hc.1 ⟨ha'.1.trans h6, hc.2⟩ h5.symm h4.symm
    refine h2 ?_
    have h7 := (hM.isStripNumber_iff C).1 hN
    rw [DiscKind.Count.snd_linearWords_value] at h7 ⊢
    trans (N : ZMod N.natAbs)
    · rw [h7, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [Pi.single_apply]
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl)

/-- Operators for a second knot that are those of the data over the common part. -/
private theorem exists_operators_carry {K' : SpaceKnot} {U : Set Space} (D : LinkChoices K)
    (h : AgreesOver U K K') (h' : AgreesOver U K' K)
    (hJ : IsRegularLinkStructure K' D.point D.acs) :
    ∃ (cap : LinkChord K' D.point → EndOperator)
      (cocap : AnyFromKnotChord K' D.point → EndOperator), (∀ c, IsCapping D.acs c (cap c)) ∧
        (∀ c, IsCocapping D.acs c.1 (cocap c) ∧ AreCoherent D.acs c.1 (cap c.1) (cocap c)) ∧
        ∀ c (hc : c.IsOver U), cap (c.carry h hc) = D.cap c ∧
          insertedCocap cap cocap (c.carry h hc) = insertedCocap D.cap D.cocap c := by
  have h1 (c : LinkChord K' D.point) : ∃ E : EndOperator × EndOperator, IsCapping D.acs c E.1 ∧
      (c.IsFromKnot → IsCocapping D.acs c E.2 ∧ AreCoherent D.acs c E.1 E.2) ∧ ∀ hc : c.IsOver U,
        E = (D.cap (c.carry h' hc), insertedCocap D.cap D.cocap (c.carry h' hc)) := by
    by_cases hc : c.IsOver U
    · refine ⟨(D.cap (c.carry h' hc), insertedCocap D.cap D.cocap (c.carry h' hc)),
        (c.isCapping_carry h' D.isRegular.notMem hc _).1 (D.isCapping _), fun h2 => ?_,
        fun _ => rfl⟩
      have h3 := (c.isFromKnot_carry h' D.isRegular.notMem hc).2 h2
      have h4 := D.isCocapping ⟨_, h3⟩
      rw [insertedCocap, dif_pos h3]
      exact ⟨(c.isCocapping_carry h' D.isRegular.notMem hc _).1 h4.1,
        (c.areCoherent_carry h' D.isRegular.notMem hc _ _).1 h4.2⟩
    · obtain ⟨E, E', h2, h3⟩ :=
        c.exists_areCoherent hJ.cylindrical hJ.nondegenerate.hasMorseLinkChords
      exact ⟨(E, E'), h2, fun _ => h3, fun h4 => absurd h4 hc⟩
  choose E hE hE' hE'' using h1
  refine ⟨fun c => (E c).1, fun c => (E c.1).2, hE, fun c => hE' _ c.2, fun c hc => ?_⟩
  have h2 : E (c.carry h hc) = (D.cap c, insertedCocap D.cap D.cocap c) := hE'' (c.carry h hc) hc
  refine ⟨congrArg Prod.fst h2, ?_⟩
  rw [insertedCocap]
  split_ifs with h4
  · exact congrArg Prod.snd h2
  · rw [insertedCocap, dif_neg ((c.isFromKnot_carry h hJ.notMem hc).not.1 h4)]
    exact congrArg Prod.fst h2

/-- **The number of strips from `b` to `a` is a unit** if some knot that agrees with the given one
near the strips has a window of lengths where the chords cancel, and if `b` is the only chord there
that can bound strips to `a`. -/
theorem isUnit_of_agreesOver {K' : SpaceKnot} {U : Set Space} (h : AgreesOver U K K')
    (h' : AgreesOver U K' K) (hJ : IsRegularLinkStructure K' D.point D.acs) {L₁ L₂ : ℝ}
    (hw : ∀ D' : LinkChoices K', D'.point = D.point → ∀ N : ℕ,
      D'.IsWindowTrivial (ZMod N) L₁ L₂) (hb : b.IsOver U) (ha : a.IsOver U) (ha₀ : a.IsLowest)
    (haL : a.length ∈ Ico L₁ L₂) (hL : ∀ c : LinkChord K' D.point, ¬ c.IsPure →
      c.length ∈ Ico L₁ L₂ → c.degree = a.degree + 1 →
        (c.start ∈ unitConormal K' ↔ a.start ∈ unitConormal K) → c = b.carry h hb)
    (hU : ∀ E : LinkDisc K D.point D.acs, E.IsStrip b a → E.IsOver U)
    (hU' : ∀ E : LinkDisc K' D.point D.acs, E.IsStrip (b.carry h hb) (a.carry h ha) → E.IsOver U)
    {N : ℤ} (hN : IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b a N) : IsUnit N := by
  obtain ⟨cap, cocap, hcap, hcocap, h1⟩ := D.exists_operators_carry h h' hJ
  obtain ⟨N', hN'⟩ := exists_isSeifertNormal K'
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN' D.point
  let D' : LinkChoices K' :=
    ⟨D.point, D.acs, hJ, N', coord, hcoord, cap, hcap, cocap, hcocap⟩
  have hp := hJ.notMem
  have hP (E : LinkDisc K D.point D.acs) (hE : E.IsOver U) :
      (E.carry h hE).IsStrip (b.carry h hb) (a.carry h ha) ↔ E.IsStrip b a := by
    simp only [LinkDisc.IsStrip, LinkDisc.carry, LinkChord.carry_inj]
  refine IsWindowTrivial.isUnit (D := D') (b := b.carry h hb) (a := a.carry h ha) (hw D' rfl)
    (ha₀.imp (And.imp (a.isToKnot_carry h hp ha).2 (a.degree_carry h hp ha).trans)
      (And.imp (a.isFromKnot_carry h hp ha).2 (a.degree_carry h hp ha).trans)) haL
    (fun c hc hc' hd hs => hL c hc hc' (hd.trans (congrArg (· + 1) (a.degree_carry h hp ha)))
      (hs.trans (h.mem_unitConormal_iff hp a.start_mem ha.1)))
    (IsSignedCount.carry h h' (fun E hE => hU E hE.1) (fun E hE => hU' E hE.1)
      (fun E hE => and_congr (hP E hE) (by rw [E.dimension_carry h hp hE])) (AddMonoidHom.id ℤ) id 1
      (fun E hE _ σ v hσ _ => ⟨?_, trivial, by simp⟩) hN)
  rw [Pi.one_apply, one_mul]
  exact (E.hasSign_carry h hp hE h1 σ).2 hσ

end LinkChoices

end KnotContact

end
