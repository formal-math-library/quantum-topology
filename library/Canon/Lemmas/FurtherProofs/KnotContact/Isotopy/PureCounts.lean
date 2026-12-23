/-
The counts of pure chords in enhanced data.
-/
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordTotal
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.WordLetters
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Sums

/-!
# The counts of pure chords in enhanced data

The discs that the differential of a pure chord counts in enhanced data are discs of the conormal
torus.  So without the classes of the torus this differential has the numbers of the words in a
differential of the Legendrian algebra.

## Main definition

* `KnotContact.forgetClasses`: the words without the classes of the torus.

## Main results

* `KnotContact.LinkChoices.exists_wordTotal_eq`: the numbers of the words.
* `KnotContact.LinkChoices.exists_disc_of_coeff_ne_zero`: the discs with a word.
-/

open ComplementaryLemmas (lineWord)
open ContactCurves.ConormalDGA

noncomputable section

namespace KnotContact

/-- An element of the free algebra without the classes of the torus in its words. -/
def forgetClasses {A : Type} : ChordAlgebra A →+* MonoidAlgebra ℤ (FreeMonoid A) :=
  MonoidAlgebra.mapDomainRingHom ℤ Monoid.Coprod.snd

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The capping operators of a pure chord are those of the torus. -/
theorem IsCapping.exists_toEndOperator_eq (hp : ∀ s, K 0 s ≠ p) {c : ReebChord K}
    {E : EndOperator} (h : IsCapping J (c.toLinkChord p) E) :
    ∃ C : FramedCapping J c, C.toEndOperator = E := by
  obtain ⟨F, B, k, f⟩ := E
  obtain ⟨h1, ⟨h2, R, -, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h
  obtain rfl : k = c.degree + 2 := h1.trans (congrArg (· + 2) c.degree_toLinkChord)
  have h (x : Phase) (hx : x ∈ unitConormal K) : linkCondition K p J x = coneCondition K J x := by
    obtain ⟨s, hs, -⟩ := hx
    exact congrArg _ (if_neg fun h => hp s (hs.trans h))
  exact ⟨FurtherNotions.ConormalCaps.framedCapping F B f h6 h7 h8 h2
    ⟨R, fun s hs => (h3 s hs).trans (h _ c.start_mem),
      fun s hs => (h4 s hs).trans (h _ c.finish_mem), h5⟩ h9, rfl⟩

/-- A disc with pure chords is a disc of the torus. -/
theorem LinkDisc.exists_toLinkDisc_eq (hp : ∀ s, K 0 s ≠ p) {E : LinkDisc K p J}
    (hE : E.IsDifferentialShape) (ht : E.top.IsPure) (hc : ∀ i, (E.chord i).IsPure) :
    ∃ D : ConeDisc K J, D.toLinkDisc p = E := by
  obtain ⟨k, x, hx, σ, u, top, chord, h0, h1, h2, h3, h4, h5, h6, h7⟩ := E
  obtain rfl : σ = fun _ => false := funext hE
  obtain ⟨top, rfl⟩ : ∃ a : ReebChord K, a.toLinkChord p = top := ⟨top.toReebChord ht, rfl⟩
  obtain ⟨chord, rfl⟩ : ∃ a : Fin k → ReebChord K, (fun i => (a i).toLinkChord p) = chord :=
    ⟨fun i => (chord i).toReebChord (hc i), rfl⟩
  exact ⟨torusDisc (W := fun _ _ _ => True) (cap := fun _ => ⟨0, 0, 0, Fin.elim0⟩) hp
    ⟨⟨k, x, hx, _, u, _, _, h0, h1, h2, h3, h4, h5, h6, h7⟩, (top, chord), rfl,
      fun _ => ⟨rfl, rfl⟩⟩, rfl⟩

/-- A disc of the torus is rigid when it has dimension one. -/
theorem ConeDisc.dimension_toLinkDisc (E : ConeDisc K J) :
    (E.toLinkDisc p).dimension = 1 ↔ E.IsRigid := by
  have h1 : (E.toLinkDisc p).dimension =
      (E.positive.degree : ℤ) - ∑ i, ((E.negative i).degree : ℤ) := by
    rw [LinkDisc.dimension, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [ConeDisc.toLinkDisc, ReebChord.degree_toLinkChord]
    rfl
  rw [h1, sub_eq_iff_eq_add', ← Nat.cast_sum, ConeDisc.IsRigid]
  norm_cast

namespace LinkChoices

variable {D : LinkChoices K}

/-- The signs of discs of the torus. -/
theorem hasSign_of_toLinkDisc {cap : ∀ c : ReebChord K, FramedCapping D.acs c}
    (hcap : ∀ c, (cap c).toEndOperator = D.cap (c.toLinkChord D.point))
    {E : ConeDisc K D.acs} {σ : ℤˣ}
    (h : (E.toLinkDisc D.point).HasSign D.cap (insertedCocap D.cap D.cocap) σ) :
    E.HasFramedSign cap σ := by
  have h1 := ((E.toLinkDisc D.point).hasSign_iff _ _ _).1 h |>.2
  refine (hasSign_torusDisc (W := fun _ _ _ => True) D.isRegular.notMem (linkDisc E) σ).2 ?_
  change (linkTarget K D.point D.acs).HasSign _ _ _ _ (cap E.positive).toEndOperator
    (fun i => (cap (E.negative i)).toEndOperator) σ
  simp only [hcap]
  exact h1

variable (hD : D.HasFiniteCounts)

/-- The words of the differential are those of discs. -/
theorem exists_disc_of_coeff_ne_zero {c : PureChord K D.point 1}
    {w : ChordWord (PureChord K D.point 0)} (h : (dA hD c).coeff w ≠ 0) :
    ∃ E : LinkDisc K D.point D.acs,
      IsDifferentialDisc c.1 E ∧ HasPureWord D.normal D.coord E w := by
  obtain ⟨k, E, σ, v, h1, -, -, h2⟩ := (hD.count_dA c).exists.choose_spec
  rw [dA, h2, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain rfl : v i = w := by
    by_contra h3
    simp [wordElement, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, h3] at hi
  exact ⟨E i, (h1 i).1, (h1 i).2.2⟩

/-- **The differential of pure chords without the classes of the torus** has the numbers of the
words in a differential of the Legendrian algebra. -/
theorem exists_wordTotal_eq : ∃ d, IsFramedDifferential K D.acs d ∧
    ∀ (c : PureChord K D.point 1) (w : List (PureChord K D.point 0)),
      (forgetClasses (dA hD c)).coeff (.ofList w) =
        wordTotal (w.map fun a => a.1.toReebChord a.2.1) (d (c.1.toReebChord c.2.1)) := by
  classical
  have hp := D.isRegular.notMem
  obtain ⟨R, hR⟩ := D.isSeifertNormal.exists_isTorusFrame
  let S : LinkCoordinates K D.point := ⟨D.normal, D.isSeifertNormal, R, hR, hp⟩
  choose cap hcap using fun c : ReebChord K =>
    (D.isCapping (c.toLinkChord D.point)).exists_toEndOperator_eq hp
  let path (c : ReebChord K) : FramedPath K D.normal c :=
    (hR.nonempty_framedPath D.isSeifertNormal c).some
  have hJ := D.isRegular.isRegularStructure
  obtain ⟨C⟩ := (isGeneric_torusData (S := S) (path := path) (cap := cap) hJ
    D.isRegular.nondegenerate.hasMorseLinkChords).nonempty_count
  have hsum := isSumOverClasses_conormalValue (torusCount C) fun _ _ hD hDE _ hσ =>
    hσ.of_isSame hJ hD hDE
  refine ⟨conormalValue (torusCount C), ⟨hJ, D.normal, D.isSeifertNormal, cap, path, hsum⟩,
    fun c w => ?_⟩
  obtain ⟨k', F', s', m', h1', h2', h3', h4'⟩ := hsum (c.1.toReebChord c.2.1)
  obtain ⟨k, E, s, v, h1, h2, h3, h4⟩ := (hD.count_dA c).exists.choose_spec
  choose β b hb hv using fun i => (h1 i).2.2
  have hchord (i l) : (E i).chord l = b i l := by simpa using ((hb i).2.1 l).2
  choose F hF using fun i => LinkDisc.exists_toLinkDisc_eq hp (h1 i).1.1 ((h1 i).1.2.1 ▸ c.2.1)
    fun l => hchord i l ▸ (b i l).2.1
  have hword (E : ConeDisc K D.acs) :
      lineWord E = ((List.ofFn E.negative).map (FreeAlgebra.ι Coefficient)).prod := by
    rw [lineWord, List.map_ofFn]
    rfl
  have hsame {E E' : ConeDisc K D.acs} (h : E.IsSame E') :
      List.ofFn E.negative = List.ofFn E'.negative := by
    obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := h
    rw [List.ofFn_congr hn.symm]
    exact congrArg List.ofFn (funext fun i => (hi i).1.symm)
  have hletters (i) : List.ofFn (b i) = w ↔
      w.map (fun a => a.1.toReebChord a.2.1) = List.ofFn (F i).negative := by
    have h5 : (List.ofFn (F i).negative).map (ReebChord.toLinkChord D.point) =
        (List.ofFn (b i)).map Subtype.val := by
      rw [List.map_ofFn, List.map_ofFn]
      exact (congrArg (fun E => List.ofFn E.chord) (hF i)).trans
        (congrArg List.ofFn (funext (hchord i)))
    rw [← (List.map_injective_iff.2 (ReebChord.toLinkChord_injective (p := D.point))).eq_iff, h5,
      List.map_map, eq_comm]
    exact (List.map_injective_iff.2 Subtype.val_injective).eq_iff.symm
  rw [dA, h4, h4', map_sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [hword, wordTotal_single_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_classes_eq (V := ℤˣ)
    (counted := fun E : ConeDisc K D.acs => E.positive = c.1.toReebChord c.2.1 ∧ E.IsRigid)
    (same := ConeDisc.IsSame) (value := fun E v => E.HasFramedSign cap v) isSame_trans
    (fun h h' => ConeDisc.HasFramedSign.eq h h')
    (fun v E => if w.map (fun a => a.1.toReebChord a.2.1) = List.ofFn E.negative then (v : ℤ)
      else 0)
    (fun v h => by rw [hsame h]) (D := F) (D' := F') (v := s) (v' := s') (fun i => ⟨?_, ?_⟩)
    (fun j => (h1' j).1) (fun i j hij => h2 i j ?_) h2' (fun E hE => ?_)
    fun E hE => (h3' E hE).imp fun _ h => ⟨h.1, h.2.1⟩)
  · simp only [← hletters]
    rw [map_zsmul, MonoidAlgebra.coeff_smul_apply, hv, wordElement, MonoidAlgebra.of_apply,
      forgetClasses, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, snd_alternatingWord, prod_ofFn_of,
      FreeMonoid.ofList.apply_eq_iff_eq]
    simp
  · exact ⟨ReebChord.toLinkChord_injective ((congrArg LinkDisc.top (hF i)).trans (h1 i).1.2.1),
      (F i).dimension_toLinkDisc.1 (hF i ▸ (h1 i).1.2.2)⟩
  · exact hasSign_of_toLinkDisc hcap (hF i ▸ (h1 i).2.1)
  · rw [← hF i, ← hF j]
    exact ConeDisc.isSame_toLinkDisc.2 hij
  · obtain ⟨i, h5, h6, -⟩ := h3 (E.toLinkDisc D.point) ⟨fun _ => rfl,
      congrArg (ReebChord.toLinkChord D.point) hE.1, E.dimension_toLinkDisc.2 hE.2⟩
    exact ⟨i, ConeDisc.isSame_toLinkDisc.1 (hF i ▸ h5), hasSign_of_toLinkDisc hcap h6⟩

end LinkChoices

end KnotContact

end
