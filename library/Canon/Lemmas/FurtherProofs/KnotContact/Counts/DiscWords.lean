/-
Discs with other words do not change the number of a word.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordTotal
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Sums

/-!
# The discs that the number of a word sees

The number of a word in a sum over classes of discs depends only on the discs with this word, and
the number of a word and a monomial only on the discs with this word and weight.

## Main results

* `KnotContact.wordTotal_eq_of_forall_iff`: sums with the same discs with a word have the same
  number of it.
* `KnotContact.wordCount_eq_wordTotal`: the same for one monomial.
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)

noncomputable section

namespace KnotContact

open ContactCurves.ConormalDGA

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The discs of a class have the same negative chords. -/
theorem ConeDisc.IsSame.ofFn_negative_eq {D E : ConeDisc K J} (h : D.IsSame E) :
    List.ofFn D.negative = List.ofFn E.negative := by
  obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := h
  rw [List.ofFn_congr hn.symm]
  exact congrArg List.ofFn (funext fun i => (hi i).1.symm)

/-- The part of a disc in a sum, with the sign `s` and the weight `m`. -/
private abbrev ConeDisc.summand (D : ConeDisc K J) (s : ℤˣ) (m : Fin 3 → ℤ) :
    FreeAlgebra Coefficient (ReebChord K) :=
  (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) (s : ℤ) : Coefficient) • lineWord D

variable {N N' : ℝ → Space} {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K N'}
  {cap : ∀ c : ReebChord K, FramedCapping J c} {path : ∀ c : ReebChord K, FramedPath K N c}
  {path' : ∀ c : ReebChord K, FramedPath K N' c} {x y : FreeAlgebra Coefficient (ReebChord K)}
  {w : List (ReebChord K)} {counted counted' : ConeDisc K J → Prop}

/-- Additive functions that see the signs of the same discs agree. -/
private theorem map_eq_of_forall_iff {φ ψ : FreeAlgebra Coefficient (ReebChord K) →+ ℤ}
    {P Q : ConeDisc K J → Prop} (hP : ∀ D E : ConeDisc K J, D.IsSame E → (P D ↔ P E))
    (hQ : ∀ D E : ConeDisc K J, D.IsSame E → (Q D ↔ Q E))
    (hφ : ∀ D s m, D.HasFramedWeight hN path m → P D → φ (D.summand s m) = s)
    (hφ₀ : ∀ D s m, D.HasFramedWeight hN path m → ¬P D → φ (D.summand s m) = 0)
    (hψ : ∀ D s m, Q D → ψ (D.summand s m) = s) (hψ₀ : ∀ D s m, ¬Q D → ψ (D.summand s m) = 0)
    (h : ∀ D, counted D ∧ P D ↔ counted' D ∧ Q D)
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hy : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN' path' m) lineWord y) :
    φ x = ψ y := by
  obtain ⟨_, _, rfl, ⟨n, D, s, m, hD, hinj, hall, rfl⟩, _, E, t, l, hE, -, -, rfl⟩ :=
    hx.exists_add P hP
  obtain ⟨_, _, rfl, ⟨n', D', s', m', hD', hinj', hall', rfl⟩, _, E', t', l', hE', -, -, rfl⟩ :=
    hy.exists_add Q hQ
  simp only [map_add, map_sum, hφ _ _ _ (hD _).2.2 (hD _).1.2, hφ₀ _ _ _ (hE _).2.2 (hE _).1.2,
    hψ _ _ _ (hD' _).1.2, hψ₀ _ _ _ (hE' _).1.2, Finset.sum_const_zero, add_zero]
  exact sum_classes_eq (V := ℤˣ) (counted := fun D => counted D ∧ P D)
    (same := ConeDisc.IsSame) (value := fun D v => D.HasFramedSign cap v) isSame_trans
    (fun h h' => h.eq h') (fun v _ => (v : ℤ)) (fun _ _ => rfl)
    (fun i => ⟨(hD i).1, (hD i).2.1⟩) (fun j => (h _).2 (hD' j).1) hinj hinj'
    (fun E hE => (hall E hE).imp fun _ h => ⟨h.1, h.2.1⟩)
    fun E hE => (hall' E ((h E).1 hE)).imp fun _ h => ⟨h.1, h.2.1⟩

private theorem wordTotal_summand (D : ConeDisc K J) (s : ℤˣ) (m : Fin 3 → ℤ) :
    (List.ofFn D.negative = w → wordTotal w (D.summand s m) = s) ∧
      (¬List.ofFn D.negative = w → wordTotal w (D.summand s m) = 0) := by
  classical
  rw [ConeDisc.summand, lineWord_eq_prod, wordTotal_single_smul]
  exact ⟨fun h => if_pos h.symm, fun h => if_neg (Ne.symm h)⟩

/-- **Only the discs with the word `w`** are seen by the number of this word, which does not depend
on the normal and the framed paths. -/
theorem wordTotal_eq_of_forall_iff
    (h : ∀ D : ConeDisc K J, List.ofFn D.negative = w → (counted D ↔ counted' D))
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hy : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN' path' m) lineWord y) :
    wordTotal w x = wordTotal w y := by
  have hP (D E : ConeDisc K J) (hDE : D.IsSame E) :
      List.ofFn D.negative = w ↔ List.ofFn E.negative = w := by rw [hDE.ofFn_negative_eq]
  exact map_eq_of_forall_iff hP hP (fun D s m _ => (wordTotal_summand D s m).1)
    (fun D s m _ => (wordTotal_summand D s m).2) (fun D s m => (wordTotal_summand D s m).1)
    (fun D s m => (wordTotal_summand D s m).2) (fun D => and_congr_left (h D)) hx hy

/-- The number of the word `w` with the weight `a` sees only the discs with this word and weight. -/
theorem wordCount_eq_wordTotal {a : Fin 3 → ℤ}
    (h : ∀ D : ConeDisc K J, List.ofFn D.negative = w →
      (counted D ∧ D.HasFramedWeight hN path a ↔ counted' D))
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hy : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN' path' m) lineWord y) :
    wordCount w a x = wordTotal w y := by
  classical
  refine map_eq_of_forall_iff (P := fun D => D.HasFramedWeight hN path a ∧ List.ofFn D.negative = w)
    (fun D E hDE => ?_) (fun D E hDE => by rw [hDE.ofFn_negative_eq])
    (fun D s m hm hD => ?_) (fun D s m hm hD => ?_) (fun D s m => (wordTotal_summand D s m).1)
    (fun D s m => (wordTotal_summand D s m).2)
    (fun D => by rw [← and_assoc]; exact and_congr_left (h D)) hx hy
  · rw [hDE.ofFn_negative_eq]
    exact and_congr_left fun _ =>
      ⟨hasFramedWeight_of_isSame hDE, hasFramedWeight_of_isSame (isSame_symm hDE)⟩
  · rw [ConeDisc.summand, lineWord_eq_prod, wordCount_single_smul,
      if_pos ⟨hD.2.symm, hasFramedWeight_eq _ hD.1 hm⟩]
  · rw [ConeDisc.summand, lineWord_eq_prod, wordCount_single_smul,
      if_neg fun h : w = List.ofFn D.negative ∧ a = m => hD ⟨h.2 ▸ hm, h.1.symm⟩]

end KnotContact

end
