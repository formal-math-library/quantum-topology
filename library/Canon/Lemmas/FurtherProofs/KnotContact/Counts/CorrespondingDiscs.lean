/-
Discs of two knots that correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscWords

/-!
# Corresponding discs

If the discs of a chord of one knot correspond to those of a chord of another knot, with their
letters and signs, then the numbers of discs with corresponding words are equal.

## Main results

* `KnotContact.wordTotal_eq_of_discs`
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)

noncomputable section

namespace KnotContact

open ContactCurves.ConormalDGA

variable {K K' : SpaceKnot} {J J' : Phase → Phase →L[ℝ] Phase} {N N' : ℝ → Space}
  {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
  {cap : ∀ c : ReebChord K, FramedCapping J c} {cap' : ∀ c : ReebChord K', FramedCapping J' c}
  {path : ∀ c : ReebChord K, FramedPath K N c} {path' : ∀ c : ReebChord K', FramedPath K' N' c}
  {counted : ConeDisc K J → Prop} {counted' : ConeDisc K' J' → Prop}
  {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')}
  {w : List (ReebChord K)} {w' : List (ReebChord K')}

/-- **Corresponding discs are counted alike.** -/
theorem wordTotal_eq_of_discs {R : ReebChord K → ReebChord K' → Prop} (hR : Relator.BiUnique R)
    (hw : List.Forall₂ R w w') (f : ∀ D, counted D → ConeDisc K' J')
    (hletters : ∀ D hD, ∃ e : (f D hD).arity = D.arity,
      ∀ i, R (D.negative (i.cast e)) ((f D hD).negative i))
    (hsign : ∀ D hD s, (f D hD).HasFramedSign cap' s ↔ D.HasFramedSign cap s)
    (hsame : ∀ D hD E hE, (f D hD).IsSame (f E hE) ↔ D.IsSame E)
    (hf : ∀ D hD, counted' (f D hD)) (hsurj : ∀ E, counted' E → ∃ D hD, f D hD = E)
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN' path' m) lineWord x') :
    wordTotal w x = wordTotal w' x' := by
  classical
  obtain ⟨n, D, s, m, hD, hinj, hall, rfl⟩ := hx
  obtain ⟨n', D', s', m', hD', hinj', hall', rfl⟩ := hx'
  have hletters' (D) (hD : counted D) :
      w = List.ofFn D.negative ↔ w' = List.ofFn (f D hD).negative := by
    obtain ⟨e, he⟩ := hletters D hD
    have h : List.Forall₂ R (List.ofFn D.negative) (List.ofFn (f D hD).negative) := by
      refine List.forall₂_iff_get.2 ⟨by simp [e], fun i _ h₂ => ?_⟩
      rw [List.get_ofFn, List.get_ofFn]
      exact he (Fin.cast _ ⟨i, h₂⟩)
    exact ⟨fun e => hR.forall₂.2 hw (e ▸ h), fun e => hR.forall₂.1 hw (e ▸ h)⟩
  simp only [map_sum, lineWord_eq_prod, wordTotal_single_smul]
  simp only [hletters' _ (hD _).1]
  refine sum_classes_eq (V := ℤˣ) (counted := counted') (same := ConeDisc.IsSame)
    (value := fun D v => D.HasFramedSign cap' v) isSame_trans (fun h h' => h.eq h')
    (fun v D => if w' = List.ofFn D.negative then (v : ℤ) else 0)
    (fun v h => by rw [h.ofFn_negative_eq])
    (D := fun i => f (D i) (hD i).1) (D' := D') (v := s) (v' := s')
    (fun i => ⟨hf _ _, (hsign _ _ _).2 (hD i).2.1⟩) (fun j => (hD' j).1)
    (fun i j hij => hinj i j ((hsame _ _ _ _).1 hij)) hinj' (fun E hE => ?_)
    fun E hE => (hall' E hE).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨E, hE', rfl⟩ := hsurj E hE
  obtain ⟨i, hi, h1, -⟩ := hall E hE'
  exact ⟨i, (hsame _ _ _ _).2 hi, (hsign _ _ _).2 h1⟩

end KnotContact

end
