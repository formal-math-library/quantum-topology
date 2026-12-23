import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.LoopPermutations
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Fibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Maps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootMarks

/-!
# Marked pairs of graded submanifolds

The values of a point of the fibre over the symmetric points at the roots are a mark for the regular
pairs of two graded submanifolds.  Two pairs of submanifolds may have regular pairs that are
connected when the values are moved by a function.

## Main definitions

* `SeidelSmith.GradedSubmanifold.IsRegular`: regular pairs of two graded submanifolds.
* `SeidelSmith.SameMarked`: regular pairs are connected, the values are moved.

## Main results

* `SeidelSmith.SameMarked.trans`
* `SeidelSmith.sameMarked_of_carries`: a braid moves both submanifolds and permutes the values.
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

variable {n n' n'' : ℕ}

/-- The symmetric points are different. -/
theorem injective_symmetricPoints (n : ℕ) : Injective fun k => (symmetricPoints n k : ℂ) :=
  Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective

/-- The marked pair `P` is a regular pair of `A` and `B`, with the mark `v`. -/
abbrev GradedSubmanifold.IsRegular {T : Type} (A B : GradedSubmanifold n) (v : Slice n → T)
    (P : MarkedPair T) : Prop :=
  IsPairOf n (fibreVolume n) (fibre n fun k => (symmetricPoints n k : ℂ)) A.carrier A.grading
    B.carrier B.grading v P

/-- Regular pairs exist. -/
theorem GradedSubmanifold.exists_isRegular {T : Type} (hn : 1 ≤ n) (A B : GradedSubmanifold n)
    (v : Slice n → T) : ∃ P, A.IsRegular B v P :=
  exists_isPairOf_fibre hn (injective_symmetricPoints n) A.isExactPath A.isGrading A.isSpherePower
    B.isExactPath B.isGrading B.isSpherePower v

/-- Regular pairs of `A'` and `B'` with the values at the roots as marks are connected to those of
`A` and `B` with the values moved by `f`, and the degrees of the first ones are moved by `s`. -/
def SameMarked (A B : GradedSubmanifold n) (A' B' : GradedSubmanifold n')
    (f : (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) → Fin (2 * n') → Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℤ) : Prop :=
  ∀ P P', A.IsRegular B (fun q => f (rootValue (fun k => (symmetricPoints n k : ℂ)) q)) P →
    A'.IsRegular B' (rootValue fun k => (symmetricPoints n' k : ℂ)) P' →
      P'.IsSame (singularTuples (2 * n')) P s

variable {A B : GradedSubmanifold n} {A' B' : GradedSubmanifold n'}
  {A'' B'' : GradedSubmanifold n''}
  {f : (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) → Fin (2 * n') → Matrix (Fin 2) (Fin 2) ℂ}
  {g : (Fin (2 * n') → Matrix (Fin 2) (Fin 2) ℂ) → Fin (2 * n'') → Matrix (Fin 2) (Fin 2) ℂ}
  {s t : ℤ}

theorem SameMarked.trans (hn : 1 ≤ n') (h : SameMarked A B A' B' f s)
    (h' : SameMarked A' B' A'' B'' g t) (hg : ContDiff ℝ ∞ g)
    (hS : MapsTo g (singularTuples _) (singularTuples _)) :
    SameMarked A B A'' B'' (g ∘ f) (s + t) := by
  intro P P'' hP hP''
  obtain ⟨P₀, hP₀, rfl⟩ := hP.exists_map (f := g) (v := fun q =>
    f (rootValue (fun k => (symmetricPoints n k : ℂ)) q))
  obtain ⟨P', hP'⟩ := A'.exists_isRegular hn B' (rootValue fun k => (symmetricPoints n' k : ℂ))
  exact (h' _ _ (hP'.map g) hP'').trans ((h _ _ hP₀ hP').map hg hS)

theorem mapsTo_comp_perm {m : ℕ} (e : Equiv.Perm (Fin m)) :
    MapsTo (fun v : Fin m → Matrix (Fin 2) (Fin 2) ℂ => v ∘ e) (singularTuples m)
      (singularTuples m) := fun _ hv k => hv (e k)

theorem contDiff_comp_perm {m : ℕ} (e : Equiv.Perm (Fin m)) :
    ContDiff ℝ ∞ fun v : Fin m → Matrix (Fin 2) (Fin 2) ℂ => v ∘ e :=
  contDiff_pi.2 fun k => contDiff_apply ℝ _ (e k)

/-- The inverse of a permutation of the values. -/
theorem SameMarked.symm {A B A' B' : GradedSubmanifold n} {e : Equiv.Perm (Fin (2 * n))}
    (h : SameMarked A B A' B' (fun v => v ∘ e) s) :
    SameMarked A' B' A B (fun v => v ∘ e.symm) (-s) := by
  intro P P' hP hP'
  obtain ⟨P₀, hP₀, rfl⟩ := hP.exists_map (f := fun v => v ∘ e.symm)
  have h1 := (h _ _ (hP'.map fun v => v ∘ e) hP₀).map (contDiff_comp_perm e.symm)
    (mapsTo_comp_perm e.symm)
  have h2 : ((P'.map fun v => v ∘ e).map fun v => v ∘ e.symm) = P' :=
    (congrArg P'.map (funext fun v => funext fun k => congrArg v (e.apply_symm_apply k)) :
      P'.map (fun v => (v ∘ e) ∘ e.symm) = P'.map id)
  exact (h2 ▸ h1).symm

/-- The values for the points in another order. -/
theorem rootValue_comp_perm (c : Fin (2 * n) → ℂ) (e : Equiv.Perm (Fin (2 * n))) (Q : Slice n) :
    rootValue (c ∘ e) Q = rootValue c Q ∘ e := by
  funext k
  simp only [rootValue, centred, comp_apply, Equiv.sum_comp e c]

/-- **A braid** moves both submanifolds and permutes the values. -/
theorem sameMarked_of_carries (hn : 1 ≤ n) {β : BraidGroup (2 * n)}
    {A B A' B' : GradedSubmanifold n} (h : Carries β A A') (h' : Carries β B B') :
    SameMarked A B A' B' (fun v => v ∘ (BraidGroup.toPerm _ β).symm) 0 := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨γ, hγ, hγ1⟩ := exists_isBraidLoop_toPerm ht (sum_symmetricPoints n) β
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  obtain ⟨p, hp, h⟩ := h.exists_hasBraid (isConfigurationOf_real ht)
  obtain ⟨p', hp', h'⟩ := h'.exists_hasBraid (isConfigurationOf_real ht)
  intro P P' hP hP'
  have h1 := fibre_eq_of_range_eq (hγ.1.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1
    (injective_symmetricPoints n) hγ.1.2.2.1.symm
  have key : P.IsSame (singularTuples _) P' 0 := by
    refine IsPairOf.isSame_fibre
      (v := fun p => rootValue (γ p.1) p.2 ∘ (BraidGroup.toPerm _ β).symm) hn hγ.1.1
      (fun r hr => (hγ.1.2.2.2 r hr).1)
      (h.areJoined hn hγ.1.1 hq (hp.homotopic ht hγ hq).symm)
      (h'.areJoined hn hγ.1.1 hq (hp'.homotopic ht hγ hq).symm)
      ((contDiff_comp_perm _).comp ((hγ.1.1.comp contDiff_fst).rootValue contDiff_snd))
      (fun r hr y hy => mapsTo_comp_perm _ (rootValue_mem (hγ.1.2.2.2 r hr).1 hy)) ?_ ?_
    · simp only [hγ.1.2.1]
      exact hP
    · have h2 : ∀ y, rootValue (γ 1) y ∘ (BraidGroup.toPerm _ β).symm =
          rootValue (fun k => (symmetricPoints n k : ℂ)) y := fun y => by
        rw [hγ1]
        refine (congrArg (· ∘ _) (rootValue_comp_perm (fun k => (symmetricPoints n k : ℂ))
          (BraidGroup.toPerm _ β) y)).trans ?_
        rw [comp_assoc, Equiv.self_comp_symm, comp_id]
      simp only [h2]
      rw [← h1]
      exact hP'
  exact neg_zero (G := ℤ) ▸ key.symm

end SeidelSmith
