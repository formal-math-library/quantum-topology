/-
Pairs of subsets with the same cohomology for all systems of orientations.
-/
import Canon.Lemmas.Algebra.MutualEmbedding
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Coefficients

/-!
# Cohomology with signs for all systems of orientations

Two pairs of subsets have the same cohomology with signs if they have systems of orientations, the
differentials have square zero for all of these, and all of them have the same cohomology.

## Main definitions and results

* `SeidelSmith.SameSignedCohomology`: the cohomology with signs is the same.
* `SeidelSmith.SignedInjection`: the cohomology with signs of one pair embeds in that of another.
* `SeidelSmith.SignedInjection.sameSignedCohomology`: two embeddings are enough.
-/

open Set HeegaardFloer Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d d' d'' : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d'' → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d'' → ℂ) ∞ X'']

/-- The subsets `Tα`, `Tβ` of `X` and the subsets `Tα'`, `Tβ'` of `X'` have the same cohomology with
signs, for all systems of orientations, with degrees moved by `c`. -/
structure SameSignedCohomology (R : Type*) [CommRing R] (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Tα Tβ : Set X) (deg : X → ℤ) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X') (Tα' Tβ' : Set X')
    (deg' : X' → ℤ) (c : ℤ) : Prop where
  nonempty_fst : Nonempty (CoherentOrientation {J} Tα Tβ)
  nonempty_snd : Nonempty (CoherentOrientation {J'} Tα' Tβ')
  comp_self_fst : ∀ o : CoherentOrientation {J} Tα Tβ,
    signedDifferential R o J ∘ₗ signedDifferential R o J = 0
  comp_self_snd : ∀ o : CoherentOrientation {J'} Tα' Tβ',
    signedDifferential R o J' ∘ₗ signedDifferential R o J' = 0
  nonempty_equiv : ∀ (o : CoherentOrientation {J} Tα Tβ) (o' : CoherentOrientation {J'} Tα' Tβ')
    (k : ℤ), Nonempty (SignedCohomology R o J deg (k + c) ≃ₗ[R] SignedCohomology R o' J' deg' k)

namespace SameSignedCohomology

variable {R : Type*} [CommRing R] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {deg : X → ℤ} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {Tα' Tβ' : Set X'} {deg' : X' → ℤ}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin d'' → ℂ) X''} {Tα'' Tβ'' : Set X''} {deg'' : X'' → ℤ} {c c' : ℤ}

theorem symm (h : SameSignedCohomology R J Tα Tβ deg J' Tα' Tβ' deg' c) :
    SameSignedCohomology R J' Tα' Tβ' deg' J Tα Tβ deg (-c) :=
  ⟨h.nonempty_snd, h.nonempty_fst, h.comp_self_snd, h.comp_self_fst, fun o o' k => by
    obtain ⟨e⟩ := h.nonempty_equiv o' o (k + -c)
    rw [neg_add_cancel_right] at e
    exact ⟨e.symm⟩⟩

theorem trans (h : SameSignedCohomology R J Tα Tβ deg J' Tα' Tβ' deg' c)
    (h' : SameSignedCohomology R J' Tα' Tβ' deg' J'' Tα'' Tβ'' deg'' c') :
    SameSignedCohomology R J Tα Tβ deg J'' Tα'' Tβ'' deg'' (c' + c) :=
  ⟨h.nonempty_fst, h'.nonempty_snd, h.comp_self_fst, h'.comp_self_snd, fun o o'' k => by
    obtain ⟨o'⟩ := h.nonempty_snd
    obtain ⟨e⟩ := h.nonempty_equiv o o' (k + c')
    rw [add_assoc] at e
    exact (h'.nonempty_equiv o' o'' k).map e.trans⟩

/-- Only the degrees of the common points matter. -/
theorem congr (h : SameSignedCohomology R J Tα Tβ deg J' Tα' Tβ' deg' c) {deg₁ : X → ℤ}
    (hd : ∀ x ∈ Tα ∩ Tβ, deg₁ x = deg x) :
    SameSignedCohomology R J Tα Tβ deg₁ J' Tα' Tβ' deg' c := by
  have hs : (fun i => Finsupp.supported R R {x : ↥(Tα ∩ Tβ) | deg₁ x.1 = i}) =
      fun i => Finsupp.supported R R {x : ↥(Tα ∩ Tβ) | deg x.1 = i} := funext fun i =>
    congrArg _ (Set.ext fun x => by rw [mem_ofPred, mem_ofPred, hd x x.2])
  refine ⟨h.nonempty_fst, h.nonempty_snd, h.comp_self_fst, h.comp_self_snd, fun o o' k => ?_⟩
  unfold SignedCohomology
  rw [hs]
  exact h.nonempty_equiv o o' k

end SameSignedCohomology

/-- There are systems of orientations for `Tα`, `Tβ`, all with differentials of square zero, and for
all of them the cohomology embeds in that of `Tα'`, `Tβ'`. -/
def SignedInjection (R : Type*) [CommRing R] (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Tα Tβ : Set X) (deg : X → ℤ) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X') (Tα' Tβ' : Set X')
    (deg' : X' → ℤ) : Prop :=
  Nonempty (CoherentOrientation {J} Tα Tβ) ∧ ∀ o : CoherentOrientation {J} Tα Tβ,
    signedDifferential R o J ∘ₗ signedDifferential R o J = 0 ∧
      ∀ (o' : CoherentOrientation {J'} Tα' Tβ') (k : ℤ),
        ∃ f : SignedCohomology R o J deg k →ₗ[R] SignedCohomology R o' J' deg' k, Injective f

/-- **Two embeddings over the integers** give equal cohomology over every ring. -/
theorem SignedInjection.sameSignedCohomology {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Tα Tβ : Set X} {deg : X → ℤ} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {Tα' Tβ' : Set X'}
    {deg' : X' → ℤ} (h : SignedInjection ℤ J Tα Tβ deg J' Tα' Tβ' deg')
    (h' : SignedInjection ℤ J' Tα' Tβ' deg' J Tα Tβ deg) (hd : LowersDegree J Tα Tβ deg)
    (hd' : LowersDegree J' Tα' Tβ' deg') (R : Type*) [CommRing R] :
    SameSignedCohomology R J Tα Tβ deg J' Tα' Tβ' deg' 0 :=
  ⟨h.1, h'.1, fun o => hd.comp_self (h.2 o).1 R, fun o => hd'.comp_self (h'.2 o).1 R,
    fun o o' k => by
      rw [add_zero]
      refine hd.nonempty_signedCohomology_equiv hd' (h.2 o).1 (h'.2 o').1 (fun i => ?_) R k
      obtain ⟨f, hf⟩ := (h.2 o).2 o' i
      obtain ⟨f', hf'⟩ := (h'.2 o').2 o i
      have := hd.finite_signedCohomology o i
      have := hd'.finite_signedCohomology o' i
      exact FurtherNotions.nonempty_linearEquiv_of_embeddings hf hf'⟩

end SeidelSmith
