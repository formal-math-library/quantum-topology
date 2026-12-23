import Canon.Lemmas.Links2.Proofs.TemperleyLieb.CloseRight
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Monoidal
import Canon.Lemmas.TemperleyLieb.LastStrandClosure

/-!
# The closure of a stable tangle

At a loop value that is not zero a stable tangle of the proofs is closed to a morphism from no
points: all strands that it has in common on the right are closed, each for one loop value.

## Main results

* `homEquiv_stableClose`: for a morphism from `n` to `N + n` this is the official conditional
  expectation over `n` strands.
* `stableClose_eq_markovTrace_smul`: for an endomorphism of `n` points it is the official Markov
  trace, divided by the trace of the identity.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

variable {K : Type u} [Field K] {δ : K}

/-- **Closing a stable tangle.** The closure of the stable tangle of a morphism from `n` to `N + n`
is the official conditional expectation of the morphism over all `n` strands. -/
theorem homEquiv_stableClose (hδ : δ ≠ 0) {N n : ℕ} (g : TLCat.of δ n ⟶ TLCat.of δ (N + n)) :
    homEquiv δ 0 N (TL.stableClose hδ N (TL.stableOf g)) =
      Published2.TemperleyLieb.expectation (Units.mk0 δ hδ) 0 N n
        (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) (zero_add n)) ≫
          homEquiv δ n (N + n) g) := by
  rw [TL.stableClose, TL.stableLift_stableOf, TL.closeAt, dif_pos rfl, LinearMap.comp_apply,
    TL.castHom_rfl, homEquiv_closeRight hδ]

/-- The Markov trace of the partial trace over all strands. -/
private theorem markovTrace_partialTrace {R : Type u} [CommRing R] (δ : R) (m n : ℕ)
    (x : TemperleyLiebB.TLCat.obj R δ (m + n) ⟶ TemperleyLiebB.TLCat.obj R δ (m + n)) :
    TemperleyLiebB.markovTrace R δ m (Published2.TemperleyLieb.partialTrace δ m m n x) =
      TemperleyLiebB.markovTrace R δ (m + n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : TemperleyLiebB.Diagram.arcUp = TemperleyLiebB.Diagram.cup := Subtype.ext (by decide)
    have h2 : TemperleyLiebB.Diagram.arcDown = TemperleyLiebB.Diagram.cap :=
      Subtype.ext (by decide)
    have h := TemperleyLiebB.compose_id_tensor_cup_cap (n := m + n) δ x
    rw [← h1, ← h2] at h
    refine (ih (Published2.TemperleyLieb.partialTrace δ (m + n) (m + n) 1 x)).trans ?_
    exact (congrArg (TemperleyLiebB.markovTrace R δ (m + n)) h).trans
      (TemperleyLiebB.markovTrace_ptrace δ x)

/-- The trace of a morphism between two names of the same number of points. -/
private theorem markovTrace_eqToHom_comp {a b : ℕ} (h : a = b)
    (x : TemperleyLiebB.TLCat.obj K δ b ⟶ TemperleyLiebB.TLCat.obj K δ a) :
    TemperleyLiebB.markovTrace K δ a
        (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) h) ≫ x) =
      TemperleyLiebB.markovTrace K δ b
        (x ≫ eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) h)) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An endomorphism of no points is its trace. -/
private theorem eq_closureTrace_smul_id (y : TLCat.of δ 0 ⟶ TLCat.of δ 0) :
    y = TL.closureTrace y • 𝟙 (TLCat.of δ 0) := by
  induction y using TL.hom_induction with
  | h0 => simp
  | hadd f g hf hg =>
    rw [map_add, add_smul, ← hf, ← hg]
  | hsingle D a =>
    have hD : D = PlanarMatching.id 0 :=
      (matchingEquiv 0 0).injective (Subtype.ext (funext isEmptyElim))
    have h : TL.diagram δ D = 𝟙 (TLCat.of δ 0) := by
      rw [hD]
      rfl
    rw [h, map_smul, TL.closureTrace_id, pow_zero, smul_eq_mul, mul_one]

/-- **The trace of a stable tangle.** The closure to no points of the stable tangle of an
endomorphism of `n` points is its official Markov trace divided by `δ ^ n`. -/
theorem stableClose_eq_markovTrace_smul (hδ : δ ≠ 0) {n : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ n) :
    TL.stableClose hδ 0 (TL.stableOf f) =
      (TemperleyLiebB.markovTrace K δ n (homEquiv δ n n f) / δ ^ n) • 𝟙 (TLCat.of δ 0) := by
  have hn : n = 0 + n := (zero_add n).symm
  have h1 (x : TLCat.of δ 0 ⟶ TLCat.of δ 0) : TL.closureTrace x =
      TemperleyLiebB.markovTrace K δ 0 (homEquiv δ 0 0 x) := closureTrace_eq x
  have h2 : ∀ {m : ℕ} (h : n = m), homEquiv δ n m (TL.castHom rfl h f) ≫
      eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) h.symm) = homEquiv δ n n f := by
    rintro _ rfl
    rw [TL.castHom_rfl, eqToHom_refl, Category.comp_id]
  have h3 := markovTrace_partialTrace δ 0 n
    (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) (zero_add n)) ≫
      homEquiv δ n (0 + n) (TL.castHom rfl hn f))
  rw [markovTrace_eqToHom_comp (zero_add n), h2 hn] at h3
  rw [eq_closureTrace_smul_id (TL.stableClose hδ 0 (TL.stableOf f)), h1,
    ← TL.stableOf_castHom rfl hn f, homEquiv_stableClose]
  refine congrArg (· • 𝟙 (TLCat.of δ 0)) ?_
  refine (map_smul (TemperleyLiebB.markovTrace K δ 0) (δ⁻¹ ^ n) _).trans ?_
  refine (congrArg (δ⁻¹ ^ n • ·) h3).trans ?_
  rw [smul_eq_mul, inv_pow, div_eq_inv_mul]

end Published2.Links.TemperleyLieb
