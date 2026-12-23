/-
Signed counts of discs on pointed diagrams up to the bound of the multiplicities.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.LevelEquivalence
import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels

/-!
# Signed counts on pointed diagrams

On a set of generators with a bound on the multiplicities the signed counts of the discs of a
regular path vanish below zero and beyond the bound, so counts that agree in between give
isomorphic homology over the integers in every flavour (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §4.1 and Lemma 4.14).

## Main results

* `HeegaardFloer.SignedStages.nonempty_levelHomology_equiv_of_tamedCount_eq`: counts that agree up
  to the bound give isomorphic homology.
-/

open scoped Manifold ContDiff Polynomial
open Set Function FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels

noncomputable section

namespace HeegaardFloer.SignedStages

variable {D D' : PointedDiagram} {A : AnalyticData D} {J : PlusPath D} {S : Set D.Generator}
  {N : ℕ}

/-- Signed counts vanish in negative multiplicities. -/
theorem tamedCount_of_neg (õ : TamedOrientations D) (hJ : IsPlusRegular A J) (m : Fin D.k)
    (x y : S) {n : ℤ} (hn : n < 0) : tamedCount õ m J S x y n = 0 :=
  DiscLevels.weightCount_of_neg (fun _ _ t n hn => by
    obtain ⟨u, hu, -⟩ := t.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu (D.w_notMem m) hn)
    x.1 y.1 hn

/-- Signed counts vanish beyond the bound of the multiplicities. -/
theorem tamedCount_of_gt (õ : TamedOrientations D) (hJ : IsPlusRegular A J)
    (hN : HasMultiplicityBound N D S) (m : Fin D.k) (x y : S) {n : ℤ} (hn : (N : ℤ) < n) :
    tamedCount õ m J S x y n = 0 := by
  by_contra hne
  obtain ⟨⟨⟨⟨φ, hμ⟩, O, u, hu, hOu⟩, ht⟩⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hne
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have h1 := hN x.1 x.2 y.1 y.2 φ f hμ hf
    (fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu hq
      ((hf q hq _).2 rfl)) m
  have h2 := (hf _ (D.w_notMem m) n).1 ht
  omega

/-- **Signed counts that agree up to the bound give isomorphic homology**, in every flavour. -/
theorem nonempty_levelHomology_equiv_of_tamedCount_eq {A' : AnalyticData D'} {J' : PlusPath D'}
    {S' : Set D'.Generator} (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J')
    (hN : HasMultiplicityBound N D S) (hN' : HasMultiplicityBound N D' S')
    (õ : TamedOrientations D) (õ' : TamedOrientations D') (m : Fin D.k) (m' : Fin D'.k)
    (e : S ≃ S') (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ (N : ℤ) →
      tamedCount õ' m' J' S' (e x) (e y) n = tamedCount õ m J S x y n) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount õ m J S) L ≃ₗ[ℤ[X]]
      levelHomology (tamedCount õ' m' J' S') L) := by
  refine nonempty_linearEquiv_of_units e (fun _ => 1) fun x y n => ?_
  rw [Units.val_one, one_mul, mul_one]
  rcases lt_or_ge n 0 with h0 | h0
  · rw [tamedCount_of_neg õ' hJ' m' _ _ h0, tamedCount_of_neg õ hJ m x y h0]
  rcases lt_or_ge (N : ℤ) n with h1 | h1
  · rw [tamedCount_of_gt õ' hJ' hN' m' _ _ h1, tamedCount_of_gt õ hJ hN m x y h1]
  · exact h x y n h0 h1

end HeegaardFloer.SignedStages

end
