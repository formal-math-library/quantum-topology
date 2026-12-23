/-
Lemmas only: the number of towers modulo a prime does not see the orientation.
-/
import Canon.Lemmas.FloerTheory.InfinityMirror.Transpose
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.Count
import Canon.Lemmas.FloerTheory.MirrorSigns.Proofs.ReversedOrientations
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists

/-!
# The number of towers modulo a prime of the reversed manifold

At the reversed path the signed counts of the diagram `(Σ, β, α, z)` of `(Y, -o)` are, for some
system of orientations, the transposed ones up to signs of the sources.  A transposition and a
change of the signs of the sources keep the dimensions of the folded complex over every field, so
the two manifolds have one number of towers modulo every prime.

## Main results

* `FloerTheory.InfinityPrime.primeCount_neg`
-/

open scoped Manifold ContDiff Polynomial
open Set Module HeegaardFloer HeegaardFloer.Reversal FloerAnalysis FloerAnalysis.GradedTower
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.InfinityPrime

/-- **Transposed counts up to signs of the sources keep the dimensions.** -/
theorem finrank_folded_signedTranspose {K G G' : Type*} [Field K] [Fintype G] [Fintype G']
    {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} (E : G' ≃ G) (s : G → ℤˣ)
    (h : ∀ x y n, c' x y n = ((s (E x) : ℤ) : K) * c (E y) (E x) n) :
    finrank K (LinearMap.range (foldedDifferential c')) =
        finrank K (LinearMap.range (foldedDifferential c)) ∧
      finrank K (LinearMap.ker (foldedDifferential c')) =
        finrank K (LinearMap.ker (foldedDifferential c)) := by
  classical
  let g : (G →₀ K) →ₗ[K] (G →₀ K) :=
    Finsupp.linearCombination K fun x => Finsupp.single x ((s x : ℤ) : K)
  have hg : ∀ v y, g v y = ((s y : ℤ) : K) * v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
    | single x r => rcases eq_or_ne x y with rfl | h <;> simp [g, mul_comm, *]
  have hgg : ∀ v, g (g v) = v := fun v => Finsupp.ext fun y => by
    rw [hg, hg, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hinj : Function.Injective g := Function.LeftInverse.injective (g := g) hgg
  let d : G → G → ℤ → K := fun a b n => ((s b : ℤ) : K) * c a b n
  have hcomp : foldedDifferential d = g ∘ₗ foldedDifferential c :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
      rw [LinearMap.comp_apply, hg, foldedDifferential_single_apply,
        foldedDifferential_single_apply, ← mul_finsum]
      ring
  obtain ⟨hr, hk⟩ := InfinityMirror.finrank_folded_transpose (c := d) E fun x y =>
    finsum_congr fun n => h x y n
  rw [hr, hk, hcomp, LinearMap.range_comp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.2 hinj)]
  exact ⟨(Submodule.equivMapOfInjective g hinj _).finrank_eq.symm, rfl⟩

/-- **The number of towers modulo a prime does not see the orientation**, granted that the numbers
of both manifolds exist. -/
theorem primeCount_neg {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hn : ∃ n, HasPrimeCount M.orientation n) (hn' : ∃ n, HasPrimeCount (-M.orientation) n)
    {q : ℕ} (hq : q.Prime) :
    primeCount q { carrier := M.carrier, orientation := -M.orientation } = primeCount q M := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram M.orientation hM
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨or', s, hs⟩ := MirrorSigns.exists_orientations_reversed D or
  have h := holdsForGenericPath_primeCount hn D hg or
  have h' := holdsForGenericPath_primeCount hn' (reversedDiagram D) hg or'
  have pair : ∀ {P : D.StructurePath → Prop} {P' : (reversedDiagram D).StructurePath → Prop},
      D.HoldsForGenericPath P → (reversedDiagram D).HoldsForGenericPath P' →
        ∃ J, P J ∧ P' (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) :=
    fun {P P'} hP hP' => by
    obtain ⟨J', hJ', J, rfl, hJ⟩ := exists_path (reversedDiagram D)
      (holdsForGenericPath_and (reversedDiagram D) hP'
        (holdsForGenericPath_reversed D (P' := fun J' => ∃ J,
          J' = Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J ∧ P J)
          (fun J hJ => ⟨J, rfl, hJ⟩) hP))
    exact ⟨J, hJ, hJ'⟩
  have hnear : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J := by
    obtain ⟨U, hU, hi, W, hW, hd, -⟩ := h
    exact ⟨U, hU, hi, W, hW, hd, fun J _ => J.2.1⟩
  obtain ⟨J, ⟨hJn, hJ⟩, hJ'⟩ := pair (holdsForGenericPath_and D hnear h) h'
  let E : (univ : Set (reversedDiagram D).Generator) ≃ (univ : Set D.Generator) :=
    { toFun := fun x => ⟨reversedGenerator D x.1, mem_univ _⟩
      invFun := fun x => ⟨(reversedGenerator D).symm x.1, mem_univ _⟩
      left_inv := fun x => Subtype.ext ((reversedGenerator D).symm_apply_apply _)
      right_inv := fun x => Subtype.ext ((reversedGenerator D).apply_symm_apply _) }
  have := Fintype.ofFinite (univ : Set D.Generator)
  have : Fintype (univ : Set (reversedDiagram D).Generator) := Fintype.ofEquiv _ E.symm
  obtain ⟨hr, hk⟩ := finrank_folded_signedTranspose (K := ZMod q) E (fun x => s x.1)
    (c := fun x y n => (integralCoefficients or J univ x y n : ZMod q))
    (c' := fun x y n => (integralCoefficients or'
      (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) univ x y n : ZMod q))
    fun x y n => by
      rw [(hs J hJn x.1 y.1 univ univ x.2 y.2 (mem_univ _) (mem_univ _) n).1, Int.cast_mul]
      rfl
  have e' := hJ' q hq
  have e := hJ q hq
  rw [hk, hr, e] at e'
  exact (add_left_cancel e').symm

end FloerTheory.InfinityPrime

end
