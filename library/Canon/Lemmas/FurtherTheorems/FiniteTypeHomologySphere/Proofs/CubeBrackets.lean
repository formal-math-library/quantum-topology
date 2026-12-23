/-
Brackets of claspers with more than `n` nodes in homology cubes.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.SurgeriesFactor
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Split
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.Splitting
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.YScheme

/-!
# Brackets of claspers in homology cubes

A clasper with `k` nodes splits into `k` Y-graphs, and surgeries along disjoint Y-graphs factor
through the standard pair.  So the alternating sum of the surgeries of a homology cube along the
subfamilies of disjoint claspers with more than `n` nodes in total is zero in the group of homology
cubes modulo `Y_{n+1}`-equivalence.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.sum_isCube_eq_zero`.
-/

open FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open ClassMod

/-- An integral combination of points, seen over the rational numbers. -/
theorem mapRange_sum_single {α ι : Type*} (s : Finset ι) (c : ι → ℤ) (a : ι → α) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) (∑ i ∈ s, Finsupp.single (a i) (c i)) =
      ∑ i ∈ s, (c i : ℚ) • Finsupp.single (a i) (1 : ℚ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Integral combinations of points that agree over the rational numbers have the same values in
every abelian group. -/
theorem sum_eq_sum_of_single {α ι κ A : Type*} [AddCommGroup A] {s : Finset ι} {t : Finset κ}
    {c : ι → ℤ} {d : κ → ℤ} {a : ι → α} {b : κ → α}
    (h : ∑ i ∈ s, (c i : ℚ) • Finsupp.single (a i) (1 : ℚ) =
      ∑ j ∈ t, (d j : ℚ) • Finsupp.single (b j) 1) (v : α → A) :
    ∑ i ∈ s, c i • v (a i) = ∑ j ∈ t, d j • v (b j) := by
  have h' : ∑ i ∈ s, Finsupp.single (a i) (c i) = ∑ j ∈ t, Finsupp.single (b j) (d j) :=
    Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective
      ((mapRange_sum_single s c a).trans (h.trans (mapRange_sum_single t d b).symm))
  simpa using congrArg (Finsupp.liftAddHom fun x : α => (zmultiplesHom A) (v x)) h'

/-- **Brackets of claspers with more than `n` nodes in homology cubes vanish** modulo
`Y_{n+1}`-equivalence. -/
theorem sum_isCube_eq_zero {n k m : ℕ} (hk : n + 1 ≤ k) {C : Finset (Fin m) → LagrangianClass 0 0}
    (hC : IsCube k fun s => (C s).1) :
    ∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • Additive.ofMul (mk n (C s)) = 0 := by
  obtain ⟨M, P, H, U, κ, R, hH, hU, rfl, hR⟩ := hC
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hM : Quot.mk _ M = (C ∅).1 := (Quot.sound ((hR ∅).2.equivalent_of_isFramedTubes
    (isFramedTubes_sigma (G := fun i : (∅ : Finset (Fin m)) => H i) (fun i => (hH i).2.2)
      fun i _ _ => absurd i.2 (Finset.notMem_empty _))
    (isSurgeryRelBoundary_self_of_isEmpty _ _))).symm.trans (hR ∅).1
  have h : ∀ p, C p ∈ yGraphClass (C ∅) := fun p =>
    Checks.OneNodeClasper.mem_yGraphClass_iff.2 (ykEquivalent_one_zero _ _)
  obtain ⟨S, V, θ, hS, hV, hall⟩ := FurtherTheory.SurgeryBracket.exists_split (M := M) hH hU
  obtain ⟨G, hG⟩ := FurtherTheory.SurgeryBracket.exists_isSurgeryBracket_of_blocks
    (W := fun p => (⟨C p, h p⟩ : yGraphClass (C ∅)))
    (fun i => (hH i).2.1.numNodes_pos (hH i).1.nonempty) hS hV (fun p => (hR p).1)
    fun q => hall q _ (hR _).2
  obtain ⟨R', W, hW, hx⟩ := surgeriesFactor_pair (C ∅) _ _ ⟨⟨_, h ∅⟩, M, hM, P, G, hG⟩
  have h₀ := sum_comp_idTensorPair_eq_zero hk pairE pairY R'
  simp only [← hW] at h₀
  rw [Finset.smul_sum] at hx
  have h₁ := sum_eq_sum_of_single (s := Finset.univ) (t := Finset.univ)
    (c := fun p : Finset (Fin m) => (-1) ^ (∑ i, (H i).numNodes + m) * (-1) ^ p.card)
    (d := fun q : Finset (Fin (∑ i, (H i).numNodes)) => (-1) ^ q.card)
    (a := fun p => (⟨C p, h p⟩ : yGraphClass (C ∅))) (b := W)
    (by push_cast; simpa only [mul_smul] using hx) fun c => Additive.ofMul (mk n c.1)
  simp only [h₀, mul_smul, ← Finset.smul_sum] at h₁
  rcases neg_one_pow_eq_or ℤ (∑ i, (H i).numNodes + m) with h' | h' <;> simpa [h'] using h₁

end FurtherTheorems.FiniteTypeHomologySphere

end
