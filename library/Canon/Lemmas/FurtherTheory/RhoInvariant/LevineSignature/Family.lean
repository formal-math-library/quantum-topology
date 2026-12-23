/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.GramSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Form

/-!
# Classes with the Seifert form as intersection form

A pairing of rank at most `r` over the Laurent polynomials has one family of `r` classes with a
given nondegenerate matrix if it has three families with this matrix as the mutual one.  So the
classes of the curves of a Seifert surface have the Seifert form as their intersection form.

## Main results

* `FurtherTheory.RhoInvariant.exists_levineFamily`: the classes.
-/

open Set GroupRing AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature
open TopManifold.IsRhoInvariant TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology FarTopology.Rank.Base FurtherTheory.Rho Topology
open Knot.CappedTube (Sphere₃)
open Manifold3 (smoothHandlebody)
open Surface (StandardCut.carrier StandardCut.level)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}

/-- **Three families make one.**  In a pairing of rank at most `r` three families of `r` classes
with one nondegenerate mutual matrix have it as their own. -/
theorem gram_eq_of_three {Γ : Type} [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {V : Type*}
    {B : V → V → MonoidAlgebra ℂ Γ} (hrank : ∀ x : Fin (r + 1) → V, ¬RowsIndependent B x)
    {G : Matrix (Fin r) (Fin r) (MonoidAlgebra ℂ Γ)} (hG : ∀ d, d ᵥ* G = 0 → d = 0)
    {φ : Fin 3 → Fin r → V} (h : ∀ p q, p < q → ∀ i k, B (φ p i) (φ q k) = G i k)
    (i k : Fin r) : B (φ 1 i) (φ 1 k) = G i k := by
  have hdep := hrank (Fin.snoc (φ 0) (φ 1 i))
  simp only [RowsIndependent, not_forall] at hdep
  obtain ⟨c, hc, hc0⟩ := hdep
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hc
  have h1 : (fun j => c (Fin.castSucc j)) + Pi.single i (c (Fin.last r)) = 0 := by
    refine hG _ (funext fun m => ?_)
    have h2 := hc (φ 2 m)
    simp only [h 0 2 (by decide), h 1 2 (by decide)] at h2
    rw [Matrix.add_vecMul, Matrix.single_vecMul, Pi.add_apply]
    exact h2
  have hcj : ∀ j, c (Fin.castSucc j) = -(Pi.single i (c (Fin.last r)) : Fin r → _) j := fun j =>
    eq_neg_of_add_eq_zero_left (congrFun h1 j)
  have hu : c (Fin.last r) ≠ 0 := fun hu => hc0 (funext fun j => by
    refine Fin.lastCases hu (fun j => ?_) j
    rw [hcj, hu, Pi.single_zero, Pi.zero_apply, neg_zero, Pi.zero_apply])
  have h2 := hc (φ 1 k)
  simp only [h 0 1 (by decide), hcj, neg_mul, Finset.sum_neg_distrib] at h2
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, neg_add_eq_zero] at h2
  exact (mul_left_cancel₀ hu h2).symm

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W]
  {a : singularCochain W (Multiplicative ℤ) 1} {z : singularChain W 4}

/-- **Classes with the Seifert form as intersection form**, up to a positive factor and the sign of
the fundamental cycle. -/
theorem exists_levineFamily [T2Space W] [CompactSpace W] {j : C(Ball₄, W)}
    {j₂ : C(smoothHandlebody g × Circle, W)} (h : IsSeamGlued β j j₂) (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1)
    (ha₂ : pullCochain j₂ a = pullCochain ContinuousMap.snd collapseCochain)
    (hz : IsRelativeFundamentalCycle z) (e : C(EuclideanSpace ℝ (Fin 3), Sphere₃))
    (he : IsOpenEmbedding e) {α : Fin r → C(Circle, StandardCut.carrier g)}
    (hα : ∀ i w, (α i w : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g)
    {γ : Fin r → ℝ → C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ i s w, e (γ i s w) = bandSphere β (α i w, s))
    (hγc : ∀ i s, ContDiff ℝ 1 fun t => γ i s (Circle.exp t))
    (hlt : ∀ i k s s', s < s' → Knot.curveLinkingNumber (fun t => γ i s (Circle.exp t))
      (fun t => γ k s' (Circle.exp t)) = S i k)
    (hgt : ∀ i k s s', s' < s → Knot.curveLinkingNumber (fun t => γ i s (Circle.exp t))
      (fun t => γ k s' (Circle.exp t)) = S k i) (hS : (S - Sᵀ).det ≠ 0)
    (hrank : ∀ x : Fin (r + 1) → equivariantCocycles a (boundary 4 W),
      ¬RowsIndependent (Rho.cocyclePairing a z (boundary 4 W)) x) :
    ∃ (u : ℤ) (c : ℝ) (φ : Fin r → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2),
      IsUnit u ∧ 0 < c ∧ (∀ i, φ i ∈ equivariantCocycles a (boundary 4 W)) ∧
      ∀ i k, equivariantPairing a (u • z) (φ i) (φ k) = (c : ℂ) • levineMatrix S i k := by
  obtain ⟨κ, φ, hκ, hφ, hpair⟩ := exists_threeFamilies h ha haj ha₂ hz e he hα hγ hγc hlt hgt
  have hone := gram_eq_of_three (r := r) (B := Rho.cocyclePairing a z (boundary 4 W)) hrank
    (G := (κ : ℂ) • levineMatrix S) (fun d hd => ?_) (φ := fun p i => ⟨φ p i, hφ p i⟩)
    fun p q hpq i k => hpair p q hpq i k
  · have hsmul : ∀ (u : ℤ) (x y),
        equivariantPairing a (u • z) x y = u • equivariantPairing a z x y :=
      fun u x y => map_zsmul (Finsupp.linearCombination ℤ _) u z
    obtain ⟨u, hu, hpos⟩ : ∃ u : ℤ, IsUnit u ∧ 0 < (u : ℝ) * κ := by
      rcases lt_or_gt_of_ne hκ with h | h
      · exact ⟨-1, isUnit_one.neg, by
          have : (κ : ℝ) < 0 := by exact_mod_cast h
          push_cast
          linarith⟩
      · exact ⟨1, isUnit_one, by
          have : (0 : ℝ) < κ := by exact_mod_cast h
          push_cast
          linarith⟩
    refine ⟨u, u * κ, φ 1, hu, hpos, hφ 1, fun i k => ?_⟩
    rw [hsmul, show equivariantPairing a z (φ 1 i) (φ 1 k) = (κ : ℂ) • levineMatrix S i k from
      hone i k, ← Int.cast_smul_eq_zsmul ℂ u, smul_smul]
    push_cast
    rfl
  · rw [Matrix.vecMul_smul] at hd
    exact eq_zero_of_vecMul_levineMatrix hS
      ((smul_eq_zero.1 hd).resolve_left (Rat.cast_ne_zero.2 hκ))

end FurtherTheory.RhoInvariant
