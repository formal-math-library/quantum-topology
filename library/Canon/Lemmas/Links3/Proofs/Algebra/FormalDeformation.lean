/-
Formal deformations along a central parameter and over the ring of formal power series.
-/
import Canon.Lemmas.SharedLemmasB.TwinsTopologicallyFree
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Hadic.QUEAlgebra
import Canon.Lemmas.Links3.Algebra.DiscreteDeformation
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Deformation

/-!
# Formal deformations along a central parameter

The proof about Drinfeld's category uses formal deformations of an algebra `B ≠ 0` over a field `k`
along a central element `ħ` of an algebra `A` over `k`.  On a separated and complete algebra the
central element `ħ` is the action of the variable for a structure of an algebra over `k⟦X⟧`, and
for it these are the formal deformations `Published3.IsFormalDeformation` of the discrete algebra.

## Main results

* `Published3.Links.FormalDeformation.isFormalDeformation_iff`: the two notions agree.
-/

open PowerSeries Finset

namespace Published3.Links.FormalDeformation

variable {k : Type*} [Field k]

/-- Over a field the topologically free modules are the separated and complete modules without
torsion. -/
theorem isTopologicallyFree_iff {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] :
    Hadic.IsTopologicallyFree k V ↔
      IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V ∧ ∀ x : V, (X : k⟦X⟧) • x = 0 → x = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨hs.isAdicComplete, fun x hx => hs.coord_injective (funext fun i => ?_)⟩
    have h := congrFun (congrArg hs.coord hx) i
    rw [map_smul, map_zero] at h
    rw [map_zero]
    exact (mul_eq_zero.1 h).resolve_left X_ne_zero
  · rintro ⟨_, hX⟩
    obtain ⟨ι, ⟨f⟩⟩ := FormalHom.Series.exists_linearEquiv_of_field k hX
    exact (SharedLemmasB.TopologicallyFree.isTopologicalBasis_map
      (SharedLemmasB.TopologicallyFree.isTopologicalBasis_const
        (Finsupp.basisSingleOne : Module.Basis ι k (ι →₀ k))) f).isTopologicallyFree

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The algebra `A` over `k⟦X⟧` is a formal deformation of `B` exactly if it is one along the action
of the variable. -/
theorem isFormalDeformation_X_iff [Nontrivial B] [Algebra k⟦X⟧ A]
    (hC : ∀ c : k, algebraMap k⟦X⟧ A (C c) = algebraMap k A c) {π : A →ₐ[k] B} :
    Canon.IsFormalDeformation (algebraMap k⟦X⟧ A X) π ↔
      Published3.IsFormalDeformation k ⊥ (π : A →+* B) := by
  have hX : ∀ (n : ℕ) (a : A), (X ^ n : k⟦X⟧) • a = algebraMap k⟦X⟧ A X ^ n * a := fun n a => by
    rw [Algebra.smul_def, map_pow]
  have hX' : ∀ a : A, (X : k⟦X⟧) • a = algebraMap k⟦X⟧ A X * a := fun a => Algebra.smul_def _ _
  constructor
  · intro h
    refine isFormalDeformation_bot_iff.2 ⟨isTopologicallyFree_iff.2
      ⟨{ (Hadic.isHausdorff_span_iff _).2 ?_, (Hadic.isPrecomplete_span_iff _).2 ?_ with }, ?_⟩,
      fun c a => ?_, h.surjective, ?_⟩
    · simpa only [hX] using h.separated
    · simpa only [hX] using h.complete
    · simpa only [hX'] using h.regular
    · rw [Algebra.smul_def, hC, ← Algebra.smul_def]
      exact map_smul π c a
    · simp only [hX']
      exact h.map_eq_zero
  · intro h
    obtain ⟨hc, hr⟩ := isTopologicallyFree_iff.1 h.isTopologicallyFree
    refine ⟨fun a => Algebra.commutes _ a, h.surjective, ?_, ?_, ?_, ?_⟩
    · simp only [← hX']
      exact h.map_eq_zero_iff
    · simpa only [hX'] using hr
    · simpa only [hX] using (Hadic.isHausdorff_span_iff _).1 hc.toIsHausdorff
    · simpa only [hX] using (Hadic.isPrecomplete_span_iff _).1 hc.toIsPrecomplete

/-- On a separated and complete algebra a central element is the action of the variable for a
structure of an algebra over the ring of formal power series. -/
theorem exists_algebra {ħ : A} {π : A →ₐ[k] B} (h : Canon.IsFormalDeformation ħ π) :
    ∃ _ : Algebra k⟦X⟧ A, (∀ c : k, algebraMap k⟦X⟧ A (C c) = algebraMap k A c) ∧
      algebraMap k⟦X⟧ A X = ħ := by
  have hcomm : ∀ (p : Polynomial k) (a : A), Polynomial.aeval ħ p * a = a * Polynomial.aeval ħ p :=
    fun p a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact (Commute.sum_left _ _ _ fun i _ => ((h.central a).pow_left i).smul_left _).eq
  let _ : Algebra (Polynomial k) A := (Polynomial.aeval ħ).toRingHom.toAlgebra' hcomm
  have hX : ∀ (n : ℕ) (a : A), (Polynomial.X ^ n : Polynomial k) • a = ħ ^ n * a := fun n a => by
    rw [Algebra.smul_def, map_pow]
    exact congrArg (fun x => x ^ n * a) (Polynomial.aeval_X ħ)
  have : IsAdicComplete (Ideal.span {(Polynomial.X : Polynomial k)}) A := by
    refine { (Hadic.isHausdorff_span_iff _).2 ?_, (Hadic.isPrecomplete_span_iff _).2 ?_ with }
    · simpa only [hX] using h.separated
    · simpa only [hX] using h.complete
  let S : k⟦X⟧ → A := fun f =>
    Hadic.hsum (Polynomial.X : Polynomial k) fun n => algebraMap k A (coeff n f)
  have hSC : ∀ c : k, S (C c) = algebraMap k A c := fun c =>
    (Hadic.hsum_congr _ fun n => by rw [coeff_C, apply_ite (algebraMap k A), map_zero]).trans
      (Hadic.hsum_single _ _)
  let ev : k⟦X⟧ →+* A :=
    { toFun := S
      map_one' := (hSC 1).trans (map_one _)
      map_zero' := (congrArg S (map_zero C)).symm.trans ((hSC 0).trans (map_zero _))
      map_mul' := fun f g => (Hadic.hsum_congr _ fun n => by
        simp only [coeff_mul, map_sum, map_mul]).trans (Hadic.hsum_mul_hsum _ _ _).symm
      map_add' := fun f g => (Hadic.hsum_congr _ fun n => by rw [map_add, map_add]).trans
        (Hadic.hsum_add _ _ _) }
  refine ⟨ev.toAlgebra' fun f a => ?_, hSC, ?_⟩
  · change S f * a = a * S f
    rw [Hadic.hsum_mul, Hadic.mul_hsum]
    exact Hadic.hsum_congr _ fun n => Algebra.commutes _ _
  · have h1 : Hadic.hsum (Polynomial.X : Polynomial k)
        (fun n => algebraMap k A (coeff (n + 1) (X : k⟦X⟧))) = 1 :=
      (Hadic.hsum_congr _ fun n => by simp [coeff_X, apply_ite (algebraMap k A)]).trans
        (Hadic.hsum_single _ 1)
    refine (Hadic.hsum_succ _ _).trans ?_
    rw [h1, coeff_zero_X, map_zero, zero_add]
    simpa using hX 1 1

/-- **The formal deformations along a central element are the formal deformations over the ring of
formal power series**, for a structure of an algebra over this ring that extends the one over the
field and in which the variable acts as the central element. -/
theorem isFormalDeformation_iff [Nontrivial B] {ħ : A} {π : A →ₐ[k] B} :
    Canon.IsFormalDeformation ħ π ↔
      ∃ _ : Algebra k⟦X⟧ A, (∀ c : k, algebraMap k⟦X⟧ A (C c) = algebraMap k A c) ∧
        algebraMap k⟦X⟧ A X = ħ ∧ Published3.IsFormalDeformation k ⊥ (π : A →+* B) := by
  constructor
  · intro h
    obtain ⟨i, hC, hX⟩ := exists_algebra h
    exact ⟨i, hC, hX, (isFormalDeformation_X_iff hC).1 (hX ▸ h)⟩
  · rintro ⟨i, hC, rfl, h⟩
    exact (isFormalDeformation_X_iff hC).2 h

end Published3.Links.FormalDeformation
