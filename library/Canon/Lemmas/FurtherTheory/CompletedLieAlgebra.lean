/-
Isomorphisms with a completed graded Lie algebra as completions for the degree filtration.
-/
import Canon.FurtherTheory.FilteredLieIso
import Canon.Lemmas.SharedLemmasB.DegreeFiltration
import Canon.Lemmas.FurtherTheory.GradedLieCompletion
import Canon.Lemmas.StatementNotions.CompleteHopf.Completion

/-!
# The completion of a graded Lie algebra for its filtration by the degree

A filtered Lie algebra is isomorphic to the Lie algebra of formal sums of homogeneous elements of a
graded Lie algebra exactly when it is the completion of that Lie algebra for its filtration by the
degree.

## Main results

* `FurtherTheory.decompose_lie`: the homogeneous terms of a bracket.
* `FurtherTheory.exists_isFilteredLieIso_iff`: the two descriptions of the completion agree.
-/

open DirectSum SharedLemmasB.DegreeFiltration StatementNotions

namespace FurtherTheory

variable {k M L : Type*} [CommRing k] [LieRing M] [LieAlgebra k M] [LieRing L] [LieAlgebra k L]
  {F : ℕ → Submodule k M} {ℳ : ℕ → Submodule k L} [Decomposition ℳ]

/-- The homogeneous terms of a homogeneous element. -/
theorem decompose_homogeneous {i : ℕ} {a : L} (ha : a ∈ ℳ i) (d : ℕ) :
    (decompose ℳ a d : L) = (Pi.single i a : ℕ → L) d := by
  rcases eq_or_ne d i with rfl | h
  · rw [decompose_of_mem_same ℳ ha, Pi.single_eq_same]
  · rw [decompose_of_mem_ne ℳ ha h.symm, Pi.single_eq_of_ne h]

variable [SetLike.GradedBracket ℳ]

/-- The homogeneous terms of a bracket. -/
theorem decompose_lie (x y : L) (d : ℕ) : (decompose ℳ ⁅x, y⁆ d : L) =
    ∑ q ∈ Finset.antidiagonal d, ⁅(decompose ℳ x q.1 : L), (decompose ℳ y q.2 : L)⁆ := by
  classical
  induction x using Decomposition.inductionOn ℳ with
  | zero => simp
  | add x x' hx hx' => simp [add_lie, hx, hx', Finset.sum_add_distrib, decompose_add]
  | @homogeneous i a =>
    induction y using Decomposition.inductionOn ℳ with
    | zero => simp
    | add y y' hy hy' => simp [lie_add, hy, hy', Finset.sum_add_distrib, decompose_add]
    | @homogeneous j b =>
      rw [decompose_homogeneous (SetLike.GradedBracket.bracket_mem a.2 b.2), ← sum_lie_single]
      simp only [decompose_homogeneous a.2, decompose_homogeneous b.2]

/-- `FurtherTheory.IsFilteredLieIso` says that a filtered Lie algebra `M` is **the completion of the
graded Lie algebra `L` for its filtration by the degree**: there is such an isomorphism exactly when
some homomorphism of Lie algebras from `L` to `M` is the map of `L` to its completion, the inverse
limit of the quotients by the sums of degree at least `m`. -/
theorem exists_isFilteredLieIso_iff (hF : ∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, ⁅x, y⁆ ∈ F (i + j)) :
    (∃ e, IsFilteredLieIso F ℳ e) ↔
      ∃ f : L →ₗ⁅k⁆ M, IsCompletion (atLeast ℳ) F f.toLinearMap := by
  constructor
  · rintro ⟨e, he⟩
    let g : L →ₗ[k] M := e.symm.toLinearMap ∘ₗ (completionEquiv ℳ).symm.toLinearMap ∘ₗ
      GoldmanTuraev.filtrationCompletion.of (atLeast ℳ)
    have hg (x d) : (e (g x)).1 d = decompose ℳ x d := by
      change (e (e.symm _)).1 d = _
      rw [e.apply_symm_apply]
      exact completionEquiv_symm_of x d
    refine ⟨{ g with map_lie' := fun {x y} => e.injective (Subtype.ext (funext fun d => ?_)) },
      e.trans (completionEquiv ℳ), fun x => ?_, fun m => ?_⟩
    · refine (hg _ d).trans ((decompose_lie x y d).trans (Eq.trans ?_ (he.map_lie _ _ d).symm))
      exact Finset.sum_congr rfl fun q _ => by rw [← hg, ← hg]; rfl
    · change completionEquiv ℳ (e (e.symm _)) = _
      rw [e.apply_symm_apply]
      exact (completionEquiv ℳ).apply_symm_apply _
    · ext s
      obtain ⟨x, rfl⟩ := (e.trans (completionEquiv ℳ)).surjective s
      refine Iff.trans ?_ ((he.mem_iff x m).trans completionEquiv_mem_filtration_iff.symm)
      exact ⟨fun ⟨y, hy, h⟩ => (e.trans (completionEquiv ℳ)).injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨E, hE, hG⟩ := id hf
    let e : M ≃ₗ[k] GradedCompletion.space ℳ := E.trans (completionEquiv ℳ).symm
    have he (x : L) (d) : (e (f x)).1 d = decompose ℳ x d :=
      (congrArg (fun s => ((completionEquiv ℳ).symm s).1 d) (hE x)).trans
        (completionEquiv_symm_of x d)
    have hmem (x m) : x ∈ F m ↔ ∀ d < m, (e x).1 d = 0 := by
      have h : completionEquiv ℳ (e x) = E x := (completionEquiv ℳ).apply_symm_apply _
      rw [← completionEquiv_mem_filtration_iff, h, ← hG m]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => E.injective h ▸ hy⟩
    refine ⟨e, fun x y d => ?_, hmem⟩
    have hterm {x a i} (h : x - f a ∈ F (d + 1)) (hi : i ≤ d) : (e x).1 i = decompose ℳ a i := by
      have h := (hmem _ _).1 h i (Nat.lt_succ_of_le hi)
      rw [map_sub] at h
      exact (sub_eq_zero.1 h).trans (he a i)
    obtain ⟨a, ha⟩ := hf.exists_sub_mem (d + 1) x
    obtain ⟨b, hb⟩ := hf.exists_sub_mem (d + 1) y
    have h0 (x) : x ∈ F 0 := (hmem x 0).2 fun d hd => absurd hd d.not_lt_zero
    have h1 : ⁅x, y⁆ - f ⁅a, b⁆ ∈ F (d + 1) := by
      have h : ⁅x, y⁆ - f ⁅a, b⁆ = ⁅x - f a, y⁆ + ⁅f a, y - f b⁆ := by simp
      rw [h]
      exact add_mem (hF _ 0 _ ha _ (h0 _)) (zero_add (d + 1) ▸ hF 0 _ _ (h0 _) _ hb)
    rw [hterm h1 le_rfl, decompose_lie]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_antidiagonal.1 hq
    rw [hterm ha (hq ▸ Nat.le_add_right _ _), hterm hb (hq ▸ Nat.le_add_left _ _)]

end FurtherTheory
