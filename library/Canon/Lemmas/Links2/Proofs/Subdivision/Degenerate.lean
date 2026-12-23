/-
The homotopy to barycentric subdivision, up to degenerate simplices.
-/
import Canon.Lemmas.Links2.Subdivision.Singular
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The homotopy to barycentric subdivision, up to degenerate simplices

The official operator `T` from the identity to the barycentric subdivision `S` sends a point to the
constant edge there, and a linear simplex `λ` with barycentre `b` to `b (λ - T ∂λ)`.  The operator
of the proofs vanishes on points and sends `λ` to `b (λ - S λ - T ∂λ)`.  The two differ by
degenerate simplices.

## Main results

* `Published2.Links.Subdivision.homotopy_sub_mem`: the difference on linear chains is a sum of
  linear simplices with two equal consecutive vertices.
* `Published2.Links.Subdivision.pushforward_mem_degenerate`: such linear simplices give degenerate
  singular simplices.
-/

open CategoryTheory Opposite Simplicial Finsupp Published2.LinearChain

namespace Published2.Links.Subdivision

/-- A linear map that carries each element of a set to a combination of elements of another one does
so with all combinations. -/
theorem map_mem_supported {α β : Type*} (f : (α →₀ ℤ) →ₗ[ℤ] β →₀ ℤ) {P : Set α} {Q : Set β}
    (h : ∀ a ∈ P, f (single a 1) ∈ supported ℤ ℤ Q) {c : α →₀ ℤ} (hc : c ∈ supported ℤ ℤ P) :
    f c ∈ supported ℤ ℤ Q := by
  rw [supported_eq_span_single] at hc
  refine (Submodule.map_span_le f _ _).2 ?_ (Submodule.mem_map_of_mem hc)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E}

/-- An operator on linear chains that vanishes on points and sends each linear simplex `λ` of
positive dimension to the cone `b (λ - S λ - T ∂λ)` from its barycentre differs from the official
homotopy to the subdivision `S` by linear simplices with two equal consecutive vertices. -/
theorem homotopy_sub_mem (hY : Convex ℝ Y) {T : ∀ k, LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 1)}
    (h0 : T 0 = 0) (h : ∀ k w, T (k + 1) (single w 1) = cone (barycentre hY w) (k + 1)
      (single w 1 - subdivision hY (k + 1) (single w 1) - T k (boundary Y k (single w 1))))
    {k : ℕ} (c : LinearChain Y k) :
    subdivisionHomotopy hY k c - T k c ∈
      supported ℤ ℤ {w | ∃ i : Fin (k + 1), w i.castSucc = w i.succ} := by
  induction k with
  | zero =>
    refine map_mem_supported (subdivisionHomotopy hY 0 - T 0) (P := Set.univ) (fun w _ => ?_)
      fun _ _ => trivial
    rw [h0, sub_zero, subdivisionHomotopy, linearCombination_single, one_smul, cone_single]
    exact single_mem_supported ℤ 1 ⟨0, barycentre_zero hY w⟩
  | succ k ih =>
    refine map_mem_supported (subdivisionHomotopy hY (k + 1) - T (k + 1)) (P := Set.univ)
      (fun w _ => ?_) fun _ _ => trivial
    rw [LinearMap.sub_apply, subdivisionHomotopy_single, h, ← map_sub, sub_sub_sub_comm,
      sub_sub_cancel, map_sub]
    refine Submodule.sub_mem _ ?_ (map_mem_supported _ (fun v hv => ?_) (ih _))
    · rw [subdivision_single, ← LinearMap.comp_apply]
      refine map_mem_supported _ (P := Set.univ) (fun v _ => ?_) fun _ _ => trivial
      rw [LinearMap.comp_apply, cone_single, cone_single]
      exact single_mem_supported ℤ 1 ⟨0, rfl⟩
    · rw [cone_single]
      obtain ⟨i, hi⟩ := hv
      exact single_mem_supported ℤ 1 ⟨i.succ, hi⟩

end Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- A linear simplex after the map of simplices that a map `f` of vertices induces. -/
theorem simplex_map (hY : Convex ℝ Y) {m : ℕ} (w : Fin (k + 1) → Y)
    (f : Fin (m + 1) → Fin (k + 1)) :
    (simplex hY w).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ = simplex hY (w ∘ f) := by
  have h : (⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ : C(_, _)) =
      simplex (convex_stdSimplex ℝ (Fin (k + 1))) (SingularSubdivision.vertices k ∘ f) := by
    rw [simplex_eq_affine]
    exact ContinuousMap.ext fun t => SingularSubdivision.map_eq_affine _ t
  rw [h, simplex_comp_simplex]
  exact congrArg _ (funext fun i => simplex_vertex hY w (f i))

/-- The singular chain of a sum of linear simplices with two equal consecutive vertices is a sum of
degenerate singular simplices. -/
theorem pushforward_mem_degenerate (hY : Convex ℝ Y) (f : C(Y, X)) {c : LinearChain Y (k + 1)}
    (hc : c ∈ supported ℤ ℤ {w | ∃ i : Fin (k + 1), w i.castSucc = w i.succ}) :
    (pushforward ℤ hY f (k + 1) c : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℤ) ∈
      supported ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).degenerate (k + 1)) := by
  refine map_mem_supported (pushforward ℤ hY f (k + 1)) ?_ hc
  rintro w ⟨i, hi⟩
  refine (congrArg (· ∈ supported ℤ ℤ _) (pushforward_single ℤ hY f w)).mpr
    (single_mem_supported ℤ 1 ?_)
  have h : (w ∘ i.castSucc.succAbove) ∘ i.predAbove = w := funext fun j => by
    obtain rfl | hj := eq_or_ne j i.castSucc
    · simp [hi]
    · exact congrArg w (Fin.succAbove_predAbove hj)
  have h1 := simplex_map hY (w ∘ i.castSucc.succAbove) i.predAbove
  rw [h] at h1
  rw [← h1]
  exact SSet.σ_mem_degenerate _ i (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).symm
    (f.comp (simplex hY (w ∘ i.castSucc.succAbove))))

end Published2.Links.Subdivision
