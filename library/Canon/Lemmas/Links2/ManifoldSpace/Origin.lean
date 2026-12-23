import Canon.Lemmas.Links2.ManifoldSpace.Family
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A point as a manifold of dimension zero

A point is the simplest closed submanifold of a euclidean space. With the only tangential structure
that there is in dimension zero it is a constant continuous family.
-/

open Set HigherBord
open scoped ContDiff

namespace Published2.ManifoldSpace

/-- A point of `ℝ^m` is a constant family of manifolds of dimension `0` with structure. -/
theorem isStructuredFamily_singleton {P : Type*} [TopologicalSpace P] (n : ℕ∞) {m : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) :
    IsStructuredFamily n 0 univ (fun _ : PUnit => (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin m))))
      fun _ : P => {(a, PUnit.unit)} := by
  let L := EuclideanSpace.equiv (Fin m) ℝ
  let F := fun x => L (x - a)
  have hF (x : EuclideanSpace ℝ (Fin m)) : x ∈ ({a} : Set _) ↔ F x = 0 := by simp [F, sub_eq_zero]
  have hFc : ContDiff ℝ ∞ F := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd : fderiv ℝ F a = (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin m → ℝ) :=
    (fderiv_comp_sub a).trans L.fderiv
  have hs : Function.Surjective (fderiv ℝ F a) := by
    rw [hd]
    exact L.surjective
  refine ⟨fun _ _ => rfl, ?_, fun _ O hO => .of_forall fun _ _ _ => mem_of_mem_nhds hO, ?_⟩
  · simp only [image_singleton]
    refine ⟨fun _ => subset_univ _, fun z hz _ => ?_, fun p x hx => ?_⟩
    · exact closure_minimal (fun _ h => h) (isClosed_singleton.preimage continuous_snd) hz
    · obtain rfl : x = a := hx
      exact ⟨m, fun _ => F, by simp, fun _ => hFc, hs, univ, Filter.univ_mem,
        fun z _ => hF z.2, fun i _ => ((hFc.continuous_iteratedFDeriv (m := i)
          (mod_cast le_top)).comp continuous_snd).continuousOn⟩
  · rintro p x y hx
    obtain rfl : x = a := congrArg Prod.fst hx
    have h : IsLocalEquation ({x} : Set (EuclideanSpace ℝ (Fin m))) x F :=
      ⟨hFc, hs, univ, isOpen_univ, trivial, by
        ext y
        simpa using hF y⟩
    rw [image_singleton, tangentSpace_eq_ker h rfl, hd]
    exact LinearMap.ker_eq_bot.2 L.injective

/-- The origin of `ℝ^m` is a constant family of manifolds of dimension `0` with structure. -/
theorem isStructuredFamily_origin {P : Type*} [TopologicalSpace P] (n : ℕ∞) (m : ℕ) :
    IsStructuredFamily n 0 univ (fun _ : PUnit => (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin m))))
      fun _ : P => {(0, PUnit.unit)} :=
  isStructuredFamily_singleton n 0

end Published2.ManifoldSpace
