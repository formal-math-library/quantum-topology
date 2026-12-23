/-
The classes that vanish on a subspace come from the relative cohomology.
-/
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# The image of relative cohomology

A cohomology class of a space `X` restricts to zero on the subspace `S` exactly when it is the
image of a class relative to `S`: this is the exactness of the sequence of the pair at `H^n(X)`.

## Main result

* `Published2.range_forget`: the statement for submodules.
-/

open AlgebraicTopology Set

universe u v w

namespace Published2

/-- The image of the relative cohomology of `(X, S)` in the cohomology of `X` consists of the
classes that restrict to zero on `S`. -/
theorem range_forget (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    {X : Type u} [TopologicalSpace X] (S : Set X) (n : ℕ) :
    LinearMap.range (relativeCohomology.forget R X A S n) =
      LinearMap.ker (singularCohomologyB.map R A n ((ContinuousMap.id X).restrict S)) := by
  have hid : MapsTo (ContinuousMap.id X) (∅ : Set X) S := mapsTo_empty _ _
  refine le_antisymm ?_ fun a ha => ?_
  · rintro _ ⟨c, rfl⟩
    exact relativeCohomology.map_restrict_forget R A S n c
  · obtain ⟨a', rfl⟩ := (relativeCohomology.forget_empty_bijective R A rfl n).2 a
    have h0 : relativeCohomology.map R A n ((ContinuousMap.id X).restrict S)
        (fun _ hx => hx : MapsTo _ (Subtype.val ⁻¹' (∅ : Set X)) ∅) a' = 0 := by
      refine (relativeCohomology.forget_empty_bijective R A preimage_empty n).1 ?_
      rw [map_zero, ← LinearMap.mem_ker.1 ha]
      induction a' using Submodule.Quotient.induction_on with
      | _ φ => rfl
    obtain ⟨c, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A n hid
      (fun _ hx => hx) a' h0
    exact ⟨c, (relativeCohomology.forget_map_id R A n hid c).symm⟩

end Published2
