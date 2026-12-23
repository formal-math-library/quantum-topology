/-
The index of a linear map that has a framing.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# The index of a framing

A linear map with a framing is a Fredholm operator, whose index is the number of equations minus the
number of unknowns of the framing: the vectors that it carries to a space `F` of finite dimension,
which holds the vectors of the framing, form a space of finite dimension `dim F + n - m`.

## Main result

* `SingularInstanton.Border.IsFraming.exists_finrank_eq`
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b : Border U T}

/-- The preimage of a space of finite dimension that holds the vectors of a framing. -/
theorem Border.IsFraming.exists_finrank_eq (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hb : b.IsFraming D U0 T0 Q0) (F : Submodule ℝ T) [FiniteDimensional ℝ F] (hF : F ≤ T0)
    (hψ : ∀ j, b.ψ j ∈ F) : ∃ E : Submodule ℝ U, (E : Set U) = {u | u ∈ U0 ∧ D u ∈ F} ∧
      FiniteDimensional ℝ E ∧ Module.finrank ℝ E + b.m = Module.finrank ℝ F + b.n := by
  let K : Submodule ℝ U0 := F.comap (IsLinearMap.mk' _ hD)
  let L : K →ₗ[ℝ] F × (Fin b.n → ℝ) :=
    { toFun := fun v => (⟨D v.1, v.2⟩, b.Q v.1)
      map_add' := fun v w => Prod.ext (Subtype.ext (hD.map_add v.1 w.1)) (hb.2.2.1 _ v.1.2 _ w.1.2)
      map_smul' := fun c v => Prod.ext (Subtype.ext (hD.map_smul c v.1))
        (hb.2.2.2.1 c _ v.1.2) }
  have hL : Function.Injective L := fun v w e => by
    have h1 : D v.1 = D w.1 := congrArg (fun z => (z.1 : T)) e
    have h2 : b.Q v.1 = b.Q w.1 := congrArg Prod.snd e
    have h3 := (hb.2.2.2.2 _ (hF v.2) (b.Q v.1)).unique (y₁ := (v.1, 0)) (y₂ := (w.1, 0))
      ⟨v.1.2, by simp [Border.extend]⟩ ⟨w.1.2, by simp [Border.extend, h1, h2]⟩
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst h3))
  have : FiniteDimensional ℝ K := FiniteDimensional.of_injective L hL
  refine ⟨K.map U0.subtype, ?_, inferInstance, ?_⟩
  · ext u
    simp [K, and_comm]
  · rw [Submodule.finrank_map_subtype_eq, hb.finrank_eq hD F hF hψ]

end SingularInstanton
