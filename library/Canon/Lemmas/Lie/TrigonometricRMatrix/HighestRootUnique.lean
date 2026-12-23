import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRoot

/-!
# The highest root of a simple Lie algebra exists and is unique

Two roots of greatest height dominate each other in every coordinate, so they are equal.

## Main results

* `LieAlgebra.IsKilling.existsUnique_forall_height_le`: the highest root of a base.
-/

open Module LieModule

namespace LieAlgebra.IsKilling

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] [IsSimple K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g]

/-- Two roots of greatest height are equal. -/
theorem eq_of_forall_height_le {base : (rootSystem H).Base} {θ θ' : H.root}
    (hθ : ∀ β : H.root, base.height β ≤ base.height θ)
    (hθ' : ∀ β : H.root, base.height β ≤ base.height θ') : θ = θ' :=
  eq_of_rootCoef_eq base fun γ ↦
    le_antisymm (rootCoef_le_highest hθ' θ γ) (rootCoef_le_highest hθ θ' γ)

omit [CharZero K] in
/-- A simple Lie algebra has a root. -/
theorem nonempty_root : Nonempty H.root := by
  by_contra hne
  have hz : ∀ χ : Weight K H g, χ.IsZero := fun χ ↦ by
    by_contra hχ
    exact hne ⟨⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩⟩
  have htop : rootSpace H (0 : H → K) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← iSup_genWeightSpace_eq_top' K H g]
    exact iSup_le fun χ ↦ by rw [(hz χ).eq]
  have hH : ∀ x : g, x ∈ H := fun x ↦ by
    have hx : x ∈ rootSpace H (0 : H → K) := by rw [htop]; trivial
    rwa [rootSpace_zero_eq] at hx
  have hab : IsLieAbelian g := ⟨fun x y ↦ by
    simpa using congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨x, hH x⟩ : H) (⟨y, hH y⟩ : H))⟩
  exact IsSimple.non_abelian K hab

/-- **The highest root**: a base of the roots of a simple Lie algebra has exactly one root of
greatest height. -/
theorem existsUnique_forall_height_le (base : (rootSystem H).Base) :
    ∃! θ : H.root, ∀ β : H.root, base.height β ≤ base.height θ := by
  have := nonempty_root (K := K) (g := g) (H := H)
  obtain ⟨θ, hθ⟩ := Finite.exists_max fun β : H.root ↦ base.height β
  exact ⟨θ, hθ, fun θ' hθ' ↦ eq_of_forall_height_le hθ' hθ⟩

end LieAlgebra.IsKilling
