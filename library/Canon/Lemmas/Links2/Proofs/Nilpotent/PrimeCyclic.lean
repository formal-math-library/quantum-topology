/-
Chains of extensions by groups of prime order and the official cyclically nilpotent categories.
-/
import Canon.Lemmas.TensorCat.PrimeCyclicChain
import Canon.Lemmas.TensorCat.VecG.Nilpotent
import Canon.TensorCat.Nilpotent

/-!
# Cyclic nilpotency by groups of prime order

The chains of `TensorCat.IsPrimeCyclicallyNilpotent` have steps by groups of prime order, those of
the official `TensorCat.IsCyclicallyNilpotent` have steps by cyclic groups, finite or not.  The
first notion implies the second, and the two agree for categories without infinite families of
pairwise orthogonal objects, such as the fusion categories.  They differ in general: for the vector
spaces graded by a group `G`, the first is the second together with the finiteness of `G`, and it
fails for the infinite cyclic group.

## Main statements

* `Published2.Links.Nilpotent.isPrimeCyclicallyNilpotent_iff_isCyclicallyNilpotent`: the agreement.
* `Published2.Links.Nilpotent.isPrimeCyclicallyNilpotent_vecG_iff`: the comparison for graded vector
  spaces.
* `Published2.Links.Nilpotent.isCyclicallyNilpotent_and_not_isPrimeCyclicallyNilpotent_vecG_int`: a
  category that separates the two notions.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace Published2.Links.Nilpotent

universe w v u v₁

variable {k : Type w} [Field k]

/-- For a linear monoidal category with additive tensor product in which every family of non-zero
objects without non-zero morphisms between different members is finite, being reached from the
vector spaces by extensions by groups of prime order is the same as being cyclically nilpotent in
the official sense.  Fusion categories satisfy the hypothesis, by
`TensorCat.hasFiniteOrthogonalFamilies_of_isFusion`. -/
theorem isPrimeCyclicallyNilpotent_iff_isCyclicallyNilpotent {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    (hC : HasFiniteOrthogonalFamilies C) :
    IsPrimeCyclicallyNilpotent k C ↔ IsCyclicallyNilpotent k C :=
  ⟨fun h => h.isCyclicallyNilpotent,
    fun h => isPrimeCyclicallyNilpotent_of_isCyclicallyNilpotent_aux h hC⟩

/-- If a category tensor equivalent to `Vec_G^ω` is reached from the vector spaces by extensions by
groups of prime order, then `G` is finite. -/
theorem finite_of_isPrimeCyclicallyNilpotent {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (h : IsPrimeCyclicallyNilpotent k C) :
    ∀ (G : Type v₁) [Group G] (ω : mulCocycles₃ G kˣ),
      IsTensorEquivalent k C (VecG k ω) → Finite G := by
  induction h with
  | vec C hC =>
    intro G _ ω e
    have := VecG.subsingleton_of_isTensorEquivalent_fgModuleCat ω (e.symm.trans_vec hC)
    infer_instance
  | extension C D Z hZ γ hγ hD _ ih =>
    intro G _ ω e
    obtain ⟨ψ, -, hψ⟩ := VecG.exists_hom_isTensorEquivalent_comap_ker ω γ e
    have : Finite ψ.ker := ih _ _ (hD.trans_left hψ)
    have : Finite (G ⧸ ψ.ker) :=
      Finite.of_injective (QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)
    exact Finite.of_subgroup_quotient ψ.ker

/-- The vector spaces graded by a group `G`, with any twist of the associator, are reached from the
vector spaces by extensions by groups of prime order exactly if they are cyclically nilpotent in the
official sense and `G` is finite. -/
theorem isPrimeCyclicallyNilpotent_vecG_iff {G : Type v₁} [Group G] (ω : mulCocycles₃ G kˣ) :
    IsPrimeCyclicallyNilpotent k (VecG k ω) ↔ IsCyclicallyNilpotent k (VecG k ω) ∧ Finite G := by
  refine ⟨fun h => ⟨h.isCyclicallyNilpotent,
    finite_of_isPrimeCyclicallyNilpotent h G ω (IsTensorEquivalent.refl k _)⟩, fun ⟨h, hG⟩ => ?_⟩
  have : IsFusion k (VecG k ω) := inferInstance
  exact h.isPrimeCyclicallyNilpotent

/-- Over every field the two notions differ: the vector spaces graded by the infinite cyclic group
are cyclically nilpotent in the official sense, and are not reached from the vector spaces by
extensions by groups of prime order. -/
theorem isCyclicallyNilpotent_and_not_isPrimeCyclicallyNilpotent_vecG_int
    (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) :
    IsCyclicallyNilpotent k (VecG k ω) ∧ ¬ IsPrimeCyclicallyNilpotent k (VecG k ω) :=
  ⟨VecG.isCyclicallyNilpotent_of_isCyclic ω, fun h =>
    have := ((isPrimeCyclicallyNilpotent_vecG_iff ω).1 h).2
    not_finite (Multiplicative ℤ)⟩

end Published2.Links.Nilpotent
