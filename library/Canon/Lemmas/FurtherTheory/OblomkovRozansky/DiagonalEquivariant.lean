import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism

/-!
# Closure maps are equivariant along homomorphisms of the acting groups

A map of points underlies a diagonal morphism if and only if it is regular and equivariant along a
regular homomorphism of the acting groups that is the diagonal on `B` and the identity on `T_sc`.

## Main results

* `FurtherTheory.DiagonalMorphism.exists_toFun_eq_iff`
-/

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.DiagonalMorphism

variable {n : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n 1} {S : BorelSpace G R₀ n 2}

/-- **Diagonal morphisms** are the regular maps equivariant along a regular homomorphism of groups
that is the diagonal on `B` and the identity on `T_sc`. -/
theorem exists_toFun_eq_iff {f : S'.Point → S.Point} :
    (∃ φ : DiagonalMorphism S' S, φ.toFun = f) ↔ (∀ a ∈ S.ring, (fun z => a (f z)) ∈ S'.ring) ∧
      ∃ ψ : EquivGroup G' n 1 →* EquivGroup G n 2,
        (∀ b ∈ equivGroupRing R₀ n 2, (fun h => b (ψ h)) ∈ equivGroupRing R₀' n 1) ∧
          (∀ h, (ψ h).2 = (fun _ => h.2.1 0, h.2.2)) ∧ ∀ h z, f (h • z) = ψ h • f z := by
  refine ⟨?_, fun ⟨hf, ψ, hψ, h₂, he⟩ => ⟨⟨f, (MonoidHom.fst _ _).comp ψ, hf, fun a ha => ?_,
    fun h z => (he h z).trans (congrArg (· • f z) (Prod.ext rfl (h₂ h)))⟩, rfl⟩⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.regular, φ.groupHom, fun b hb => φ.comp_groupHom_mem hb, fun _ => rfl, φ.map_smul⟩
  · exact hψ (fun g => a g.1)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))))

end FurtherTheory.DiagonalMorphism
