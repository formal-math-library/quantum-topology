import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Exchanging an exact functor with the cohomology of a derived functor

Let `Φ` and `Ψ` be triangulated functors of derived categories with values in degrees `≤ 0` on
objects in degree zero and `E`, `E'` exact functors. If `H⁰ Φ (E -)` and `E' H⁰ Ψ` are naturally
isomorphic and every object is a quotient of one on which both have no other cohomology, then
`H^i Φ (E M) ≅ E' (H^i Ψ M)` for every object and degree, by dimension shifting.

## Main results

* `LanglandsSatake.nonempty_homology_exchange_of_effaceable`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace LanglandsSatake

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- Next to vanishing middle terms the connecting map of the homology sequence is invertible. -/
theorem isIso_homologySequence_δ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (i j : ℤ) (hij : i + 1 = j) (hi : IsZero ((homologyFunctor C i).obj T.obj₂))
    (hj : IsZero ((homologyFunctor C j).obj T.obj₂)) :
    IsIso (HomologySequence.δ T i j hij) := by
  have : Mono (HomologySequence.δ T i j hij) :=
    (HomologySequence.exact₃ T hT i j hij).mono_g (hi.eq_of_src _ _)
  have : Epi (HomologySequence.δ T i j hij) :=
    (HomologySequence.exact₁ T hT i j hij).epi_f (hj.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- After a vanishing middle term the homology is the kernel of the next map. -/
theorem nonempty_homology_iso_kernel {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (i j : ℤ) (hij : i + 1 = j) (hi : IsZero ((homologyFunctor C i).obj T.obj₂)) :
    Nonempty ((homologyFunctor C i).obj T.obj₃ ≅ kernel ((homologyFunctor C j).map T.mor₁)) := by
  have : Mono (HomologySequence.δ T i j hij) :=
    (HomologySequence.exact₃ T hT i j hij).mono_g (hi.eq_of_src _ _)
  exact ⟨(HomologySequence.exact₁ T hT i j hij).fIsKernel.conePointUniqueUpToIso
    (limit.isLimit _)⟩

variable {A : Type u₂} [Category.{v₂} A] [Abelian A] [HasDerivedCategory.{w₂} A]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B : Type u₄} [Category.{v₄} B] [Abelian B] [HasDerivedCategory.{w₄} B]
  (Φ : DerivedCategory A' ⥤ DerivedCategory C) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (Ψ : DerivedCategory A ⥤ DerivedCategory B) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  (E : A ⥤ A') [PreservesFiniteLimits E] [PreservesFiniteColimits E] [E.Additive]
  (E' : B ⥤ C) [PreservesFiniteLimits E'] [E'.Additive]
  (hΦ : ∀ M : A', (Φ.obj ((singleFunctor A' 0).obj M)).IsLE 0)
  (hΨ : ∀ M : A, (Ψ.obj ((singleFunctor A 0).obj M)).IsLE 0)
  (e : E ⋙ singleFunctor A' 0 ⋙ Φ ⋙ homologyFunctor C 0 ≅
    singleFunctor A 0 ⋙ Ψ ⋙ homologyFunctor B 0 ⋙ E')
  (eff : ∀ M : A, ∃ (Q : A) (π : Q ⟶ M), Epi π ∧ ∀ i : ℤ, i < 0 →
    IsZero ((homologyFunctor C i).obj (Φ.obj ((singleFunctor A' 0).obj (E.obj Q)))) ∧
      IsZero ((homologyFunctor B i).obj (Ψ.obj ((singleFunctor A 0).obj Q))))

include hΦ hΨ e eff in
/-- **The exchange.** The cohomology of `Φ` at `E M` is the image by `E'` of that of `Ψ` at `M`. -/
theorem nonempty_homology_exchange_of_effaceable (M : A) (i : ℤ) :
    Nonempty ((homologyFunctor C i).obj (Φ.obj ((singleFunctor A' 0).obj (E.obj M))) ≅
      E'.obj ((homologyFunctor B i).obj (Ψ.obj ((singleFunctor A 0).obj M)))) := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  rotate_left
  · exact ⟨e.app M⟩
  · have := hΦ (E.obj M)
    have := hΨ M
    exact ⟨(isZero_of_isLE _ 0 i hi).iso
      (E'.map_isZero (isZero_of_isLE (Ψ.obj ((singleFunctor A 0).obj M)) 0 i hi))⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -((n + 1 : ℕ) : ℤ) := ⟨(-i).toNat - 1, by omega⟩
  clear hi
  induction n generalizing M with
  | zero =>
    obtain ⟨Q, π, _, hQ⟩ := eff M
    let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hS' := hS.map_of_exact E
    obtain ⟨a⟩ := nonempty_homology_iso_kernel (Φ.map_distinguished _ hS'.singleTriangle_distinguished)
      (-((0 + 1 : ℕ) : ℤ)) 0 (by omega) (hQ _ (by omega)).1
    obtain ⟨b⟩ := nonempty_homology_iso_kernel (Ψ.map_distinguished _ hS.singleTriangle_distinguished)
      (-((0 + 1 : ℕ) : ℤ)) 0 (by omega) (hQ _ (by omega)).2
    exact ⟨a ≪≫ kernel.mapIso _ _ (e.app S.X₁) (e.app S.X₂) (e.hom.naturality S.f) ≪≫
      (PreservesKernel.iso E' _).symm ≪≫ E'.mapIso b.symm⟩
  | succ n ih =>
    obtain ⟨Q, π, _, hQ⟩ := eff M
    let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hS' := hS.map_of_exact E
    obtain ⟨a⟩ := ih S.X₁
    have hδ := isIso_homologySequence_δ (Φ.map_distinguished _ hS'.singleTriangle_distinguished)
      (-((n + 1 + 1 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) (by omega) (hQ _ (by omega)).1
      (hQ _ (by omega)).1
    have hδ' := isIso_homologySequence_δ (Ψ.map_distinguished _ hS.singleTriangle_distinguished)
      (-((n + 1 + 1 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) (by omega) (hQ _ (by omega)).2
      (hQ _ (by omega)).2
    exact ⟨@asIso _ _ _ _ _ hδ ≪≫ a ≪≫ E'.mapIso (@asIso _ _ _ _ _ hδ').symm⟩

end LanglandsSatake

end
