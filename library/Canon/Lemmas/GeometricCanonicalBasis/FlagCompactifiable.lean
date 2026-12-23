import Canon.Lemmas.GeometricCanonicalBasis.CompactifiableLine
import Canon.Lemmas.GeometricCanonicalBasis.FlagForget
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood
import Canon.Lemmas.GeometricCanonicalBasis.FlagLine
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper

/-!
# The schemes of stable flags are compactifiable

A representation with a stable flag consists of a flag and of the coordinates of the representation,
so the scheme of stable flags is a closed subscheme of an affine space over a scheme of flags.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] [IsAlgClosed k] [NeZero (ℓ : k)] {m : ℕ} {d : I → ℕ} {ν : Fin m → I → ℕ}

/-- The scheme of stable flags is compactifiable over the base field. -/
theorem isCompactifiable_flagMap_over :
    IsCompactifiable ℓ k (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) := by
  let p := flagForget out inn k d ν (PEmpty.elim : PEmpty.{u + 1} → Ω)
  let f := flagMap (out ∘ (PEmpty.elim : PEmpty.{u + 1} → Ω)) (inn ∘ PEmpty.elim) k d ν
  let q := f ≫ (repSpace _ _ k d ↘ Spec (.of k))
  let L := AffineSpace.homOfVector p fun b => (flagMap out inn k d ν).appTop (AffineSpace.coord _ b)
  have hL₀ : L ≫ (𝔸(_; _) ↘ _) = p := AffineSpace.homOfVector_over _ _
  have hp : p ≫ q = flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) := by
    rw [← repForget_over (PEmpty.elim : PEmpty.{u + 1} → Ω), ← flagForget_flagMap_assoc]
  have hL : L ≫ AffineSpace.map _ q = flagMap out inn k d ν := by
    refine AffineSpace.hom_ext ?_ fun b => ?_
    · rw [Category.assoc, AffineSpace.map_over, reassoc_of% hL₀, hp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  have : IsProper f := isProper_flagMap ..
  have : IsSeparated (AffineSpace.map (Σ h : Ω, Fin (d (inn h)) × Fin (d (out h))) q) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map q).flip inferInstance
  have : IsClosedImmersion L := by
    refine (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨?_, ⟨fun x y h => ?_⟩⟩
    · have : IsProper (L ≫ AffineSpace.map _ q) := hL ▸ isProper_flagMap ..
      exact .of_comp L (AffineSpace.map _ q)
    · refine hom_flagScheme_ext ?_ fun i => ?_
      · rw [← hL, reassoc_of% h]
      · have hxy : x ≫ p = y ≫ p := by rw [← hL₀, reassoc_of% h]
        rw [← flagPoint_comp_flagForget (PEmpty.elim : PEmpty.{u + 1} → Ω) x,
          ← flagPoint_comp_flagForget (PEmpty.elim : PEmpty.{u + 1} → Ω) y]
        exact congrArg (flagPoint · i) hxy
  have : IsIso (repSpace (out ∘ (PEmpty.elim : PEmpty.{u + 1} → Ω)) (inn ∘ PEmpty.elim) k d ↘
    Spec (.of k)) := isIso_repSpace_over isEmptyElim
  have : IsCompactifiable ℓ k q := (MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _
    (isGood_flagMap (NeZero.ne _) ν) (.of_isClosedImmersion _)).isCompactifiable (𝟙 _)
  rw [← hp, ← hL₀, Category.assoc]
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
