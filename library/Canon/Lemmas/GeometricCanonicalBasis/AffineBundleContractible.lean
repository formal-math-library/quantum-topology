import Canon.Lemmas.GeometricCanonicalBasis.AffineBundle
import Canon.Lemmas.GeometricCanonicalBasis.IsContractible

/-!
# Bundles of affine spaces are contractible, locally on the base
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X X' Y S : Scheme.{u}}

namespace AdicComplex.IsContractible

/-- The projection from an affine space is contractible. -/
theorem affineSpace (P : Type u) (S : Scheme.{u}) : IsContractible (𝔸(P; S) ↘ S) := by
  let q := 𝔸(PUnit.{u + 1}; 𝔸(P; S)) ↘ 𝔸(P; S)
  let v (p : P) : Γ(𝔸(PUnit.{u + 1}; 𝔸(P; S)), ⊤) :=
    AffineSpace.coord _ PUnit.unit * q.appTop (AffineSpace.coord S p)
  have h (c : PUnit.{u + 1} → Γ(𝔸(P; S), ⊤)) (p : P) :
      (AffineSpace.homOfVector (𝟙 _) c).appTop (v p) = c PUnit.unit * AffineSpace.coord S p := by
    rw [map_mul, AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
    rfl
  refine ⟨AffineSpace.homOfVector (𝟙 S) 0, AffineSpace.homOfVector (q ≫ 𝔸(P; S) ↘ S) v,
    AffineSpace.homOfVector_over _ _, AffineSpace.homOfVector_over _ _, ?_, ?_⟩
  · rw [AffineSpace.comp_homOfVector]
    refine AffineSpace.hom_ext ?_ fun p ↦ ?_
    · rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over_assoc, Category.id_comp]
    · rw [AffineSpace.homOfVector_appTop_coord, Function.comp_apply, h]
      exact one_mul _
  · rw [AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector]
    refine AffineSpace.hom_ext ?_ fun p ↦ ?_
    · rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over,
        AffineSpace.homOfVector_over_assoc, Category.comp_id, Category.id_comp]
    · rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord,
        Function.comp_apply, Function.comp_apply, h, Pi.zero_apply, Pi.zero_apply, zero_mul,
        map_zero]

/-- Contractible morphisms are stable under isomorphisms. -/
theorem of_iso {a : X ⟶ Y} (ha : IsContractible a) (e : X' ≅ X) : IsContractible (e.hom ≫ a) := by
  obtain ⟨s, H, hs, hH, h₁, h₀⟩ := ha
  have h {c' : PUnit.{u + 1} → Γ(X', ⊤)} {c : PUnit.{u + 1} → Γ(X, ⊤)}
      (hc : ∀ x, e.hom.appTop (c x) = c' x) : AffineSpace.homOfVector (𝟙 X') c' ≫
        AffineSpace.map _ e.hom = e.hom ≫ AffineSpace.homOfVector (𝟙 X) c := by
    rw [AffineSpace.comp_homOfVector]
    refine AffineSpace.hom_ext (by simp) fun p ↦ ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
    exact (hc p).symm
  refine ⟨s ≫ e.inv, AffineSpace.map _ e.hom ≫ H ≫ e.inv, by simp [hs], ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc, hH, AffineSpace.map_over_assoc]
  · rw [← Category.assoc, h (c' := 1) (c := 1) fun _ ↦ map_one _, Category.assoc,
      reassoc_of% h₁, e.hom_inv_id]
  · rw [← Category.assoc, h (c' := 0) (c := 0) fun _ ↦ map_zero _, Category.assoc,
      reassoc_of% h₀, Category.assoc]

end AdicComplex.IsContractible

/-- Bundles of affine spaces are contractible, locally on the base. -/
theorem IsAffineBundle.exists_isContractible {g : X ⟶ Y} {e : ℕ} (hg : IsAffineBundle g e) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ AdicComplex.IsContractible (g ∣_ U) := by
  obtain ⟨U, hy, P, _, x, -, sq⟩ := hg y
  refine ⟨U, hy, ?_⟩
  rw [← (isPullback_morphismRestrict g U).flip.isoIsPullback_hom_snd _ _ sq]
  exact (AdicComplex.IsContractible.affineSpace P U).of_iso _

end ComparisonTheorems.GeometricCanonicalBasis
