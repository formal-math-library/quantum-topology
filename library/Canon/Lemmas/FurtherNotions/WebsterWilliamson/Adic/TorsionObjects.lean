import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Torsion objects

The objects that a power of `ℓ` kills are closed under subobjects, quotients and extensions, and
additive functors keep them. A projective system that is torsion on an open substack is torsion on
the smaller ones.
-/

open CategoryTheory Limits WebsterWilliamson QuotientStack

namespace WebsterWilliamson.IsTorsion

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {ℓ : ℕ} {X Y : C}

theorem of_isZero (h : IsZero X) : IsTorsion ℓ X :=
  ⟨0, h.eq_of_src _ _⟩

/-- An additive functor keeps torsion objects. -/
theorem map (h : IsTorsion ℓ X) (G : C ⥤ D) [G.Additive] : IsTorsion ℓ (G.obj X) :=
  h.imp fun _ h ↦ by rw [← G.map_id, ← G.map_nsmul, h, G.map_zero]

/-- A faithful functor detects torsion objects. -/
theorem map_iff (G : C ⥤ D) [G.Additive] [G.Faithful] : IsTorsion ℓ (G.obj X) ↔ IsTorsion ℓ X :=
  ⟨fun h ↦ h.imp fun _ h ↦ G.map_injective (by rwa [G.map_nsmul, G.map_id, G.map_zero]),
    fun h ↦ h.map G⟩

theorem of_epi (h : IsTorsion ℓ X) (f : X ⟶ Y) [Epi f] : IsTorsion ℓ Y :=
  h.imp fun n hn ↦ by
    rw [← cancel_epi f, comp_zero, Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp f,
      ← Preadditive.nsmul_comp, hn, zero_comp]

theorem of_mono (h : IsTorsion ℓ Y) (f : X ⟶ Y) [Mono f] : IsTorsion ℓ X :=
  h.imp fun n hn ↦ by
    rw [← cancel_mono f, zero_comp, Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id f,
      ← Preadditive.comp_nsmul, hn, comp_zero]

theorem of_iso (h : IsTorsion ℓ X) (e : Y ≅ X) : IsTorsion ℓ Y :=
  h.of_mono e.hom

instance : (IsTorsion ℓ : ObjectProperty C).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso e.symm

/-- Extensions of torsion objects are torsion. -/
theorem of_exact {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C} (hS : S.Exact)
    (h₁ : IsTorsion ℓ S.X₁) (h₃ : IsTorsion ℓ S.X₃) : IsTorsion ℓ S.X₂ := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₃
  obtain ⟨A, π, _, x, hx⟩ := hS.exact_up_to_refinements (ℓ ^ n • 𝟙 S.X₂) (by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id S.g, ← Preadditive.comp_nsmul,
      hn, comp_zero])
  refine ⟨m + n, ?_⟩
  rw [← cancel_epi π, pow_add, mul_smul, Preadditive.comp_nsmul, hx, ← Category.id_comp S.f,
    ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, hm, zero_comp, comp_zero, comp_zero]

/-- Over a field of characteristic zero, torsion objects are zero. -/
theorem isZero (K : Type*) [Field K] [CharZero K] [Linear K C] (hℓ : ℓ ≠ 0) (h : IsTorsion ℓ X) :
    IsZero X := by
  obtain ⟨n, hn⟩ := h
  rw [← Nat.cast_smul_eq_nsmul K,
    smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (pow_ne_zero n hℓ))] at hn
  exact (IsZero.iff_id_eq_zero _).2 hn

end WebsterWilliamson.IsTorsion

/-- A projective system that is torsion on an open substack is torsion on the smaller ones. -/
theorem FurtherNotions.WebsterWilliamson.isTorsion_restriction_of_le {k : Type} [Field k] [Fintype k]
    {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
    [CommRing R] {U V : OpenPart S} (h : V.1 ≤ U.1) {ℓ : ℕ} {A : WeilSystem S F R}
    (hA : IsTorsion ℓ ((Weil.restriction F U R).obj A)) :
    IsTorsion ℓ ((Weil.restriction F V R).obj A) :=
  have := isIso_restriction_counit R h A
  ((hA.map (Weil.restriction F U R).leftAdjoint).map (Weil.restriction F V R)).of_iso
    (@asIso _ _ _ _ _ this).symm
