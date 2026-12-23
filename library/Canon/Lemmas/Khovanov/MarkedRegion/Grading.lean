/-
The local relations between decorated cobordisms over a region of the plane are homogeneous.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces
import Canon.Lemmas.Khovanov.MarkedRegion.EulerCharacteristic

/-!
# The local relations are homogeneous

The Euler characteristic of a surface minus twice the number of its dots is the same for all the
decorated cobordisms that occur in one of the relations.  So the morphisms have homogeneous parts.

## Main result

* `Supplements.MarkedRegion.Hom.exists_homogeneousPart`
-/

open Set AlgebraicTopology FurtherNotions BarNatan.EmbeddedCob3 ComparisonTheorems.WehrliEmbedded
open FurtherNotions.AnnularCobordism (IsWindow sphere neck caps isCompact_sphere isConnected_sphere
  eulerCharacteristic_sphere exists_isCompact_core)

namespace Supplements.MarkedRegion

variable {R : MarkedRegion} {O₁ O₂ : R.Curve}

namespace DecoratedCobordism

variable {X Y : DecoratedCobordism O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ} {A B : Set (ℂ × ℝ)}

/-- Isotopic decorated cobordisms have the same Euler characteristic and the same number of dots. -/
theorem Isotopic.eulerCharacteristic_eq (h : X.Isotopic Y) :
    eulerCharacteristic X.surface = eulerCharacteristic Y.surface ∧
      X.dots.ncard = Y.dots.ncard := by
  obtain ⟨H, -, h1, h2⟩ := h
  rw [← h1, ← h2, ncard_image_of_injective _ (H 1).injective]
  exact ⟨eulerCharacteristic_eq_of_homeomorph ((H 1).image _), rfl⟩

/-- If there is one dot more in the ball, there is one dot more. -/
theorem ncard_dots_of_agreeOff (hX : X.LooksLike e A {p}) (hY : Y.LooksLike e B ∅)
    (h : X.dots \ range e = Y.dots \ range e) : X.dots.ncard = Y.dots.ncard + 1 := by
  have h1 : X.dots ∩ range e = {e p} := by
    rw [← image_preimage_eq_inter_range, hX.2, image_singleton]
  have h2 : Disjoint Y.dots (range e) := by
    rw [disjoint_iff_inter_eq_empty, ← image_preimage_eq_inter_range, hY.2, image_empty]
  rw [← inter_union_sdiff X.dots (range e), h, h1, h2.sdiff_eq_left, singleton_union,
    ncard_insert_of_notMem (disjoint_right.1 h2 ⟨p, rfl⟩) Y.finite_dots]

/-- A split sphere has Euler characteristic two. -/
theorem eulerCharacteristic_of_sphere (he : R.IsBall e) (hX : e ⁻¹' X.surface = sphere)
    (hY : e ⁻¹' Y.surface = ∅) (h : X.surface \ range e = Y.surface \ range e) :
    eulerCharacteristic X.surface = eulerCharacteristic Y.surface + 2 := by
  have emb := IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  have h1 : Disjoint Y.surface (range e) := by
    rw [disjoint_iff_inter_eq_empty, ← image_preimage_eq_inter_range, hY, image_empty]
  have h2 : X.surface = e '' sphere ∪ Y.surface := by
    rw [← inter_union_sdiff X.surface (range e), h, h1.sdiff_eq_left,
      ← image_preimage_eq_inter_range, hX]
  have h3 := h1.symm.mono_left (image_subset_range e sphere)
  have hc := (isCompact_sphere.image emb.continuous).isClosed
  obtain ⟨N, hN⟩ := X.exists_isHomologyFinite
  rw [h2] at hN ⊢
  rw [eulerCharacteristic_union_of_isClosed hc Y.isCompact.isClosed h3
    (isHomologyFinite_left_of_union hc Y.isCompact.isClosed h3 hN)
    (isHomologyFinite_left_of_union Y.isCompact.isClosed hc h3.symm (by rwa [union_comm])),
    ← eulerCharacteristic_eq_of_homeomorph (emb.isEmbedding.homeomorphImage sphere),
    eulerCharacteristic_sphere, add_comm]

/-- Cutting a neck adds two to the Euler characteristic. -/
theorem eulerCharacteristic_of_neck (he : R.IsBall e) (hX : e ⁻¹' X.surface = neck)
    (hY : e ⁻¹' Y.surface = caps) (h : X.surface \ range e = Y.surface \ range e) :
    eulerCharacteristic Y.surface = eulerCharacteristic X.surface + 2 := by
  have emb := IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  obtain ⟨N, hN⟩ := X.exists_isHomologyFinite
  obtain ⟨B, hB, hBc, h1, h2, h3, h4, h5⟩ := exists_isCompact_core emb hX hY h
  exact eulerCharacteristic_eq_add_two emb.isOpen_range hBc.isClosed hB h1 hN h2 h3 h4 h5

end DecoratedCobordism

/-- **The part of a morphism in a degree**: a linear map that keeps the decorated cobordisms whose
Euler characteristic minus twice the number of dots is `n`, and that takes the others to zero. -/
theorem Hom.exists_homogeneousPart (O₁ O₂ : R.Curve) (n : ℤ) :
    ∃ P : Hom O₁ O₂ →ₗ[ZMod 2] Hom O₁ O₂, ∀ S, P (mk S) =
      if eulerCharacteristic S.surface - 2 * S.dots.ncard = n then mk S else 0 := by
  let f : (DecoratedCobordism O₁ O₂ →₀ ZMod 2) →ₗ[ZMod 2] Hom O₁ O₂ :=
    Finsupp.linearCombination (ZMod 2) fun S =>
      if eulerCharacteristic S.surface - 2 * S.dots.ncard = n then mk S else 0
  have hf : ∀ S, f (.single S 1) =
      if eulerCharacteristic S.surface - 2 * S.dots.ncard = n then mk S else 0 := fun S => by
    simp [f]
  refine ⟨Submodule.liftQ _ f (Submodule.span_le.2 fun x hx => ?_), fun S => hf S⟩
  show f x = 0
  have hx0 := mk_eq_zero hx
  rcases hx with ⟨X, Y, h, rfl⟩ | ⟨e, he, ⟨X, h, rfl⟩ | ⟨X, Y, p, hX, hY, h, rfl⟩ |
    ⟨X, Y, Z, p, q, hp, hq, hX, hY, hZ, hXY, hXZ, rfl⟩⟩
  · rw [map_sub, hf, hf, h.eulerCharacteristic_eq.1, h.eulerCharacteristic_eq.2,
      mk_eq_of_isotopic h, sub_self]
  · rw [hf, show mk X = 0 from hx0, ite_self]
  · have h1 := DecoratedCobordism.eulerCharacteristic_of_sphere he hX.1 hY.1 h.1
    have h2 := DecoratedCobordism.ncard_dots_of_agreeOff hX hY h.2
    have h3 : mk X = mk Y := sub_eq_zero.1 hx0
    rw [map_sub, hf, hf, h1, h2, h3, sub_eq_zero]
    congr 2
    push_cast
    ring
  · have h1 := DecoratedCobordism.eulerCharacteristic_of_neck he hX.1 hY.1 hXY.1
    have h2 := DecoratedCobordism.ncard_dots_of_agreeOff hY hX hXY.2.symm
    have h1' := DecoratedCobordism.eulerCharacteristic_of_neck he hX.1 hZ.1 hXZ.1
    have h2' := DecoratedCobordism.ncard_dots_of_agreeOff hZ hX hXZ.2.symm
    have h3 : mk X = mk Y + mk Z := sub_eq_zero.1 hx0
    have h4 : ∀ a b : ℤ, a + 2 - 2 * (b + 1) = a - 2 * b := fun a b => by ring
    rw [map_sub, map_add, hf, hf, hf, h1, h2, h1', h2', h3, sub_eq_zero]
    push_cast
    rw [h4]
    split_ifs <;> simp

end Supplements.MarkedRegion
