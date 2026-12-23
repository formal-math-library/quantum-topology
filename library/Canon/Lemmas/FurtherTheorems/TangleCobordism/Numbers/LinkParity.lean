/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Parity
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceOrientation
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Components

/-!
# The parity of a link cobordism

The surface of a link cobordism is oriented, so its Euler characteristic has the parity of the
number of its boundary circles.

## Main results

* `FurtherTheorems.TangleCobordism.even_eulerCharacteristic_add_add`
-/

open Set Manifold AlgebraicTopology
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- **The parity of a link cobordism**: the Euler characteristic of its surface has the parity of
the number of components of its ends. -/
theorem even_eulerCharacteristic_add_add (S : Knot.LinkCobordism L₀ L₁) :
    Even (eulerCharacteristic S.surface + (n₀ + n₁)) := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have _ := hm
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  obtain ⟨o, -⟩ := Knot.exists_orientation_of_wedge_neg (F := S.surface) inter_subset_left
    hsd.contMDiff hinj fun x => by
      obtain ⟨V, χ, h1, h2⟩ := S.exists_chart' x.1 x.2.1
      exact ⟨V, χ, h1, h2⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, h₁⟩ := S.top'
  -- the circles of the boundary
  let c : Fin n₀ ⊕ Fin n₁ → ℝ → S.surface := Sum.elim
    (fun i s => ⟨(L₀ i s, 0), ((h₀ 0 hε₀).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), le_rfl, zero_le_one⟩)
    fun i s => ⟨(L₁ i s, 1), ((h₁ 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), zero_le_one,
      le_rfl⟩
  have hcc : ∀ x, Continuous (c x) := by
    rintro (i | i)
    · exact ((L₀.contMDiff i).continuous.prodMk continuous_const).subtype_mk _
    · exact ((L₁.contMDiff i).continuous.prodMk continuous_const).subtype_mk _
  have hcp : ∀ x, Function.Periodic (c x) (2 * Real.pi) := by
    rintro (i | i) s
    · exact Subtype.ext (Prod.ext (L₀.periodic i s) rfl)
    · exact Subtype.ext (Prod.ext (L₁.periodic i s) rfl)
  have hne : ∀ x y, (range (c x) ∩ range (c y)).Nonempty → x = y := by
    rintro (i | i) (j | j) ⟨_, ⟨s, rfl⟩, t, ht⟩
    all_goals obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val ht)
    · exact congrArg Sum.inl (L₀.injective h1).1.symm
    · exact absurd h2 one_ne_zero
    · exact absurd h2 zero_ne_one
    · exact congrArg Sum.inr (L₁.injective h1).1.symm
  have hbdy : (𝓡∂ 2).boundary S.surface = ⋃ x, range (c x) := by
    rw [hbd]
    ext ⟨⟨x, t⟩, hx⟩
    constructor
    · rintro (h | h)
      all_goals
        have h : t = _ := h
        subst h
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (((h₀ 0 hε₀).1 _).1 hx.1)
        exact mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (((h₁ 1 (by linarith)).1 _).1 hx.1)
        exact mem_iUnion.2 ⟨Sum.inr i, s, rfl⟩
    · intro h
      obtain ⟨i | i, s, hs⟩ := mem_iUnion.1 h
      · exact Or.inl (congrArg (fun p : S.surface => p.1.2) hs).symm
      · exact Or.inr (congrArg (fun p : S.surface => p.1.2) hs).symm
  obtain ⟨e⟩ := nonempty_equiv_connectedComponents_of_eq_iUnion (fun x => isConnected_range (hcc x))
    (fun x => (hcp x).image_Icc Real.two_pi_pos 0 ▸
      (isCompact_Icc.image (hcc x)).isClosed) hbdy
  have hfin := Finite.of_equiv _ e
  have h := KhovanovStudies.LasagnaOne.even_eulerCharacteristic_add_boundary o
  have hq : Nat.card (Quot fun x y => (range (c x) ∩ range (c y)).Nonempty) = n₀ + n₁ := by
    rw [Nat.card_eq_of_bijective (Quot.lift id hne)
      ⟨by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg _ h, fun x => ⟨Quot.mk _ x, rfl⟩⟩]
    simp
  rwa [← Nat.card_congr e, hq, Nat.cast_add] at h

end FurtherTheorems.TangleCobordism
