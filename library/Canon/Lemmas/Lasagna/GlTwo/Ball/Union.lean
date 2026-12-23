/-
Unions of disjoint cobordisms, and products between two unions of the same points.
-/
import Canon.Lemmas.Lasagna.GlTwo.Split.Union

/-!
# Disjoint unions

Two cobordisms with disjoint surfaces have a union.  Two links with the same points and the same
velocities are joined by a product, so the groupings and orders of a union of three are.

## Main results

* `Lasagna.GlTwo.exists_isUnionOf_disjoint`: unions;
* `Lasagna.GlTwo.exists_isProductOver_append_assoc`, `exists_isProductOver_append_swap`;
* `IsUnionOf.cover_swap`: the two orders of three parts have one orientation.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L L' K K' M M' W W' U U' V V' X Y Z : SpaceLink}

/-- **Cobordisms with disjoint surfaces have a union.** -/
theorem exists_isUnionOf_disjoint (S : Knot.LinkCobordism L.2 L'.2)
    (S' : Knot.LinkCobordism K.2 K'.2) (hd : Disjoint S.carrier S'.carrier)
    (h : ∀ i j s t, L.2 i s ≠ K.2 j t) (h' : ∀ i j s t, L'.2 i s ≠ K'.2 j t) :
    ∃ T : Knot.LinkCobordism (L.2.append K.2 h) (L'.2.append K'.2 h'),
      IsUnionOf (U := ⟨_, L.2.append K.2 h⟩) (U' := ⟨_, L'.2.append K'.2 h'⟩) T S S' := by
  obtain ⟨O, O', hO, hO', hS, hS', hOO⟩ :=
    normal_separation (isClosed_cobordism S) (isClosed_cobordism S') hd
  exact exists_isUnionOf_of_open hO hO' hOO S S' hS hS' h h'

/-- Links with the same points and velocities are joined by a product. -/
theorem exists_isProductOver_of_velocity (hc : X.2.carrier = Y.2.carrier)
    (hv : ∀ x ∈ X.2.carrier, X.2.velocityAt x = Y.2.velocityAt x) :
    ∃ C : Knot.LinkCobordism X.2 Y.2, IsProductOver C := by
  refine ⟨Knot.LinkCobordism.cylinderTo X.2 Y.2 hc fun x => ?_, fun _ _ => Iff.rfl⟩
  by_cases hx : x ∈ X.2.carrier
  · exact hv x hx
  · have hX : ¬ ∃ i s, X.2 i s = x := fun ⟨i, s, e⟩ => hx (mem_iUnion.2 ⟨i, s, e⟩)
    have hY : ¬ ∃ i s, Y.2 i s = x := fun ⟨i, s, e⟩ => hx (hc ▸ mem_iUnion.2 ⟨i, s, e⟩)
    rw [Knot.Link.velocityAt, dif_neg hX, Knot.Link.velocityAt, dif_neg hY]

/-- The two groupings of three disjoint links are joined by a product. -/
theorem exists_isProductOver_append_assoc (hLK : ∀ i j s t, L.2 i s ≠ K.2 j t)
    (hKM : ∀ i j s t, K.2 i s ≠ M.2 j t) (h₁ : ∀ i j s t, (L.2.append K.2 hLK) i s ≠ M.2 j t)
    (h₂ : ∀ i j s t, L.2 i s ≠ (K.2.append M.2 hKM) j t) :
    ∃ C : Knot.LinkCobordism ((L.2.append K.2 hLK).append M.2 h₁)
        (L.2.append (K.2.append M.2 hKM) h₂),
      IsProductOver (L := ⟨_, (L.2.append K.2 hLK).append M.2 h₁⟩)
        (M := ⟨_, L.2.append (K.2.append M.2 hKM) h₂⟩) C := by
  obtain ⟨a₁, a₁'⟩ := velocityAt_append ⟨_, L.2.append K.2 hLK⟩ M h₁
  obtain ⟨b₁, b₁'⟩ := velocityAt_append L K hLK
  obtain ⟨a₂, a₂'⟩ := velocityAt_append L ⟨_, K.2.append M.2 hKM⟩ h₂
  obtain ⟨b₂, b₂'⟩ := velocityAt_append K M hKM
  refine exists_isProductOver_of_velocity (X := ⟨_, (L.2.append K.2 hLK).append M.2 h₁⟩)
    (Y := ⟨_, L.2.append (K.2.append M.2 hKM) h₂⟩)
    (by simp only [Knot.Link.carrier_append, union_assoc]) fun x hx => ?_
  simp only [Knot.Link.carrier_append, mem_union] at hx
  rcases hx with (hx | hx) | hx
  · rw [a₁ x (by simp [Knot.Link.carrier_append, hx]), b₁ x hx, a₂ x hx]
  · rw [a₁ x (by simp [Knot.Link.carrier_append, hx]), b₁' x hx,
      a₂' x (by simp [Knot.Link.carrier_append, hx]), b₂ x hx]
  · rw [a₁' x hx, a₂' x (by simp [Knot.Link.carrier_append, hx]), b₂' x hx]

/-- The two orders of two disjoint links are joined by a product. -/
theorem exists_isProductOver_append_comm (hKM : ∀ i j s t, K.2 i s ≠ M.2 j t)
    (hMK : ∀ i j s t, M.2 i s ≠ K.2 j t) :
    ∃ C : Knot.LinkCobordism (K.2.append M.2 hKM) (M.2.append K.2 hMK),
      IsProductOver (L := ⟨_, K.2.append M.2 hKM⟩) (M := ⟨_, M.2.append K.2 hMK⟩) C := by
  obtain ⟨a, a'⟩ := velocityAt_append K M hKM
  obtain ⟨b, b'⟩ := velocityAt_append M K hMK
  refine exists_isProductOver_of_velocity (X := ⟨_, K.2.append M.2 hKM⟩)
    (Y := ⟨_, M.2.append K.2 hMK⟩)
    (by simp only [Knot.Link.carrier_append, union_comm]) fun x hx => ?_
  simp only [Knot.Link.carrier_append, mem_union] at hx
  rcases hx with hx | hx
  · rw [a x hx, b' x hx]
  · rw [a' x hx, b x hx]

/-- The two orders of three disjoint links are joined by a product. -/
theorem exists_isProductOver_append_swap (hLK : ∀ i j s t, L.2 i s ≠ K.2 j t)
    (hLM : ∀ i j s t, L.2 i s ≠ M.2 j t) (h₁ : ∀ i j s t, (L.2.append K.2 hLK) i s ≠ M.2 j t)
    (h₂ : ∀ i j s t, (L.2.append M.2 hLM) i s ≠ K.2 j t) :
    ∃ C : Knot.LinkCobordism ((L.2.append K.2 hLK).append M.2 h₁)
        ((L.2.append M.2 hLM).append K.2 h₂),
      IsProductOver (L := ⟨_, (L.2.append K.2 hLK).append M.2 h₁⟩)
        (M := ⟨_, (L.2.append M.2 hLM).append K.2 h₂⟩) C := by
  obtain ⟨a₁, a₁'⟩ := velocityAt_append ⟨_, L.2.append K.2 hLK⟩ M h₁
  obtain ⟨b₁, b₁'⟩ := velocityAt_append L K hLK
  obtain ⟨a₂, a₂'⟩ := velocityAt_append ⟨_, L.2.append M.2 hLM⟩ K h₂
  obtain ⟨b₂, b₂'⟩ := velocityAt_append L M hLM
  refine exists_isProductOver_of_velocity (X := ⟨_, (L.2.append K.2 hLK).append M.2 h₁⟩)
    (Y := ⟨_, (L.2.append M.2 hLM).append K.2 h₂⟩)
    (by simp only [Knot.Link.carrier_append, union_right_comm]) fun x hx => ?_
  simp only [Knot.Link.carrier_append, mem_union] at hx
  rcases hx with (hx | hx) | hx
  · rw [a₁ x (by simp [Knot.Link.carrier_append, hx]), b₁ x hx,
      a₂ x (by simp [Knot.Link.carrier_append, hx]), b₂ x hx]
  · rw [a₁ x (by simp [Knot.Link.carrier_append, hx]), b₁' x hx, a₂' x hx]
  · rw [a₁' x hx, a₂ x (by simp [Knot.Link.carrier_append, hx]), b₂' x hx]

/-- The two orders of three parts have one orientation. -/
theorem IsUnionOf.cover_swap {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} {S'' : Knot.LinkCobordism M.2 M'.2}
    {R : Knot.LinkCobordism W.2 W'.2} {R' : Knot.LinkCobordism X.2 Y.2}
    {T : Knot.LinkCobordism U.2 U'.2} {T' : Knot.LinkCobordism V.2 V'.2}
    (hR : IsUnionOf R S S') (hT : IsUnionOf T R S'') (hR' : IsUnionOf R' S S'')
    (hT' : IsUnionOf T' R' S') :
    T.carrier = T'.carrier ∧ ∀ p ∈ T.carrier, ∃ O ξ,
      Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
        Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O := by
  refine ⟨by rw [hT.1, hR.1, hT'.1, hR'.1, union_right_comm], fun p hp => ?_⟩
  rw [hT.1, hR.1] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S.exists_chart' p hp
    exact ⟨O, ξ, hT.2.1 O ξ (hR.2.1 O ξ hξ), hT'.2.1 O ξ (hR'.2.1 O ξ hξ), hpξ⟩
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S'.exists_chart' p hp
    exact ⟨O, ξ, hT.2.1 O ξ (hR.2.2 O ξ hξ), hT'.2.2 O ξ hξ, hpξ⟩
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S''.exists_chart' p hp
    exact ⟨O, ξ, hT.2.2 O ξ hξ, hT'.2.1 O ξ (hR'.2.2 O ξ hξ), hpξ⟩

end Lasagna.GlTwo

end
