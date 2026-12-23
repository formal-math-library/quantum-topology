/-
Disjoint unions of twisted spaces whose necks are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinSymm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedRests
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumUnion

/-!
# Necks of a disjoint union

Each of finitely many twisted spaces contains a neck.  If the necks of their disjoint union are cut
and joined in another way, then each of the spaces is obtained from the new space in this way.

## Main result

* `FurtherProofs.PropertyP.TwistedSpace.IsSum.exists_isJoin`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold TopologicalSpace Topology

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedSpace

variable {α : Type} {P : Piece (Fin 2 → ℤˣ) pairTwist} {τ : P → ℝ}
  {X : α → TwistedSpace} {Z Y : TwistedSpace} {j : ∀ a, (X a).toPiece → Z.toPiece}
  {k : ∀ a, P → (X a).toPiece} {π : α × Bool → α} {c : α → P → Y.toPiece} {V : Opens Z.toPiece}
  {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : Z.toPiece.restrict V hV → Y.toPiece}
  {π' : α → Unit × Bool → α}

/-- The parts of a disjoint union are closed. -/
theorem IsSum.isClosed_range (hZ : Z.IsSum X j) (a : α) : IsClosed (range (j a)) := by
  have h1 : (range (j a))ᶜ = ⋃ (b) (_ : b ≠ a), range (j b) := by
    ext x
    obtain ⟨⟨b, x⟩, rfl⟩ := hZ.bijective.2 x
    have h1 : ∀ b', j b x ∈ range (j b') ↔ b' = b := fun b' => by
      constructor
      · rintro ⟨y, hy⟩
        exact congrArg Sigma.fst (hZ.bijective.1 (a₁ := ⟨b', y⟩) (a₂ := ⟨b, x⟩) hy)
      · rintro rfl
        exact ⟨x, rfl⟩
    simp only [mem_compl_iff, mem_iUnion, h1, exists_prop, exists_eq_right]
    exact ne_comm
  exact isOpen_compl_iff.1 (h1 ▸ isOpen_iUnion fun b => isOpen_iUnion fun _ =>
    (hZ.isEmbedding b).isPart.isOpenEmbedding.isOpen_range)

/-- **The parts of a disjoint union before their necks are joined in another way.** -/
theorem IsSum.exists_isJoin (hZ : Z.IsSum X j) (hk : ∀ a, Piece.IsPart (k a))
    (h : Piece.IsJoin τ (fun a y => j a (k a y)) π c ι)
    (hVe : ∀ x, x ∈ V ↔ ∀ a y, τ y = 0 → j a (k a y) ≠ x)
    (hπ : ∀ a l, π (π' a l, l.2) = a) (hD : ∀ a D, Piece.IsSide {x | ∀ y, τ y = 0 → k a y ≠ x} D →
      D.Nonempty → ∀ t, ∃ x ∈ D, t < (X a).time x)
    (hι : ∃ r, ∀ x : V, Y.time (ι x) = lateTime (Z.time x.1 - r) ∧
      (r < Z.time x.1 → Piece.IsRotationAt ι x)) :
    ∃ (U : α → Opens Y.toPiece) (hU : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ U a, g • x ∈ U a)
      (ι' : ∀ a, Y.toPiece.restrict (U a) (hU a) → (X a).toPiece),
      (∀ a, Piece.IsJoin τ c (π' a) (fun _ => k a) (ι' a)) ∧
      (∀ a a' x, x ∈ U a → x ∈ U a' → a = a') ∧
      (∀ x, (∀ a, x ∉ U a) → ∃ i y, τ y = 0 ∧ c i y = x) ∧
      (∀ D, Piece.IsSide {x | ∀ i y, τ y = 0 → c i y ≠ x} D → D.Nonempty →
        ∀ t, ∃ x ∈ D, t < Y.time x) ∧
      ∀ a, ∃ C, IsCompact C ∧ ∀ x : U a, ι' a x ∉ C → Piece.IsRotationAt (ι' a) x := by
  have hjj : ∀ {a a' x x'}, j a x = j a' x' → a = a' := fun {a a' x x'} hx =>
    congrArg Sigma.fst (hZ.bijective.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨a', x'⟩) hx)
  choose U hU ι' h1 h2 h3 using fun a => h.exists_symm hVe (hZ.isEmbedding a).isPart
    (hZ.isClosed_range a) (σ := fun _ : Unit => a) (fun _ _ _ => rfl) (k := fun _ => k a)
    (fun _ => hk a) (fun _ _ => rfl) (fun i y ⟨x, hx⟩ => ⟨(), hjj hx⟩) (π' := π' a) (hπ a)
  have hj : ∀ a r, IsCompact {x | Z.time (j a x) ≤ r} := fun a r =>
    (IsClosedEmbedding.mk (hZ.isEmbedding a).isPart.isOpenEmbedding.isEmbedding
      (hZ.isClosed_range a)).isCompact_preimage (Z.isEndSystem.isCompact_le r)
  obtain ⟨r, hr⟩ := hι
  refine ⟨U, hU, ι', h1, fun a a' x hx hx' => ?_, fun x hx => ?_, fun D hS hD0 t => ?_, fun a => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (h2 a x).1 hx
    obtain ⟨y', hy', h4⟩ := (h2 a' _).1 hx'
    exact hjj (congrArg Subtype.val (h.isPart.injective h4)).symm
  · by_contra! h4
    obtain ⟨⟨z, hz⟩, rfl⟩ := (h.mem_range_iff x).2 h4
    obtain ⟨⟨a, z⟩, rfl⟩ := hZ.bijective.2 z
    exact hx a ((h2 a _).2 ⟨z, hz, rfl⟩)
  · obtain ⟨y, hy⟩ := hD0
    obtain ⟨⟨z, hz⟩, rfl⟩ := (h.mem_range_iff y).2 fun i y hy' => hS.subset hy i y hy'
    obtain ⟨⟨a, z⟩, rfl⟩ := hZ.bijective.2 z
    have hja := (hZ.isEmbedding a).isPart
    let W : Opens (X a).toPiece := ⟨j a ⁻¹' V, V.isOpen.preimage hja.contMDiff.continuous⟩
    let g (x : W) : Y.toPiece := ι ⟨j a x, x.2⟩
    have hg : Continuous g := h.isPart.contMDiff.continuous.comp
      ((hja.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _)
    have hW : ∀ x, (∀ y, τ y = 0 → k a y ≠ x) → x ∈ W := fun x hx => by
      refine (hVe (j a x)).2 fun b w hw hwx => ?_
      obtain rfl : b = a := hjj hwx
      exact hx w hw (hja.injective hwx)
    have hW' : ∀ x ∈ W, ∀ y, τ y = 0 → k a y ≠ x := fun x hx w hw hwx =>
      (hVe (j a x)).1 hx a w hw (hwx ▸ rfl)
    obtain ⟨t', ht'⟩ := ((hj a (max (t + 2 + r) (2 + r))).image
      (X a).isEndSystem.contMDiff.continuous).bddAbove
    have h4 : Piece.IsSide {x | ∀ y, τ y = 0 → k a y ≠ x} (Subtype.val '' (g ⁻¹' D)) := by
      refine ⟨?_, W.isOpen.isOpenMap_subtype_val _ (hS.isOpen.preimage hg), ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩
        exact hW' x.1 x.2
      · convert W.isOpen.isOpenMap_subtype_val _ (hS.isOpen_diff.preimage hg) using 1
        ext x
        constructor
        · exact fun ⟨h4, h5⟩ => ⟨⟨x, hW x h4⟩, ⟨(h.mem_range_iff _).1 ⟨_, rfl⟩, fun h6 =>
            h5 ⟨_, h6, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨-, h4⟩, rfl⟩
          refine ⟨hW' x.1 x.2, ?_⟩
          rintro ⟨x', h5, h6⟩
          exact h4 (Subtype.ext h6 ▸ h5)
      · rintro g' _ ⟨x, hx, rfl⟩
        have h5 : j a (g' • x.1) = g' • j a x.1 := hja.map_smul g' x.1
        have h6 : g' • x.1 ∈ W := by
          show j a (g' • x.1) ∈ V
          exact h5 ▸ hV g' _ x.2
        refine ⟨⟨g' • x.1, h6⟩, ?_, rfl⟩
        have h7 : g ⟨g' • x.1, h6⟩ = g' • g x :=
          (congrArg ι (Subtype.ext h5)).trans (h.isPart.map_smul g' (⟨j a x, x.2⟩ : V))
        exact (h7 ▸ hS.smul_mem g' _ hx : _ ∈ D)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ := hD a _ h4 ⟨_, ⟨z, hz⟩, hy, rfl⟩ t'
    refine ⟨_, hx, ?_⟩
    have h5 : max (t + 2 + r) (2 + r) < Z.time (j a x) := by
      by_contra! h5
      exact hxt.not_ge (ht' ⟨x.1, h5, rfl⟩)
    obtain ⟨h6, h7⟩ := max_lt_iff.1 h5
    show t < Y.time (ι _)
    rw [(hr _).1, lateTime_of_ge (by linarith)]
    linarith
  · refine ⟨_, hj a r, fun x hx => ?_⟩
    have h4 : ∀ x : U a, ∃ hx : j a (ι' a x) ∈ V, ι ⟨_, hx⟩ = x.1 := fun x => by
      obtain ⟨y, hy, h4⟩ := (h2 a x.1).1 x.2
      have h5 : ι' a x = y := (congrArg (ι' a) (Subtype.ext h4.symm)).trans (h3 a y hy (h4 ▸ x.2))
      exact ⟨h5 ▸ hy, (congrArg ι (Subtype.ext (congrArg (j a) h5))).trans h4⟩
    choose h5 h6 using h4
    have hja := (hZ.isEmbedding a).isPart
    have h7 := hja.comp (h1 a).isPart
    have h8 := h7.isPart_codRestrict V hV h5
    have h9 : Piece.IsRotationAt (X := Y.toPiece.restrict (U a) (hU a))
        (Y := Z.toPiece.restrict V hV) (fun x => (⟨j a (ι' a x), h5 x⟩ : V)) x := by
      refine Piece.IsRotationAt.of_comp_left h.isPart h8 ?_ ((hr _).2 (not_le.1 hx))
      rw [show ι ∘ (fun x => (⟨j a (ι' a x), h5 x⟩ : V)) = Subtype.val from funext h6]
      exact (Piece.isEmbedding_val (U a) (hU a)).isRotationAt x
    have h10 := Piece.IsRotationAt.comp (Piece.isEmbedding_val V hV).isPart h8
      ((Piece.isEmbedding_val V hV).isRotationAt _) h9
    exact Piece.IsRotationAt.of_comp_left hja (h1 a).isPart h10 ((hZ.isEmbedding a).isRotationAt _)

end TwistedSpace

end FurtherProofs.PropertyP
