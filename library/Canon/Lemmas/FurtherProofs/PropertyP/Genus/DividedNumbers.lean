/-
Numbers of two spaces with the same insertions in many disjoint open sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.EmptyPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces

/-!
# Insertions in many open sets

Two spaces contain the same open set.  If their numbers are proportional for insertions which lie in
one of many disjoint open subsets each, then they are so for all insertions in the union of these
subsets.

## Main results

* `FurtherProofs.PropertyP.Place.IsPartition.isImage`: images of divided surfaces are divided.
* `FurtherProofs.PropertyP.IsInvariant.number_eq_mul`
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Images of divided surfaces are divided. -/
theorem Place.IsPartition.isImage {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    {p p₁ p₂ : Place X} {p' p₁' p₂' : Place Y} (h : p.IsPartition p₁ p₂) (hf : InjOn f p.region)
    (hp : p.IsImage f p') (h₁ : p₁.IsImage f p₁') (h₂ : p₂.IsImage f p₂') :
    p'.IsPartition p₁' p₂' where
  disjoint := by
    rw [h₁.region_eq, h₂.region_eq]
    exact h.disjoint.image hf h.subset_left h.subset_right
  subset_left := by
    rw [h₁.region_eq, hp.region_eq]
    exact image_mono h.subset_left
  subset_right := by
    rw [h₂.region_eq, hp.region_eq]
    exact image_mono h.subset_right
  apply_left := by
    rw [h₁.region_eq]
    rintro _ ⟨x, hx, rfl⟩
    rw [h₁.apply_eq x hx, hp.apply_eq x (h.subset_left hx), h.apply_left x hx]
  apply_right := by
    rw [h₂.region_eq]
    rintro _ ⟨x, hx, rfl⟩
    rw [h₂.apply_eq x hx, hp.apply_eq x (h.subset_right hx), h.apply_right x hx]
  zeros_subset := by
    rw [hp.zeros_eq, h₁.region_eq, h₂.region_eq, ← image_union]
    exact image_mono h.zeros_subset

variable {n : Counting} {Y : Piece (Fin 2 → ℤˣ) pairTwist} {X X' : TwistedSpace} {U : Set Y}
  {f : Y → X.toPiece} {f' : Y → X'.toPiece} {𝒢 : Set (Set Y)} {r : ℚ}

/-- **Insertions in many disjoint open sets.** -/
theorem IsInvariant.number_eq_mul (hn : IsInvariant n) (hX : X.IsConnected) (hX' : X'.IsConnected)
    (hf : Piece.IsPartOn f U) (hf' : Piece.IsPartOn f' U)
    (hG : ∀ V ∈ 𝒢, IsOpen V ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (hGd : 𝒢.PairwiseDisjoint id)
    (h : ∀ l l₁ l₂, IsSeparated l → (∀ p ∈ l, p.region ⊆ U ∧ ∃ V ∈ 𝒢, p.zeros ⊆ V) →
      List.Forall₂ (Place.IsImage f) l l₁ → List.Forall₂ (Place.IsImage f') l l₂ →
      (n X' l₂ : ℚ) = r * n X l₁) {l l₁ l₂} (hl : IsSeparated l)
    (hlU : ∀ p ∈ l, p.region ⊆ U ∧ p.zeros ⊆ ⋃₀ 𝒢) (h₁ : List.Forall₂ (Place.IsImage f) l l₁)
    (h₂ : List.Forall₂ (Place.IsImage f') l l₂) : (n X' l₂ : ℚ) = r * n X l₁ := by
  let P (l : List (Place Y)) : Prop := ∀ l₁ l₂, List.Forall₂ (Place.IsImage f) l l₁ →
    List.Forall₂ (Place.IsImage f') l l₂ → (n X' l₂ : ℚ) = r * n X l₁
  have hz {l : List (Place Y)} (hl : ∀ p ∈ l, p.region ⊆ U) : ∀ p ∈ l, p.zeros ⊆ U :=
    fun p hp x hx => hl p hp hx.1
  have hperm {l m : List (Place Y)} (hl : IsSeparated l) (hlU : ∀ p ∈ l, p.region ⊆ U)
      (hlm : l.Perm m) (h : P l) : P m := fun m₁ m₂ hm₁ hm₂ => by
    obtain ⟨l₁, hl₁, h1⟩ := List.perm_comp_forall₂ hlm hm₁
    obtain ⟨l₂, hl₂, h2⟩ := List.perm_comp_forall₂ hlm hm₂
    rw [← hn.perm hX ((IsSeparated.of_injOn hf.injOn (hz hlU) hl₁).1 hl) h1,
      ← hn.perm hX' ((IsSeparated.of_injOn hf'.injOn (hz hlU) hl₂).1 hl) h2, h l₁ l₂ hl₁ hl₂]
  have hpart {p p₁ p₂ : Place Y} {l : List (Place Y)} (hp : p.IsPartition p₁ p₂)
      (hl : IsSeparated (p :: l)) (hlU : ∀ q ∈ p :: l, q.region ⊆ U) (h₁ : P (p₁ :: l))
      (h₂ : P (p₂ :: l)) : P (p :: l) := by
    rintro _ _ (_ | ⟨hq, hl₁⟩) (_ | ⟨hq', hl₂⟩)
    have hpU := hlU p List.mem_cons_self
    obtain ⟨q₁, h3⟩ := Place.exists_isImage hf (hp.subset_left.trans hpU)
    obtain ⟨q₂, h4⟩ := Place.exists_isImage hf (hp.subset_right.trans hpU)
    obtain ⟨q₁', h5⟩ := Place.exists_isImage hf' (hp.subset_left.trans hpU)
    obtain ⟨q₂', h6⟩ := Place.exists_isImage hf' (hp.subset_right.trans hpU)
    rw [hn.partition hX ((IsSeparated.of_injOn hf.injOn (hz hlU) (.cons hq hl₁)).1 hl)
        (hp.isImage (hf.injOn.mono hpU) hq h3 h4),
      hn.partition hX' ((IsSeparated.of_injOn hf'.injOn (hz hlU) (.cons hq' hl₂)).1 hl)
        (hp.isImage (hf'.injOn.mono hpU) hq' h5 h6), Int.cast_add, Int.cast_add,
      h₁ _ _ (.cons h3 hl₁) (.cons h5 hl₂), h₂ _ _ (.cons h4 hl₁) (.cons h6 hl₂), mul_add]
  have key : ∀ l m : List (Place Y), IsSeparated (l ++ m) →
      (∀ p ∈ l, p.region ⊆ U ∧ p.zeros ⊆ ⋃₀ 𝒢) →
      (∀ p ∈ m, p.region ⊆ U ∧ ∃ V ∈ 𝒢, p.zeros ⊆ V) → P (l ++ m) := fun l => by
    induction l with
    | nil => exact fun m hm _ hmG l₁ l₂ => h m l₁ l₂ hm hmG
    | cons p l ih =>
      intro m hs hpl hm
      obtain ⟨⟨hpU, hpG⟩, hl⟩ := List.forall_mem_cons.1 hpl
      have hlm : ∀ q ∈ l ++ m, q.region ⊆ U :=
        List.forall_mem_append.2 ⟨fun q hq => (hl q hq).1, fun q hq => (hm q hq).1⟩
      obtain ⟨t, ht, htf, hpt⟩ := IsCompact.elim_finite_subcover_image (s := p.zeros) p.isCompact
        (fun V hV => (hG V hV).1) (sUnion_eq_biUnion ▸ hpG)
      rw [← sUnion_eq_biUnion] at hpt
      clear hpG hpl
      induction t, htf using Set.Finite.induction_on generalizing p with
      | empty =>
        have h0 : p.zeros = ∅ := subset_empty_iff.1 (by simpa using hpt)
        have hpl : ∀ q ∈ l ++ m, q.zeros ⊆ U := fun q hq x hx => hlm q hq hx.1
        rintro _ _ (_ | ⟨hq, hl₁⟩) (_ | ⟨hq', hl₂⟩)
        rw [hn.number_eq_zero hX (by rw [hq.zeros_eq, h0, image_empty])
            ((IsSeparated.of_injOn hf.injOn hpl hl₁).1 hs.of_cons),
          hn.number_eq_zero hX' (by rw [hq'.zeros_eq, h0, image_empty])
            ((IsSeparated.of_injOn hf'.injOn hpl hl₂).1 hs.of_cons), Int.cast_zero, mul_zero]
      | @insert V t hVt htf ih' =>
        obtain ⟨hV, ht⟩ := insert_subset_iff.1 ht
        rw [sUnion_insert] at hpt
        obtain ⟨p₁, p₂, hp, h1, h2⟩ := p.exists_isPartition (hG V hV).1
          (isOpen_sUnion fun W hW => (hG W (ht hW)).1) (hG V hV).2
          (fun g x ⟨W, hW, hx⟩ => ⟨W, hW, (hG W (ht hW)).2 g x hx⟩)
          (disjoint_sUnion_right.2 fun W hW => hGd hV (ht hW) fun h => hVt (h ▸ hW)) hpt
        obtain ⟨hs', hs''⟩ := List.pairwise_cons.1 hs
        have h3 {p' : Place Y} (h : p'.zeros ⊆ p.zeros) : IsSeparated (p' :: (l ++ m)) :=
          List.pairwise_cons.2 ⟨fun q hq => (hs' q hq).mono_left h, hs''⟩
        have h4 : IsSeparated (l ++ p₁ :: m) := (List.perm_middle.pairwise_iff fun h => h.symm).2
          (h3 (h1 ▸ inter_subset_left))
        have h5 := hp.subset_left.trans hpU
        have h6 : ∀ q ∈ p₁ :: (l ++ m), q.region ⊆ U := List.forall_mem_cons.2 ⟨h5, hlm⟩
        have h7 := ih (p₁ :: m) h4 hl (List.forall_mem_cons.2
          ⟨⟨h5, V, hV, h1 ▸ inter_subset_right⟩, hm⟩)
        exact hpart hp hs (List.forall_mem_cons.2 ⟨hpU, hlm⟩)
          (hperm h4 (fun q hq => h6 q (List.perm_middle.mem_iff.1 hq)) List.perm_middle h7)
          (ih' p₂ (h3 (h2 ▸ inter_subset_left)) (hp.subset_right.trans hpU) ht
            (h2 ▸ inter_subset_right))
  have h3 := key l [] (by simpa) hlU (by simp)
  rw [List.append_nil] at h3
  exact h3 l₁ l₂ h₁ h₂

end FurtherProofs.PropertyP
