/-
Towers on a face of a double before and after an exchange of one circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.ExchangedTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FaceTowers

/-!
# Exchanged circles on a face

Two systems that differ in one circle, where the two circles cross once, are copied to a face of the
double. All copies have dual circles in the lens. So there are towers along the copies of the two
systems whose bends carry the surgery between the handlebodies to one on the other side.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExchangeIn`: handlebodies that differ by an exchange of one
  circle in an open part of the surface.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsCircleSystem.isConnected_insert`: the complement
  of the circles of both systems;
* `FurtherProofs.FloerNaturality.IsFace.hasDuals_insert`: dual circles of the copies;
* `FurtherProofs.FloerNaturality.IsFace.exists_towers`: the two towers.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe v w

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {c : Set (Set F)} {γ γ' : SimpleClosedCurve (𝓡 2) F}

/-- Two circles that cross once do not separate the surface together with other circles when each of
the two does not. -/
theorem BasedSurface.IsCircleSystem.isConnected_insert (hc : F.IsCircleSystem (insert γ.range c))
    (hc' : F.IsCircleSystem (insert γ'.range c)) (ht : γ.IsTransverse γ')
    (hx : ∃ x, γ.range ∩ γ'.range = {x}) :
    IsConnected (⋃₀ insert γ.range (insert γ'.range c))ᶜ := by
  have hγ := hc'.range_notMem hx
  have hγ' := hc.range_notMem (inter_comm γ.range _ ▸ hx)
  have hcl : IsClosed (⋃₀ c) := (isCompact_sUnion (hc.finite.subset (subset_insert _ _)) fun S hS =>
    hc.exists_curve S (.inr hS)).isClosed
  have h : ∀ {γ : SimpleClosedCurve (𝓡 2) F}, F.IsCircleSystem (insert γ.range c) → γ.range ∉ c →
      γ.range ⊆ (⋃₀ c)ᶜ := fun hc hγ x hx => fun ⟨S, hS, hxS⟩ =>
    disjoint_left.1 (hc.disjoint (.inl rfl) (.inr hS) fun h => hγ (h ▸ hS)) hx hxS
  have h1 := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation hcl.isOpen_compl (h hc hγ)
    (h hc' hγ') ht (ncard_eq_one.2 hx) (by
      rw [sdiff_eq, ← compl_union, union_comm, ← sUnion_insert]
      exact hc.isConnected.2)
  have h2 := (dense_compl (((hc.finite.subset (subset_insert _ _)).insert γ'.range).insert
    γ.range).countable (P := ∅) countable_empty (by
      rintro S (rfl | rfl | hS)
      exacts [⟨γ, rfl⟩, ⟨γ', rfl⟩, hc.exists_curve S (.inr hS)])).nonempty
  rw [union_empty] at h2
  have h3 : (⋃₀ insert γ.range (insert γ'.range c))ᶜ = ((⋃₀ c)ᶜ \ γ.range) \ γ'.range := by
    rw [sUnion_insert, sUnion_insert]
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_union]
    tauto
  exact ⟨h2, h3 ▸ h1⟩

variable {D : BasedSurface} {O : Set F} {u : F → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point} {U : Body D}

/-- **Dual circles of copies** of two systems that differ in one circle. -/
theorem IsFace.hasDuals_insert (hu : IsFace O u p q U) (hc : F.IsCircleSystem (insert γ.range c))
    (hc' : F.IsCircleSystem (insert γ'.range c)) (ht : γ.IsTransverse γ')
    (hx : ∃ x, γ.range ∩ γ'.range = {x}) (hO : ∀ S ∈ insert γ.range (insert γ'.range c), S ⊆ O) :
    U.HasDuals (insert (u '' γ.range) (insert (u '' γ'.range) ((u '' ·) '' c))) := by
  have hγ := hc'.range_notMem hx
  have hγ' := hc.range_notMem (inter_comm γ.range _ ▸ hx)
  have h := hu.hasDuals (((hc.finite.subset (subset_insert _ _)).insert γ'.range).insert γ.range)
    (by
      rintro S (rfl | rfl | hS)
      exacts [⟨γ, rfl⟩, ⟨γ', rfl⟩, hc.exists_curve S (.inr hS)]) hO
    (hc.isConnected_insert hc' ht hx) ?_
  · rwa [image_insert_eq, image_insert_eq] at h
  have key : ∀ {γ γ' : SimpleClosedCurve (𝓡 2) F}, F.IsCircleSystem (insert γ.range c) →
      γ.range ∉ c → (∃ x, γ.range ∩ γ'.range = {x}) →
        ∃ x ∈ γ.range, x ∉ γ'.range ∧ ∀ S ∈ c, x ∉ S := by
    rintro γ γ' hc hγ ⟨x, hx⟩
    obtain ⟨t, ht⟩ := exists_apply_ne_of_curve γ x
    exact ⟨γ t, ⟨t, rfl⟩, fun h => ht (hx.le ⟨⟨t, rfl⟩, h⟩), fun S hS h => disjoint_left.1
      (hc.disjoint (.inl rfl) (.inr hS) fun h => hγ (h ▸ hS)) ⟨t, rfl⟩ h⟩
  rintro S (rfl | rfl | hS)
  · obtain ⟨x, hx, hx', hxc⟩ := key hc hγ hx
    refine ⟨x, hx, ?_⟩
    rintro S' (rfl | rfl | hS') hne
    exacts [absurd rfl hne, hx', hxc S' hS']
  · obtain ⟨x, hx, hx', hxc⟩ := key hc' hγ' (inter_comm γ.range _ ▸ hx)
    refine ⟨x, hx, ?_⟩
    rintro S' (rfl | rfl | hS') hne
    exacts [hx', absurd rfl hne, hxc S' hS']
  · obtain ⟨δ, rfl⟩ := hc.exists_curve S (.inr hS)
    refine ⟨δ 0, ⟨0, rfl⟩, ?_⟩
    rintro S' (rfl | rfl | hS') hne h
    exacts [disjoint_left.1 (hc.disjoint (.inl rfl) (.inr hS) hne) h ⟨0, rfl⟩,
      disjoint_left.1 (hc'.disjoint (.inl rfl) (.inr hS) hne) h ⟨0, rfl⟩,
      disjoint_left.1 (hc.disjoint (.inr hS') (.inr hS) hne) h ⟨0, rfl⟩]

/-- One circle of a complete system of `X` is exchanged for one that crosses it once, and the result
is a complete system of `X'`, all in the open part `O` of the surface. -/
def IsExchangeIn (O : Set F) (X X' : Body F) : Prop :=
  ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F) (j : Fin g), X.IsCompleteSystem b ∧
    X'.IsCompleteSystem b' ∧ (∀ i ≠ j, (b i).range = (b' i).range) ∧ (b j).IsTransverse (b' j) ∧
      (∃ x, (b j).range ∩ (b' j).range = {x}) ∧ ∀ i, (b i).range ⊆ O ∧ (b' i).range ⊆ O

/-- The exchange back. -/
theorem IsExchangeIn.symm {X X' : Body F} (h : IsExchangeIn O X X') : IsExchangeIn O X' X := by
  obtain ⟨g, b, b', j, hb, hb', hj, ht, hx, hO⟩ := h
  exact ⟨g, b', b, j, hb', hb, fun i hi => (hj i hi).symm, ht.symm, inter_comm (b j).range _ ▸ hx,
    fun i => (hO i).symm⟩

variable {C : Type v} [Category.{w} C] {M : ModelTheory bodyPairs C}
  {N : SurgeryModel bodySurgeries M}
  {τ : ∀ {F : BasedSurface} (P : N.toSurgeryTheory.Pair F),
    N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}

/-- **Towers on a face before and after an exchange.** -/
theorem IsFace.exists_towers (hu : IsFace O u p q U) (hτ : N.toSurgeryTheory.ComparesBirths τ)
    (hT : M.toBendTheory.Commutes) (hB : M.toBendTheory.BirthsAgree)
    (hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c)
    {P Q : BodyPair F} (h : P.IsUpperSurgery Q) {X X' : Body F} [X.Normal] [X'.Normal]
    (hX : P.upper = X) (hX' : Q.upper = X') (hO : IsExchangeIn O X X') :
    ∃ t t' : Tower F D, t.IsOnFace O u p q U X ∧ t'.IsOnFace O u p q U X' ∧
      ∀ l : BodyPair.IsLowerSurgery (M.toBendTheory.towerPair t P) (M.toBendTheory.towerPair t' Q),
        (M.toBendTheory.towerBend t P).hom ≫ N.toSurgeryTheory.lowerHom l =
          N.toSurgeryTheory.upperHom h ≫ τ Q ≫ (M.toBendTheory.towerBend t' Q).hom := by
  obtain ⟨g, b, b', j, hb, hb', hj, ht, hx, hO⟩ := hO
  let c : Set (Set F) := (fun i => (b i).range) '' {j}ᶜ
  have hc : circleSet b = insert (b j).range c := by
    rw [← image_insert_eq (f := fun i => (b i).range), insert_eq, union_compl_self, image_univ]
    rfl
  have hc' : circleSet b' = insert (b' j).range c := by
    rw [show c = (fun i => (b' i).range) '' {j}ᶜ from image_congr hj,
      ← image_insert_eq (f := fun i => (b' i).range), insert_eq, union_compl_self, image_univ]
    rfl
  obtain ⟨x, hx₁⟩ := hu.exists_isAlong hT hB hX hb fun i => (hO i).1
  obtain ⟨x', hx₁'⟩ := hu.exists_isAlong hT hB hX' hb' fun i => (hO i).2
  obtain ⟨γ, hγ, hγr⟩ := hu.exists_range_eq (hO j).1
  obtain ⟨γ', hγ', hγr'⟩ := hu.exists_range_eq (hO j).2
  have hs : F.IsCircleSystem (circleSet b) := IsSystem.isCircleSystem
    ⟨hb.isOfSystem.1, hb.isOfSystem.2.1, hb.isOfSystem.2.2.1⟩
  have hs' : F.IsCircleSystem (circleSet b') := IsSystem.isCircleSystem
    ⟨hb'.isOfSystem.1, hb'.isOfSystem.2.1, hb'.isOfSystem.2.2.1⟩
  have hu₁ := hu.isCircleSystem hs (forall_mem_range.2 fun i => (hO i).1)
  have hu₁' := hu.isCircleSystem hs' (forall_mem_range.2 fun i => (hO i).2)
  rw [hc] at hs
  rw [hc'] at hs'
  have hi : (u '' ·) '' circleSet b = insert γ.range ((u '' ·) '' c) := by
    rw [hc, image_insert_eq, hγr]
  have hi' : (u '' ·) '' circleSet b' = insert γ'.range ((u '' ·) '' c) := by
    rw [hc', image_insert_eq, hγr']
  have hd := hu.hasDuals_insert hs hs' ht hx (by
    rintro S (rfl | rfl | ⟨i, -, rfl⟩)
    exacts [(hO j).1, (hO j).2, (hO i).1])
  rw [← hγr, ← hγr'] at hd
  rw [hi] at hu₁ hx₁
  rw [hi'] at hu₁' hx₁'
  have hx' : ∃ x, γ.range ∩ γ'.range = {x} := by
    obtain ⟨x, hx⟩ := hx
    rw [hγr, hγr']
    exact ⟨u x, (hu.injOn.image_inter (hO j).1 (hO j).2).symm.trans
      ((congrArg _ hx).trans image_singleton)⟩
  obtain ⟨t, t', h₁, h₂, -, h₃⟩ := hτ.exists_towers (α := MonoidHom.fst _ _)
    (α' := MonoidHom.fst _ _) hT hB h (hX.trans (QuotientGroup.ker_mk' X).symm)
    (hX'.trans (QuotientGroup.ker_mk' X').symm) rfl rfl rfl
    (hu.isTransverse (hO j).1 (hO j).2 hγ hγ' ht) hx' hu₁ hu₁' rfl hx₁ hx₁' hU hd
    (hu.le_ker_foldHom X) (hu.le_ker_foldHom X')
  rw [hX, ← hi] at h₁
  rw [hX', ← hi'] at h₂
  exact ⟨t, t', ⟨g, b, hb, fun i => (hO i).1, h₁⟩, ⟨g, b', hb', fun i => (hO i).2, h₂⟩, h₃⟩

end FurtherProofs.FloerNaturality

end
