/-
The pieces of a spanning surface that is not connected.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The pieces of a spanning surface

A spanning surface need not be connected.  If it is the union of two disjoint closed sets, each of
them spans the sublink of the components that it contains; and there is a connected piece of this
kind as soon as the link is not empty.  So a property of spanning surfaces holds for all of them if
it holds for the connected ones and passes to unions.

## Main results

* `FurtherTheorems.GordonLitherland.exists_isSpanningSurface_of_union`: a piece spans a sublink.
* `FurtherTheorems.GordonLitherland.induction_pieces`: the induction principle.
-/

open scoped Manifold ContDiff
open Set Knot
open Knot.GordonLitherland (E3)

noncomputable section

namespace FurtherTheorems.GordonLitherland

/-- **A piece spans a sublink.**  If a spanning surface is the union of two disjoint closed sets,
the first of them spans the sublink of the components that it contains. -/
theorem exists_isSpanningSurface_of_union {n : ℕ} {L : Link (𝓡 3) E3 n} {A B : Set E3}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hF : L.IsSpanningSurface (A ∪ B)) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin n), (L.sublink f).IsSpanningSurface A ∧
      (L.sublink f).carrier = L.carrier ∩ A ∧ ∀ i, i ∈ range f ↔ L i 0 ∈ A := by
  classical
  have hside : ∀ i s t, L i s ∈ A → L i t ∈ A := fun i s t h0 => by
    have hsub : range (L i) ⊆ A ∪ B := by
      rintro _ ⟨u, rfl⟩
      have hs : L i u ∈ L.carrier := mem_iUnion.2 ⟨i, mem_range_self u⟩
      exact (hF.2.2.2 _ hs).mem hs
    have hd : range (L i) ∩ (A ∩ B) = ∅ := by rw [hAB.inter_eq, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (L.contMDiff i).continuous) A B hA hB hsub hd with h | h
    · exact h (mem_range_self t)
    · exact absurd (h (mem_range_self s)) (disjoint_left.1 hAB h0)
  set S : Finset (Fin n) := Finset.univ.filter fun i => L i 0 ∈ A with hS
  have hr : ∀ i, i ∈ range (S.orderEmbOfFin rfl) ↔ L i 0 ∈ A := fun i => by
    rw [Finset.range_orderEmbOfFin]
    simp [hS]
  have hcar : (L.sublink (S.orderEmbOfFin rfl).toEmbedding).carrier = L.carrier ∩ A := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range, mem_inter_iff]
    constructor
    · rintro ⟨k, t, rfl⟩
      exact ⟨⟨_, t, rfl⟩, hside _ _ _ ((hr _).1 (mem_range_self k))⟩
    · rintro ⟨⟨i, t, rfl⟩, hx⟩
      obtain ⟨k, rfl⟩ := (hr i).2 (hside i t 0 hx)
      exact ⟨k, t, rfl⟩
  have htrace : ∀ S : Set E3, (S ∩ (A ∪ B)) ∩ Bᶜ = (S ∩ A) ∩ Bᶜ := fun S => by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  have hAB' : (A ∪ B) ∩ Bᶜ = A ∩ Bᶜ := by simpa using htrace univ
  have hcar' : L.carrier ∩ Bᶜ = L.carrier ∩ A ∩ Bᶜ := by
    rw [← htrace, inter_eq_left.2 fun x hx => (hF.2.2.2 x hx).mem hx]
  refine ⟨_, _, ⟨hF.1.of_isClosed_subset hA subset_union_left, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩, hcar, hr⟩
  · rw [hcar]
    obtain ⟨x, hx, hxL⟩ := hF.2.1 p (Or.inl hp)
    have hsub : connectedComponentIn (A ∪ B) p ⊆ A := by
      have hd : connectedComponentIn (A ∪ B) p ∩ (A ∩ B) = ∅ := by rw [hAB.inter_eq, inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        A B hA hB (connectedComponentIn_subset _ _) hd with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (Or.inl hp))) (disjoint_left.1 hAB hp)
    have hpc : p ∈ connectedComponentIn (A ∪ B) p := mem_connectedComponentIn (Or.inl hp)
    exact ⟨x, isPreconnected_connectedComponentIn.subset_connectedComponentIn hpc hsub hx, hxL,
      hsub hx⟩
  · rw [hcar] at hp
    exact (hF.2.2.1 p ⟨Or.inl hp.1, fun h => hp.2 ⟨h, hp.1⟩⟩).of_inter_eq hB.isOpen_compl
      (disjoint_left.1 hAB hp.1) hAB'
  · rw [hcar] at hp ⊢
    exact (hF.2.2.2 p hp.1).of_inter_eq hB.isOpen_compl (disjoint_left.1 hAB hp.2) hAB' hcar'

/-- The connected components of a compact surface with edge are open and closed in it. -/
theorem isClosed_connectedComponentIn {F C : Set E3} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (x : E3) :
    IsClosed (connectedComponentIn F x) ∧ IsClosed (F \ connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · obtain ⟨cs, -, -, -, -⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
    let _ := cs
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
    have h := isClopen_connectedComponent (x := (⟨x, hx⟩ : F))
    have hcl := hF.isClosed.isClosedEmbedding_subtypeVal.isClosedMap
    rw [connectedComponentIn_eq_image hx]
    refine ⟨hcl _ h.isClosed, ?_⟩
    convert hcl _ h.compl.isClosed using 1
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
  · rw [connectedComponentIn_eq_empty hx, sdiff_empty]
    exact ⟨isClosed_empty, hF.isClosed⟩

/-- **Induction on the pieces.**  A property of a surface and its edge holds for all spanning
surfaces if it holds for the empty one and for the connected ones and passes from two disjoint
closed pieces to their union. -/
theorem induction_pieces {P : Set E3 → Set E3 → Prop} (hempty : P ∅ ∅)
    (hconn : ∀ {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}, 0 < n → L.IsSpanningSurface F →
      IsConnected F → P F L.carrier)
    (hunion : ∀ {n : ℕ} {L : Link (𝓡 3) E3 n} {A B : Set E3}, IsClosed A → IsClosed B →
      Disjoint A B → L.IsSpanningSurface (A ∪ B) → P A (L.carrier ∩ A) → P B (L.carrier ∩ B) →
        P (A ∪ B) L.carrier)
    {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} (hF : L.IsSpanningSurface F) : P F L.carrier := by
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  rcases n.eq_zero_or_pos with rfl | hn
  · have hL : L.carrier = ∅ := by simp [Link.carrier]
    have hF0 : F = ∅ := eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨x, -, hx⟩ := hF.2.1 p hp
      rwa [hL] at hx
    rwa [hL, hF0]
  set x := L ⟨0, hn⟩ 0
  set K := connectedComponentIn F x
  have hxL : x ∈ L.carrier := mem_iUnion.2 ⟨_, mem_range_self 0⟩
  have hxF : x ∈ F := (hF.2.2.2 x hxL).mem hxL
  obtain ⟨hK, hK'⟩ := isClosed_connectedComponentIn hF.1 hF.2.2.1 hF.2.2.2 x
  have hu : K ∪ F \ K = F := union_sdiff_cancel (connectedComponentIn_subset F x)
  rw [← hu] at hF ⊢
  obtain ⟨m, f, hf, hfc, hfr⟩ := exists_isSpanningSurface_of_union hK hK' disjoint_sdiff_right hF
  obtain ⟨m', f', hf', hfc', hfr'⟩ := exists_isSpanningSurface_of_union hK' hK disjoint_sdiff_left
    (union_comm _ _ ▸ hF)
  have hxK : x ∈ K := mem_connectedComponentIn hxF
  refine hunion hK hK' disjoint_sdiff_right hF ?_ ?_
  · rw [← hfc]
    obtain ⟨k, -⟩ := (hfr ⟨0, hn⟩).2 hxK
    exact hconn (Fin.pos k) hf (isConnected_connectedComponentIn_iff.2 hxF)
  · rw [← hfc']
    refine ih m' ?_ hf'
    have h0 : ⟨0, hn⟩ ∉ range f' := fun h => ((hfr' ⟨0, hn⟩).1 h).2 hxK
    simpa using Fintype.card_lt_of_injective_of_notMem f' f'.injective h0

end FurtherTheorems.GordonLitherland
