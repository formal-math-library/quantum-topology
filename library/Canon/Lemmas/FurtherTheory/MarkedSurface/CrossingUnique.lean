/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcPath
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart

/-!
# The crossing sequence of an arc is unique

A chain of lifted triangles between two cusps, opposite to the first and the last crossed side, is
determined by the two cusps. So two crossing sequences of one arc are equal up to the direction.

## Main results

* `FurtherTheory.IsLiftedChain.eq_of_ends`: the chain between two cusps.
* `MarkedSurface.CrossingPath.IsCrossingSequence.eq_or_reverse`: the uniqueness.
-/

open Set FurtherTheory FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace FurtherTheory

section Chains

variable {S : Type*} [TopologicalSpace S] {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {U : FareySet.IdealTriangulation G p cusp ι} {m : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin m) ι} {π : C × C × C → Fin m × Fin 3}

/-- A cusp lies beyond one side of a triangle at most. -/
theorem eq_of_sbtw_side {X : Fin 3 → C} (hX : ∀ k, sbtw (X k) (X (k + 1)) (X (k + 2))) {w : C}
    {k l : Fin 3} (hk : sbtw (X k) w (X (k + 1))) (hl : sbtw (X l) w (X (l + 1))) : k = l := by
  have key : ∀ k, sbtw (X k) w (X (k + 1)) → ¬ sbtw (X (k + 1)) w (X (k + 1 + 1)) := by
    intro k h h'
    rw [add_assoc] at h'
    exact sbtw_asymm (h'.trans_right (hX k).cyclic_left) h
  rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ a = b + 1 by decide) k l with rfl | rfl | rfl
  · rfl
  · exact absurd hl (key _ hk)
  · exact absurd hk (key _ hl)

/-- A triangle is determined by a corner and a cusp beyond the opposite side. -/
theorem eq_of_isCorner_of_sbtw {v w x y x' y' : C} (h : IsCorner U.label v x y)
    (h' : IsCorner U.label v x' y') (hw : sbtw x w y) (hw' : sbtw x' w y') :
    x' = x ∧ y' = y := by
  have n1 := U.not_crosses _ _ h.2.2.1 h'.2.1
  have n2 := U.not_crosses _ _ h'.2.2.1 h.2.1
  have n3 := U.not_crosses _ _ h.2.2.1 h'.2.2.2
  have n4 := U.not_crosses _ _ h'.2.2.1 h.2.2.2
  have s1 := h.1
  have s2 := h'.1
  rw [crosses_iff] at n1 n2 n3 n4
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have := hbot x
  have := hbot y
  have := hbot x'
  have := hbot y'
  clear h h' hbot
  simp only [hL] at *
  constructor <;> grind

namespace IsLiftedChain

variable {n : ℕ} {fc : ℕ → Fin m} {cl : ℕ → Fin 3 → C} {ex en : ℕ → Fin 3}
  (h : IsLiftedChain U T₀ π n fc cl ex en)

include h

/-- A chain read backwards. -/
theorem reverse : IsLiftedChain U T₀ π n (fun i => fc (n - i)) (fun i => cl (n - i))
    (fun i => en (n - 1 - i)) (fun i => ex (n - 1 - i)) := by
  have e : ∀ i < n, n - i = n - 1 - i + 1 ∧ n - (i + 1) = n - 1 - i := fun i hi => by omega
  refine ⟨fun i _ => h.isLiftedFace _ (Nat.sub_le _ _), fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [(e i hi).1, (e i hi).2]
    exact (h.ne _ (by omega)).symm
  · simp only [(e i hi).1, (e i hi).2]
    exact (h.side_eq _ (by omega)).symm
  · simp only [(e i hi).1, (e i hi).2]
    exact (h.entry_succ_eq _ (by omega)).symm
  · simp only [(e i hi).1, (e i hi).2]
    exact (h.entry_eq _ (by omega)).symm
  · have := h.turn (n - 1 - (i + 1)) (by omega)
    rw [show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at this
    exact this.symm

/-- **The last cusp lies beyond every crossed side** if it is opposite to the last one. -/
theorem sbtw_end {j : ℕ} (hj : j < n) :
    sbtw (cl j (ex j)) (cl n (en (n - 1) + 2)) (cl j (ex j + 1)) := by
  have := h.reverse.sbtw_of_opposite (j := n - 1 - j) (by omega)
  simp only [Nat.sub_zero, show n - (n - 1 - j) = j + 1 by omega,
    show n - 1 - (n - 1 - j) = j by omega] at this
  rwa [h.entry_eq j hj, h.entry_succ_eq j hj] at this

/-- **A chain is determined by its ends**, opposite to the first and the last crossed side. -/
theorem eq_of_ends {fc' : ℕ → Fin m} {cl' : ℕ → Fin 3 → C} {ex' en' : ℕ → Fin 3}
    (h' : IsLiftedChain U T₀ π n fc' cl' ex' en') (hn : n ≠ 0)
    (h0 : cl' 0 (ex' 0 + 2) = cl 0 (ex 0 + 2))
    (h1 : cl' n (en' (n - 1) + 2) = cl n (en (n - 1) + 2)) :
    (∀ i ≤ n, fc' i = fc i ∧ cl' i = cl i) ∧ ∀ i < n, ex' i = ex i ∧ en' i = en i := by
  have hex : ∀ i < n, cl' i = cl i → ex' i = ex i := fun i hi e => by
    have hw' := h'.sbtw_end hi
    rw [h1, e] at hw'
    exact eq_of_sbtw_side (fun k => (h.isLiftedFace i hi.le k).1.1) hw' (h.sbtw_end hi)
  have hen : ∀ i < n, fc' i = fc i ∧ cl' i = cl i →
      (fc' (i + 1) = fc (i + 1) ∧ cl' (i + 1) = cl (i + 1)) ∧ en' i = en i := fun i hi e => by
    obtain ⟨e1, e2, e3⟩ := (h'.isLiftedFace (i + 1) hi).eq_of_two (h.isLiftedFace (i + 1) hi)
      (k := en' i) (k' := en i)
      (by rw [h'.entry_eq i hi, h.entry_eq i hi, e.2, hex i hi e.2])
      (by rw [h'.entry_succ_eq i hi, h.entry_succ_eq i hi, e.2, hex i hi e.2])
    exact ⟨⟨e1, e3⟩, e2⟩
  have hall : ∀ i ≤ n, fc' i = fc i ∧ cl' i = cl i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hc := (h.isLiftedFace 0 hpos.le (ex 0 + 2)).1
      have hc' := (h'.isLiftedFace 0 hpos.le (ex' 0 + 2)).1
      have e : ∀ a : Fin 3, a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by decide
      rw [(e _).1, (e _).2] at hc hc'
      rw [h0] at hc'
      have hw' := h'.sbtw_end hpos
      rw [h1] at hw'
      obtain ⟨e0, e1⟩ := eq_of_isCorner_of_sbtw hc hc' (h.sbtw_end hpos) hw'
      obtain ⟨e2, -, e3⟩ := (h'.isLiftedFace 0 hpos.le).eq_of_two (h.isLiftedFace 0 hpos.le) e0 e1
      exact ⟨e2, e3⟩
    | succ i ih => exact fun hi => (hen i hi (ih (by omega))).1
  exact ⟨hall, fun i hi => ⟨hex i hi (hall i hi.le).2, (hen i hi (hall i hi.le)).2⟩⟩

end IsLiftedChain

end Chains

end FurtherTheory

namespace MarkedSurface.CrossingPath.IsCrossingSequence

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {R : Realisation o T} {γ : Arc (𝓡∂ 2) M}

omit [ConnectedSpace S] [T2Space S] [CompactSpace S] in
/-- Two crossing sequences of an arc have the same number of crossings. -/
theorem length_eq {d d' : ℕ} {c : CrossingPath R.triangulation.side d}
    {c' : CrossingPath R.triangulation.side d'} (h : c.IsCrossingSequence γ)
    (h' : c'.IsCrossingSequence γ) : d' = d :=
  le_antisymm (h'.2 d c h.1) (h.2 d' c' h'.1)

/-- **An arc outside the triangulation has one crossing sequence**, up to its direction. -/
theorem eq_or_reverse [Finite ι] {d : ℕ} {c c' : CrossingPath R.triangulation.side d}
    (h : c.IsCrossingSequence γ) (h' : c'.IsCrossingSequence γ) (hγ : γ ∉ range T) :
    c' = c ∨ (∀ i, c'.face i = c.face i.rev) ∧ (∀ j, c'.exit j = c.entry j.rev) ∧
      ∀ j, c'.entry j = c.exit j.rev := by
  have hd : 0 < d := h.one_le hγ
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  obtain ⟨cl, hcl, e⟩ := exists_isLiftedPath_of_isCrossingSequence h hγ hd hπ hL
  obtain ⟨cl', hcl', e'⟩ := exists_isLiftedPath_of_isCrossingSequence h' hγ hd hπ hL
  obtain ⟨g, hg⟩ := Quotient.exact (e'.symm.trans e)
  replace hcl' : IsLiftedPath L π c' fun i k => g • cl' i k :=
    ⟨fun i hi => (hcl'.isLiftedFace i hi).smul hπ g, fun i hi => by rw [hcl'.entry_eq i hi],
      fun i hi => by rw [hcl'.entry_succ_eq i hi]⟩
  obtain ⟨fc, ex, en, hch, he⟩ := hcl.exists_isLiftedChain
  obtain ⟨fc', ex', en', hch', he'⟩ := hcl'.exists_isLiftedChain
  have hfc : ∀ i : Fin (d + 1), fc i = c.face i := fun i =>
    congrArg Prod.fst ((hch.isLiftedFace i (by omega) 0).2.symm.trans (hcl.isLiftedFace i i.2 0).2)
  have hfc' : ∀ i : Fin (d + 1), fc' i = c'.face i := fun i =>
    congrArg Prod.fst ((hch'.isLiftedFace i (by omega) 0).2.symm.trans
      (hcl'.isLiftedFace i i.2 0).2)
  rw [Sym2.map_mk, Sym2.eq_iff, (he 0 hd).1, (he' 0 hd).1, (he (d - 1) (by omega)).2,
    (he' (d - 1) (by omega)).2] at hg
  rcases hg with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨hf, hs⟩ := hch.eq_of_ends hch' hd.ne' h0 h1
    left
    have e1 : c'.face = c.face := funext fun i => by rw [← hfc, ← hfc', (hf i (by omega)).1]
    have e2 : c'.exit = c.exit := funext fun j => by
      rw [(he j j.2).1, (he' j j.2).1, (hs j j.2).1]
    have e3 : c'.entry = c.entry := funext fun j => by
      rw [(he j j.2).2, (he' j j.2).2, (hs j j.2).2]
    have e4 : c'.label = c.label := funext fun j => Sum.inl_injective (by
      rw [← c'.side_exit, ← c.side_exit, e1, e2])
    cases c
    cases c'
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  · obtain ⟨hf, hs⟩ := hch.reverse.eq_of_ends hch' hd.ne' (by simpa using h0) (by simpa using h1)
    refine Or.inr ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
    · rw [← hfc, ← hfc', (hf i (by omega)).1, Fin.val_rev]
      congr 1
      omega
    · rw [(he' j j.2).1, (he j.rev j.rev.2).2, (hs j j.2).1, Fin.val_rev, Nat.sub_sub, add_comm]
    · rw [(he' j j.2).2, (he j.rev j.rev.2).1, (hs j j.2).2, Fin.val_rev, Nat.sub_sub, add_comm]

end MarkedSurface.CrossingPath.IsCrossingSequence
