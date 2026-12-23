/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChordDiagram.NeighbouringFeet
import Canon.Lemmas.Kontsevich.FramedLimit.FootOrder
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram

/-!
# The chord diagrams between a knot and its push-off

The chords between a framed Morse knot `K` and its push-off by a small distance have one foot on
each of the two curves, and their chord diagram is read off from the order of the parameters of
all feet.  When no two feet of different chords come too near to each other, this order is that of
the feet of the same word of chords on `K`.  So the diagram is that of the word, if every chord of
the word joins two different edges; a chord that joins an edge to itself is isolated, because its
two feet are neighbours.

## Main results

* `IsPushFamily.exists_footParam_lt_iff`: the order of two feet on one edge.
* `IsPushFamily.exists_diagram_eq`: the chord diagram of a word at separated heights.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The parameter of a foot of the chord `q` between the knot and its push-off by `u`: the foot
`false` lies on the knot and the foot `true` on the push-off. -/
def footParam (G : ℝ → Knot3) (s : Fin (c + 1) → ℝ) (u : ℝ) (q : Fin c × Fin c) (b : Bool) (t : ℝ) :
    ℝ :=
  edgeParam (G (bif b then u else 0)) s (bif b then q.2 else q.1) t

namespace IsPushFamily

/-- The feet of the chords at the heights of their edges lie on the arcs of these edges. -/
theorem footParam_mem (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ)
    {q : Fin c × Fin c} {t : ℝ} (hq : (pushPicture G s up ξ 0).Alive q.1 t ∧
      (pushPicture G s up ξ 0).Alive q.2 t) (b : Bool) :
    footParam G s u q b t ∈
      Ioo (s (bif b then q.2 else q.1).castSucc) (s (bif b then q.2 else q.1).succ) := by
  cases b
  · exact (h.presentsBy h.zero_mem).edgeParam_mem hq.1
  · exact (h.presentsBy hu).edgeParam_mem ((h.alive_iff hu _ _).2 hq.2)

/-- The chord diagram of a word is that of the parameters of its feet. -/
theorem diagram_eq_ofEndpoints (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ)
    {m : ℕ} (w : Fin m → Fin c × Fin c) (τ : Fin m → ℝ)
    (ha : ∀ j, (pushPicture G s up ξ 0).Alive (w j).1 (τ j) ∧
      (pushPicture G s up ξ 0).Alive (w j).2 (τ j)) :
    (pushChords G s up ξ u).diagram w τ =
      ofEndpoints fun j b => ((0 : Fin 1), footParam G s u (w j) b (τ j)) := by
  have hT := Real.two_pi_pos
  have hwin : ∀ j b, toIcoMod hT (s 0) (footParam G s u (w j) b (τ j)) =
      footParam G s u (w j) b (τ j) := fun j b =>
    (toIcoMod_eq_self hT).2 ((h.presentsBy hu).mem_Ico_of_mem_Ioo (h.footParam_mem hu (ha j) b))
  have hmod := ofEndpoints_toIcoMod hT
    (fun j b => ((0 : Fin 1), footParam G s u (w j) b (τ j))) fun _ => s 0
  simp only [hwin] at hmod
  rw [hmod]
  unfold ChordFamily.diagram
  congr 1
  funext j b
  cases b <;> rfl

/-- **The order of two feet on one edge.**  At separated heights, the feet of two different chords
on one edge come in the order of the heights if the edge is ascending, and against it if the edge
is descending. -/
theorem exists_footParam_lt_iff (h : IsPushFamily K G s up ξ δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ δ' ≤ δ ∧ ∀ u ∈ Ioo 0 δ', ∀ (m : ℕ) (w : Fin m → Fin c × Fin c)
      (τ : Fin m → ℝ), StrictAnti τ →
        (∀ j, (pushPicture G s up ξ 0).Alive (w j).1 (τ j) ∧
          (pushPicture G s up ξ 0).Alive (w j).2 (τ j)) →
        IsSeparated (pushPicture G s up ξ 0) (C * u) w τ → ∀ j b j' b' e, j ≠ j' →
          (bif b then (w j).2 else (w j).1) = e → (bif b' then (w j').2 else (w j').1) = e →
            (footParam G s u (w j) b (τ j) < footParam G s u (w j') b' (τ j') ↔
              if up e then j' < j else j < j') := by
  obtain ⟨C, δ', hC, hδ', hδ'δ, hlt⟩ := h.exists_edgeParam_lt_iff
  refine ⟨C, δ', hC, hδ', hδ'δ, fun u hu m w τ hτ ha hsep j b j' b' e hne he he' => ?_⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu.2.trans_le hδ'δ⟩
  have hj : (pushPicture G s up ξ 0).Alive e (τ j) := by
    rw [← he]
    cases b
    exacts [(ha j).1, (ha j).2]
  have hj' : (pushPicture G s up ξ 0).Alive e (τ j') := by
    rw [← he']
    cases b'
    exacts [(ha j').1, (ha j').2]
  have hsame : ∀ v ∈ Ioo (-δ) δ, edgeParam (G v) s e (τ j) < edgeParam (G v) s e (τ j') ↔
      if up e then j' < j else j < j' := fun v hv => by
    refine not_le.symm.trans ((not_congr ((h.presentsBy hv).edgeParam_le_edgeParam_iff hτ
      ((h.alive_iff hv _ _).2 hj') ((h.alive_iff hv _ _).2 hj))).trans ?_)
    change ¬ (e < e ∨ e = e ∧ if up e then j ≤ j' else j' ≤ j) ↔ _
    split_ifs <;> simp
  unfold footParam
  rw [he, he']
  cases b <;> cases b'
  · exact hsame 0 h.zero_mem
  · refine (hlt u hu e _ _ hj hj' (he' ▸ hsep j j' hne (he.trans he'.symm))).2.trans ?_
    simp only [hτ.lt_iff_gt]
  · obtain ⟨h1, h2⟩ := hlt u hu e _ _ hj' hj (he ▸ hsep j' j hne.symm (he'.trans he.symm))
    refine not_le.symm.trans ((not_congr (h1.le_iff_lt.trans h2)).trans ?_)
    simp only [hτ.lt_iff_gt]
    split_ifs
    · exact not_lt.trans hne.symm.le_iff_lt
    · exact not_lt.trans hne.le_iff_lt
  · exact hsame u huδ

/-- **The chord diagrams between a knot and its push-off.**  At separated heights, the diagram of a
word of chords between a knot and its push-off by a small distance is that of the word on the
knot if every chord joins two different edges, and otherwise it has an isolated chord. -/
theorem exists_diagram_eq (h : IsPushFamily K G s up ξ δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ δ' ≤ δ ∧ ∀ u ∈ Ioo 0 δ', ∀ (m : ℕ) (w : Fin m → Fin c × Fin c)
      (τ : Fin m → ℝ), StrictAnti τ →
        (∀ j, (pushPicture G s up ξ 0).Alive (w j).1 (τ j) ∧
          (pushPicture G s up ξ 0).Alive (w j).2 (τ j)) →
        IsSeparated (pushPicture G s up ξ 0) (C * u) w τ →
          ((∀ j, (w j).1 ≠ (w j).2) → (pushChords G s up ξ u).diagram w τ = wordDiagram up w) ∧
          (¬ (∀ j, (w j).1 ≠ (w j).2) →
            ((pushChords G s up ξ u).diagram w τ).HasIsolatedChord) := by
  obtain ⟨C, δ', hC, hδ', hδ'δ, hlt⟩ := h.exists_footParam_lt_iff
  refine ⟨C, δ', hC, hδ', hδ'δ, fun u hu m w τ hτ ha hsep => ?_⟩
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu.2.trans_le hδ'δ⟩
  have hedge : ∀ j b j' b',
      (bif b then (w j).2 else (w j).1) < (bif b' then (w j').2 else (w j').1) →
        footParam G s u (w j) b (τ j) < footParam G s u (w j') b' (τ j') := fun j b j' b' hlt' =>
    (h.presentsBy huδ).lt_of_mem_Ioo_of_lt hlt' (h.footParam_mem huδ (ha j) b)
      (h.footParam_mem huδ (ha j') b')
  have hsame := hlt u hu m w τ hτ ha hsep
  rw [h.diagram_eq_ofEndpoints huδ w τ ha]
  refine ⟨fun hw => ofEndpoints_eq_wordDiagram up w _ fun j b j' b' => ?_, fun hw => ?_⟩
  · rcases lt_trichotomy (bif b then (w j).2 else (w j).1) (bif b' then (w j').2 else (w j').1)
      with h1 | h1 | h1
    · exact iff_of_true (hedge j b j' b' h1).le (Or.inl h1)
    · rcases eq_or_ne j j' with rfl | hne
      · have hb : b = b' := by
          cases b <;> cases b'
          · rfl
          · exact absurd h1 (hw j)
          · exact absurd h1.symm (hw j)
          · rfl
        subst hb
        simp
      · rw [← not_lt, hsame j' b' j b _ hne.symm rfl h1, h1]
        split_ifs <;> simp
    · exact iff_of_false (hedge j' b' j b h1).not_ge (by simp [h1.not_gt, h1.ne'])
  · obtain ⟨j, hj⟩ := not_forall.1 hw
    rw [not_not] at hj
    have hj' : ∀ b, (bif b then (w j).2 else (w j).1) = (w j).1 := fun b => by
      cases b
      · rfl
      · exact hj.symm
    refine hasIsolatedChord_ofEndpoints_of_notMem_uIcc _ j 0 (fun _ => rfl) fun j' b hne _ => ?_
    rcases lt_trichotomy (bif b then (w j').2 else (w j').1) (w j).1 with h1 | h1 | h1
    · exact notMem_uIcc_of_lt (hedge _ _ _ _ (h1.trans_eq (hj' _).symm))
        (hedge _ _ _ _ (h1.trans_eq (hj' _).symm))
    · by_cases h2 : if up (w j).1 then j < j' else j' < j
      · exact notMem_uIcc_of_lt ((hsame j' b j _ _ hne h1 (hj' _)).2 h2)
          ((hsame j' b j _ _ hne h1 (hj' _)).2 h2)
      · have h3 : if up (w j).1 then j' < j else j < j' := by
          split_ifs at h2 ⊢
          · exact (not_lt.1 h2).lt_of_ne hne
          · exact (not_lt.1 h2).lt_of_ne hne.symm
        exact notMem_uIcc_of_gt ((hsame j _ j' b _ hne.symm (hj' _) h1).2 h3)
          ((hsame j _ j' b _ hne.symm (hj' _) h1).2 h3)
    · exact notMem_uIcc_of_gt (hedge _ _ _ _ ((hj' _).trans_lt h1))
        (hedge _ _ _ _ ((hj' _).trans_lt h1))

end IsPushFamily

end Kontsevich.FramedLimit

end
