import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Links

/-!
# The number of strands

The strands of a bordism are those at its lines, two at every edge inside a surface and one at every
edge of the ends.

## Main results

* `FurtherTheory.EulerRT.card_surfaceCell`: the resulting number of triangles.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k] {P : Type (u + 1)} {K : StratifiedComplex (trivialRTLabels k P) 0}

/-- A triangle has three edges. -/
theorem card_edges (t : SurfaceCell K) :
    Nat.card {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2} = 3 := by
  classical
  have h : (t.cell.powersetCard 2).card = 3 := by
    rw [card_powersetCard, show t.cell.card = 3 from t.card_eq]
    rfl
  exact (Nat.subtype_card _ fun e => mem_powersetCard).trans h

instance (t : SurfaceCell K) : Finite {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2} :=
  Nat.finite_of_card_ne_zero (by rw [card_edges]; decide)

variable (K) in
/-- Two strands that meet at an edge inside a surface. -/
abbrev StrandPair : Type (u + 1) :=
  {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
    (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell}

variable {E : Set (Finset ℕ)}

theorem strand_ext {q q' : Strand K} (h : q.1 = q'.1) (h' : q.2.1 = q'.2.1) : q = q' := by
  obtain ⟨t, e⟩ := q
  obtain ⟨t', e'⟩ := q'
  obtain rfl : t = t' := h
  obtain rfl : e = e' := Subtype.ext h'
  rfl

theorem card_eq_add_card_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card α = Nat.card {a // p a} + Nat.card {a // ¬ p a} := by
  classical
  exact (Nat.card_congr (Equiv.sumCompl p).symm).trans Nat.card_sum

/-- Inside the surfaces the strands come in pairs. -/
theorem card_strandPair (hK : K.HasFacets E) :
    Nat.card {q : Strand K // (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∧ q.2.1 ∉ E} =
      Nat.card (StrandPair K) + Nat.card (StrandPair K) := by
  let D := {q : Strand K × Strand K // (q.1.2.1 = q.2.2.1 ∧ ∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧
    q.1.1 ≠ q.2.1}
  have hE (q : D) : q.1.1.2.1 ∉ E := fun h => by
    obtain ⟨σ, hσ⟩ := q.2.1.2
    exact q.2.2 ((existsUnique_of_mem hK q.1.1.2.2.2 hσ h).unique q.1.1.2.2.1
      (q.2.1.1 ▸ q.1.2.2.2.1))
  have h : Nat.card D = _ := Nat.card_eq_of_bijective (β :=
      {q : Strand K // (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∧ q.2.1 ∉ E})
    (fun q => ⟨q.1.1, q.2.1.2, hE q⟩) ((Function.bijective_iff_existsUnique _).2 ?_)
  · rw [← h, card_eq_add_card_not fun q : D => toColex q.1.1.1.cell < toColex q.1.2.1.cell]
    have hlt {t t' : SurfaceCell K} : toColex t.cell < toColex t'.cell ↔
        t ≠ t' ∧ ¬ toColex t'.cell < toColex t.cell := by
      rw [not_lt, lt_iff_le_and_ne, and_comm, ne_eq, ne_eq, toColex_inj]
      exact and_congr_left' (not_congr ⟨SurfaceCell.ext_cell, congrArg _⟩)
    refine congrArg₂ (· + ·) (Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun q :
      Strand K × Strand K => toColex q.1.1.cell < toColex q.2.1.cell).trans
        (Equiv.subtypeEquivRight fun q => ?_))) (Nat.card_congr
          ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun q : Strand K × Strand K =>
            ¬ toColex q.1.1.cell < toColex q.2.1.cell).trans ((Equiv.prodComm _ _).subtypeEquiv
              fun q => ?_)))
    · exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, (hlt.1 h.2.2).1⟩, h.2.2⟩⟩
    · exact ⟨fun h => ⟨h.1.1.1.symm, h.1.1.1 ▸ h.1.1.2, hlt.2 ⟨h.1.2.symm, h.2⟩⟩,
        fun h => ⟨⟨⟨h.1.symm, h.1 ▸ h.2.1⟩, (hlt.1 h.2.2).1.symm⟩, (hlt.1 h.2.2).2⟩⟩
  · rintro ⟨⟨t, e, ht, he⟩, ⟨σ, hσ⟩, h⟩
    obtain ⟨s, hs, hst, hall⟩ : ∃ s : SurfaceCell K, e ⊆ s.cell ∧ s ≠ t ∧
        ∀ r : SurfaceCell K, e ⊆ r.cell → r ≠ t → r = s := by
      obtain ⟨x, y, hne, hx, hy, hxy⟩ := exists_ne_of_notMem hK he hσ h
      rcases hxy t ht with rfl | rfl
      · exact ⟨y, hy, hne.symm, fun r hr => (hxy r hr).resolve_left⟩
      · exact ⟨x, hx, hne, fun r hr => (hxy r hr).resolve_right⟩
    refine ⟨⟨(⟨t, e, ht, he⟩, ⟨s, e, hs, he⟩), ⟨rfl, σ, hσ⟩, hst.symm⟩, rfl, ?_⟩
    rintro ⟨⟨_, r, f, hr, hf⟩, ⟨h₁, _⟩, h₂⟩ hq
    obtain rfl := congrArg Subtype.val hq
    obtain rfl : e = f := h₁
    obtain rfl := hall r hr h₂.symm
    rfl

/-- The strands at the lines are those of their sheets. -/
theorem card_lineStrand (hK : K.HasFacets E) (d : LineFraming K) :
    Nat.card {q : Strand K // ¬ ∃ σ, K.label q.2.1 = some ⟨2, σ⟩} =
      ∑ᶠ e : LineCell K, e.label.size := by
  have := Fintype.ofFinite (LineCell K)
  have hl (e : LineCell K) : Nat.card {t : SurfaceCell K // e.cell ⊆ t.cell} = e.label.size :=
    Nat.card_eq_of_equiv_fin (d e).1.number
  have h (e : LineCell K) : ¬ ∃ σ, K.label e.cell = some ⟨2, σ⟩ := fun ⟨σ, h⟩ =>
    absurd (congrArg Sigma.fst (Option.some.inj (e.label_eq.symm.trans h))) (by simp)
  rw [finsum_eq_sum_of_fintype, ← sum_congr rfl fun e _ => hl e, ← Nat.card_sigma]
  refine (Nat.card_eq_of_bijective (fun q : Σ e : LineCell K, {t : SurfaceCell K // e.cell ⊆ t.cell}
    => ⟨⟨q.2.1, q.1.cell, q.2.2, q.1.card_eq⟩, h q.1⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨e, t, h⟩ ⟨e', t', h'⟩ hq
    have hq := congrArg Subtype.val hq
    obtain rfl : t = t' := congrArg (·.1) hq
    obtain rfl : e = e' := LineCell.ext_cell (congrArg (·.2.1) hq)
    rfl
  · rintro ⟨⟨t, e, ht, he⟩, h⟩
    obtain ⟨⟨i, l⟩, hx⟩ := Option.isSome_iff_exists.1 (K.isSome_of_subset
      (Option.isSome_of_eq_some t.label_eq) ht (card_pos.1 (he.symm ▸ two_pos)))
    have h₁ : e.card ≤ i + 1 := K.card_le hx
    rcases hK.frontier t.label_eq ht hx with h₂ | h₂
    · exact absurd ⟨_, hx.trans (congrArg some h₂)⟩ h
    · obtain rfl : i = 1 := Fin.ext (by have : (i : ℕ) < 2 := h₂; change (i : ℕ) = 1; omega)
      exact ⟨⟨.mk e l hx he, t, ht⟩, rfl⟩

section End

variable {M : StratifiedComplex (trivialRTLabels k P) 1} {f : ℕ → ℕ} (hf : Set.InjOn f M.vertices)
  (hM : ∀ s ∈ M.faces, K.label (s.image f) = M.label s)

include hf hM

/-- Every edge of an end has one strand. -/
theorem card_endStrand (hK : K.HasFacets E) (hE : ∀ s ∈ M.faces, s.image f ∈ E) :
    Nat.card {q : SurfaceCell M × Strand K // q.1.cell.image f = q.2.2.1} =
      Nat.card (SurfaceCell M) := by
  have hs (s : SurfaceCell M) : s.cell ∈ M.faces :=
    mem_faces.2 (Option.isSome_of_eq_some s.label_eq)
  have hc (s : SurfaceCell M) : (s.cell.image f).card = 2 :=
    (card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem (hs s) hv)).trans
      (Nat.add_right_cancel s.card_eq)
  have key (s : SurfaceCell M) : ∃! t : SurfaceCell K, s.cell.image f ⊆ t.cell :=
    existsUnique_of_mem hK (hc s) ((hM _ (hs s)).trans s.label_eq) (hE _ (hs s))
  refine Nat.card_eq_of_bijective (fun q => q.1.1) ⟨?_, fun s => ?_⟩
  · rintro ⟨⟨s, q⟩, h⟩ ⟨⟨s', q'⟩, h'⟩ (rfl : s = s')
    obtain rfl : q = q' := strand_ext
      ((key s).unique (h.trans_subset q.2.2.1) (h'.trans_subset q'.2.2.1)) (h.symm.trans h')
    rfl
  · obtain ⟨t, ht, -⟩ := key s
    exact ⟨⟨(s, ⟨t, s.cell.image f, ht, hc s⟩), rfl⟩, rfl⟩

/-- The strands at an end lie at the images of its edges. -/
theorem card_strand_mem :
    Nat.card {q : Strand K // (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∧ q.2.1 ∈ (·.image f) '' M.faces} =
      Nat.card {q : SurfaceCell M × Strand K // q.1.cell.image f = q.2.2.1} := by
  have hs (s : SurfaceCell M) : s.cell ∈ M.faces :=
    mem_faces.2 (Option.isSome_of_eq_some s.label_eq)
  refine (Nat.card_eq_of_bijective (fun q => ⟨q.1.2, ⟨q.1.1.label, q.2 ▸ (hM _ (hs q.1.1)).trans
    q.1.1.label_eq⟩, _, hs q.1.1, q.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨s, q⟩, h⟩ ⟨⟨s', q'⟩, h'⟩ hq
    obtain rfl : q = q' := congrArg Subtype.val hq
    have hv (s : SurfaceCell M) : (s.cell : Set ℕ) ⊆ M.vertices := fun v =>
      mem_vertices_of_mem (hs s)
    obtain rfl : s = s' := SurfaceCell.ext_cell (coe_injective
      ((hf.image_eq_image_iff (hv s) (hv s')).1 (by exact_mod_cast h.trans h'.symm)))
    rfl
  · rintro ⟨q, ⟨σ, hσ⟩, s, hs, h⟩
    refine ⟨⟨(.mk s σ ((hM s hs).symm.trans ((congrArg K.label h).trans hσ)) ?_, q), h⟩, rfl⟩
    rw [← card_image_of_injOn (hf.mono fun v => mem_vertices_of_mem hs)]
    exact congrArg (· + 1) ((congrArg card h).trans q.2.2.2)

end End

/-- The edges of the triangles of the surfaces in a bordism. -/
theorem card_surfaceCell {M N : StratifiedComplex (trivialRTLabels k P) 1} {f g : ℕ → ℕ}
    (hK : K.HasFacets (ends M N f g)) (hf : Set.InjOn f M.vertices) (hg : Set.InjOn g N.vertices)
    (hM : ∀ s ∈ M.faces, K.label (s.image f) = M.label s)
    (hN : ∀ s ∈ N.faces, K.label (s.image g) = N.label s)
    (hfg : Disjoint (f '' M.vertices) (g '' N.vertices)) (d : LineFraming K) :
    3 * Nat.card (SurfaceCell K) = ∑ᶠ e : LineCell K, e.label.size +
      ((Nat.card (StrandPair K) + Nat.card (StrandPair K)) +
        (Nat.card (SurfaceCell M) + Nat.card (SurfaceCell N))) := by
  have := Fintype.ofFinite (SurfaceCell K)
  have h : Nat.card (Strand K) = 3 * Nat.card (SurfaceCell K) := by
    rw [Nat.card_sigma, sum_congr rfl fun t _ => card_edges t]
    simp [mul_comm]
  let p (q : Strand K) : Prop := ∃ σ, K.label q.2.1 = some ⟨2, σ⟩
  have hd : Disjoint (fun q : Strand K => p q ∧ q.2.1 ∈ (·.image f) '' M.faces)
      fun q => p q ∧ q.2.1 ∈ (·.image g) '' N.faces := by
    refine disjoint_iff_inf_le.2 ?_
    rintro q ⟨⟨-, s, hs, h⟩, -, s', hs', h'⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    have h : s'.image g = s.image f := h'.trans h.symm
    obtain ⟨w, hw, hvw⟩ := mem_image.1 (h ▸ mem_image_of_mem f hv)
    exact Set.disjoint_left.1 hfg ⟨v, mem_vertices_of_mem hs hv, rfl⟩
      ⟨w, mem_vertices_of_mem hs' hw, hvw⟩
  classical
  rw [← h, card_eq_add_card_not p, card_lineStrand hK d, add_comm,
    card_eq_add_card_not fun q : {q // p q} => q.1.2.1 ∈ ends M N f g, add_comm (Nat.card _),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun q => q.2.1 ∉ ends M N f g),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun q => q.2.1 ∈ ends M N f g),
    card_strandPair hK]
  refine congrArg _ (congrArg _ ((Nat.card_congr ((Equiv.subtypeEquivRight fun q =>
    and_or_left).trans (subtypeOrEquiv _ _ hd))).trans (Nat.card_sum.trans (congrArg₂ _ ?_ ?_))))
  · exact (card_strand_mem hf hM).trans (card_endStrand hf hM hK fun s hs => .inl ⟨s, hs, rfl⟩)
  · exact (card_strand_mem hg hN).trans (card_endStrand hg hN hK fun s hs => .inr ⟨s, hs, rfl⟩)

end FurtherTheory.EulerRT
