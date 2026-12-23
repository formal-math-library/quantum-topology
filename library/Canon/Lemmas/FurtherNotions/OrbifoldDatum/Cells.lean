import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndLines
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Surfaces
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Collar

/-!
# Functions on the cells of a decorated bordism

In a decorated bordism that is the product of its incoming end with an interval, functions on the
triangles of the surfaces and on the edges of the lines are determined by their values at this end.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory

noncomputable section

universe u

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k] {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N}
  (hW : W.IsDecorated) {l : LineMultimodule k} {σ : SurfaceLabel k} {s : Finset ℕ}

include hW

/-- Every simplex inside a line lies in an edge of it. -/
theorem exists_lineCell (hs : W.complex.label s = some ⟨1, l⟩) :
    ∃ e : LineCell W.complex, s ⊆ e.cell := by
  have hc := W.complex.card_le hs
  have hpos := card_pos.2 (W.complex.nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
  simp only [Fin.isValue, Fin.val_one, add_zero] at hc
  obtain h2 | h1 : s.card = 2 ∨ s.card = 1 := by omega
  · exact ⟨.mk s l hs (by rw [h2]), subset_rfl⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    simp only [singleton_subset_iff]
    have hend {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
        (hl : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
        (hcone : ∀ a ∈ O.complex.vertices, EquivalentRel (O.complex.link a).faces
          (W.complex.link (f a), f) (O.complex.endCone a κ, (· + 1)))
        (h : {v} ∈ (·.image f) '' O.complex.faces) : ∃ e : LineCell W.complex, v ∈ e.cell := by
      obtain ⟨a, ha, rfl⟩ := singleton_mem_image_faces_iff.1 h
      exact exists_lineCell_of_lineEnd hcone
        ((hl {a} ha).symm.trans ((congrArg _ (image_singleton f a)).trans hs))
    by_cases hE : {v} ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces
    · exact hE.elim (hend hW.label_in hW.cone_in) (hend hW.label_out hW.cone_out)
    · obtain ⟨e, -, he, -⟩ := hW.hasFacets.exists_line_edges hs hE
      exact ⟨e, he⟩

/-- At a point of an end a line has one edge. -/
theorem lineCell_eq_of_mem_end {v : ℕ} (hv : W.complex.label {v} = some ⟨1, l⟩)
    (hE : {v} ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces)
    {e e' : LineCell W.complex} (he : v ∈ e.cell) (he' : v ∈ e'.cell) : e = e' := by
  obtain ⟨a, ha⟩ := hW.hasFacets.exists_one {v} hE _ hv (by simp)
  have key (e : LineCell W.complex) (he : v ∈ e.cell) : e.cell = {v, a} := by
    obtain ⟨d, hd⟩ : ∃ d, e.cell.erase v = {d} :=
      card_eq_one.1 (by rw [card_erase_of_mem he, show e.cell.card = 2 from e.card_eq])
    have hins : e.cell = {v, d} := by rw [← hd, insert_erase he]
    have hdv : d ≠ v := ne_of_mem_erase (hd ▸ mem_singleton_self d)
    rw [hins, (ha d).1 ⟨by simpa using hdv, ?_⟩]
    rw [pair_comm, ← hins, e.label_eq, hv]
    rcases hW.hasFacets.frontier e.label_eq (singleton_subset_iff.2 he) hv with h | h
    · exact congrArg some h.symm
    · exact absurd h (lt_irrefl _)
  exact LineCell.ext_cell ((key e he).trans (key e' he').symm)

/-- Every simplex inside a surface lies in a triangle of it. -/
theorem exists_surfaceCell (hs : W.complex.label s = some ⟨2, σ⟩) :
    ∃ t : SurfaceCell W.complex, s ⊆ t.cell := by
  have hc := W.complex.card_le hs
  have hpos := card_pos.2 (W.complex.nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
  simp only [Fin.isValue, Fin.val_two, add_zero] at hc
  obtain h3 | h2 | h1 : s.card = 3 ∨ s.card = 2 ∨ s.card = 1 := by omega
  · exact ⟨.mk s σ hs (by rw [h3]), subset_rfl⟩
  · obtain ⟨m, rfl⟩ := EulerRT.Link.exists_edge_eq hW h2 hs
    exact ⟨m.triangle, (m.spec hW).1⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    obtain ⟨t, ht, -⟩ := hW.exists_anchor ⟨(v, σ), hs⟩
    exact ⟨t, singleton_subset_iff.2 ht⟩

/-- Triangles with a common simplex inside a surface are joined. -/
theorem surfaceJoined_of_subset (hs : W.complex.label s = some ⟨2, σ⟩)
    {t t' : SurfaceCell W.complex} (ht : s ⊆ t.cell) (ht' : s ⊆ t'.cell) :
    SurfaceJoined W.complex ∅ t t' := by
  have hc := W.complex.card_le hs
  have hpos := card_pos.2 (W.complex.nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
  simp only [Fin.isValue, Fin.val_two, add_zero] at hc
  obtain h3 | h2 | h1 : s.card = 3 ∨ s.card = 2 ∨ s.card = 1 := by omega
  · have key (t : SurfaceCell W.complex) (h : s ⊆ t.cell) : s = t.cell :=
      eq_of_subset_of_card_le h (by rw [h3]; exact t.card_eq.le)
    rw [SurfaceCell.ext_cell ((key t ht).symm.trans (key t' ht'))]
    exact .refl
  · exact .single ⟨s, σ, empty_subset _, ht, ht', h2, hs⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    have key (t : SurfaceCell W.complex) (h : {v} ⊆ t.cell) : t.label = σ := by
      rcases hW.hasFacets.frontier t.label_eq h hs with h | h
      · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
      · exact absurd h (lt_irrefl _)
    exact EulerRT.surfaceJoined_mono (empty_subset _) (hW.surfaceJoined_of_mem hs
      (singleton_subset_iff.1 ht) (singleton_subset_iff.1 ht') (key t ht) (key t' ht'))

variable (h : IsCollar W.complex M.complex W.inMap) {A : Type*} {F : Finset ℕ → A}

include h

/-- A function on the triangles of surfaces that agrees on joined ones is determined by its values
at the incoming end. -/
theorem surface_apply_eq (hF : IsStratal W.complex ⟨2, σ⟩ F) {κ : SurfaceCell W.complex → A}
    (hκ : ∀ t t', SurfaceJoined W.complex ∅ t t' → κ t = κ t')
    (hend : ∀ (s : SurfaceCell M.complex) t, s.cell.image W.inMap ⊆ t.cell →
      κ t = F (s.cell.image W.inMap)) {t : SurfaceCell W.complex} (ht : t.label = σ) :
    κ t = F t.cell := by
  refine h.apply_eq_of_cells hF (fun s hs => exists_surfaceCell hW hs)
    (fun s t t' hs h h' => hκ _ _ (surfaceJoined_of_subset hW hs h h')) (fun u hu => ?_)
    (ht ▸ t.label_eq)
  have key (s : SurfaceCell M.complex) (hus : u ⊆ s.cell) (hs : s.label = σ) :
      ∃ t : SurfaceCell W.complex, u.image W.inMap ⊆ t.cell ∧ κ t = F (u.image W.inMap) := by
    obtain ⟨t, ht, -⟩ := existsUnique_surfaceCell_of_end hW.cone_in s
    refine ⟨t, (image_subset_image hus).trans ht, (hend s t ht).trans (hF (image_subset_image hus)
      ((hW.label_in u (mem_faces.2 (by rw [hu]; rfl))).trans hu)
      ((hW.label_in _ s.mem_faces).trans (hs ▸ s.label_eq))).symm⟩
  have hc := M.complex.card_le hu
  have hpos := card_pos.2 (M.complex.nonempty_of_mem_faces (mem_faces.2 (by rw [hu]; rfl)))
  simp only [Fin.isValue, Fin.val_two] at hc
  obtain h2 | h1 : u.card = 2 ∨ u.card = 1 := by omega
  · exact key (.mk u σ hu (by rw [h2])) subset_rfl rfl
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    obtain ⟨w, hw, hl⟩ := exists_edge_of_surface_vertex hu
    exact key (.mk {a, w} σ hl (by rw [card_pair hw.symm]))
      (singleton_subset_iff.2 (mem_insert_self a {w})) rfl

/-- A function on the edges of lines that agrees where two of them meet is determined by its values
at the incoming end. -/
theorem line_apply_eq (hF : IsStratal W.complex ⟨1, l⟩ F) {ξ : LineCell W.complex → A}
    (hξ : ∀ v, W.complex.label {v} = some ⟨1, l⟩ → {v} ∉ (·.image W.inMap) '' M.complex.faces →
      {v} ∉ (·.image W.outMap) '' N.complex.faces → ∀ e e' : LineCell W.complex, v ∈ e.cell →
        v ∈ e'.cell → ξ e = ξ e')
    (hend : ∀ (p : LineCell M.complex) e, p.cell.image W.inMap ⊆ e.cell →
      ξ e = F (p.cell.image W.inMap)) {e : LineCell W.complex} (he : e.label = l) :
    ξ e = F e.cell := by
  refine h.apply_eq_of_cells hF (fun s hs => exists_lineCell hW hs)
    (fun s e e' hs h h' => ?_) (fun u hu => ?_) (he ▸ e.label_eq)
  · have hc := W.complex.card_le hs
    have hpos :=
      (nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl) : s ∈ W.complex.faces)).card_pos
    simp only [Fin.isValue, Fin.val_one, add_zero] at hc
    obtain h2 | h1 : s.card = 2 ∨ s.card = 1 := by omega
    · have key (t : LineCell W.complex) (h : s ⊆ t.cell) : s = t.cell :=
        eq_of_subset_of_card_le h (by rw [h2]; exact t.card_eq.le)
      rw [LineCell.ext_cell ((key e h).symm.trans (key e' h'))]
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      rw [singleton_subset_iff] at h h'
      by_cases hE : {v} ∈
          (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces
      · rw [lineCell_eq_of_mem_end hW hs hE h h']
      · exact hξ v hs (fun h => hE (.inl h)) (fun h => hE (.inr h)) e e' h h'
  · have hc := M.complex.card_le hu
    have hpos :=
      (nonempty_of_mem_faces (mem_faces.2 (by rw [hu]; rfl) : u ∈ M.complex.faces)).card_pos
    simp only [Fin.isValue, Fin.val_one] at hc
    obtain ⟨e, he⟩ := exists_lineCell hW
      ((hW.label_in u (mem_faces.2 (by rw [hu]; rfl))).trans hu)
    exact ⟨e, he, hend (.mk u l hu (by omega)) e he⟩

end FurtherNotions.OrbifoldDatum
