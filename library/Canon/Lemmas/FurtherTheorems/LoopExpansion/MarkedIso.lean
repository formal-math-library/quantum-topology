/-
Marked open diagrams that differ by a renaming.
-/
import Canon.Jacobi.MarkedOpenDiagram
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass

/-!
# Marked open diagrams that differ by a renaming

Bijections of the vertices and of the edges that respect the gluing and the marks do not change
the series of open diagrams that a marked open diagram stands for.

## Main results

* `FurtherTheorems.LoopExpansion.attachFun_rename`: the graphs with legs correspond.
* `FurtherTheorems.LoopExpansion.expand_rename`: the series agree.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Jacobi Jacobi.MarkedOpenDiagram Jacobi.TangleDiagram

variable {k : Type*} [CommRing k] {M M' : MarkedOpenDiagram k}

/-- The renaming of the places of the gluing. -/
abbrev renamePlace (f : M.V ≃ M'.V) (g : M.E ≃ M'.E) :
    (M.V × Fin 3) ⊕ (M.E × Fin 2) → (M'.V × Fin 3) ⊕ (M'.E × Fin 2) :=
  Sum.map (Prod.map f id) (Prod.map g id)

variable (f : M.V ≃ M'.V) (g : M.E ≃ M'.E)

/-- The renaming of the legs. -/
abbrev renameLeg (n : M'.E → ℕ) : (Σ e : M.E, Fin (n (g e))) ≃ Σ e : M'.E, Fin (n e) :=
  Equiv.sigmaCongrLeft (β := fun e => Fin (n e)) g

/-- The renaming of the half-edges of the graphs with legs. -/
abbrev renameHalf (n : M'.E → ℕ) :
    HalfEdge (M.V ⊕ Σ e : M.E, Fin (n (g e))) (Σ e : M.E, Fin (n (g e))) ≃
      HalfEdge (M'.V ⊕ Σ e : M'.E, Fin (n e)) (Σ e : M'.E, Fin (n e)) :=
  halfEdgeEquiv (f.sumCongr (renameLeg g n)) (renameLeg g n)

variable {f g} (h : ∀ x, M'.glue (renamePlace f g x) = renamePlace f g (M.glue x))
include h

/-- Beyond an edge one arrives at corresponding places. -/
theorem across_rename (n : M'.E → ℕ) (e : M.E) (i : Fin 2)
    (c : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n (g e))) (Σ e : M.E, Fin (n (g e)))) :
    renameHalf f g n (across M.glue (fun e => n (g e)) e i c) =
      across M'.glue n (g e) i (renameHalf f g n c) := by
  have h' : M'.glue (Sum.inr (g e, i)) = renamePlace f g (M.glue (Sum.inr (e, i))) :=
    h (Sum.inr (e, i))
  cases hg : M.glue (Sum.inr (e, i)) with
  | inl y =>
    rw [hg] at h'
    rw [across_of_slot (v := y.1) (j := y.2) hg, across_of_slot (v := f y.1) (j := y.2) h']
    rfl
  | inr y =>
    rw [hg] at h'
    rw [across_of_end hg, across_of_end h']

/-- The graphs with legs attached correspond. -/
theorem attachFun_rename (n : M'.E → ℕ)
    (x : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n (g e))) (Σ e : M.E, Fin (n (g e)))) :
    renameHalf f g n (attachFun M.glue (fun e => n (g e)) x) =
      attachFun M'.glue n (renameHalf f g n x) := by
  rcases x with ⟨v | ⟨e, i⟩, j⟩ | ⟨e, i⟩
  · have h' : M'.glue (Sum.inl (f v, j)) = renamePlace f g (M.glue (Sum.inl (v, j))) :=
      h (Sum.inl (v, j))
    cases hg : M.glue (Sum.inl (v, j)) with
    | inl y => exact absurd hg (M.glue_slot _ _)
    | inr y =>
      obtain ⟨e, i⟩ := y
      rw [hg] at h'
      change _ = attachFun M'.glue n (Sum.inl (Sum.inl (f v), j))
      rw [attachFun_slot hg, attachFun_slot (e := g e) (i := i) h']
      by_cases h0 : 0 < n (g e)
      · rw [dif_pos h0, dif_pos h0]
        split_ifs <;> rfl
      · rw [dif_neg h0, dif_neg h0, across_rename h]
        rfl
  · change _ = attachFun M'.glue n (Sum.inl (Sum.inr ⟨g e, i⟩, j))
    fin_cases j
    · rfl
    · simp only [attachFun, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_false, if_true]
      by_cases hi : i.1 + 1 < n (g e)
      · rw [dif_pos hi, dif_pos hi]
        rfl
      · rw [dif_neg hi, dif_neg hi, across_rename h]
        rfl
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false]
      by_cases hi : 0 < i.1
      · rw [dif_pos hi, dif_pos hi]
        rfl
      · rw [dif_neg hi, dif_neg hi, across_rename h]
        rfl
  · rfl

/-- The terms agree. -/
theorem term_rename (n : M'.E → ℕ) : M'.term n = M.term fun e => n (g e) := by
  have hgraph : M'.attachGraph n =
      (M.attachGraph fun e => n (g e)).map (renameHalf f g n) := by
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (renameHalf f g n).surjective y
    rw [Diagram.map_pair_apply]
    exact (attachFun_rename h n x).symm
  have hlegs : M'.HasLegs n ↔ M.HasLegs fun e => n (g e) := by
    refine and_congr ?_ ?_
    · refine ⟨fun h1 e he => h1 (g e) ?_, fun h1 e' he' => ?_⟩
      · exact (h (Sum.inr (e, 0))).trans (congrArg (renamePlace f g) he)
      · obtain ⟨e, rfl⟩ := g.surjective e'
        refine h1 e ?_
        have h2 := (h (Sum.inr (e, 0))).symm.trans he'
        rcases hg : M.glue (Sum.inr (e, 0)) with y | y
        · rw [hg] at h2
          simp at h2
        · rw [hg] at h2
          simp only [Sum.map_inr, Prod.map, id_eq, Sum.inr.injEq, Prod.mk.injEq,
            EmbeddingLike.apply_eq_iff_eq] at h2
          exact congrArg Sum.inr (Prod.ext h2.1 h2.2)
    · rw [hgraph]
      exact Diagram.forall_exists_linked_map_iff _ _ _
  unfold term
  by_cases hM : M.HasLegs fun e => n (g e)
  · rw [dif_pos hM, dif_pos (hlegs.2 hM)]
    refine TangleSpace.of_iso (k := k) (κ := fun _ : Unit => SiteKind.asterisk)
      (Iso.of_pair (D := M.attach _ hM) (E := M'.attach n (hlegs.2 hM))
        (f.sumCongr (renameLeg g n)) (renameLeg g n)
        (fun x => (attachFun_rename h n x).symm) fun s => ?_)
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map (Equiv.injective _))).2 fun l => ?_
    refine iff_of_true (Finset.mem_toList.2 (Finset.mem_univ l)) (List.mem_map.2
      ⟨(renameLeg g n).symm l, Finset.mem_toList.2 (Finset.mem_univ _),
        Equiv.apply_symm_apply _ _⟩)
  · rw [dif_neg hM, dif_neg (mt hlegs.1 hM)]

/-- **A renaming does not change the series** that a marked open diagram stands for. -/
theorem expand_rename (hs : ∀ e, M'.series (g e) = M.series e) (d : ℕ) :
    (M'.expand.1 d : OpenSpace k) = M.expand.1 d := by
  refine Finset.sum_equiv (g.arrowCongr (Equiv.refl ℕ)).symm (fun n => ?_) fun n _ => ?_
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Fintype.card_congr f]
    refine and_congr ⟨fun h1 e => h1 (g e), fun h1 e => ?_⟩ ?_
    · simpa using h1 (g.symm e)
    · rw [← Equiv.sum_comp g]
      rfl
  · rw [term_rename h, ← Equiv.prod_comp g]
    simp only [hs]
    rfl

end FurtherTheorems.LoopExpansion

end
