import Canon.Lemmas.KLR.WStendhalPicture.Local
import Canon.Lemmas.KLR.WStendhalPicture.Moves

/-!
# The moves of `w`-Stendhal diagrams over a crossing of red strands

The moves (6.21a–c) of Webster inside drawn `w`-Stendhal diagrams are those of stacks of crossings
and dots. With the local relations of Stendhal diagrams they give all relations of `B̃_w`.

## Main results

* `KLR.WStendhalPicture.IsCrossingMove.exists_hasStack`,
  `KLR.WStendhalDiagram.CrossingMove.exists_picture`: moves of pictures and moves of stacks.
* `KLR.WStendhalPicture.map_span_relations`: the relations between pictures are the local relations
  of `B̃_w`.
-/

universe u v

noncomputable section

namespace KLR

open FloerLinks.Webster (relabelPiece)
open WStendhalDiagram (Piece localRelationSpan toSpan)

namespace WStendhalPicture

variable {I : Type u} {k : Type v} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam lam₁ lam₂ : Fin l → I → ℕ} {t u v w : Equiv.Perm (Fin l)} {ν : Multiset I}

section Layers

variable {P P' : WStendhalPicture lam w ν} {U : WStendhalPicture lam u ν}
  {T T' : WStendhalPicture lam₁ t ν} {V : WStendhalPicture lam₂ v ν} {lam₀ : Fin l → I → ℕ}

/-- The pieces of a picture in layers. -/
theorem HasLayers.hasStack (h : P.HasLayers U T V) {E E' E'' : List (Piece lam₀ ν)}
    (hU : U.HasStack E) (hT : T.HasStack E') (hV : V.HasStack E'') :
    P.HasStack (E ++ (E' ++ E'')) := by
  obtain ⟨x, M, hM, hP⟩ := h
  exact hP.hasStack hU (hM.hasStack hT hV)

/-- The triples at the bottom and at the top of a picture in layers. -/
theorem HasLayers.triple_eq (h : P.HasLayers U T V) :
    (P.row 0).triple P.label = ((V.row 0).triple V.label : StendhalTriple lam₀ ν) ∧
      (P.row 1).triple P.label = ((U.row 1).triple U.label : StendhalTriple lam₀ ν) := by
  obtain ⟨x, M, hM, hP⟩ := h
  exact ⟨hP.triple_eq.1.trans hM.triple_eq.1, hP.triple_eq.2.2⟩

/-- The two sides of a move are read as the two sides of a move of stacks. -/
theorem IsCrossingMove.exists_hasStack (h : IsCrossingMove T T') (lam₀ : Fin l → I → ℕ) :
    ∃ E E' : List (Piece lam₀ ν), T.HasStack E ∧ T'.HasStack E' ∧
      (WStendhalDiagram.CrossingMove E E' ∨ WStendhalDiagram.CrossingMove E' E) := by
  obtain ⟨hl, hr, x, y, z, hxy, hyz, hb, ⟨h₁, h₂, h₃, hT⟩, h₁', h₂', h₃', hT'⟩ := h
  obtain ⟨E, hE⟩ := hT.exists_run
  obtain ⟨E', hE'⟩ := hT'.exists_run
  have h0 : T'.row 0 = T.row 0 :=
    ((T'.fits_row (Or.inl rfl)).congr hr).eq (T.fits_row (Or.inl rfl))
  refine ⟨_, _, ⟨_, hT, hE.relabel⟩, ⟨_, hT', hE'.relabel⟩, ?_⟩
  rw [hl, h0] at hE'
  have hp (s t) : (T.row 0).pos s < (T.row 0).pos t ↔ T.curve s 0 < T.curve t 0 :=
    WStrandRow.Fits.lt_iff_lt (T.row 0).fits_pos (T.fits_row (Or.inl rfl)) (T.row 0).pos_injective
      T.curve_zero_injective s t
  exact WStrandRow.crossingMove_of_run ((hp _ _).2 hxy) ((hp _ _).2 hyz) hb hE.relabel hE'.relabel

/-- The moves inside pictures hold. -/
theorem spanEquiv_mem_of_crossingMoves {x : Span k lam w ν} (hx : x ∈ crossingMoves k lam w ν) :
    spanEquiv k lam w ν x ∈ localRelationSpan Q lam w ν := by
  obtain ⟨lam₁, lam₂, u, t, v, U, T, T', V, P, P', h, hP, hP', rfl⟩ := hx
  obtain ⟨E, E', hT, hT', h⟩ := h.exists_hasStack lam
  obtain ⟨D, hU⟩ := U.exists_hasStack
  obtain ⟨D', hV⟩ := V.exists_hasStack
  have hV := hV.relabel (lam₂ := lam)
  rw [map_sub, (hP.hasStack hU hT hV).spanEquiv_draw, (hP'.hasStack hU hT' hV).spanEquiv_draw,
    hP.triple_eq.1, hP.triple_eq.2, hP'.triple_eq.1, hP'.triple_eq.2, ← map_sub]
  have key {E E' : List (Piece lam ν)} (h : WStendhalDiagram.CrossingMove E E')
      (a b : StendhalTriple lam ν) (D D' : List (Piece lam ν)) :
      toSpan w (Finsupp.single (a, D ++ (E ++ D'), b) 1 -
        Finsupp.single (a, D ++ (E' ++ D'), b) 1) ∈ localRelationSpan Q lam w ν :=
    Submodule.subset_span (Or.inr ⟨D, D', E, E', a, b, h, by simp only [List.append_assoc]⟩)
  obtain h | h := h
  · exact key h _ _ _ _
  · rw [← neg_sub, map_neg, neg_mem_iff]
    exact key h _ _ _ _

/-- Pictures that fit together are the layers of a picture when no two red strands cross twice. -/
theorem exists_hasLayers {E E' E'' : List (Piece lam₀ ν)} (hU : U.HasStack E) (hT : T.HasStack E')
    (hV : V.HasStack E'') (hu : ∀ m, lam m = lam₁ (u m)) (ht : ∀ m, lam₁ m = lam₂ (t m))
    (h : (V.row 1).triple V.label = ((T.row 0).triple T.label : StendhalTriple lam₀ ν))
    (h' : (T.row 1).triple T.label = ((U.row 0).triple U.label : StendhalTriple lam₀ ν))
    (hw : WStendhalDiagram.IsReducedFor w (E ++ (E' ++ E''))) :
    ∃ P : WStendhalPicture lam w ν, P.HasLayers U T V := by
  have hTV := hT.isStack.1.append (h ▸ hV.isStack.1)
  obtain ⟨M, hM⟩ := exists_isStack ht h hT hV (hw.of_append (hU.isStack.1.append (h' ▸ hTV))).2
  obtain ⟨P, hP⟩ := exists_isStack hu (hM.triple_eq.2.2.trans h') hU (hM.hasStack hT hV) hw
  exact ⟨P, _, M, hM, hP⟩

/-- The two sides of a move of stacks are read off from the two sides of a move. -/
theorem _root_.KLR.WStendhalDiagram.CrossingMove.exists_picture {E E' : List (Piece lam₀ ν)}
    (h : WStendhalDiagram.CrossingMove E E') {c d : StendhalTriple lam₀ ν}
    (hE : WStendhalDiagram.IsStack E c d ∨ WStendhalDiagram.IsStack E' c d)
    (lam : Fin l → I → ℕ) : ∃ (t : Equiv.Perm (Fin l)) (T T' : WStendhalPicture lam t ν),
      T.HasStack E ∧ T'.HasStack E' ∧ (T.row 0).triple T.label = c ∧ (T.row 1).triple T.label = d ∧
        (T'.row 0).triple T'.label = c ∧ (T'.row 1).triple T'.label = d ∧
          (IsCrossingMove T T' ∨ IsCrossingMove T' T) := by
  let r : WStrandRow l ν := ⟨⟨1, c.kappa⟩, WStendhalDiagram.redPerm E⟩
  obtain ⟨x, y, z, r', hxy, hyz, hb, hr⟩ := h.exists_run (r := r) (i := c.seq) hE
  have hr' : r'.red = 1 := hr.elim (fun h => h.1.red_eq.trans (mul_inv_cancel _))
    fun h => h.2.red_eq.trans (mul_inv_cancel _)
  have hd : r'.triple c.seq = d := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE with hE | hE
    exacts [h1.isStack.top_unique hE, h2.isStack.top_unique hE, h2.isStack.top_unique hE,
      h1.isStack.top_unique hE]
  have hne : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    exacts [hxy.false, hyz.false, (hxy.trans hyz).false]
  have key {e e' e'' : Sym2 (Strand l ν)} (he : [e, e', e''].Nodup) {F : List (Piece lam₀ ν)}
      (hF : WStrandRow.Run c.seq r [e, e', e''] F r') :
      ∃ T : WStendhalPicture lam (WStendhalDiagram.redPerm E)⁻¹ ν, T.label = c.seq ∧ T.row 0 = r ∧
        T.row 1 = r' ∧ (∃ h₁ h₂ h₃, T.WeaklyReads [(h₁, e), (h₂, e'), (h₃, e'')]) ∧
          T.HasStack F := by
    obtain ⟨T, L, h1, h2, h3, hL, hM⟩ := exists_weaklyReads_of_run (hF.relabel (lam := lam)) rfl
      (inv_inv _).symm hr' fun a b => List.nodup_iff_count_le_one.1 he _
    refine ⟨T, h1, h2, h3, ?_, L, hL, by rw [h1, h2, h3, hM]; exact hF⟩
    obtain ⟨⟨y₁, _⟩, L₁, rfl, rfl, h4⟩ := List.map_eq_cons_iff.1 hM
    obtain ⟨⟨y₂, _⟩, L₂, rfl, rfl, h5⟩ := List.map_eq_cons_iff.1 h4
    obtain ⟨⟨y₃, _⟩, L₃, rfl, rfl, h6⟩ := List.map_eq_cons_iff.1 h5
    obtain rfl := List.map_eq_nil_iff.1 h6
    exact ⟨y₁, y₂, y₃, hL⟩
  have hpos {T : WStendhalPicture lam (WStendhalDiagram.redPerm E)⁻¹ ν} (hT : T.row 0 = r) (s t) :
      T.curve s 0 < T.curve t 0 ↔ r.pos s < r.pos t :=
    WStrandRow.Fits.lt_iff_lt (hT ▸ T.fits_row (Or.inl rfl)) r.fits_pos T.curve_zero_injective
      r.pos_injective s t
  have h1 : [s(x, y), s(x, z), s(y, z)].Nodup := by simp [hne, hne.1.symm, hne.2.1.symm]
  have h2 : [s(y, z), s(x, z), s(x, y)].Nodup := by simpa using List.nodup_reverse.2 h1
  have fin {F F' : List (Piece lam₀ ν)}
      (hF : WStrandRow.Run c.seq r [s(x, y), s(x, z), s(y, z)] F r')
      (hF' : WStrandRow.Run c.seq r [s(y, z), s(x, z), s(x, y)] F' r') :
      ∃ T T' : WStendhalPicture lam (WStendhalDiagram.redPerm E)⁻¹ ν,
        T.HasStack F ∧ T'.HasStack F' ∧ (T.row 0).triple T.label = c ∧
          (T.row 1).triple T.label = d ∧ (T'.row 0).triple T'.label = c ∧
            (T'.row 1).triple T'.label = d ∧ IsCrossingMove T T' := by
    obtain ⟨T, hl, h0, h1, hL, hT⟩ := key h1 hF
    obtain ⟨T', hl', h0', h1', hL', hT'⟩ := key h2 hF'
    refine ⟨T, T', hT, hT', by rw [hl, h0]; rfl, by rw [hl, h1, hd], by rw [hl', h0']; rfl,
      by rw [hl', h1', hd], hl'.trans hl.symm, fun s t => (hpos h0' s t).trans (hpos h0 s t).symm,
      x, y, z, (hpos h0 _ _).2 hxy, (hpos h0 _ _).2 hyz, hb, hL, hL'⟩
  rcases hr with ⟨hF, hF'⟩ | ⟨hF, hF'⟩
  · obtain ⟨T, T', h1, h2, h3, h4, h5, h6, h7⟩ := fin hF hF'
    exact ⟨_, T, T', h1, h2, h3, h4, h5, h6, Or.inl h7⟩
  · obtain ⟨T, T', h1, h2, h3, h4, h5, h6, h7⟩ := fin hF hF'
    exact ⟨_, T', T, h2, h1, h5, h6, h3, h4, Or.inr h7⟩

/-- Every move inside a stack is one inside pictures. -/
theorem toSpan_mem_of_crossingMove {E E' : List (Piece lam ν)}
    (h : WStendhalDiagram.CrossingMove E E') (D D' : List (Piece lam ν))
    (a b : StendhalTriple lam ν) : toSpan w (Finsupp.single (a, D ++ (E ++ D'), b) 1 -
      Finsupp.single (a, D ++ (E' ++ D'), b) 1) ∈
        (Submodule.span k (crossingMoves k lam w ν)).map (spanEquiv k lam w ν).toLinearMap := by
  by_cases hv : (WStendhalDiagram.IsStack (D ++ (E ++ D')) a b ∧
      WStendhalDiagram.IsReducedFor w (D ++ (E ++ D'))) ∨
    (WStendhalDiagram.IsStack (D ++ (E' ++ D')) a b ∧
      WStendhalDiagram.IsReducedFor w (D ++ (E' ++ D')))
  · have key {F : List (Piece lam ν)} (h1 : WStendhalDiagram.IsStack (D ++ (F ++ D')) a b)
        (h2 : WStendhalDiagram.IsReducedFor w (D ++ (F ++ D'))) : ∃ c d,
          WStendhalDiagram.IsStack D d b ∧ WStendhalDiagram.IsStack F c d ∧
            WStendhalDiagram.IsStack D' a c ∧
              WStendhalDiagram.IsReducedFor (WStendhalDiagram.redPerm D)⁻¹ D ∧
                WStendhalDiagram.IsReducedFor (WStendhalDiagram.redPerm D')⁻¹ D' := by
      obtain ⟨d, h3, h4⟩ := h1.split
      obtain ⟨c, h5, h6⟩ := h4.split
      exact ⟨c, d, h3, h5, h6, (h2.of_append h1).1, ((h2.of_append h1).2.of_append h4).2⟩
    obtain ⟨c, d, hD, hE, hD', hDr, hDr'⟩ : ∃ c d, WStendhalDiagram.IsStack D d b ∧
        (WStendhalDiagram.IsStack E c d ∨ WStendhalDiagram.IsStack E' c d) ∧
          WStendhalDiagram.IsStack D' a c ∧
            WStendhalDiagram.IsReducedFor (WStendhalDiagram.redPerm D)⁻¹ D ∧
              WStendhalDiagram.IsReducedFor (WStendhalDiagram.redPerm D')⁻¹ D' := by
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨c, d, h3, h4, h5⟩ := key h1 h2
      exacts [⟨c, d, h3, Or.inl h4, h5⟩, ⟨c, d, h3, Or.inr h4, h5⟩]
    generalize (WStendhalDiagram.redPerm D)⁻¹ = u at hDr
    generalize (WStendhalDiagram.redPerm D')⁻¹ = v at hDr'
    obtain ⟨U, hU, hU0, rfl⟩ := exists_hasStack_eq (lam := lam) hD hDr
    obtain ⟨t, T, T', hT, hT', hT0, hT1, hT0', hT1', hTT⟩ := h.exists_picture hE (lam ∘ ⇑u⁻¹)
    obtain ⟨V, hV, rfl, hV1⟩ := exists_hasStack_eq (lam := (lam ∘ ⇑u⁻¹) ∘ ⇑t⁻¹) hD' hDr'
    have hw : WStendhalDiagram.IsReducedFor w (D ++ (E ++ D')) ↔
        WStendhalDiagram.IsReducedFor w (D ++ (E' ++ D')) := by
      simp only [WStendhalDiagram.IsReducedFor, WStendhalDiagram.redPerm_append, List.map_append,
        List.sum_append, hT.isStack.2.1, hT'.isStack.2.1, hT.isStack.2.2, hT'.isStack.2.2]
    obtain ⟨P, hP⟩ := exists_hasLayers (lam := lam) (w := w) hU hT hV
      (fun m => (congrArg lam (u.symm_apply_apply m)).symm)
      (fun m => (congrArg (lam ∘ ⇑u⁻¹) (t.symm_apply_apply m)).symm) (hV1.trans hT0.symm)
      (hT1.trans hU0.symm) (hv.elim (fun h => h.2) fun h => hw.2 h.2)
    obtain ⟨P', hP'⟩ := exists_hasLayers (lam := lam) (w := w) hU hT' hV
      (fun m => (congrArg lam (u.symm_apply_apply m)).symm)
      (fun m => (congrArg (lam ∘ ⇑u⁻¹) (t.symm_apply_apply m)).symm) (hV1.trans hT0'.symm)
      (hT1'.trans hU0.symm) (hv.elim (fun h => hw.1 h.2) fun h => h.2)
    have e := (hP.hasStack hU hT hV).spanEquiv_draw (k := k)
    have e' := (hP'.hasStack hU hT' hV).spanEquiv_draw (k := k)
    rw [hP.triple_eq.1, hP.triple_eq.2] at e
    rw [hP'.triple_eq.1, hP'.triple_eq.2] at e'
    rw [map_sub, ← e, ← e', ← map_sub]
    refine Submodule.mem_map_of_mem ?_
    rcases hTT with hTT | hTT
    · exact Submodule.subset_span ⟨_, _, u, t, v, U, T, T', V, P, P', hTT, hP, hP', rfl⟩
    · rw [← neg_sub, neg_mem_iff]
      exact Submodule.subset_span ⟨_, _, u, t, v, U, T', T, V, P', P, hTT, hP', hP, rfl⟩
  · rw [not_or] at hv
    rw [map_sub, WStendhalDiagram.toSpan_of_not hv.1, WStendhalDiagram.toSpan_of_not hv.2, sub_zero]
    exact zero_mem _

end Layers

/-- **The local relations of `B̃_w`** are those of the pictures. -/
theorem map_span_relations (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    (Submodule.span k (localRelations Q lam w ν ∪ crossingMoves k lam w ν)).map
      (spanEquiv k lam w ν).toLinearMap = localRelationSpan Q lam w ν := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx | hx, rfl⟩
    exacts [spanEquiv_mem_of_localRelations hx, spanEquiv_mem_of_crossingMoves hx]
  · rintro _ (⟨E, t, x, p, q, h, rfl⟩ | ⟨D, D', E, E', a, b, h, rfl⟩)
    · exact Submodule.map_mono (Submodule.span_mono Set.subset_union_left)
        (toSpan_mem_of_rel (σ := (WStendhalDiagram.redPerm E)⁻¹) (inv_inv _).symm t x h)
    · rw [List.append_assoc, List.append_assoc]
      exact Submodule.map_mono (Submodule.span_mono Set.subset_union_right)
        (toSpan_mem_of_crossingMove h D D' a b)

end WStendhalPicture

end KLR
