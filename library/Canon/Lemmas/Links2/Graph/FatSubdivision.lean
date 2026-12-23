import Canon.Published2.FatGraph.Face
import Canon.Published2.FatGraph.Subdivision

/-!
# The faces of a subdivided fat graph

The subdivision has the same faces and the same Euler characteristic.
-/

namespace Published2.FatGraph

variable {V L W K : Type*} (Γ : FatGraph V L) {Δ : LinkGraph W K} (f : GraphMap Γ.toLinkGraph Δ)
  (hf : ∀ e, f.onEdge e ≠ [])

/-- After the last strand of a link comes the last strand of the next link. -/
theorem next_lastStrand (e : L) :
    (subdivision Γ f hf).next (f.lastStrand hf e) = f.lastStrand hf (Γ.next e) :=
  dif_neg (f.not_lt_lastStrand hf e)

/-- At a cut the strand from the other side comes next. -/
theorem next_of_lt (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    (subdivision Γ f hf).next s = f.otherStrand s h :=
  dif_pos h

/-- On the boundary of a face a strand is followed by the next piece of its edge. -/
theorem facePerm_of_lt (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    (subdivision Γ f hf).facePerm s = ⟨s.edge, s.index + 1, h⟩ :=
  (congrArg f.subdivision.reverse (next_of_lt Γ f hf s h)).trans
    (f.subdivision.reverse_reverse _)

/-- On the boundary of a face the last strand of a link is followed by the first strand of the next
link on this boundary. -/
theorem facePerm_lastStrand (e : L) : (subdivision Γ f hf).facePerm (f.lastStrand hf e) =
    ⟨Γ.facePerm e, 0, List.length_pos_iff.2 (hf _)⟩ :=
  (congrArg f.subdivision.reverse (next_lastStrand Γ f hf e)).trans
    (GraphMap.Strand.ext rfl (Nat.sub_self _))

/-- A strand lies on the boundary of the same face as the last strand of its edge. -/
theorem sameCycle_lastStrand (s : f.Strand) :
    (subdivision Γ f hf).facePerm.SameCycle s (f.lastStrand hf s.edge) := by
  obtain ⟨e, i, hi⟩ := s
  induction h : (f.onEdge e).length - 1 - i generalizing i with
  | zero =>
    rw [← f.eq_lastStrand hf ⟨e, i, hi⟩ (by dsimp only; omega)]
    exact .rfl
  | succ n ih =>
    have h' : i + 1 < (f.onEdge e).length := by omega
    rw [← Equiv.Perm.sameCycle_apply_left, facePerm_of_lt Γ f hf ⟨e, i, hi⟩ h']
    exact ih (i + 1) h' (by omega)

/-- Two strands lie on the boundary of one face exactly if their edges do. -/
theorem sameCycle_facePerm_iff (s t : f.Strand) : (subdivision Γ f hf).facePerm.SameCycle s t ↔
    Γ.facePerm.SameCycle s.edge t.edge := by
  have := Γ.finite_links
  have := f.finite_strand
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set t := ((subdivision Γ f hf).facePerm ^ n) s
      refine ih.trans ?_
      by_cases h : t.index + 1 < (f.onEdge t.edge).length
      · rw [facePerm_of_lt Γ f hf t h]
      · rw [← f.eq_lastStrand hf t h, facePerm_lastStrand]
        exact Equiv.Perm.sameCycle_apply_right.2 .rfl
  · refine (sameCycle_lastStrand Γ f hf s).trans (.trans ?_ (sameCycle_lastStrand Γ f hf t).symm)
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn h
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ih.trans ?_
      rw [← Equiv.Perm.sameCycle_apply_left, facePerm_lastStrand]
      exact sameCycle_lastStrand Γ f hf _

/-- The vertices without links are those of `Γ`. -/
theorem forall_target_ne_iff (x : f.SubdivisionVertex) :
    (∀ s, (subdivision Γ f hf).target s ≠ x) ↔ ∃ v, x = .inl v ∧ ∀ e, Γ.target e ≠ v := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain v | ⟨s, hs⟩ := x
    · exact ⟨v, rfl, fun e he => h (f.lastStrand hf e) (by
        rw [← he]
        exact f.target_of_not_lt _ (f.not_lt_lastStrand hf e))⟩
    · exact absurd (f.source_subdivision_of_pos s hs) (h _)
  · rintro ⟨v, rfl, hv⟩ s hs
    by_cases h : s.index + 1 < (f.onEdge s.edge).length
    · exact Sum.inr_ne_inl ((f.target_of_lt s h).symm.trans hs)
    · exact hv _ (Sum.inl_injective ((f.target_of_not_lt s h).symm.trans hs))

/-- The faces of the subdivision are those of `Γ`: the face of a strand is that of its edge. -/
noncomputable def faceEquiv : Face (subdivision Γ f hf) ≃ Face Γ :=
  Equiv.sumCongr
    (Equiv.ofBijective (Quotient.map GraphMap.Strand.edge fun s t h =>
        (sameCycle_facePerm_iff Γ f hf s t).1 h) <| by
      refine ⟨?_, ?_⟩
      · rintro ⟨s⟩ ⟨t⟩ h
        exact Quotient.sound ((sameCycle_facePerm_iff Γ f hf s t).2 (Quotient.exact h))
      · rintro ⟨e⟩
        exact ⟨Quotient.mk _ (f.lastStrand hf e), rfl⟩)
    (Equiv.ofBijective (fun x => ⟨((forall_target_ne_iff Γ f hf x.1).1 x.2).choose,
        ((forall_target_ne_iff Γ f hf x.1).1 x.2).choose_spec.2⟩) <| by
      refine ⟨fun x y h => ?_, fun v => ?_⟩
      · have hx := ((forall_target_ne_iff Γ f hf x.1).1 x.2).choose_spec.1
        have hy := ((forall_target_ne_iff Γ f hf y.1).1 y.2).choose_spec.1
        exact Subtype.ext (hx.trans ((congrArg Sum.inl (Subtype.ext_iff.1 h)).trans hy.symm))
      · have h := (forall_target_ne_iff Γ f hf (.inl v.1)).2 ⟨_, rfl, v.2⟩
        refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
        exact (Sum.inl_injective ((forall_target_ne_iff Γ f hf (.inl v.1)).1 h).choose_spec.1).symm)

/-- A face of the subdivision is marked if and only if it is marked in `Γ`. -/
theorem faceEquiv_mem_markedPlaquette (p : Face (subdivision Γ f hf)) :
    faceEquiv Γ f hf p ∈ Γ.markedPlaquette ↔ p ∈ (subdivision Γ f hf).markedPlaquette := by
  obtain q | x := p
  · obtain ⟨s, rfl⟩ := Quotient.exists_rep q
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, h⟩
      exact ⟨f.lastStrand hf e, he,
        Quotient.sound ((sameCycle_facePerm_iff Γ f hf _ s).2 (Quotient.exact h))⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t.edge, ht,
        Quotient.sound ((sameCycle_facePerm_iff Γ f hf t s).1 (Quotient.exact h))⟩
  · have h := ((forall_target_ne_iff Γ f hf x.1).1 x.2).choose_spec.1
    refine ⟨fun hx => ⟨_, hx, h.symm⟩, ?_⟩
    rintro ⟨v, hv, e⟩
    exact (congrArg (· ∈ Γ.markedVertices) (Sum.inl_injective (e.trans h))).mp hv

/-- Every cut of an edge has two strands that start there. -/
theorem card_cut [Finite L] : Nat.card {s : f.Strand // 0 < s.index} =
    2 * Nat.card (Quot fun s t : {s : f.Strand // 0 < s.index} =>
      t.1.edge = Γ.reverse s.1.edge ∧ t.1.index = (f.onEdge s.1.edge).length - s.1.index) := by
  have := f.finite_strand
  set R := fun s t : {s : f.Strand // 0 < s.index} =>
    t.1.edge = Γ.reverse s.1.edge ∧ t.1.index = (f.onEdge s.1.edge).length - s.1.index
  have := Fintype.ofFinite (Quot R)
  have h : ∀ q : Quot R, Nat.card {s // Quot.mk R s = q} = 2 := by
    rintro ⟨s⟩
    have hs := s.1.index_lt
    have hl := f.length_onEdge_reverse s.1.edge
    let t : {s : f.Strand // 0 < s.index} :=
      ⟨⟨Γ.reverse s.1.edge, (f.onEdge s.1.edge).length - s.1.index, by have := s.2; omega⟩,
        by dsimp only; omega⟩
    have hst : R s t := ⟨rfl, rfl⟩
    refine Nat.card_eq_two_iff.2 ⟨⟨s, rfl⟩, ⟨t, (Quot.sound hst).symm⟩, fun h => ?_, ?_⟩
    · exact Γ.reverse_ne _ (congrArg (fun u => u.1.1.edge) h).symm
    · refine Set.eq_univ_iff_forall.2 fun u => ?_
      rcases (f.mk_eq_mk_iff).1 (congrArg Sum.inr u.2.symm) with e | e
      · exact .inl (Subtype.ext e)
      · exact .inr (Subtype.ext (Subtype.ext (GraphMap.Strand.ext e.1 e.2)))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quot.mk R)), Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

/-- There is one first strand for each link. -/
theorem card_strand [Finite L] (hf : ∀ e, f.onEdge e ≠ []) :
    Nat.card f.Strand = Nat.card L + Nat.card {s : f.Strand // 0 < s.index} := by
  have := f.finite_strand
  let e : L ≃ {s : f.Strand // ¬ 0 < s.index} :=
    { toFun := fun e => ⟨⟨e, 0, List.length_pos_iff.2 (hf e)⟩, Nat.lt_irrefl 0⟩
      invFun := fun s => s.1.edge
      left_inv := fun _ => rfl
      right_inv := fun s =>
        Subtype.ext (GraphMap.Strand.ext rfl (Nat.eq_zero_of_not_pos s.2).symm) }
  rw [← Nat.card_congr (Equiv.sumCompl fun s : f.Strand => 0 < s.index), Nat.card_sum,
    Nat.card_congr e, add_comm]

/-- The subdivision has the same Euler characteristic. -/
theorem eulerChar_subdivision : eulerChar (subdivision Γ f hf) = eulerChar Γ := by
  have := Γ.finite_links
  have := Γ.finite_vertices
  have := f.finite_strand
  have hF : Nat.card (subdivision Γ f hf).Plaquette = Nat.card Γ.Plaquette :=
    Nat.card_congr (faceEquiv Γ f hf)
  rw [eulerChar, eulerChar, _root_.FatGraph.eulerChar, _root_.FatGraph.eulerChar, hF, Nat.card_sum,
    card_strand Γ f hf, card_cut, Nat.add_mul_div_left _ _ two_pos]
  push_cast
  ring

end Published2.FatGraph
