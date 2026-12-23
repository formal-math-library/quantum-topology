import Canon.Lemmas.Links2.BarycentricSubdivision.StdRealization
import Canon.Published2.ChainMail

/-!
# The height over the dual graph

## Main results

* `Published2.ChainMail.height_of_isCoordinates`: the height in terms of the coordinates with
  respect to the barycentric subdivision.
* `Published2.ChainMail.height_of_mem_closedFace`,
  `Published2.ChainMail.height_of_mem_closedFace_insert`: the height in a triangle, and in a
  tetrahedron near one of its triangles.
* `Published2.ChainMail.height_le_iff_of_mem_closedFace`: the points of a triangle below a height.
-/

open AbstractSimplicialComplex Published2.BarycentricSubdivision Set

noncomputable section

namespace Published2.ChainMail

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V} {x : K.stdRealization}
  {c : Finset V →₀ ℝ}

/-- The height is the sum of the weights of the vertices and the edges. -/
theorem height_of_isCoordinates (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) : height K x = ∑ s with s.card ≤ 2, c s :=
  Finset.sum_congr rfl fun s _ => h.coordinate_eq s

/-- The weights of the larger simplices make up the rest. -/
theorem height_eq_one_sub (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) : height K x = 1 - ∑ s with ¬ s.card ≤ 2, c s := by
  rw [height_of_isCoordinates h, eq_sub_iff_add_eq, Finset.sum_filter_add_sum_filter_not,
    ← h.sum_eq_one]
  exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
    Finsupp.notMem_support_iff.1 hs).symm

/-- In a triangle the height is one less the weight of the triangle. -/
theorem height_eq_one_sub_weight (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) {f : Finset V} (hf : f.card = 3)
    (hx : x.1 ∈ closedFace f) : height K x = 1 - c f := by
  rw [height_eq_one_sub h, Finset.sum_eq_single f]
  · intro s hs hsf
    by_contra h0
    have hsub := subset_of_mem_closedFace h hx h0
    exact hsf (Finset.eq_of_subset_of_card_le hsub (by
      have := (Finset.mem_filter.1 hs).2
      omega))
  · intro hn
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ f, by omega⟩) hn

/-- In a triangle the height is one less three times the least coordinate. -/
theorem height_of_mem_closedFace {f : Finset V} (hf : f.card = 3) (hx : x.1 ∈ closedFace f) :
    height K x = 1 - 3 * ⨅ v : f, x.1 v := by
  obtain ⟨c, h⟩ := exists_isCoordinates x
  have h0 := h.weight_eq (Finset.card_pos.1 (by omega : 0 < f.card))
  have h1 : (⨆ w : {w // w ∉ f}, Finsupp.equivFunOnFinite.symm x.1 w) = 0 := by
    have : ∀ w : {w // w ∉ f}, Finsupp.equivFunOnFinite.symm x.1 w = 0 := fun w => hx.2 w w.2
    simp [this]
  have h2 : 0 ≤ ⨅ v : f, Finsupp.equivFunOnFinite.symm x.1 v :=
    Real.iInf_nonneg fun v => hx.1.1 v
  rw [h1, sub_zero, hf, max_eq_right h2] at h0
  rw [height_eq_one_sub_weight h hf hx, h0]
  rfl

/-- In a tetrahedron, the height of a point whose least coordinate is that at the vertex `w`. -/
theorem height_of_mem_closedFace_insert [DecidableEq V] {f : Finset V} {w : V} (hf : f.card = 3)
    (hw : w ∉ f) (hx : x.1 ∈ closedFace (insert w f)) (hle : ∀ v ∈ f, x.1 w ≤ x.1 v) :
    height K x = 1 - 3 * (⨅ v : f, x.1 v) - x.1 w := by
  obtain ⟨c, h⟩ := exists_isCoordinates x
  have hfs : Nonempty f := (Finset.card_pos.1 (by omega : 0 < f.card)).to_subtype
  have hws : Nonempty {v // v ∉ f} := ⟨⟨w, hw⟩⟩
  have hts : Nonempty ↥(insert w f) := ⟨⟨w, Finset.mem_insert_self w f⟩⟩
  have hle' : x.1 w ≤ ⨅ v : f, x.1 v := le_ciInf fun v => hle v v.2
  -- the weight of the tetrahedron
  have ht : c (insert w f) = 4 * x.1 w := by
    have h1 : (⨆ v : {v // v ∉ insert w f}, x.1 v) = 0 := by
      have : ∀ v : {v // v ∉ insert w f}, x.1 v = 0 := fun v => hx.2 v v.2
      simp [this]
    have h2 : (⨅ v : ↥(insert w f), x.1 v) = x.1 w :=
      le_antisymm (ciInf_le (f := fun v : ↥(insert w f) => x.1 v) (finite_range _).bddBelow
        ⟨w, Finset.mem_insert_self w f⟩) (le_ciInf fun v =>
          (Finset.mem_insert.1 v.2).elim (fun h => by rw [h]) (hle v))
    have h3 := h.weight_eq (Finset.insert_nonempty w f)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
    rw [h3, h1, h2, sub_zero, max_eq_right (hx.1.1 w), Finset.card_insert_of_notMem hw, hf]
    norm_num
  -- the weight of the triangle opposite to `w`
  have hf' : c f = 3 * ((⨅ v : f, x.1 v) - x.1 w) := by
    have h1 : (⨆ v : {v // v ∉ f}, x.1 v) = x.1 w := by
      refine le_antisymm (ciSup_le fun v => ?_) (le_ciSup (f := fun v : {v // v ∉ f} => x.1 v)
        (finite_range _).bddAbove ⟨w, hw⟩)
      by_cases hv : v.1 = w
      · rw [hv]
      · exact (hx.2 v fun h => (Finset.mem_insert.1 h).elim hv v.2).trans_le (hx.1.1 w)
    have h3 := h.weight_eq (Finset.card_pos.1 (by omega : 0 < f.card))
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
    rw [h3, h1, hf, max_eq_right (sub_nonneg.2 hle')]
    norm_num
  -- the other triangles have no weight
  have h0 : ∀ s : Finset V, ¬ s.card ≤ 2 → s ≠ f ∧ s ≠ insert w f → c s = 0 := by
    rintro s hs ⟨hsf, hst⟩
    by_contra hc
    have hsub := subset_of_mem_closedFace h hx hc
    have hlt := Finset.card_lt_card (hsub.ssubset_of_ne hst)
    rw [Finset.card_insert_of_notMem hw, hf] at hlt
    have hws : w ∈ s := by
      by_contra hws
      exact hsf (Finset.eq_of_subset_of_card_le
        ((Finset.subset_insert_iff_of_notMem hws).1 hsub) (by omega))
    obtain ⟨v, hvf, hvs⟩ := Finset.not_subset.1 fun h : f ⊆ s =>
      hst (hsub.antisymm (Finset.insert_subset hws h))
    have h1 : (⨅ v : s, x.1 v) ≤ x.1 w :=
      ciInf_le (f := fun v : s => x.1 v) (finite_range _).bddBelow ⟨w, hws⟩
    have h2 : x.1 v ≤ ⨆ v : {v // v ∉ s}, x.1 v :=
      le_ciSup (f := fun v : {v // v ∉ s} => x.1 v) (finite_range _).bddAbove ⟨v, hvs⟩
    have h3 := h.weight_eq ⟨w, hws⟩
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
    rw [max_eq_left (by linarith [hle v hvf]), mul_zero] at h3
    exact hc h3
  have hft : f ≠ insert w f := fun h => hw (h ▸ Finset.mem_insert_self w f)
  rw [height_eq_one_sub h, Finset.sum_eq_add f (insert w f) hft
    (fun s hs => h0 s (Finset.mem_filter.1 hs).2), ht, hf']
  · ring
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) h
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.card_insert_of_notMem hw]; omega⟩) h

/-- The points of a triangle of height at most `a` are those with all coordinates at least
`(1 - a) / 3`. -/
theorem height_le_iff_of_mem_closedFace {f : Finset V} (hf : f.card = 3)
    (hx : x.1 ∈ closedFace f) {a : ℝ} : height K x ≤ a ↔ ∀ v ∈ f, (1 - a) / 3 ≤ x.1 v := by
  have : Nonempty f := (Finset.card_pos.1 (by omega : 0 < f.card)).to_subtype
  rw [height_of_mem_closedFace hf hx]
  constructor
  · intro h v hv
    have := ciInf_le (finite_range fun v : f => x.1 v).bddBelow ⟨v, hv⟩
    dsimp only at this
    linarith
  · intro h
    have : (1 - a) / 3 ≤ ⨅ v : f, x.1 v := le_ciInf fun v => h v v.2
    linarith

end Published2.ChainMail
