/-
Pushing one crosscut of a ladder onto another along the rungs.
-/
import Canon.Lemmas.Jordan.Ladder

/-!
# Pushing a crosscut along the rungs of a ladder

In the closed Jordan domain of a curve `A ∪ B`, made of two arcs from `a` to `b`, let finitely
many pairwise disjoint crosscuts, the rungs, join `A` to `B`, and let `L`, `L'` be two crosscuts
from `a` to `b`, each of which meets every rung in exactly one point.  Then a homeomorphism of
the domain that fixes the boundary curve pointwise maps `L` onto `L'` and every rung onto itself.

The crosscut `L` cuts every rung into a half in the cell of `A ∪ L` and a half in the cell of
`B ∪ L`, and likewise for `L'`.  The Schoenflies theorem with crosscuts between two arcs maps
the cell of `A ∪ L` onto the cell of `A ∪ L'`, with the identity on `A`; the Schoenflies theorem
with crosscuts then maps the cell of `B ∪ L` onto the cell of `B ∪ L'`, with the identity on `B`
and the first map on `L`; the two maps are glued along `L`.

## Main results

* `Jordan.IsCut.subset_inside_left_of_inter_eq`: an arc from an inner point of the first arc of
  the curve to a point of a crosscut, which meets the crosscut in that point only, runs in the
  first cell of the crosscut.
* `Jordan.IsCut.exists_split_rung`: a crosscut from `A` to `B` that meets the crosscut `L` in
  one point is cut there into a crosscut of the cell of `A ∪ L` and one of the cell of `B ∪ L`.
* `Jordan.exists_homeomorph_cell_of_strands`: the homeomorphism.
-/

open Set Topology

namespace Jordan

section Cut

variable {J J₁ J₂ L : Set ℂ} {p q : ℂ}

/-- An arc from an inner point `c` of the first arc of the curve to a point `x` of a crosscut,
which otherwise runs inside the curve and meets the crosscut in `x` only, runs inside the first
of the two cells of the crosscut. -/
theorem IsCut.subset_inside_left_of_inter_eq (h : IsCut J J₁ J₂ L p q) {T : Set ℂ} {c x : ℂ}
    (hT : IsArc T c x) (hc : c ∈ J₁ \ {p, q}) (hTJ : T ⊆ inside J ∪ {c, x})
    (hTL : T ∩ L = {x}) : T ⊆ inside (J₁ ∪ L) ∪ {c, x} := by
  have hcJ : c ∉ inside J := fun hc' =>
    disjoint_left.1 (Jordan.disjoint_inside J) hc' (h.left_subset hc.1)
  have hsub : T \ {c, x} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    rintro z ⟨hz, hzne⟩
    have hzJ : z ∈ inside J := (hTJ hz).resolve_right hzne
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · have hzx : z ∈ ({x} : Set ℂ) := hTL ▸ (⟨hz, hzJ.1⟩ : z ∈ T ∩ L)
      exact absurd (Or.inr hzx) hzne
  rcases hT.isPreconnected_diff.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h₁ | h₂
  · intro z hz
    by_cases hz' : z ∈ ({c, x} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (h₁ ⟨hz, hz'⟩)
  · exfalso
    have hc' : c ∈ cell (J₂ ∪ L) := by
      rw [h.isJordanCurve_right.cell_eq_closure]
      exact closure_mono h₂ hT.left_mem_closure_diff
    rcases hc' with hc' | hc' | hc'
    · exact hcJ (h.inside_right_subset hc')
    · exact hc.2 (h.inter_eq ▸ (⟨hc.1, hc'⟩ : c ∈ J₁ ∩ J₂))
    · rcases h.subset hc' with hc'' | hc''
      · exact hcJ hc''
      · exact hc.2 hc''

/-- Let `L` be a crosscut from `a` to `b` of the Jordan curve `A ∪ B`, made of two arcs from `a`
to `b`.  A crosscut `σ` from an inner point `c` of `A` to an inner point `d` of `B` that meets
`L` in exactly one point `x` is cut at `x` into an arc from `c` to `x`, a crosscut of the cell
of `A ∪ L`, and an arc from `x` to `d`, a crosscut of the cell of `B ∪ L`; and `x` is an inner
point of `L`. -/
theorem IsCut.exists_split_rung {A B σ : Set ℂ} {a b c d x : ℂ}
    (h : IsCut (A ∪ B) A B L a b) (hσ : IsArc σ c d) (hσJ : σ ⊆ inside (A ∪ B) ∪ {c, d})
    (hc : c ∈ A \ {a, b}) (hd : d ∈ B \ {a, b}) (hx : σ ∩ L = {x}) :
    x ∈ L \ {a, b} ∧ ∃ S T : Set ℂ, IsArc S c x ∧ IsArc T x d ∧ S ∪ T = σ ∧
      S ⊆ inside (A ∪ L) ∪ {c, x} ∧ T ⊆ inside (B ∪ L) ∪ {x, d} := by
  have hxσL : x ∈ σ ∩ L := hx ▸ mem_singleton x
  have hnot : ∀ z ∈ A ∪ B, z ∉ inside (A ∪ B) := fun z hz hz' =>
    disjoint_left.1 (Jordan.disjoint_inside (A ∪ B)) hz' hz
  have hcL : c ∉ L := fun hcL =>
    (h.subset hcL).elim (hnot c (Or.inl hc.1)) hc.2
  have hdL : d ∉ L := fun hdL =>
    (h.subset hdL).elim (hnot d (Or.inr hd.1)) hd.2
  have hxc : x ≠ c := fun hxc => hcL (hxc ▸ hxσL.2)
  have hxd : x ≠ d := fun hxd => hdL (hxd ▸ hxσL.2)
  have hcd : ∀ z ∈ ({a, b} : Set ℂ), z ∉ σ := by
    intro z hz hzσ
    have hzA : z ∈ A := by
      rcases hz with rfl | rfl
      · exact h.left.left_mem
      · exact h.left.right_mem
    have hzB : z ∈ B := by
      rcases hz with rfl | rfl
      · exact h.right.left_mem
      · exact h.right.right_mem
    rcases hσJ hzσ with hz' | hz' | hz'
    · exact hnot z (Or.inl hzA) hz'
    · exact hc.2 (hz' ▸ hz)
    · exact hd.2 (mem_singleton_iff.1 hz' ▸ hz)
  obtain ⟨S, T, hS, hT, hST, hSTi⟩ := hσ.exists_split hxσL.1 hxc hxd
  have hSσ : S ⊆ σ := hST ▸ subset_union_left
  have hTσ : T ⊆ σ := hST ▸ subset_union_right
  refine ⟨⟨hxσL.2, fun hxab => hcd x hxab hxσL.1⟩, S, T, hS, hT, hST, ?_, ?_⟩
  · refine h.subset_inside_left_of_inter_eq hS hc (fun z hz => ?_) ?_
    · rcases hσJ (hSσ hz) with hz' | hz' | hz'
      · exact Or.inl hz'
      · exact Or.inr (Or.inl hz')
      · have hzx : z ∈ ({x} : Set ℂ) :=
          hSTi ▸ (⟨hz, mem_singleton_iff.1 hz' ▸ hT.right_mem⟩ : z ∈ S ∩ T)
        exact Or.inr (Or.inr hzx)
    · refine Subset.antisymm (fun z hz => hx ▸ (⟨hSσ hz.1, hz.2⟩ : z ∈ σ ∩ L)) ?_
      rintro z rfl
      exact ⟨hS.right_mem, hxσL.2⟩
  · rw [pair_comm]
    refine h.symm.subset_inside_left_of_inter_eq hT.symm hd (fun z hz => ?_) ?_
    · rcases hσJ (hTσ hz) with hz' | hz' | hz'
      · exact Or.inl hz'
      · have hzx : z ∈ ({x} : Set ℂ) :=
          hSTi ▸ (⟨hz' ▸ hS.left_mem, hz⟩ : z ∈ S ∩ T)
        exact Or.inr (Or.inr hzx)
      · exact Or.inr (Or.inl hz')
    · refine Subset.antisymm (fun z hz => hx ▸ (⟨hTσ hz.1, hz.2⟩ : z ∈ σ ∩ L)) ?_
      rintro z rfl
      exact ⟨hT.left_mem, hxσL.2⟩

end Cut

/-- **Pushing a crosscut along the rungs of a ladder.**  In the closed Jordan domain of
`A ∪ B`, two arcs from `a` to `b`, let the pairwise disjoint crosscuts `σ i` join inner points
of `A` to inner points of `B`, and let `L`, `L'` be two crosscuts from `a` to `b`, each of which
meets every `σ i` in exactly one point.  Then a homeomorphism of the domain that fixes the
boundary curve pointwise maps `L` onto `L'` and every `σ i` onto itself. -/
theorem exists_homeomorph_cell_of_strands {A B L L' : Set ℂ} {a b : ℂ}
    (hA : IsArc A a b) (hB : IsArc B a b) (hAB : A ∩ B = {a, b})
    (hL : IsArc L a b) (hLJ : L ⊆ inside (A ∪ B) ∪ {a, b})
    (hL' : IsArc L' a b) (hL'J : L' ⊆ inside (A ∪ B) ∪ {a, b})
    {n : ℕ} (σ : Fin n → Set ℂ) (c d : Fin n → ℂ)
    (hσ : ∀ i, IsArc (σ i) (c i) (d i))
    (hσJ : ∀ i, σ i ⊆ inside (A ∪ B) ∪ {c i, d i})
    (hc : ∀ i, c i ∈ A \ {a, b}) (hd : ∀ i, d i ∈ B \ {a, b})
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hx : ∀ i, ∃ x, σ i ∩ L = {x}) (hx' : ∀ i, ∃ x, σ i ∩ L' = {x}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell (A ∪ B)) ∧ InjOn H (cell (A ∪ B)) ∧
      H '' cell (A ∪ B) = cell (A ∪ B) ∧ (∀ z ∈ A ∪ B, H z = z) ∧
      H '' L = L' ∧ ∀ i, H '' σ i = σ i := by
  have hJ : IsJordanCurve (A ∪ B) := hA.isJordanCurve_union hB.symm hAB
  have hcut : IsCut (A ∪ B) A B L a b := ⟨hJ, hA, hB, rfl, hAB, hL, hLJ⟩
  have hcut' : IsCut (A ∪ B) A B L' a b := ⟨hJ, hA, hB, rfl, hAB, hL', hL'J⟩
  -- the two halves of every rung, for `L` and for `L'`
  choose x hx using hx
  choose x' hx' using hx'
  have hsplit := fun i => hcut.exists_split_rung (hσ i) (hσJ i) (hc i) (hd i) (hx i)
  have hsplit' := fun i => hcut'.exists_split_rung (hσ i) (hσJ i) (hc i) (hd i) (hx' i)
  choose hxL S T hS hT hST hSJ hTJ using hsplit
  choose hxL' S' T' hS' hT' hST' hSJ' hTJ' using hsplit'
  have hSσ : ∀ i, S i ⊆ σ i := fun i => hST i ▸ subset_union_left
  have hTσ : ∀ i, T i ⊆ σ i := fun i => hST i ▸ subset_union_right
  have hSσ' : ∀ i, S' i ⊆ σ i := fun i => hST' i ▸ subset_union_left
  have hTσ' : ∀ i, T' i ⊆ σ i := fun i => hST' i ▸ subset_union_right
  -- the cell of `A ∪ L` onto the cell of `A ∪ L'`, with the identity on `A`
  obtain ⟨HA, hHAc, hHAinj, hHAimg, hHAeq, hHAL, hHAS⟩ :=
    exists_homeomorph_cell_of_crosscuts_of_arc (Finset.univ : Finset (Fin n)) hA hL
      hcut.left_inter_arc hA hL' hcut'.left_inter_arc (h₀ := id) continuousOn_id (injOn_id A)
      (image_id A) rfl rfl S S' c x x' (fun i _ => hS i) (fun i _ => hSJ i) (fun i _ => hc i)
      (fun i _ => hxL i) (fun i _ j _ hij => (hdisj i j hij).mono (hSσ i) (hSσ j))
      (fun i _ => hS' i) (fun i _ => hSJ' i) (fun i _ => hxL' i)
      (fun i _ j _ hij => (hdisj i j hij).mono (hSσ' i) (hSσ' j))
  have hLc : L ⊆ cell (A ∪ L) := fun z hz => Or.inr (Or.inr hz)
  have hHAx : ∀ i, HA (x i) = x' i := by
    intro i
    have h1 : HA (x i) ∈ S' i :=
      hHAS i (Finset.mem_univ i) ▸ mem_image_of_mem HA (hS i).right_mem
    have h2 : HA (x i) ∈ L' := hHAL ▸ mem_image_of_mem HA (hxL i).1
    exact mem_singleton_iff.1 (hx' i ▸ (⟨hSσ' i h1, h2⟩ : HA (x i) ∈ σ i ∩ L'))
  -- the boundary map of the cell of `B ∪ L`: the identity on `B`, the first map on `L`
  obtain ⟨k, hkc, hkinj, hkimg, hkB, hkL⟩ := hcut.symm.exists_glue_left hcut'.symm (h₀ := id)
    continuousOn_id (injOn_id B) (image_id B) rfl rfl (hHAc.mono hLc) (hHAinj.mono hLc) hHAL
    (hHAeq hA.left_mem) (hHAeq hA.right_mem)
  have hkx : ∀ i, k (x i) = x' i := fun i => (hkL (hxL i).1).trans (hHAx i)
  have hkd : ∀ i, k (d i) = d i := fun i => hkB (hd i).1
  -- the cell of `B ∪ L` onto the cell of `B ∪ L'`
  obtain ⟨HB, hHBc, hHBinj, hHBimg, hHBeq, hHBT⟩ :=
    exists_homeomorph_cell_of_crosscuts (Finset.univ : Finset (Fin n)) hcut.isJordanCurve_right
      hcut'.isJordanCurve_right hkc hkinj hkimg T T' x d (fun i _ => hT i) (fun i _ => hTJ i)
      (fun i _ => Or.inr (hxL i).1) (fun i _ => Or.inl (hd i).1)
      (fun i _ j _ hij => (hdisj i j hij).mono (hTσ i) (hTσ j))
      (fun i _ => by rw [hkx i, hkd i]; exact hT' i)
      (fun i _ => by rw [hkx i, hkd i]; exact hTJ' i)
      (fun i _ j _ hij => (hdisj i j hij).mono (hTσ' i) (hTσ' j))
  -- the two maps agree on `L` and are glued along it
  have hAB' : EqOn HA HB L := fun z hz => ((hHBeq (Or.inr hz)).trans (hkL hz)).symm
  obtain ⟨H, hHc, hHinj, hHimg, hE₁, hE₂⟩ :=
    hcut.exists_glue hcut' hHAc hHAinj hHAimg hHBc hHBinj hHBimg hAB' hHAL
  have hSc : ∀ i, S i ⊆ cell (A ∪ L) := by
    intro i z hz
    rcases hSJ i hz with hz' | hz' | hz'
    · exact Or.inl hz'
    · exact Or.inr (Or.inl (hz' ▸ (hc i).1))
    · exact Or.inr (Or.inr (mem_singleton_iff.1 hz' ▸ (hxL i).1))
  have hTc : ∀ i, T i ⊆ cell (B ∪ L) := by
    intro i z hz
    rcases hTJ i hz with hz' | hz' | hz'
    · exact Or.inl hz'
    · exact Or.inr (Or.inr (hz' ▸ (hxL i).1))
    · exact Or.inr (Or.inl (mem_singleton_iff.1 hz' ▸ (hd i).1))
  refine ⟨H, hHc, hHinj, hHimg, ?_, ?_, fun i => ?_⟩
  · rintro z (hz | hz)
    · exact (hE₁ (Or.inr (Or.inl hz))).trans (hHAeq hz)
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hHBeq (Or.inl hz)).trans (hkB hz))
  · rw [(hE₁.mono hLc).image_eq, hHAL]
  · rw [← hST i, image_union, (hE₁.mono (hSc i)).image_eq, (hE₂.mono (hTc i)).image_eq,
      hHAS i (Finset.mem_univ i), hHBT i (Finset.mem_univ i), hST' i, hST i]

end Jordan
