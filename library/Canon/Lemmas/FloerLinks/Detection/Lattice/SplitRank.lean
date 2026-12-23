/-
Lemmas only: the rank of the squares of a face beside the rims of a split.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitPasses
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSampled

/-!
# The rank of a face beside rims

Beside the rims of a split an old square of a face has over it the slab or a cube above or below.
Its rank is `0` where the copy on the side of the cube shows the sign opposite to that of the
face, `1` in the slab and `2` where it shows the same sign.  The steps that a rim takes from
tongues are those to a higher rank, for either sign of a face and wherever the rims run.

## Main definitions

* `FloerLinks.Lattice.Layout.splitRank`

## Main results

* `FloerLinks.Lattice.Layout.splitRank_lt_of_rim`
-/

open Grid.Cubical
open FloerLinks.Detection (edgeSign edgeSquare sidePlane boundary_swap exists_edgeSquare
  exists_axis_of_adjacent adjacent_of_boundary_ne_zero edgeSquare_injective cubeOn_edgeSquare)

namespace FloerLinks.Lattice

/-- The rank of a cube over a face of the given sign: `0` on the side whose copy shows the other
sign, `1` in the slab, `2` on the side whose copy shows that sign. -/
def colourRank (slab : Finset Vertex) (above : Vertex → Bool) (sign : Bool) (c : Vertex) : ℕ :=
  if c ∈ slab then 1 else if above c = sign then 2 else 0

/-- Where a rim runs alike to a subsquare of a face, the cube beside that subsquare has lower
rank than the cube beside the other one. -/
theorem colourRank_lt {slab : Finset Vertex} {above : Vertex → Bool} (c : Bool → Vertex)
    {m qt bs bt bn : Bool}
    (ht : ((if m then -1 else 1) * if qt = bt then 1 else -1 : ℤ) =
      -((if m then -1 else 1) * if qt = bs then 1 else -1))
    (hns : ((if (if c false ∈ slab then !above (c true) else above (c false)) then -1 else 1) *
      if (!qt) = bn then 1 else -1 : ℤ) = (if m then -1 else 1) * if qt = bs then 1 else -1)
    (hchange : ¬(c (!true) ∈ slab ↔ c (!false) ∈ slab)) :
    colourRank slab above (m == !bn) (c bs) < colourRank slab above (m == !bn) (c bt) := by
  obtain rfl : bt = !bs := Bool.eq_not_of_ne fun e => by
    subst e
    cases m <;> by_cases e : qt = bt <;> simp [e] at ht
  by_cases hf : c false ∈ slab
  · have htrue : c true ∉ slab := fun h => hchange (iff_of_true hf h)
    rw [if_pos hf] at hns
    cases bs <;> simp only [Bool.not_true, Bool.not_false, colourRank, if_pos hf, if_neg htrue] <;>
      generalize above (c true) = x at hns ⊢ <;>
      cases qt <;> cases bn <;> cases m <;> cases x <;> revert hns <;> decide
  · have htrue : c true ∈ slab := not_not.1 fun h => hchange (iff_of_false hf h)
    rw [if_neg hf] at hns
    cases bs <;> simp only [Bool.not_true, Bool.not_false, colourRank, if_neg hf, if_pos htrue] <;>
      generalize above (c false) = x at hns ⊢ <;>
      cases qt <;> cases bn <;> cases m <;> cases x <;> revert hns <;> decide

namespace Layout

variable (L : Layout) (slab : Finset Vertex) (above : Vertex → Bool) (c₁ : Vertex)

open Classical in
/-- The rank of a square by the cube over it in the region of `c₁`, and `0` off that region. -/
noncomputable def splitRank (f : Square) : ℕ :=
  if SameRegion L.sheets c₁ (f.cubeOn true) then
    colourRank slab above (L.neg f == true) (f.cubeOn true)
  else if SameRegion L.sheets c₁ (f.cubeOn false) then
    colourRank slab above (L.neg f == false) (f.cubeOn false)
  else 0

variable {L slab above c₁} {M : ℕ} {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The rank of a square with one side in the region. -/
theorem splitRank_eq {f : Square} {up : Bool} (hin : SameRegion L.sheets c₁ (f.cubeOn up))
    (hout : ¬SameRegion L.sheets c₁ (f.cubeOn !up)) :
    L.splitRank slab above c₁ f = colourRank slab above (L.neg f == up) (f.cubeOn up) := by
  cases up
  · rw [Bool.not_false] at hout
    simp [splitRank, hout, hin]
  · simp [splitRank, hin]

open Classical in
/-- **A rim takes only steps to a higher rank.** -/
theorem splitRank_lt_of_rim (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (n : (L.split M slab above).squares) (s t : (L.refined M).squares) (u v : Vertex)
    (hn : (n : Square) ∉ (L.refined M).squares) (hs : (L.refined M).edgeValue s u v ≠ 0)
    (ht : (L.refined M).edgeValue t u v = -(L.refined M).edgeValue s u v)
    (hns : (L.split M slab above).edgeValue n u v = (L.refined M).edgeValue s u v) :
    (L.refined M).splitRank slab above c₁ s < (L.refined M).splitRank slab above c₁ t := by
  have key : ∀ (P : Plane) (a : Vertex), (L.refined M).edgeValue s a (P.normal.translate a) ≠ 0 →
      (L.refined M).edgeValue t a (P.normal.translate a) =
        -(L.refined M).edgeValue s a (P.normal.translate a) →
      (L.split M slab above).edgeValue n a (P.normal.translate a) =
        (L.refined M).edgeValue s a (P.normal.translate a) →
      (L.refined M).splitRank slab above c₁ s < (L.refined M).splitRank slab above c₁ t := by
    intro P a hs ht hns
    obtain ⟨qs, bs, es⟩ := exists_edgeSquare (right_ne_zero_of_mul hs)
    obtain ⟨qn, bn, en⟩ := exists_edgeSquare (right_ne_zero_of_mul (hns.trans_ne hs))
    obtain ⟨qt, bt, et⟩ := exists_edgeSquare
      (right_ne_zero_of_mul (ht.trans_ne (neg_ne_zero.2 hs)))
    obtain ⟨rfl, hall, hoff, -, -⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := qn)
      (bn := bn) (qt := qs) (bt := bs) (P := P) (a := a) (above := above) (by rw [en]; exact n.2)
      (by rw [en]; exact hn) (by rw [es]; exact s.2)
    obtain rfl : qt = qs := by
      by_contra hne
      rw [Bool.eq_not_of_ne hne] at et
      exact edgeSquare_notMem_refined hM hoff bt (by rw [et]; exact t.2)
    have hnew : edgeSquare P a (!qt) bn ∉ (L.refined M).sheets := by rw [en]; exact hn
    have hcube : ∀ x, (edgeSquare P a (!qt) bn).cubeOn x =
        (edgeSquare P a qt !x).cubeOn (!bn) := fun x => by
      rw [cubeOn_edgeSquare_eq, cubeOn_edgeSquare_eq, sideCube_not, Bool.not_not]
    have hmem : edgeSquare P a (!qt) bn ∈ (L.split M slab above).sheets := by rw [en]; exact n.2
    have hchange := (mem_split.1 hmem).resolve_left hnew
    rw [ne_eq, decide_eq_decide, hcube, hcube] at hchange
    have hreg : ∀ x, SameRegion (L.refined M).sheets c₁ ((edgeSquare P a qt x).cubeOn (!bn)) :=
        fun x => by
      obtain ⟨y, hy⟩ : ∃ y, (edgeSquare P a qt y).cubeOn (!bn) ∈ slab := by
        by_contra hno
        push Not at hno
        exact hchange (iff_of_false (hno _) (hno _))
      have := sameRegion_cubeOn hnew (!y) (!x)
      rw [hcube, hcube, Bool.not_not, Bool.not_not] at this
      exact (hslab _ hy).trans this
    have hrank : ∀ x, (L.refined M).splitRank slab above c₁ (edgeSquare P a qt x) =
        colourRank slab above ((L.refined M).neg (edgeSquare P a qt x) == !bn)
          ((edgeSquare P a qt x).cubeOn !bn) := fun x => by
      refine splitRank_eq (hreg x) fun hr => ?_
      obtain ⟨up, hK⟩ := h.side ⟨_, hall x⟩
      refine hc₁ (h.regions _ _ ?_ hK)
      rcases Bool.eq_or_eq_not up !bn with e | e
      · exact (e ▸ (hreg x).symm :)
      · exact (e ▸ hr.symm :)
    have hneg : (L.refined M).neg (edgeSquare P a qt bt) =
        (L.refined M).neg (edgeSquare P a qt bs) := by
      obtain ⟨x, -, hx⟩ := (mem_refined hM _).1 (hall bt)
      obtain ⟨y, -, hy⟩ := (mem_refined hM _).1 (hall bs)
      rw [(refined_keep (L := L) hM hx).1, (refined_keep (L := L) hM hy).1,
        ((isSubsquare_edgeSquare_iff hM x qt bt).1 hx).2,
        ((isSubsquare_edgeSquare_iff hM y qt bs).1 hy).2]
      simp [hoff]
    have vs : (L.refined M).edgeValue s a (P.normal.translate a) =
        (if (L.refined M).neg (edgeSquare P a qt bs) then -1 else 1) *
          if qt = bs then 1 else -1 := by
      rw [show s = ⟨_, hall bs⟩ from Subtype.ext es.symm]
      exact edgeValue_edgeSquare P a qt bs _
    have vt : (L.refined M).edgeValue t a (P.normal.translate a) =
        (if (L.refined M).neg (edgeSquare P a qt bs) then -1 else 1) *
          if qt = bt then 1 else -1 := by
      rw [show t = ⟨_, hall bt⟩ from Subtype.ext et.symm, ← hneg]
      exact edgeValue_edgeSquare P a qt bt _
    have vn : (L.split M slab above).edgeValue n a (P.normal.translate a) =
        (if (if (edgeSquare P a qt false).cubeOn (!bn) ∈ slab then
            !above ((edgeSquare P a qt true).cubeOn (!bn))
          else above ((edgeSquare P a qt false).cubeOn (!bn))) then -1 else 1) *
          if (!qt) = bn then 1 else -1 := by
      rw [show n = ⟨_, hmem⟩ from Subtype.ext en.symm]
      refine (edgeValue_edgeSquare P a (!qt) bn _).trans ?_
      rw [split_neg_of_notMem hnew, hcube, hcube, Bool.not_true, Bool.not_false]
    rw [vt, vs] at ht
    rw [vn, vs] at hns
    simp only at es et
    rw [← es, ← et, hrank, hrank, hneg]
    exact colourRank_lt (fun x => (edgeSquare P a qt x).cubeOn (!bn)) ht hns hchange
  have hadj : Adjacent u v := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hs)
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent hadj
  · exact key P u hs ht hns
  · have hswap : ∀ (L₂ : Layout) (x : L₂.squares), L₂.edgeValue x (P.normal.translate v) v =
        -L₂.edgeValue x v (P.normal.translate v) := fun L₂ x => by
      simp [edgeValue, edgeSign, boundary_swap _ v (P.normal.translate v)]
    refine key P v ?_ ?_ ?_
    · intro e; exact hs (by rw [hswap, e, neg_zero])
    · rw [hswap, hswap] at ht; omega
    · rw [hswap, hswap] at hns; omega

end Layout

end FloerLinks.Lattice
