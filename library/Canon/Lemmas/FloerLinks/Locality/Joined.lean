/-
Crossingless insides that are joined across the rim take one pigment.
-/
import Canon.Lemmas.FloerLinks.Locality.RigidArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# Joined insides

The pigment is constant along the connected parts of an inside without crossings, and at a point of
the rim it is that of the segment outside, which two diagrams that agree outside share.  So where
what is constant along the connected parts of the two insides and alike on the rim is constant,
colourings of completions that agree outside have one pigment inside.

## Main definitions

* `FloerLinks.Locality.insideSupport`: the points of the segments inside.
* `FloerLinks.Locality.IsJoinedInside`: the two insides are joined across the rim.

## Main results

* `FloerLinks.Locality.hasOnePigmentInside_of_joined`: **joined insides have one pigment.**
-/

noncomputable section

open GlFoam GlFoam.FoamBetween FoamCat Set
open FloerLinks.RootValue FloerLinks.TangleMaps

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The points of the segments of the diagram in the set. -/
def insideSupport (U : Set (ℝ × ℝ)) (D : DrawnDiagram) : Set (ℝ × ℝ) :=
  ⋃ e ∈ {e | InDisc D U e}, segment ℝ (D.tail e) (D.head e)

/-- What is constant along the connected parts of each of the two insides and alike at the points
of the rim that both have is constant on both. -/
def IsJoinedInside (U : Set (ℝ × ℝ)) (D D' : DrawnDiagram) : Prop :=
  ∀ {β : Type} (κ : Bool → ℝ × ℝ → β),
    (∀ b S, IsPreconnected S → S ⊆ insideSupport U (cond b D' D) →
      ∀ x ∈ S, ∀ y ∈ S, κ b x = κ b y) →
    (∀ x, x ∉ interior U → x ∈ insideSupport U D → x ∈ insideSupport U D' →
      κ false x = κ true x) →
    ∀ b b' x y, x ∈ insideSupport U (cond b D' D) → y ∈ insideSupport U (cond b' D' D) →
      κ b x = κ b' y

/-- A segment inside of a resolution without crossings inside is one of the diagram. -/
theorem exists_inDisc_of_inner (hU : Convex ℝ U) (hne : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State)
    {i : Fin (D.resolution r).numEdges}
    (h₁ : (D.resolution r).tail i ∈ U) (h₂ : (D.resolution r).head i ∈ U) :
    ∃ q, InDisc D U q ∧ D.tail q = (D.resolution r).tail i ∧
      D.head q = (D.resolution r).head i := by
  change D.pieceTail (D.pieceAt r i) ∈ U at h₁
  change D.pieceHead (D.pieceAt r i) ∈ U at h₂
  suffices h : ∃ q, InDisc D U q ∧ D.tail q = D.pieceTail (D.pieceAt r i) ∧
      D.head q = D.pieceHead (D.pieceAt r i) from h
  generalize D.pieceAt r i = x at h₁ h₂ ⊢
  rcases x with q | ⟨c, k⟩
  · exact ⟨q, ⟨h₁, h₂⟩, rfl, rfl⟩
  · have hout := fun {y : ℝ × ℝ} (hy : y ∈ interior (convexHull ℝ (corners D c))) =>
      notMem_of_mem_interior hU hne (hD.2.2.1 c (lt_of_lt_of_eq c.2 hm)) hy
    rcases (piece_mem_interior c k).1 with q | q
    exacts [(hout q h₁).elim, (hout q h₂).elim]

/-- A segment of the diagram inside is one of each resolution, of thickness one. -/
theorem exists_inner_of_inDisc (hU : Convex ℝ U) (hne : (interior U).Nonempty)
    (hu : D.IsUncoloured) (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State)
    {q : Fin D.numEdges} (hq : InDisc D U q) :
    ∃ i, (D.resolution r).tail i = D.tail q ∧ (D.resolution r).head i = D.head q ∧
      (D.resolution r).thickness i = 1 := by
  have hplain : D.IsPlain q := fun c => by
    obtain ⟨ho, hu'⟩ := not_inDisc_of_outer hU hne hD (lt_of_lt_of_eq c.2 hm)
    exact ⟨fun h => ho (h ▸ hq), fun h => hu' (h ▸ hq)⟩
  have hth : D.pieceThickness r (.inl q) = 1 := by
    simp [DrawnDiagram.pieceThickness, hplain, hu q]
  obtain ⟨i, it, ih, ith⟩ := ResolutionPieces.exists_segment D r (.inl q) (by rw [hth]; omega)
  exact ⟨i, it, ih, ith.trans hth⟩

/-- The tangle inside determines the points inside. -/
theorem insideSupport_congr (h : SameInside D E U m m') :
    insideSupport U D = insideSupport U E := by
  ext x
  simp only [insideSupport, mem_iUnion₂, mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside h he
    exact ⟨e', he', ht ▸ hh ▸ hx⟩
  · rintro ⟨e, he, hx⟩
    obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm h) he
    exact ⟨e', he', ht ▸ hh ▸ hx⟩

section Web

variable {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- The segments inside of a web. -/
def innerEdges (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (Fin Γ.numEdges) :=
  {i | Γ.tail i ∈ U ∧ Γ.head i ∈ U}

/-- Segments inside that meet carry the same pigments where no vertex is inside. -/
theorem colour_eq_inside (hU : Convex ℝ U) (hv : ∀ p ∈ U, ¬ Γ.IsVertex p)
    (hγ : Γ.IsColouring γ) {i j : Fin Γ.numEdges} (hi : i ∈ innerEdges U Γ) {p : ℝ × ℝ}
    (hpi : p ∈ segment ℝ (Γ.tail i) (Γ.head i)) (hpj : p ∈ segment ℝ (Γ.tail j) (Γ.head j)) :
    γ i = γ j := by
  by_cases hne : i = j
  · rw [hne]
  obtain ⟨h, h'⟩ := Γ.meet i j hne ⟨hpi, hpj⟩
  have hs : i ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (h.imp Eq.symm fun h => Eq.symm h)
  have hdeg := Γ.degree p (h.imp (fun h => ⟨i, h.symm⟩) fun h => ⟨i, Eq.symm h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  exact (hγ.eq_of_card_two hs (hdeg.resolve_right (hv p (hU.segment_subset hi.1 hi.2 hpi))) j
    (PlaneWeb.mem_segmentsThrough.2 (h'.imp Eq.symm fun h => Eq.symm h))).symm

open Classical in
/-- The pigments at a point of the segments inside. -/
def pigmentsAt (U : Set (ℝ × ℝ)) (γ : Fin Γ.numEdges → Finset (Fin N)) (x : ℝ × ℝ) :
    Finset (Fin N) :=
  if h : ∃ i ∈ innerEdges U Γ, x ∈ segment ℝ (Γ.tail i) (Γ.head i) then γ h.choose else ∅

/-- The pigments at a point of a segment inside are those of the segment. -/
theorem pigmentsAt_eq (hU : Convex ℝ U) (hv : ∀ p ∈ U, ¬ Γ.IsVertex p) (hγ : Γ.IsColouring γ)
    {i : Fin Γ.numEdges} (hi : i ∈ innerEdges U Γ) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (Γ.tail i) (Γ.head i)) : pigmentsAt U γ x = γ i := by
  have h : ∃ j ∈ innerEdges U Γ, x ∈ segment ℝ (Γ.tail j) (Γ.head j) := ⟨i, hi, hx⟩
  rw [pigmentsAt, dif_pos h]
  exact (colour_eq_inside hU hv hγ hi hx h.choose_spec.2).symm

/-- **The pigment is constant along connected parts of the inside.** -/
theorem pigmentsAt_congr (hU : Convex ℝ U) (hv : ∀ p ∈ U, ¬ Γ.IsVertex p)
    (hγ : Γ.IsColouring γ) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hsub : S ⊆ ⋃ i ∈ innerEdges U Γ, segment ℝ (Γ.tail i) (Γ.head i)) {x y : ℝ × ℝ}
    (hx : x ∈ S) (hy : y ∈ S) : pigmentsAt U γ x = pigmentsAt U γ y := by
  by_contra hne
  let part (P : Finset (Fin N) → Prop) : Set (ℝ × ℝ) :=
    ⋃ i ∈ {i ∈ innerEdges U Γ | P (γ i)}, segment ℝ (Γ.tail i) (Γ.head i)
  have hclosed : ∀ P, IsClosed (part P) := fun P =>
    (Set.toFinite _).isClosed_biUnion fun i _ => by
      rw [← convexHull_pair]
      exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
  have hpart : ∀ P z, z ∈ part P → P (pigmentsAt U γ z) := fun P z hz => by
    simp only [part, mem_iUnion₂, mem_ofPred_eq] at hz
    obtain ⟨i, ⟨hi, hP⟩, hzi⟩ := hz
    rwa [pigmentsAt_eq hU hv hγ hi hzi]
  have hmem : ∀ (P : Finset (Fin N) → Prop) z, z ∈ S → P (pigmentsAt U γ z) → z ∈ part P :=
    fun P z hz hP => by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hsub hz)
    exact mem_iUnion₂.2 ⟨i, ⟨hi, by rwa [← pigmentsAt_eq hU hv hγ hi hzi]⟩, hzi⟩
  let P : Finset (Fin N) → Prop := fun v => v = pigmentsAt U γ x
  let Q : Finset (Fin N) → Prop := fun v => v ≠ pigmentsAt U γ x
  have hcover : S ⊆ part P ∪ part Q := fun z hz =>
    (em (P (pigmentsAt U γ z))).imp (hmem P z hz) (hmem Q z hz)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hS (part P) (part Q) (hclosed P)
    (hclosed Q) hcover ⟨x, hx, hmem P x hx rfl⟩ ⟨y, hy, hmem Q y hy (Ne.symm hne)⟩
  exact (hpart Q z hz') (hpart P z hz)

/-- A segment goes on where a segment ends. -/
theorem exists_tail_eq_head (i : Fin Γ.numEdges) : ∃ j, Γ.tail j = Γ.head i := by
  by_contra h
  push Not at h
  have hf := Γ.flow (Γ.head i)
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun e => Γ.tail e = Γ.head i)
    fun e he => absurd (Finset.mem_filter.1 he).2 (h e)] at hf
  have := Finset.single_le_sum (f := Γ.thickness) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩ :
      i ∈ Finset.univ.filter fun e => Γ.head e = Γ.head i)
  have := Γ.thickness_pos i
  omega

end Web

/-- The segments inside of a resolution cover the inside. -/
theorem insideSupport_eq_inner (hU : Convex ℝ U) (hne : (interior U).Nonempty)
    (hu : D.IsUncoloured) (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State) :
    insideSupport U D = ⋃ i ∈ innerEdges U (D.resolution r),
      segment ℝ ((D.resolution r).tail i) ((D.resolution r).head i) := by
  ext x
  simp only [insideSupport, innerEdges, mem_iUnion₂, mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨i, it, ih, -⟩ := exists_inner_of_inDisc hU hne hu hD hm r hq
    exact ⟨i, ⟨it ▸ hq.1, ih ▸ hq.2⟩, by rwa [it, ih]⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨q, hq, qt, qh⟩ := exists_inDisc_of_inner hU hne hD hm r hi.1 hi.2
    exact ⟨q, hq, by rwa [qt, qh]⟩

/-- Where a segment inside reaches the rim a segment outside goes on. -/
theorem exists_leaves_of_rim (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hrim : TouchesRimAtEnds D U) (hs : SameInside D E U m m') (hE : FitsDisc E U m')
    (hm : E.numCrossings = m') (r : E.State) {i : Fin (E.resolution r).numEdges}
    (hi : i ∈ innerEdges U (E.resolution r)) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ ((E.resolution r).tail i) ((E.resolution r).head i))
    (hxi : x ∉ interior U) :
    ∃ k, LeavesDisc U (E.resolution r) k ∧
      x ∈ segment ℝ ((E.resolution r).tail k) ((E.resolution r).head k) := by
  have twin : ∀ {j}, j ∈ innerEdges U (E.resolution r) → ∃ q, InDisc D U q ∧
      D.tail q = (E.resolution r).tail j ∧ D.head q = (E.resolution r).head j := fun {j} hj => by
    obtain ⟨e, he, et, eh⟩ := exists_inDisc_of_inner hU.convex hne hE hm r hj.1 hj.2
    obtain ⟨q, hq, qt, qh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) he
    exact ⟨q, hq, qt.symm.trans et, qh.symm.trans eh⟩
  obtain ⟨q, hq, qt, qh⟩ := twin hi
  have hend : x = (E.resolution r).tail i ∨ x = (E.resolution r).head i := by
    rw [← convexHull_pair] at hx
    simpa using mem_of_mem_convexHull_of_notMem_interior hU
      (insert_subset hi.1 (singleton_subset_iff.2 hi.2)) hx hxi
  rcases hend with rfl | rfl
  · obtain ⟨e', he', hee⟩ := ((hrim q hq).1).resolve_left (qt ▸ hxi)
    obtain ⟨k, hk⟩ := exists_head_eq_tail i
    refine ⟨k, not_and_or.1 fun hk' => ?_, hk ▸ right_mem_segment ℝ _ _⟩
    obtain ⟨q', hq', -, qh'⟩ := twin hk'
    exact he' (D.head_injective (qh'.trans (hk.trans (qt.symm.trans hee.symm))) ▸ hq')
  · obtain ⟨e', he', hee⟩ := ((hrim q hq).2).resolve_left (qh ▸ hxi)
    obtain ⟨k, hk⟩ := exists_tail_eq_head i
    refine ⟨k, not_and_or.1 fun hk' => ?_, hk ▸ left_mem_segment ℝ _ _⟩
    obtain ⟨q', hq', qt', -⟩ := twin hk'
    exact he' (D.tail_injective (qt'.trans (hk.trans (qh.symm.trans hee.symm))) ▸ hq')

/-- **Joined insides without crossings have one pigment.** -/
theorem hasOnePigmentInside_of_joined (hN : 0 < N)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m) (hrim : TouchesRimAtEnds D U)
    (h : IsJoinedInside U D D') : HasOnePigmentInside N D D' U m := by
  intro E E' n hEE hs hs' r r' hr γ γ' hγ hγ' hout
  obtain ⟨hU, hUc, hne, hu, hu', hEf, hEf', -⟩ := id hEE
  have z := numCrossings_eq hs hm
  have z' := numCrossings_eq hs' hm'
  have hv := not_isVertex_resolution hU hne hEf z r
  have hv' := not_isVertex_resolution hU hne hEf' z' r'
  have hsup : insideSupport U D = ⋃ i ∈ innerEdges U (E.resolution r),
      segment ℝ ((E.resolution r).tail i) ((E.resolution r).head i) :=
    (insideSupport_congr hs).trans (insideSupport_eq_inner hU.convex hne hu hEf z r)
  have hsup' : insideSupport U D' = ⋃ i ∈ innerEdges U (E'.resolution r'),
      segment ℝ ((E'.resolution r').tail i) ((E'.resolution r').head i) :=
    (insideSupport_congr hs').trans (insideSupport_eq_inner hU.convex hne hu' hEf' z' r')
  let κ : Bool → ℝ × ℝ → Finset (Fin N) := fun b x =>
    cond b (pigmentsAt U γ' x) (pigmentsAt U γ x)
  have key := h κ (fun b S hS hsub x hx y hy => by
      cases b
      · exact pigmentsAt_congr hU.convex hv hγ hS (hsub.trans hsup.subset) hx hy
      · exact pigmentsAt_congr hU.convex hv' hγ' hS (hsub.trans hsup'.subset) hx hy)
    fun x hxi hx hx' => by
      rw [hsup, mem_iUnion₂] at hx
      rw [hsup', mem_iUnion₂] at hx'
      obtain ⟨i, hi, hxi'⟩ := hx
      obtain ⟨j, hj, hxj⟩ := hx'
      obtain ⟨k, hk, hxk⟩ := exists_leaves_of_rim hU hne hrim hs hEf z r hi hxi' hxi
      obtain ⟨l, lt, lh⟩ := exists_sameSegment (outerSegments_resolution_congr hEE r r' hr) hk
      have hxU : x ∈ U := hU.convex.segment_subset hi.1 hi.2 hxi'
      change pigmentsAt U γ x = pigmentsAt U γ' x
      rw [pigmentsAt_eq hU.convex hv hγ hi hxi', pigmentsAt_eq hU.convex hv' hγ' hj hxj,
        OneLine.colour_eq_through (isArcEnd_resolution hU hne hEf z r) hγ hxU hxi hxi' hxk,
        OneLine.colour_eq_through (isArcEnd_resolution hU hne hEf' z' r') hγ' hxU hxi hxj
          (e' := l) (by rwa [lt, lh]), hout k l hk lt lh]
  have hat : ∀ i, i ∈ innerEdges U (E.resolution r) →
      (E.resolution r).tail i ∈ insideSupport U D := fun i hi =>
    hsup.symm.subset (mem_iUnion₂.2 ⟨i, hi, left_mem_segment ℝ _ _⟩)
  have hat' : ∀ i, i ∈ innerEdges U (E'.resolution r') →
      (E'.resolution r').tail i ∈ insideSupport U D' := fun i hi =>
    hsup'.symm.subset (mem_iUnion₂.2 ⟨i, hi, left_mem_segment ℝ _ _⟩)
  have one : ∀ (G : DrawnDiagram) (s : G.State), G.IsUncoloured → FitsDisc G U n →
      G.numCrossings = n → ∀ {δ : Fin (G.resolution s).numEdges → Finset (Fin N)},
      (G.resolution s).IsColouring δ → ∀ i ∈ innerEdges U (G.resolution s),
        ∃ a, δ i = {a} := fun G s hGu hGf hGn δ hδ i hi => by
    obtain ⟨q, hq, qt, qh⟩ := exists_inDisc_of_inner hU.convex hne hGf hGn s hi.1 hi.2
    obtain ⟨j, jt, jh, jth⟩ := exists_inner_of_inDisc hU.convex hne hGu hGf hGn s hq
    obtain rfl : j = i := PlaneWeb.eq_of_ends _ (by rw [jt, jh, qt, qh])
    exact Finset.card_eq_one.1 ((hδ.1 j).trans jth)
  by_cases h₁ : ∃ i, i ∈ innerEdges U (E.resolution r)
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨a, ha⟩ := one E r hu hEf z hγ i hi
    refine ⟨a, fun j hjt hjh => ?_, fun j hjt hjh => ?_⟩
    · rw [← ha, ← pigmentsAt_eq hU.convex hv hγ hi (left_mem_segment ℝ _ _),
        ← pigmentsAt_eq hU.convex hv hγ ⟨hjt, hjh⟩ (left_mem_segment ℝ _ _)]
      exact key false false _ _ (hat j ⟨hjt, hjh⟩) (hat i hi)
    · rw [← ha, ← pigmentsAt_eq hU.convex hv hγ hi (left_mem_segment ℝ _ _),
        ← pigmentsAt_eq hU.convex hv' hγ' ⟨hjt, hjh⟩ (left_mem_segment ℝ _ _)]
      exact key true false _ _ (hat' j ⟨hjt, hjh⟩) (hat i hi)
  by_cases h₂ : ∃ i, i ∈ innerEdges U (E'.resolution r')
  · obtain ⟨i, hi⟩ := h₂
    obtain ⟨a, ha⟩ := one E' r' hu' hEf' z' hγ' i hi
    refine ⟨a, fun j hjt hjh => (h₁ ⟨j, hjt, hjh⟩).elim, fun j hjt hjh => ?_⟩
    rw [← ha, ← pigmentsAt_eq hU.convex hv' hγ' hi (left_mem_segment ℝ _ _),
      ← pigmentsAt_eq hU.convex hv' hγ' ⟨hjt, hjh⟩ (left_mem_segment ℝ _ _)]
    exact key true true _ _ (hat' j ⟨hjt, hjh⟩) (hat' i hi)
  exact ⟨⟨0, hN⟩, fun j hjt hjh => (h₁ ⟨j, hjt, hjh⟩).elim,
    fun j hjt hjh => (h₂ ⟨j, hjt, hjh⟩).elim⟩

end FloerLinks.Locality

end
