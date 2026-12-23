/-
Lemmas only: the layout of a layered two-sided interface is regular and balanced.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSplit
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutEdges

/-!
# Signed interfaces are regular and balanced

The sectors of a two-sided set of cubes at a vertex are its two sides, and both see all boundary
squares there.  With layered signs the squares of either sign are chained by edges, within a layer
round the edge along its axis and between the layers along the rays.  So the signed layout is
regular, and it is balanced as the squares at an edge come in pairs.

## Main definitions

* `FloerLinks.Lattice.EdgeChained`: boundary squares chained by common edges.
* `FloerLinks.Lattice.interfaceChain`: the boundary of the positive squares.

## Main results

* `FloerLinks.Lattice.IsTwoSided.isRegular_signedLayout`
* `FloerLinks.Lattice.IsTwoSided.isBalanced_signedLayout`
-/

open Grid.Cubical
open FloerLinks.Detection (outerFaces)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {σ : Square → Bool} {v : Vertex} {o : Octant} {p : Plane}

/-- The squares with the signs of one side are chained by edges in each sector. -/
theorem IsTwoSided.isNegConnectedAt_of_layered (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    {neg : Square → Bool} (e : Bool)
    (hneg : ∀ o p, IsExposed (↑(outerFaces P) : Set Square) v o p →
      (IsNegFace (↑(outerFaces P) : Set Square) neg v o p ↔
        σ (octantFace v o p) = e.xor (decide (octantCube v o ∈ P)))) :
    IsNegConnectedAt (↑(outerFaces P) : Set Square) neg v := by
  rcases hσ v with huni | ⟨r, t, hr⟩
  · refine (h.acute v).isNegConnectedAt_of_uniform fun o a b p q ha hb _ he hn => ?_
    rw [hneg b q he, huni b a q p he hn.1, (hneg a p hn.1).1 hn,
      decide_eq_decide.2 ((h.sameSector v a b).1 (ha.symm.trans hb))]
  intro o o' p p' hs hn hn'
  have hp := hr o p hn.1
  have hp' := hr o' p' hn'.1
  by_cases hside : o.side r = o'.side r
  · exact .single ((h.acute v).edgeJoinedAt hs hn' hp.1 hp'.1 hside)
  have hrfree : ∀ a, ¬IsExposed (↑(outerFaces P) : Set Square) v a r := fun a he =>
    (hr a r he).1 rfl
  obtain ⟨a, hpa, hra⟩ := exists_plane_ne p r
  obtain ⟨a', hpa', hra'⟩ := exists_plane_ne p' r
  have e₁ : (o.flip r).side r = o'.side r := by
    rw [Octant.side_flip_self]
    exact (Bool.eq_not_of_ne (Ne.symm hside)).symm
  have e₂ : (o'.flip r).side r = o.side r := by
    rw [Octant.side_flip_self]
    exact (Bool.eq_not_of_ne hside).symm
  have hmem : ∀ {a : Octant}, SameSector (↑(outerFaces P) : Set Square) v o a →
      e.xor (decide (octantCube v a ∈ P)) = e.xor (decide (octantCube v o ∈ P)) := fun ha => by
    rw [decide_eq_decide.2 ((h.sameSector v o _).1 ha)]
  have hflip : SameSector (↑(outerFaces P) : Set Square) v o (o.flip r) :=
    SameSector.flip (hrfree o)
  have hflip' : SameSector (↑(outerFaces P) : Set Square) v o (o'.flip r) :=
    hs.trans (SameSector.flip (hrfree o'))
  have hval := (hneg o p hn.1).1 hn
  have hval' := ((hneg o' p' hn'.1).1 hn').trans (hmem hs)
  -- one of the two faces has its sign in the other layer as well
  have hmove : σ (octantFace v (o.flip r) p) = e.xor (decide (octantCube v o ∈ P)) ∨
      σ (octantFace v (o'.flip r) p') = e.xor (decide (octantCube v o ∈ P)) := by
    by_cases hot : o.side r = t
    · cases hb : e.xor (decide (octantCube v o ∈ P))
      · left
        have := hp.2.2 hot
        rw [hval, hb] at this
        simpa using this
      · right
        have h₂ := (hr _ p' hp'.2.1).2.2 (e₂.trans hot)
        rw [Octant.flip_flip, hval', hb] at h₂
        exact h₂ rfl
    · have hot' : o'.side r = t := by
        revert hot hside
        cases o.side r <;> cases o'.side r <;> cases t <;> simp
      cases hb : e.xor (decide (octantCube v o ∈ P))
      · right
        have := hp'.2.2 hot'
        rw [hval', hb] at this
        simpa using this
      · left
        have h₁ := (hr _ p hp.2.1).2.2 (e₁.trans hot')
        rw [Octant.flip_flip, hval, hb] at h₁
        exact h₁ rfl
  rcases hmove with hm | hm
  · have hnf := (hneg _ p hp.2.1).2 (hm.trans (hmem hflip).symm)
    exact (Relation.ReflTransGen.single ((h.acute v).edgeJoinedAt (r := a) hflip hnf hpa hpa
      (o.side_flip_of_ne hra.symm).symm)).tail
        ((h.acute v).edgeJoinedAt (hflip.symm.trans hs) hn' hp.1 hp'.1 e₁)
  · have hnf := (hneg _ p' hp'.2.1).2 (hm.trans (hmem hflip').symm)
    exact (Relation.ReflTransGen.single ((h.acute v).edgeJoinedAt hflip' hnf hp.1 hp'.1
      e₂.symm)).tail ((h.acute v).edgeJoinedAt (r := a') (hflip'.symm.trans hs) hn' hpa' hpa'
        (o'.side_flip_of_ne hra'.symm))

/-- **The signed layout is regular.** -/
theorem IsTwoSided.isRegular_signedLayout (h : IsTwoSided P) (hσ : IsLayeredSign P σ) :
    (signedLayout P σ).IsRegular where
  acute := h.acute
  negFaces v := h.isNegConnectedAt_of_layered hσ false fun o p he => by
    refine (isNegFace_signedLayout_iff (σ := σ) he).trans ?_
    cases σ (octantFace v o p) <;> simp
  posFaces v := h.isNegConnectedAt_of_layered hσ true fun o p he => by
    have h₁ := isNegFace_signedLayout_iff (σ := σ) he
    rw [IsNegFace, sheets_signedLayout, and_iff_right he] at h₁
    rw [IsNegFace, and_iff_right he]
    cases hn : (signedLayout P σ).neg (octantFace v o p) <;> cases hs : o.side p <;>
      cases hσ' : σ (octantFace v o p) <;> simp [hn, hs, hσ'] at h₁ ⊢ <;> simp [h₁]

/-- The squares are chained by common edges among the boundary squares. -/
def EdgeChained (P : Finset Vertex) : Square → Square → Prop :=
  Relation.ReflTransGen fun a b =>
    b ∈ outerFaces P ∧ ∃ u w, a.boundary u w ≠ 0 ∧ b.boundary u w ≠ 0

/-- The boundary of the positive squares. -/
def interfaceChain (P : Finset Vertex) (σ : Square → Bool) (u v : Vertex) : ℤ :=
  ∑ s ∈ (outerFaces P).filter (fun s => σ s = true), signedValue P σ s u v

/-- The boundary of the positive squares is turned round with the edge. -/
theorem interfaceChain_swap (u v : Vertex) :
    interfaceChain P σ v u = -interfaceChain P σ u v := by
  simp only [interfaceChain, signedValue_swap _ u v, Finset.sum_neg_distrib]

/-- The squares of one sign at an edge: none unless a square there has it, else it and the other
square. -/
theorem IsTwoSided.sum_filter_signedValue (h : IsTwoSided P) {s : Square} (hs : s ∈ outerFaces P)
    {u w : Vertex} (hb : s.boundary u w ≠ 0) {s' : Square} (hs' : s' ∈ outerFaces P) (hne : s' ≠ s)
    (hb' : s'.boundary u w ≠ 0) (b : Bool) :
    ∑ r ∈ (outerFaces P).filter (fun r => σ r = b), signedValue P σ r u w =
      if σ s' = σ s then 0 else signedValue P σ s u w := by
  obtain ⟨x, -, -, -, honly, hval⟩ := h.exists_other_face σ hs hb
  obtain rfl : s' = x := (honly s' hs' hb').resolve_left hne
  rw [Finset.sum_filter, Finset.sum_eq_add_of_mem s s' hs hs' hne.symm fun c hc hcne => ?_, hval]
  · cases b <;> cases σ s <;> cases σ s' <;> simp
  · have : c.boundary u w = 0 := by
      by_contra hcb
      rcases honly c hc hcb with rfl | rfl
      exacts [hcne.1 rfl, hcne.2 rfl]
    simp [signedValue, this]

/-- At an edge the boundary of the positive squares is the value of either square if the signs
differ and zero otherwise. -/
theorem IsTwoSided.interfaceChain_eq (h : IsTwoSided P) {s s' : Square} (hs : s ∈ outerFaces P)
    (hs' : s' ∈ outerFaces P) (hne : s' ≠ s) {u w : Vertex} (hb : s.boundary u w ≠ 0)
    (hb' : s'.boundary u w ≠ 0) :
    interfaceChain P σ u w = if σ s' = σ s then 0 else signedValue P σ s u w :=
  h.sum_filter_signedValue hs hb hs' hne hb' true

/-- A nonzero value of the boundary is that of a positive square against a negative one. -/
theorem IsTwoSided.exists_of_interfaceChain_ne_zero (h : IsTwoSided P) {u w : Vertex}
    (hne : interfaceChain P σ u w ≠ 0) :
    ∃ s ∈ outerFaces P, σ s = true ∧ s.boundary u w ≠ 0 ∧
      (∀ r ∈ outerFaces P, σ r = true → r.boundary u w ≠ 0 → r = s) ∧
      interfaceChain P σ u w = signedValue P σ s u w := by
  obtain ⟨s, hs, hsv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hs, hσs⟩ := Finset.mem_filter.1 hs
  have hb : s.boundary u w ≠ 0 := right_ne_zero_of_mul hsv
  obtain ⟨s', hs', hne', hb', honly, -⟩ := h.exists_other_face σ hs hb
  have e := h.interfaceChain_eq (σ := σ) hs hs' hne' hb hb'
  have hdiff : σ s' ≠ σ s := fun hsame => hne (by rw [e, if_pos hsame])
  refine ⟨s, hs, hσs, hb, fun r hr hσr hrb => (honly r hr hrb).resolve_right fun hrs => ?_,
    by rw [e, if_neg hdiff]⟩
  exact hdiff (by rw [← hrs, hσr, hσs])

/-- The boundary of the positive squares is at most one on each edge. -/
theorem IsTwoSided.interfaceChain_le_one (h : IsTwoSided P) (u w : Vertex) :
    interfaceChain P σ u w ≤ 1 := by
  by_cases hne : interfaceChain P σ u w = 0
  · omega
  obtain ⟨s, -, -, hb, -, e⟩ := h.exists_of_interfaceChain_ne_zero hne
  obtain ⟨o, a, ha, hf, rfl⟩ := exists_face_of_boundary hb
  rw [e, signedValue, ← hf, FloerLinks.Detection.boundary_octantFace_edgeEnd]
  have hle : ∀ (o : Octant) (p a : Plane), FloerLinks.Detection.faceEdgeSign o p a = -1 ∨
      FloerLinks.Detection.faceEdgeSign o p a = 0 ∨
        FloerLinks.Detection.faceEdgeSign o p a = 1 := by
    rintro ⟨i, j, k⟩ p a
    cases p <;> cases a <;> cases i <;> cases j <;> cases k <;> decide
  rcases Int.units_eq_one_or ((signedLayout P σ).orientation (octantFace u o s.plane)) with hτ | hτ
  all_goals rcases hle o s.plane a with e' | e' | e' <;> simp [hτ, e']

/-- **The signed layout is balanced.** -/
theorem IsTwoSided.isBalanced_signedLayout (h : IsTwoSided P) :
    (signedLayout P σ).IsBalanced := by
  intro j hj u w hlow
  by_cases hex : ∃ s ∈ (signedLayout P σ).squares.filter (fun s => (signedLayout P σ).level s = j),
      s.boundary u w ≠ 0
  swap
  · exact Finset.sum_eq_zero fun s hs => by
      by_contra hne
      exact hex ⟨s, hs, right_ne_zero_of_mul hne⟩
  obtain ⟨s, hs, hb⟩ := hex
  obtain ⟨hs, hlev⟩ := Finset.mem_filter.1 hs
  have hlev' : ∀ r, (signedLayout P σ).level r = if σ r then 0 else 1 := fun _ => rfl
  have hσs : σ s = false ∧ j = 1 := by
    rw [hlev'] at hlev
    cases hσ : σ s <;> simp only [hσ, Bool.false_eq_true, if_false, if_true] at hlev
    · exact ⟨rfl, hlev.symm⟩
    · omega
  obtain ⟨s', hs', hne, hb', -, -⟩ := h.exists_other_face σ hs hb
  have hσs' : σ s' = false := by
    by_contra hc
    refine hb' (hlow s' hs' ?_)
    rw [hlev', if_pos (Bool.eq_true_of_not_eq_false hc), hσs.2]
    exact one_pos
  have e := h.sum_filter_signedValue (σ := σ) hs hb hs' hne hb' false
  rw [if_pos (hσs'.trans hσs.1.symm)] at e
  refine (Finset.sum_congr ?_ fun r _ => rfl).trans e
  refine Finset.filter_congr fun r _ => ?_
  rw [hlev', hσs.2]
  cases σ r <;> simp

end FloerLinks.Lattice
