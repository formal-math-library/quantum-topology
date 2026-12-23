/-
Lemmas only: a copy of the development in Detection/Proofs/Lattice/EvenOwnersProof
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.EvenAssembly
import Canon.Lemmas.FurtherTheory.GrigsbyNi.RefinedBendSpot
import Canon.Lemmas.FloerLinks.Detection.Balance.RefinedRimSpot
import Canon.Lemmas.FloerLinks.Detection.Balance.RetagExact
import Canon.Lemmas.FloerLinks.Detection.Balance.RimCount
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.PairingComposition
import Canon.Lemmas.FloerLinks.Detection.Refinement.Count

/-!
# Chains with even owners

A sampled chain is refined `13` times.  At every coarse edge with three squares the rim can be
shifted, and at every edge of the curve the curve can be bent, each in the window of the edge.
Some of these moves, made one after the other, leave every piece with evenly many owned vertices.

## Main results

* `FurtherTheory.GrigsbyNi.evenOwnersExist`: sampled chains have chains with even owners.
-/

noncomputable section

open Grid.Cubical Finset
open scoped Manifold
open FloerLinks.Detection

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

/-- The vertex before the first one of a spot is not on its cubes. -/
theorem notMem_cubeVertices_of_before (F : RimSpot) {v : Vertex}
    (hv : F.axis.normal.translate v = F.start) : v ∉ cubeVertices F.cubes := by
  intro hmem
  obtain ⟨c, hc, hv'⟩ := mem_biUnion.1 hmem
  obtain ⟨⟨i, j, l⟩, -, rfl⟩ := mem_image.1 hv'
  obtain ⟨h₁, -, -⟩ := RimSpot.mem_cubes.1 hc
  obtain ⟨x, y, z⟩ := c
  revert hv h₁
  simp only [RimSpot.localCube]
  generalize F.axis = P
  generalize F.start = w
  obtain ⟨a, b, d⟩ := w
  cases P <;> cases i <;> cases j <;> cases l <;>
    simp [cubeCorner, planeCoords, relativeTo, Plane.normal, Vertex.translate] <;> omega

open Classical in
/-- **A rim shift with the squares at the edge before it listed**: a move in its window that keeps
the curve and the count of the first level. -/
theorem IsRimSpot.exists_listMove {lo hi : Vertex} {X : Finset Square} {c : TongueState Square}
    {F : RimSpot} {m m' : ℕ} (hspot : IsRimSpot X c.τ c.lev F m m')
    (h : IsSampledChain lo hi c.S c.next (Subtype.val : X → Square) (fun t => c.τ t.1)
      fun t => c.lev t.1)
    (hlt : max m 1 < m') (l : List Square)
    (hgood : ∀ v ∈ cubeVertices F.cubes, v ∉ c.S ∧
      ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    {own : Vertex → Option Square} (hown : IsOwning X c own) (hl : l.Nodup) {p : Vertex}
    (hp : F.axis.normal.translate p = F.start)
    (hmem : ∀ s, s ∈ l ↔ s ∈ X ∧ s.boundary p F.start ≠ 0) :
    ∃ (X' : Finset Square) (c' : TongueState Square) (own' : Vertex → Option Square),
      c'.S = c.S ∧ c'.next = c.next ∧
      IsSampledChain lo hi c'.S c'.next (Subtype.val : X' → Square) (fun s => c'.τ s.1)
        (fun s => c'.lev s.1) ∧
      firstLevelCount c'.S (Subtype.val : X' → Square) (fun s => c'.lev s.1) =
        firstLevelCount c.S (Subtype.val : X → Square) (fun s => c.lev s.1) ∧
      IsOwning X' c' own' ∧ IsWindowMove (cubeVertices F.cubes) l X c own X' c' own' := by
  have hstep : axisStep F.start F.axis false = p := by
    rw [← hp]
    obtain ⟨x, y, z⟩ := p
    simp [axisStep, dirSign, Vertex.translate]
  obtain ⟨hX', own', hown', hagr, hsame, hreach, hpar⟩ := hspot.exists_windowMove h hlt
    (fun v hv => (hgood v hv).1) (fun v hv => (hgood v hv).2) hown
  refine ⟨_, recolouredState c (F.partLevel m m') F.movedColour (cubeVertices F.cubes), own',
    rfl, rfl, hX', hspot.firstLevelCount_recolour (by omega) c.S, hown', hagr, hsame, hreach,
    fun t ht hto => (hpar t ht hto).trans ?_⟩
  have hperm : ((X.filter fun s =>
      s.boundary F.start (axisStep F.start F.axis false) ≠ 0).toList).Perm l := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun s => ?_
    rw [hmem, Finset.mem_toList, mem_filter, hstep]
    refine and_congr_right fun _ => ?_
    rw [boundary_swap, neg_ne_zero]
  simp only [pieceParity]
  exact congrArg _ (congrArg Nat.cast (hperm.countP_eq _))

/-- An edge is one of the ascending ones at its ends. -/
theorem exists_ascending {u v : Vertex} (h : Adjacent u v) :
    ∃ e : Vertex × Plane, (u = e.1 ∧ v = e.2.normal.translate e.1) ∨
      (v = e.1 ∧ u = e.2.normal.translate e.1) := by
  obtain ⟨P, e | e⟩ := exists_axis_of_adjacent h
  exacts [⟨(u, P), .inl ⟨rfl, e⟩⟩, ⟨(v, P), .inr ⟨rfl, e⟩⟩]

end FurtherTheory.GrigsbyNi

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

open Classical in
/-- **Chains with even owners exist.** -/
theorem evenOwnersExist : EvenOwnersExist := by
  intro n L ι _ lo hi sq a h hne hL
  set sq' := refinedSquare 13 sq with hsq'
  set b := refinedState 13 a h.curve with hb
  have h' := h.refined_of_odd (k := 13) rfl
  have hinj : Function.Injective sq' := h'.injective
  -- the junction edges
  let planes : Finset Plane := {.xy, .xz, .yz}
  let rims : Finset (Vertex × Plane) :=
    ((univ.biUnion fun t => squareVertices (sq t)) ×ˢ planes).filter fun e =>
      curveChain a.S a.next e.1 (e.2.normal.translate e.1) = 0 ∧
        (univ.filter fun t => edgeSign sq a.τ t e.1 (e.2.normal.translate e.1) ≠ 0).card = 3
  have hrims : ∀ e : Vertex × Plane,
      curveChain a.S a.next e.1 (e.2.normal.translate e.1) = 0 →
      (univ.filter fun t => edgeSign sq a.τ t e.1 (e.2.normal.translate e.1) ≠ 0).card = 3 →
        e ∈ rims := fun e h₁ h₂ => by
    obtain ⟨t, ht⟩ := card_pos.1 (h₂.symm ▸ (by decide : 0 < 3))
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_biUnion.2 ⟨t, mem_univ t,
      mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul (mem_filter.1 ht).2)⟩, ?_⟩,
        h₁, h₂⟩
    obtain ⟨v, P⟩ := e
    cases P <;> simp [planes]
  choose F m m' hlev haxis hstart hspot hFsub hFdis hFpiece using fun r : rims =>
    h.exists_rimSpot_refined r.1 (mem_filter.1 r.2).2.1 (mem_filter.1 r.2).2.2 (x₀ := 6)
      ⟨by norm_num, by norm_num⟩
  let before : rims → Vertex := fun r =>
    edgePoint 13 r.1.1 (r.1.2.normal.translate r.1.1) (6 - 1)
  have hbefore : ∀ r, (F r).axis.normal.translate (before r) = (F r).start := fun r => by
    rw [haxis, hstart]
    simp only [before]
    obtain ⟨⟨⟨x, y, z⟩, P⟩, -⟩ := r
    cases P <;> simp [edgePoint, Plane.normal, Vertex.translate] <;> ring
  let rimList : rims → List (ι × Fin 13 × Fin 13) := fun r =>
    (univ.filter fun y => edgeSign sq' (fun x => a.τ x.1) y (before r) (F r).start ≠ 0).toList
  -- the bends
  choose edgeB winB ya yb hedgeB hBsub hyaB hybB hsumB hreadyB using fun u : a.S =>
    (IsSampledChain.exists_bend_refined h) u.2
  have hcurveEdge : ∀ u : a.S,
      curveChain a.S a.next (edgeB u).1 ((edgeB u).2.normal.translate (edgeB u).1) ≠ 0 :=
    fun u => by
      have h₁ : curveChain a.S a.next u.1 (a.next u.1) ≠ 0 := by
        simp [curveChain, u.2, h.curve.not_back u.1 u.2]
      rcases hedgeB u with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [← e₂, ← e₁]
        exact h₁
      · rw [← e₂, ← e₁, curveChain_swap, neg_ne_zero]
        exact h₁
  let edge : rims ⊕ a.S → Vertex × Plane := Sum.elim (fun r => r.1) edgeB
  have hedge : Function.Injective edge := by
    rintro (r | u) (r' | u') e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (hcurveEdge u' (by
        have := (mem_filter.1 r.2).2.1
        rwa [show r.1 = edgeB u' from e] at this)).elim
    · exact (hcurveEdge u (by
        have := (mem_filter.1 r'.2).2.1
        rwa [show r'.1 = edgeB u from e.symm] at this)).elim
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have e' : edgeB u = edgeB u' := e
      rcases hedgeB u with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hedgeB u' with ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ <;>
        rw [← e'] at d₁ d₂
      · exact e₁.trans d₁.symm
      · exact absurd (show a.next (a.next u'.1) = u'.1 by
          rw [d₁, ← e₁, e₂, ← d₂]) (h.curve.not_back u'.1 u'.2)
      · exact absurd (show a.next (a.next u.1) = u.1 by
          rw [e₁, ← d₁, d₂, ← e₂]) (h.curve.not_back u.1 u.2)
      · exact a.next.injective (e₁.trans d₁.symm)
  let win : rims ⊕ a.S → Finset Vertex := Sum.elim (fun r => cubeVertices (F r).cubes) winB
  let mem : rims ⊕ a.S → List (ι × Fin 13 × Fin 13) := Sum.elim rimList fun u => [ya u, yb u]
  have hwin : ∀ i, win i ⊆ edgeWindow (edge i) := by
    rintro (r | u)
    exacts [hFsub r, hBsub u]
  -- a vertex in the window of an edge is outside those of the others
  have hzout : ∀ i z, z ∈ edgeWindow (edge i) → z ∉ win i → ∀ j, z ∉ win j :=
    fun i z hz hzi j hzj => by
    by_cases e : j = i
    · exact hzi (e ▸ hzj)
    · exact disjoint_left.1 (disjoint_edgeWindow fun e' => e (hedge e')) (hwin j hzj) hz
  have hout : ∀ i, ∀ y ∈ mem i, ∀ j, IsOutside (win j) (sq' y) := by
    rintro (r | u) y hy j
    · have hy' := (mem_filter.1 (Finset.mem_toList.1 hy)).2
      refine ⟨before r, mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hy'),
        hzout (Sum.inl r) _ ?_ (notMem_cubeVertices_of_before _ (hbefore r)) j⟩
      change before r ∈ edgeWindow r.1
      simp only [before, mem_edgeWindow]
      obtain ⟨⟨⟨x, y, z⟩, P⟩, -⟩ := r
      intro q
      cases P <;> cases q <;>
        simp [windowLow, windowHigh, coordinate, edgePoint, Plane.normal, Vertex.translate]
    · change y ∈ [ya u, yb u] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · obtain ⟨z, hz, hze, hzW⟩ := hyaB u
        exact ⟨z, hz, hzout (Sum.inr u) z hze hzW j⟩
      · obtain ⟨z, hz, hze, hzW⟩ := hybB u
        exact ⟨z, hz, hzout (Sum.inr u) z hze hzW j⟩
  suffices key : ∃ (X : Finset Square) (c : TongueState Square),
      (IsSampledChain (scaled 13 lo) (scaled 13 hi) c.S c.next
        (Subtype.val : X → Square) (fun s => c.τ s.1) (fun s => c.lev s.1) ∧
          HasCurveClass c.S c.next L ∧ c.S.Nonempty ∧
          firstLevelCount c.S (Subtype.val : X → Square) (fun s => c.lev s.1) =
            firstLevelCount a.S sq a.lev) ∧
        HasEvenOwners c.S c.next (Subtype.val : X → Square) fun s => c.τ s.1 by
    obtain ⟨X, c, ⟨hX, hcL, hcne, hcount⟩, heven⟩ := key
    exact ⟨↥X, inferInstance, scaled 13 lo, scaled 13 hi, Subtype.val,
      ⟨c.S, c.next, fun s => c.τ s.1, fun s => c.lev s.1⟩, hcL, hX, hcne, heven, hcount⟩
  refine (IsSampledChain.exists_evenOwners_of_edgeMoves h) hne hedge win hwin mem hout
    (fun X c => IsSampledChain (scaled 13 lo) (scaled 13 hi) c.S c.next
      (Subtype.val : X → Square) (fun s => c.τ s.1) (fun s => c.lev s.1) ∧
        HasCurveClass c.S c.next L ∧ c.S.Nonempty ∧
        firstLevelCount c.S (Subtype.val : X → Square) (fun s => c.lev s.1) =
          firstLevelCount a.S sq a.lev)
    ⟨h'.onImage (a := b), hL.refined h.curve (by norm_num), by
      obtain ⟨v, hv⟩ := hne
      exact ⟨_, edgePoint_mem h.curve hv (by norm_num) (Nat.zero_le 13)⟩,
      (firstLevelCount_squareState hinj b).trans (firstLevelCount_refined h (by norm_num))⟩
    (fun u v huv hcard => ?_) (fun u hu => ?_) ?_
  · -- the move at a junction edge
    obtain ⟨t, ht⟩ := card_pos.1 (hcard.symm ▸ (by decide : 0 < 3))
    obtain ⟨e, he⟩ := exists_ascending (adjacent_of_boundary_ne_zero
      (right_ne_zero_of_mul (mem_filter.1 ht).2))
    obtain ⟨h₁, h₂⟩ : curveChain a.S a.next e.1 (e.2.normal.translate e.1) = 0 ∧
        (univ.filter fun t => edgeSign sq a.τ t e.1 (e.2.normal.translate e.1) ≠ 0).card = 3 := by
      rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [← e₂, ← e₁]
        exact ⟨huv, hcard⟩
      · rw [← e₂, ← e₁, curveChain_swap, huv, neg_zero]
        refine ⟨rfl, (congrArg card (filter_congr fun t _ => ?_)).trans hcard⟩
        rw [edgeSign_swap t u v, neg_ne_zero]
    refine ⟨Sum.inl ⟨e, hrims e h₁ h₂⟩, before ⟨e, hrims e h₁ h₂⟩,
      (F ⟨e, hrims e h₁ h₂⟩).start, ?_, fun q _ => ?_⟩
    · have hp := hFpiece ⟨e, hrims e h₁ h₂⟩
      rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact .inl (by rw [e₁, e₂]; exact hp)
      · exact .inr (by rw [e₁, e₂]; exact hp)
    · exact Finset.sum_map_toList _ _
  · -- the bend at an edge of the curve
    obtain ⟨p, p', hp, hsum⟩ := hsumB ⟨u, hu⟩
    exact ⟨Sum.inr ⟨u, hu⟩, p, p', .inl hp, hsum⟩
  rintro (r | u) X c own ⟨hX, hcL, hcne, hcount⟩ hown hagree
  · -- shifting a rim
    have hagree' : ∀ v ∈ cubeVertices (F r).cubes,
        AgreeAt (univ.image sq') (squareState sq' b) X c v := hagree
    obtain ⟨t, ht⟩ := card_pos.1 ((mem_filter.1 r.2).2.2.symm ▸ (by decide : 0 < 3))
    have hstartW : (F r).start ∈ cubeVertices (F r).cubes := by
      refine mem_biUnion.2 ⟨(F r).cubeAt 0, by simp [RimSpot.cubes], mem_image.2 ?_⟩
      simp only [RimSpot.cubeAt]
      generalize (F r).axis = P
      generalize (F r).offDouble = i
      generalize (F r).offSingle = j
      have hne := (F r).ne
      revert hne
      generalize (F r).doublePlane = D
      generalize (F r).singlePlane = E
      obtain ⟨x, y, z⟩ := (F r).start
      intro hne
      cases D <;> cases E <;> first
        | exact absurd rfl hne
        | (cases i <;> cases j <;> simp [cubeCorner, Plane.normal])
    have hsame : ∀ s, (F r).start ∈ squareVertices s → (s ∈ X ↔ s ∈ univ.image sq') :=
      fun s hs => (hagree' _ hstartW).mem s hs
    have hl : ∀ s, s ∈ (rimList r).map sq' ↔ s ∈ X ∧ s.boundary (before r) (F r).start ≠ 0 :=
      fun s => by
        have hsv : s.boundary (before r) (F r).start ≠ 0 → (F r).start ∈ squareVertices s :=
          fun hb => mem_squareVertices_of_boundary_ne_zero (v := before r)
            (by rw [boundary_swap]; exact neg_ne_zero.2 hb)
        simp only [rimList, List.mem_map, Finset.mem_toList, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' := (edgeSign_ne_zero_iff _ _ _ _).1 hy
          exact ⟨(hsame _ (hsv hy')).2 (mem_image_of_mem _ (mem_univ y)), hy'⟩
        · rintro ⟨hs, hb⟩
          obtain ⟨y, -, rfl⟩ := mem_image.1 ((hsame _ (hsv hb)).1 hs)
          exact ⟨y, (edgeSign_ne_zero_iff _ _ _ _).2 hb, rfl⟩
    obtain ⟨X', c', own', hS', hnext', hX', hn', hown', hmove⟩ :=
      (IsRimSpot.exists_listMove ((hspot r).of_agreeAt hagree')) hX (hlev r) ((rimList r).map sq')
        (fun v hv => ⟨fun hvS => disjoint_left.1 (hFdis r) hv ((hagree' v hv).curve.1 hvS),
          h.isBoxCube_edgeWindow (mem_filter.1 ht).2 (hFsub r hv)⟩)
        hown ((Finset.nodup_toList _).map hinj) (hbefore r) hl
    exact ⟨X', c', own', ⟨hX', hS' ▸ hnext' ▸ hcL, hS' ▸ hcne, hn'.trans hcount⟩, hown', hmove⟩
  · -- bending the curve
    obtain ⟨t, t', u', p, q, d, hr⟩ := hreadyB u X c hX.curve hagree
    obtain ⟨c', own', hne', hX', hn', hclass, hown', hmove⟩ := (IsBendReady.move hr) hX
      (fun T hT ε neg hneg => hX.isCubeExact_bend hr.lev_eq.1 hr.lev_eq.2 hr.curve.1 hr.curve.2.1
        hr.curve.2.2.2 hr.ne.2.1 hr.ne.2.2 hr.curve.2.2.1 hr.ne.1 hr.circle hr.circle'
        (fun x hx => hr.cut x (by tauto)) hr.even T hT ε neg hneg)
      hown
    exact ⟨X, c', own', ⟨hX', hclass hcL, hne', hn'.trans hcount⟩, hown', hmove⟩

end FurtherTheory.GrigsbyNi

end
