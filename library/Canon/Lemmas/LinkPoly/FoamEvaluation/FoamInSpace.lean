/-
Foams in space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChartEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.SphereGraph
import Canon.Lemmas.LinkPoly.FoamEvaluation.TriangleAngles

/-!
# Polyhedra in space as foams

A foam is a triangulated polyhedron with orientations and thicknesses of its facets and with cyclic
orders at its bindings, which have to be compatible at every vertex.  If the polyhedron lies in
space and the cyclic orders are those of the left-hand rule, then they are compatible: around a
vertex they are the orders of a graph on a small sphere, for which Euler's formula holds.  So every
foam in space is a foam in the sense of `GlFoam.Foam`.

## Main results

* `GlFoam.Triangulation.IsOrdered.isCompatibleAt_of_polyhedron`: the orders are compatible.
* `GlFoam.Foam.exists_isEmbedded_of_polyhedron`: foams in space.
-/

namespace GlFoam

open Triangulation

namespace Triangulation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- A vertex has finitely many neighbours. -/
theorem finite_neighbours (v : (ℝ × ℝ) × ℝ) : (neighbours vertex v).Finite := by
  refine (Set.finite_range fun p : Fin T × Fin 3 => vertex p.1 p.2).subset fun w hw => ?_
  obtain ⟨s, hs⟩ := hw
  obtain ⟨j, hj⟩ := (mem_range_of_edge hs).2
  exact ⟨(s.1, j), hj⟩

open Classical in
/-- **The cyclic orders around a vertex of a polyhedron in space are compatible.** -/
theorem IsOrdered.isCompatibleAt_of_polyhedron {prev : Fin T × Fin 3 → Fin T × Fin 3}
    (hprev : IsRightHanded vertex prev) (hind : ∀ t, AffineIndependent ℝ (vertex t))
    (hmeet : ∀ t t', convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
      convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t')))
    (htri : Function.Injective fun t => Set.range (vertex t))
    (hle : ∀ s, (sidesAlong vertex s).card ≤ 3) {v : (ℝ × ℝ) × ℝ}
    (hconn : (linkGraph vertex v).Connected) : IsCompatibleAt vertex prev v := by
  have hinj (t) : Function.Injective (vertex t) := (hind t).injective
  choose k hk using fun t : {t // v ∈ Set.range (vertex t)} => t.2
  -- the other two corners of a triangle at `v`
  let e (x : {t // v ∈ Set.range (vertex t)} × Bool) : (ℝ × ℝ) × ℝ :=
    vertex x.1 (k x.1 + if x.2 then 1 else 2)
  have hv (x) : e x ≠ v := fun h => by
    rw [← hk x.1] at h
    have := hinj _ h
    cases hx : x.2 <;> simp [hx] at this
  have hrange (t : {t // v ∈ Set.range (vertex t)}) :
      Set.range (vertex t) = {v, e (t, true), e (t, false)} := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      rcases (by omega : j = k t ∨ j = k t + 1 ∨ j = k t + 2) with rfl | rfl | rfl
      exacts [.inl (hk t), .inr (.inl rfl), .inr (.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [t.2, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have := (finite_neighbours (vertex := vertex) v).to_subtype
  have := Fintype.ofFinite (neighbours vertex v)
  have hmem (x) : e x ∈ Set.range (vertex x.1) := ⟨_, rfl⟩
  have hnb (x) : e x ∈ neighbours vertex v := by
    obtain ⟨j, hj⟩ := exists_side x.1.2 (hmem x) (hv x).symm
    exact ⟨_, hj⟩
  let α := LinkChart.flip {t // v ∈ Set.range (vertex t)}
  have hα (x) : α (α x) = x := by simp [α, Prod.map]
  have hα' (x) : α x ≠ x := fun h => by simpa [α] using congrArg Prod.snd h
  have hrange' (x) : Set.range (vertex x.1) = {v, e x, e (α x)} := by
    obtain ⟨t, _ | _⟩ := x
    · rw [hrange, Set.pair_comm]
      rfl
    · exact hrange t
  have hlin (x) (r s : ℝ) (h : r • (e x - v) + s • (e (α x) - v) = 0) : r = 0 ∧ s = 0 := by
    obtain ⟨t, _ | _⟩ := x
    · have := eq_zero_of_affineIndependent (hind t) (k t) s r (by
        rw [hk, add_comm]
        exact h)
      exact this.symm
    · exact eq_zero_of_affineIndependent (hind t) (k t) r s (by
        rw [hk]
        exact h)
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_turn_of_directions hα hα' (a := fun x => e x - v) hlin
    fun x x' s t s' t' hs ht hs' ht' h => by
      by_cases hx : x.1 = x'.1
      · right
        obtain ⟨t, b⟩ := x
        obtain ⟨t', b'⟩ := x'
        obtain rfl : t = t' := hx
        cases b <;> cases b' <;> simp [α]
      · obtain ⟨h5, h6, h7⟩ := eq_of_mem_angles (hrange' x) (hrange' x')
          (fun h => hx (Subtype.ext (htri h))) (hlin x) (hlin x') (hmeet _ _) hs ht hs' ht' h
        exact .inl ⟨h5, h6, by rw [h7]⟩
  simp only [sub_left_inj] at h1 h2 h4
  let C : LinkChart (neighbours vertex v) {t // v ∈ Set.range (vertex t)} :=
    ⟨fun x => ⟨e x, hnb x⟩, σ⟩
  have hnode (x y) : C.node x = C.node y ↔ e x = e y := Subtype.ext_iff
  have hsurj : Function.Surjective C.node := by
    rintro ⟨w, s, hs⟩
    obtain ⟨g1, g2⟩ := mem_range_of_edge hs
    have g3 : w ≠ v := by
      rintro rfl
      rcases Sym2.eq_iff.1 hs with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;>
        exact absurd (hinj _ (g3.trans g4.symm)) (by omega)
    rw [hrange ⟨s.1, g1⟩] at g2
    rcases g2 with g2 | g2 | g2
    exacts [absurd g2 g3, ⟨_, Subtype.ext g2.symm⟩, ⟨_, Subtype.ext g2.symm⟩]
  have hC : C.IsChartAt vertex v Subtype.val Subtype.val :=
    ⟨hsurj, Subtype.val_injective, fun n => by
      obtain ⟨x, rfl⟩ := hsurj n
      exact hv x, Subtype.val_injective, hrange, fun t ht => ⟨⟨t, ht⟩, rfl⟩⟩
  have hgraph : C.graph.Connected := by
    obtain ⟨f⟩ := hC.exists_link_iso hinj
    exact f.connected_iff.2 hconn
  have hcyc (x y) (h : C.node x = C.node y) : σ.SameCycle x y := h2 x y ((hnode x y).1 h)
  have hσ (x) : C.node (σ x) = C.node x := (hnode _ _).2 (h1 x)
  have hne (x) : C.node (LinkChart.opposite x) ≠ C.node x := fun h => by
    have := hlin x 1 (-1) (by
      rw [show e (α x) = e x from (hnode _ _).1 h]
      module)
    exact one_ne_zero this.1
  have hbool : ∀ b b' : Bool, b ≠ b' → (!b) = b' := by decide
  have hsound : C.IsSound := LinkChart.isSound_of_card_le (fun _ => rfl) hσ hcyc hne fun x => by
    obtain ⟨j, hj⟩ := exists_side x.1.2 (hmem x) (hv x).symm
    refine le_trans ?_ (hle (x.1, j))
    rw [card_sidesAlong_eq hinj hj, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn (fun y => y.1.1) (fun y hy => ?_) fun y hy z hz h => ?_
    · have hy' : e y = e x := (hnode _ _).1 (by simpa [LinkChart.endsWith] using hy)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, y.1.2, hy' ▸ hmem y⟩)
    · have hy' : e y = e x := (hnode _ _).1 (by simpa [LinkChart.endsWith] using hy)
      have hz' : e z = e x := (hnode _ _).1 (by simpa [LinkChart.endsWith] using hz)
      obtain ⟨t, b⟩ := y
      obtain ⟨t', b'⟩ := z
      obtain rfl : t = t' := Subtype.ext h
      by_contra hb
      have hb' : (!b) = b' := hbool b b' fun h => hb (by rw [h])
      refine hne (t, b) ((hnode _ _).2 ?_)
      rw [LinkChart.opposite, hb', hz', hy']
  refine hC.isCompatibleAt hprev hsound
    (LinkChart.card_region_add (fun _ => rfl) hσ hcyc hsurj h3 hgraph) fun x hx => ?_
  obtain ⟨-, g1, g2⟩ := hsound x
  have g3 := h4 x (fun y => by
    rw [← hnode, show C.node y = C.node x ↔ y ∈ C.endsWith x by simp [LinkChart.endsWith], g1]
    simp [C]) (g2.resolve_left (by omega)).1 fun h => by
      change C.endsWith x = {x, σ x, σ (σ x)} at g1
      rw [g1, h, Finset.insert_eq_of_mem (by simp)] at hx
      have := Finset.card_le_two (a := σ x) (b := x)
      omega
  exact g3

/-- The sides along an edge are at most as many as the neighbours of one end in the link of the
other. -/
theorem card_sidesAlong_le (hinj : ∀ t, Function.Injective (vertex t))
    (htri : Function.Injective fun t => Set.range (vertex t)) {s : Fin T × Fin 3}
    {v w : (ℝ × ℝ) × ℝ} (h : edge vertex s = s(v, w)) (hw : w ∈ neighbours vertex v)
    (hfin : ((linkGraph vertex v).neighborSet ⟨w, hw⟩).Finite) :
    (sidesAlong vertex s).card ≤ ((linkGraph vertex v).neighborSet ⟨w, hw⟩).ncard := by
  have hne : v ≠ w := by
    rintro rfl
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (hinj s.1 (h1.trans h2.symm)) (by omega)
  have hdec : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  have hthird (t : {t // v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)}) :
      ∃ x, x ≠ v ∧ x ≠ w ∧ Set.range (vertex t) = {v, w, x} := by
    obtain ⟨t, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := t
    obtain ⟨k, hki, hkj, hall⟩ := hdec i j fun h => hne (by rw [h])
    refine ⟨vertex t k, (hinj t).ne hki, (hinj t).ne hkj, Set.ext fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨l, rfl⟩
      rcases hall l with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  choose x hxv hxw hx using hthird
  have hmem (t) : x t ∈ Set.range (vertex t.1) := hx t ▸ by simp
  have hnb (t) : x t ∈ neighbours vertex v := by
    obtain ⟨j, hj⟩ := exists_side t.2.1 (hmem t) (hxv t).symm
    exact ⟨_, hj⟩
  have := hfin.to_subtype
  rw [card_sidesAlong_eq hinj h, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun t => ⟨⟨x t, hnb t⟩, ?_⟩) fun t t' h => ?_
  · exact ⟨fun h => hxw t (congrArg Subtype.val h).symm, t, t.2.1, t.2.2, hmem t⟩
  · have h1 : x t = x t' := congrArg (fun y => ((y.1 : neighbours vertex v) : (ℝ × ℝ) × ℝ)) h
    exact Subtype.ext (htri ((hx t).trans (h1 ▸ (hx t').symm)))

/-- The corners of a triangle seen from an end of a side. -/
theorem range_eq_apex {s : Fin T × Fin 3} {v w : (ℝ × ℝ) × ℝ} (h : edge vertex s = s(v, w)) :
    Set.range (vertex s.1) = {v, w, vertex s.1 (s.2 + 2)} := by
  have h1 : Set.range (vertex s.1) =
      {vertex s.1 s.2, vertex s.1 (s.2 + 1), vertex s.1 (s.2 + 2)} := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      rcases (by omega : j = s.2 ∨ j = s.2 + 1 ∨ j = s.2 + 2) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h1, ← h2, ← h3]
    rfl
  · rw [h1, ← h2, ← h3, Set.insert_comm]
    rfl

/-- The sides of a triangle at an end of a side are independent. -/
theorem eq_zero_of_edge (hind : ∀ t, AffineIndependent ℝ (vertex t)) {s : Fin T × Fin 3}
    {v w : (ℝ × ℝ) × ℝ} (h : edge vertex s = s(v, w)) (r t : ℝ)
    (h0 : r • (w - v) + t • (vertex s.1 (s.2 + 2) - v) = 0) : r = 0 ∧ t = 0 := by
  rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact eq_zero_of_affineIndependent (hind s.1) s.2 r t (by
      rw [← h0, ← h2, ← h3]
      rfl)
  · refine (eq_zero_of_affineIndependent (hind s.1) (s.2 + 1) t r ?_).symm
    rw [← h0, ← h2, ← h3, add_comm, show s.2 + 1 + 2 = s.2 by omega,
      show s.2 + 1 + 1 = s.2 + 2 by omega]
    rfl

variable (hind : ∀ t, AffineIndependent ℝ (vertex t))
  (hmeet : ∀ t t', convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
    convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t')))
  (htri : Function.Injective fun t => Set.range (vertex t))
include hind hmeet htri

/-- The three triangles at a binding in space, the one that is directed against the others first,
in the order of the right-hand rule. -/
theorem exists_rightHandOrder {s : Fin T × Fin 3} (hs : IsBinding vertex s) {a : Fin T × Fin 3}
    (ha : edge vertex a = edge vertex s) :
    ∃ b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (∀ x, edge vertex x = edge vertex s ↔ x = a ∨ x = b ∨ x = c) ∧
      RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
        (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a) := by
  classical
  have hmem (x) : x ∈ sidesAlong vertex s ↔ edge vertex x = edge vertex s := by simp [sidesAlong]
  have h1 := Finset.card_erase_of_mem ((hmem a).2 ha)
  rw [show (sidesAlong vertex s).card = 3 from hs] at h1
  obtain ⟨b, c, hbc, h2⟩ := Finset.card_eq_two.1 h1
  have hall (x) : edge vertex x = edge vertex s ↔ x = a ∨ x = b ∨ x = c := by
    have h3 : x ∈ (sidesAlong vertex s).erase a ↔ x = b ∨ x = c := by simp [h2]
    rw [← h3, Finset.mem_erase, hmem]
    by_cases hx : x = a
    · simp [hx, ha]
    · simp [hx]
  have hba : b ≠ a := Finset.ne_of_mem_erase (h2 ▸ by simp : b ∈ (sidesAlong vertex s).erase a)
  have hca : c ≠ a := Finset.ne_of_mem_erase (h2 ▸ by simp : c ∈ (sidesAlong vertex s).erase a)
  have he (x) (hx : edge vertex x = edge vertex s) :
      edge vertex x = s(head vertex a, tail vertex a) := (hx.trans ha.symm).trans Sym2.eq_swap
  have hne {x y : Fin T × Fin 3} (hx : edge vertex x = edge vertex s)
      (hy : edge vertex y = edge vertex s) {l μ : ℝ} (hl : 0 < l)
      (h : vertex y.1 (y.2 + 2) - head vertex a = μ • (tail vertex a - head vertex a) +
        l • (vertex x.1 (x.2 + 2) - head vertex a)) : y = x := by
    by_contra hyx
    have h3 := eq_of_mem_angles (range_eq_apex (he y hy)) (range_eq_apex (he x hx))
      (fun h4 => hyx (by
        obtain ⟨y, i⟩ := y
        obtain ⟨x, j⟩ := x
        obtain rfl : y = x := htri h4
        rw [side_unique (fun t => (hind t).injective) (hy.trans hx.symm)]))
      (eq_zero_of_edge hind (he y hy)) (eq_zero_of_edge hind (he x hx)) (hmeet _ _)
      (s := |μ| + 1) (t := 1) (s' := |μ| + 1 + μ) (t' := l) (by positivity) zero_le_one
      (by linarith [neg_abs_le μ]) hl.le (by
        rw [h]
        module)
    exact one_ne_zero h3.1
  have h3 (i) : edge vertex (![a, b, c] i) = edge vertex s :=
    (hall _).2 (by fin_cases i <;> simp)
  have hinj3 : Function.Injective ![a, b, c] := by
    simp [Function.Injective, Fin.forall_fin_succ, hba, hba.symm, hbc, hbc.symm, hca, hca.symm]
  have h4 := rightHandOrder_or_swap (x := tail vertex a - head vertex a)
    (b := fun i => vertex (![a, b, c] i).1 ((![a, b, c] i).2 + 2) - head vertex a)
    (fun i => eq_zero_of_edge hind (he _ (h3 i)))
    fun i j l μ hl h => hinj3 (hne (h3 i) (h3 j) hl h)
  rcases h4 with h4 | h4
  · exact ⟨b, c, hba.symm, hbc, hca, hall, h4⟩
  · exact ⟨c, b, hca.symm, hbc.symm, hba, fun x => by rw [hall, or_comm (a := x = b)], h4⟩

/-- **The cyclic orders of a polyhedron in space** by the left-hand rule. -/
theorem exists_isRightHanded
    (hbinding : ∀ s, IsBinding vertex s → ∃ a, edge vertex a = edge vertex s ∧
      ∀ b, edge vertex b = edge vertex s → b ≠ a → tail vertex b ≠ tail vertex a) :
    ∃ prev, IsRightHanded vertex prev ∧ ∀ s, ¬ IsBinding vertex s → prev s = s := by
  classical
  cases isEmpty_or_nonempty (Fin T × Fin 3)
  · exact ⟨id, ⟨fun t => (hind t).injective, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  have h (e : Sym2 ((ℝ × ℝ) × ℝ)) (he : ∃ s, IsBinding vertex s ∧ edge vertex s = e) :
      ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (∀ x, edge vertex x = e ↔ x = a ∨ x = b ∨ x = c) ∧
        (tail vertex b ≠ tail vertex a ∧ tail vertex c ≠ tail vertex a) ∧
        RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
          (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a) := by
    obtain ⟨s, hs, rfl⟩ := he
    obtain ⟨a, ha, ha'⟩ := hbinding s hs
    obtain ⟨b, c, h1, h2, h3, h4, h5⟩ := exists_rightHandOrder hind hmeet htri hs ha
    exact ⟨a, b, c, h1, h2, h3, h4, ⟨ha' b ((h4 b).2 (by simp)) h1.symm,
      ha' c ((h4 c).2 (by simp)) h3⟩, h5⟩
  choose! a b c hab hbc hca hall hthick horder using h
  let prev (s : Fin T × Fin 3) : Fin T × Fin 3 :=
    if IsBinding vertex s then
      if s = a (edge vertex s) then b (edge vertex s) else
        if s = b (edge vertex s) then c (edge vertex s) else a (edge vertex s)
    else s
  have hb {s x} (hs : IsBinding vertex s) (hx : edge vertex x = edge vertex s) :
      IsBinding vertex x := by
    unfold IsBinding sidesAlong at *
    rwa [hx]
  have hprev {s} (hs : IsBinding vertex s) : prev (a (edge vertex s)) = b (edge vertex s) ∧
      prev (b (edge vertex s)) = c (edge vertex s) ∧
      prev (c (edge vertex s)) = a (edge vertex s) := by
    have he := hall _ ⟨s, hs, rfl⟩
    have h1 := (he (a (edge vertex s))).2 (by simp)
    have h2 := (he (b (edge vertex s))).2 (by simp)
    have h3 := (he (c (edge vertex s))).2 (by simp)
    have n1 := hab _ ⟨s, hs, rfl⟩
    have n2 := hbc _ ⟨s, hs, rfl⟩
    have n3 := hca _ ⟨s, hs, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [prev, hb hs h1, h1, if_true]
    · simp only [prev, hb hs h2, h2, if_true, if_neg n1.symm]
    · simp only [prev, hb hs h3, h3, if_true, if_neg n2.symm, if_neg n3]
  have hcase {s} (hs : IsBinding vertex s) :
      s = a (edge vertex s) ∨ s = b (edge vertex s) ∨ s = c (edge vertex s) :=
    (hall _ ⟨s, hs, rfl⟩ s).1 rfl
  have hthick' {s} (hs : IsBinding vertex s) : IsThick vertex prev (a (edge vertex s)) := by
    obtain ⟨h1, h2, -⟩ := hprev hs
    obtain ⟨h3, h4⟩ := hthick _ ⟨s, hs, rfl⟩
    exact ⟨hb hs ((hall _ ⟨s, hs, rfl⟩ _).2 (by simp)), by rwa [h1], by rwa [h1, h2]⟩
  refine ⟨prev, ⟨fun t => (hind t).injective, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => if_neg hs⟩
  · obtain ⟨h1, h2, h3⟩ := hprev hs
    have he := hall _ ⟨s, hs, rfl⟩
    have n1 := hab _ ⟨s, hs, rfl⟩
    have n2 := hbc _ ⟨s, hs, rfl⟩
    have n3 := hca _ ⟨s, hs, rfl⟩
    rcases hcase hs with h | h | h <;> rw [he] <;> generalize edge vertex s = e at * <;> subst h
    · simp [h1, h2, h3, n1.symm]
    · simp [h1, h2, h3, n2.symm]
    · simp [h1, h2, h3, n3.symm]
  · obtain ⟨h1, h2, h3⟩ := hprev hs
    have h4 := hthick' hs
    rcases hcase hs with h | h | h <;> generalize edge vertex s = e at * <;> subst h
    · exact .inl h4
    · exact .inr (.inr (by rwa [h2, h3]))
    · exact .inr (.inl (by rwa [h3]))
  · obtain ⟨h1, h2, h3⟩ := hprev hs.1
    have he := hall _ ⟨s, hs.1, rfl⟩
    have h5 := horder _ ⟨s, hs.1, rfl⟩
    obtain ⟨h6, h7⟩ := hthick _ ⟨s, hs.1, rfl⟩
    have h8 {x y} (hx : edge vertex x = edge vertex s) (hy : edge vertex y = edge vertex s)
        (hxy : tail vertex x ≠ tail vertex y) : tail vertex x = head vertex y :=
      ((Sym2.eq_iff.1 (hx.trans hy.symm)).resolve_left fun h => hxy h.1).1
    have h9 : tail vertex (b (edge vertex s)) = tail vertex (c (edge vertex s)) :=
      (h8 ((he _).2 (by simp)) ((he _).2 (by simp)) h6).trans
        (h8 ((he _).2 (by simp)) ((he _).2 (by simp)) h7).symm
    obtain ⟨-, g1, g2⟩ := hs
    rcases (he s).1 rfl with h | h | h
    · generalize edge vertex s = e at *
      subst h
      rwa [h1, h2]
    · generalize edge vertex s = e at *
      subst h
      rw [h2] at g1
      exact absurd h9.symm g1
    · generalize edge vertex s = e at *
      subst h
      rw [h3, h1] at g2
      exact absurd h9 g2

end Triangulation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- **Every foam in space is a foam.**  Let finitely many triangles make up a polyhedron in space in
which the vertices have the links of points of a foam.  Let the triangles be oriented coherently
across regular edges, and one against the two others at every binding, and let `θ` be thicknesses
for which this one is as thick as the others together.  Then these are the data of a foam that lies
in space, with the cyclic orders of the left-hand rule. -/
theorem Foam.exists_isEmbedded_of_polyhedron (hind : ∀ t, AffineIndependent ℝ (vertex t))
    (hmeet : ∀ t t', convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
      convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t')))
    (htri : Function.Injective fun t => Set.range (vertex t))
    (hlink : ∀ v ∈ points vertex,
      IsInteriorLink (linkGraph vertex v) ∨ IsBoundaryLink (linkGraph vertex v))
    (hregular : ∀ s s', s ≠ s' → edge vertex s' = edge vertex s → IsRegular vertex s →
      tail vertex s' = head vertex s)
    (hbinding : ∀ s, IsBinding vertex s → ∃ a, edge vertex a = edge vertex s ∧
      ∀ b, edge vertex b = edge vertex s → b ≠ a → tail vertex b ≠ tail vertex a)
    {θ : Fin T → ℕ} (hpos : ∀ t, 0 < θ t) (hfacet : ∀ t t', RegularAdj vertex t t' → θ t = θ t')
    (hflow : ∀ a b c, b ≠ c → edge vertex b = edge vertex a → edge vertex c = edge vertex a →
      tail vertex b ≠ tail vertex a → tail vertex c ≠ tail vertex a → θ a.1 = θ b.1 + θ c.1) :
    ∃ (F : Foam ((ℝ × ℝ) × ℝ)) (h : F.numTriangles = T), F.IsEmbedded id ∧
      (∀ t, F.vertex t = vertex (t.cast h)) ∧ ∀ t, F.thickness (F.facet t) = θ (t.cast h) := by
  have hinj (t) : Function.Injective (vertex t) := (hind t).injective
  obtain ⟨prev, hprev, hprev'⟩ := exists_isRightHanded hind hmeet htri hbinding
  have hpoint (t i) : vertex t i ∈ points vertex :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (t, i))
  have hle (s) : (sidesAlong vertex s).card ≤ 3 := by
    have hw : head vertex s ∈ neighbours vertex (tail vertex s) := ⟨s, rfl⟩
    have hn : ((linkGraph vertex (tail vertex s)).neighborSet ⟨_, hw⟩).ncard ≤ 3 := by
      rcases hlink _ (hpoint s.1 s.2) with h | h
      · exact (h.2.1 ⟨_, hw⟩).elim (fun h => h.trans_le (by norm_num)) fun h => h.le
      · exact h.2.2.1 _
    refine (card_sidesAlong_le hinj htri rfl hw ?_).trans hn
    have := (finite_neighbours (vertex := vertex) (tail vertex s)).to_subtype
    exact Set.toFinite _
  let F : Foam ((ℝ × ℝ) × ℝ) :=
    { numTriangles := T
      vertex := vertex
      prev := prev
      vertex_injective := hinj
      triangle_injective := fun t t' h => htri (by
        simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
          congrArg ((↑) : Finset ((ℝ × ℝ) × ℝ) → Set ((ℝ × ℝ) × ℝ)) h)
      sides_le := hle
      regular_opposite := hregular
      prev_of_not_binding := hprev'
      prev_of_binding := hprev.prev_of_binding
      exists_thick := hprev.exists_thick
      thickness := Quot.lift θ hfacet
      thickness_pos := by
        rintro ⟨t⟩
        exact hpos t
      flow := fun s hs => by
        obtain ⟨h1, -, -⟩ := hprev.prev_of_binding s hs.1
        have h2 : IsBinding vertex (prev s) := by
          have := hs.1
          unfold IsBinding sidesAlong at *
          rwa [h1]
        obtain ⟨h3, h4, -⟩ := hprev.prev_of_binding _ h2
        exact hflow _ _ _ h4.symm h1 (h3.trans h1) hs.2.1 hs.2.2
      link := hlink
      compatible := fun v hv => hprev.isCompatibleAt_of_polyhedron hind hmeet htri hle
        ((hlink v hv).elim (fun h => h.1) fun h => h.1.connected) }
  refine ⟨F, rfl, ⟨Function.injective_id.injOn, hind, fun t t' => ?_, fun s hs => ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · rw [Set.image_id]
    exact hmeet t t'
  · exact hprev.order s hs

end GlFoam
