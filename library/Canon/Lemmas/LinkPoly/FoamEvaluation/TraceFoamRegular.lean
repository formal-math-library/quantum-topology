/-
The link of a point at which all edges are regular.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Prod

/-!
# Regular points of a triangulation

If at a point every edge has two opposite sides and the link is connected, then the link is a
circle and, whatever the cyclic orders elsewhere, they are compatible there: the triangles at the
point are as many as the neighbours and the regions are the two sides of the sheet.

* `GlFoam.Triangulation.regularPoint_laws`: the two laws of a foam at such a point.
-/

namespace GlFoam.Triangulation

/-- A connected finite graph with two edges at every point has no bridge. -/
theorem not_isBridge_of_two {V : Type} [Finite V] {G : SimpleGraph V}
    (h2 : ∀ x, (G.neighborSet x).ncard = 2) {a b : V} (hab : G.Adj a b) :
    ¬ G.IsBridge s(a, b) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isBridge_iff, not_not]
  set D := G.deleteEdges {s(a, b)} with hD
  by_contra hno
  let H : SimpleGraph V := {
    Adj := fun x y => D.Adj x y ∧ D.Reachable a x
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hset : ∀ x, D.Reachable a x → H.neighborSet x = D.neighborSet x := fun x hx => by
    ext y; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have ha : H.neighborSet a = G.neighborSet a \ {b} := by
    rw [hset a (SimpleGraph.Reachable.refl a)]
    ext y
    simp only [hD, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
      Set.mem_singleton_iff, Sym2.eq_iff, true_and]
    refine and_congr_right fun hay => not_congr ⟨fun h => ?_, fun h => Or.inl h⟩
    exact h.elim id fun h => absurd h.1 hab.ne
  have hdeg : ∀ x, H.degree x = (H.neighborSet x).ncard := fun x => by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
  have hodd : Odd (H.degree a) := by
    rw [hdeg, ha, Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hab), h2]
    exact odd_one
  obtain ⟨c, hca, hc⟩ := H.exists_ne_odd_degree_of_exists_odd_degree a hodd
  by_cases hr : D.Reachable a c
  · have hcb : c ≠ b := fun e => hno (e ▸ hr)
    have : H.neighborSet c = G.neighborSet c := by
      rw [hset c hr]
      ext y
      simp only [hD, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
    rw [hdeg, this, h2] at hc
    exact absurd hc (by decide)
  · have : H.neighborSet c = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => hr hy.2
    rw [hdeg, this, Set.ncard_empty] at hc
    exact absurd hc (by decide)

variable {α : Type} [DecidableEq α] {T : ℕ} {vertex : Fin T → Fin 3 → α}
  {next : Fin T × Fin 3 → Fin T × Fin 3} {v : α}

/-- At a point with two opposite sides along every edge and a connected link the link is a circle
and the cyclic orders are compatible. -/
theorem regularPoint_laws (hinj : ∀ t, Function.Injective (vertex t))
    (htri : Function.Injective fun t => Finset.univ.image (vertex t))
    (hreg : ∀ s, v ∈ edge vertex s →
      ∃ s', sidesAlong vertex s = {s, s'} ∧ s ≠ s' ∧ tail vertex s' = head vertex s)
    (hconn : (linkGraph vertex v).Connected) :
    IsInteriorLink (linkGraph vertex v) ∧ IsCompatibleAt vertex next v := by
  classical
  -- the side across
  have hacross : ∀ s, v ∈ edge vertex s → ∃ s', s' ≠ s ∧ edge vertex s' = edge vertex s ∧
      tail vertex s' = head vertex s ∧ head vertex s' = tail vertex s ∧
      ∀ x, edge vertex x = edge vertex s → x = s ∨ x = s' := by
    intro s hs
    obtain ⟨s', h1, h2, h3⟩ := hreg s hs
    have he : edge vertex s' = edge vertex s := by
      have : s' ∈ sidesAlong vertex s := by rw [h1]; simp
      simpa [sidesAlong] using this
    refine ⟨s', h2.symm, he, h3, ?_, fun x hx => ?_⟩
    · rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
      · exact b.trans (h3.symm.trans a)
      · exact b
    · have : x ∈ sidesAlong vertex s := by simp [sidesAlong, hx]
      rw [h1] at this
      simpa using this
  -- one side out of the point along every edge, one in every triangle at it
  have hout_t : ∀ t, v ∈ Set.range (vertex t) → ∃! s : Fin T × Fin 3,
      s.1 = t ∧ tail vertex s = v := by
    rintro t ⟨k, hk⟩
    refine ⟨(t, k), ⟨rfl, hk⟩, ?_⟩
    rintro ⟨t', k'⟩ ⟨rfl : t' = t, h⟩
    rw [hinj t' ((show vertex t' k' = v from h).trans hk.symm)]
  have hout_w : ∀ w : neighbours vertex v, ∃! s : Fin T × Fin 3,
      tail vertex s = v ∧ head vertex s = w := by
    rintro ⟨w, s, hs⟩
    obtain ⟨s', hne, he, ht, hh, hall⟩ := hacross s (by rw [hs]; simp)
    have hsv : tail vertex s ≠ head vertex s := fun e => absurd (hinj s.1 e) (by omega)
    have uniq : ∀ a, tail vertex a = v → head vertex a = w → ∀ x,
        tail vertex x = v → head vertex x = w → x = a := by
      intro a ha ha' x hx hx'
      have e1 : edge vertex a = edge vertex s := by rw [hs, edge, ha, ha']
      have e2 : edge vertex x = edge vertex s := by rw [hs, edge, hx, hx']
      rcases hall a e1 with rfl | rfl <;> rcases hall x e2 with rfl | rfl
      · rfl
      · exact absurd (ha.trans (hx.symm.trans ht)) hsv
      · exact absurd (hx.trans (ha.symm.trans ht)) hsv
      · rfl
    rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨s, ⟨a, b⟩, fun x hx => uniq s a b x hx.1 hx.2⟩
    · exact ⟨s', ⟨ht.trans b, hh.trans a⟩,
        fun x hx => uniq s' (ht.trans b) (hh.trans a) x hx.1 hx.2⟩
  have hnb : ∀ {s : Fin T × Fin 3}, tail vertex s = v → head vertex s ∈ neighbours vertex v :=
    fun {s} h => ⟨s, by rw [edge, h]⟩
  -- as many triangles as neighbours
  have hcard : Nat.card (neighbours vertex v) =
      (Finset.univ.filter fun t => ∃ k, vertex t k = v).card := by
    have e1 : Nat.card (neighbours vertex v) = Nat.card {s // tail vertex s = v} := by
      refine (Nat.card_eq_of_bijective (fun s => ⟨head vertex s.1, hnb s.2⟩) ⟨?_, fun w => ?_⟩).symm
      · rintro ⟨s, hs⟩ ⟨s', hs'⟩ e
        obtain ⟨_, -, hu⟩ := hout_w ⟨head vertex s, hnb hs⟩
        exact Subtype.ext ((hu s ⟨hs, rfl⟩).trans
          (hu s' ⟨hs', (congrArg Subtype.val e).symm⟩).symm)
      · obtain ⟨s, ⟨h1, h2⟩, -⟩ := hout_w w
        exact ⟨⟨s, h1⟩, Subtype.ext h2⟩
    rw [e1, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (fun s => ⟨s.1.1, by simpa using ⟨s.1.2, s.2⟩⟩) ⟨?_, ?_⟩
    · rintro ⟨s, hs⟩ ⟨s', hs'⟩ e
      obtain ⟨_, -, hu⟩ := hout_t s.1 ⟨s.2, hs⟩
      exact Subtype.ext ((hu s ⟨rfl, hs⟩).trans
        (hu s' ⟨(congrArg Subtype.val e).symm, hs'⟩).symm)
    · rintro ⟨t, ht⟩
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 ht).2
      exact ⟨⟨(t, k), hk⟩, rfl⟩
  -- two edges at every point of the link
  have htwo : ∀ w, ((linkGraph vertex v).neighborSet w).ncard = 2 := by
    intro w
    obtain ⟨s, ⟨hsv, hsw⟩, -⟩ := hout_w w
    obtain ⟨s', hne, he, ht, hh, hall⟩ := hacross s (by simp [edge, hsv])
    -- the third vertex
    have third : ∀ x : Fin T × Fin 3, edge vertex x = edge vertex s →
        vertex x.1 (x.2 + 2) ∈ neighbours vertex v ∧ vertex x.1 (x.2 + 2) ≠ v ∧
          vertex x.1 (x.2 + 2) ≠ w ∧
          Set.range (vertex x.1) = {v, (w : α), vertex x.1 (x.2 + 2)} := by
      intro x hx
      have hx' : edge vertex x = s(v, (w : α)) := by rw [hx, edge, hsv, hsw]
      obtain ⟨hv, hw⟩ := mem_range_of_edge hx'
      have hd : vertex x.1 (x.2 + 2) ≠ v ∧ vertex x.1 (x.2 + 2) ≠ w := by
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro e <;>
          first
            | exact absurd (hinj x.1 (e.trans a.symm)) (by omega)
            | exact absurd (hinj x.1 (e.trans b.symm)) (by omega)
      have hvw : (w : α) ≠ v := fun e => by
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact absurd (hinj x.1 ((show vertex x.1 x.2 = v by first | exact a | exact a.trans e).trans
            (show vertex x.1 (x.2 + 1) = v by first | exact b | exact b.trans e).symm)) (by omega)
      obtain ⟨k, hk⟩ := exists_side hv ⟨x.2 + 2, rfl⟩ hd.1.symm
      refine ⟨⟨_, hk⟩, hd.1, hd.2, ?_⟩
      ext y
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        obtain rfl | rfl | rfl : j = x.2 ∨ j = x.2 + 1 ∨ j = x.2 + 2 := by omega
        · rcases Sym2.eq_iff.1 hx' with ⟨a, -⟩ | ⟨a, -⟩
          exacts [Or.inl a, Or.inr (Or.inl a)]
        · rcases Sym2.eq_iff.1 hx' with ⟨-, a⟩ | ⟨-, a⟩
          exacts [Or.inr (Or.inl a), Or.inl a]
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        exacts [hv, hw, ⟨_, rfl⟩]
    obtain ⟨m₁, d₁, d₁', r₁⟩ := third s rfl
    obtain ⟨m₂, d₂, d₂', r₂⟩ := third s' he
    have hne' : vertex s.1 (s.2 + 2) ≠ vertex s'.1 (s'.2 + 2) := by
      intro e
      have ht' : s.1 = s'.1 := htri (Finset.coe_injective (by
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        rw [r₁, r₂, e]))
      exact hne (Prod.ext ht'.symm (side_unique hinj (t := s.1) (k := s.2) (by
        rw [show ((s.1, s'.2) : Fin T × Fin 3) = s' from Prod.ext ht' rfl]; exact he)))
    rw [Set.ncard_eq_two]
    refine ⟨⟨_, m₁⟩, ⟨_, m₂⟩, fun e => hne' (congrArg Subtype.val e), ?_⟩
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff]
    constructor
    · rintro ⟨hwy, t, hv, hw, hy⟩
      obtain ⟨k, hk⟩ := exists_side hv hw (fun e => by
        obtain ⟨-, -, -, r⟩ := third s rfl
        exact absurd (hinj s.1 (hsv.trans (e.trans hsw.symm))) (by omega))
      have hyv : (y : α) ≠ v := by
        obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hout_w y
        exact fun e => absurd (hinj x.1 (hx.trans (e.symm.trans hx'.symm))) (by omega)
      have hmem : ∀ x, t = x → (y : α) ∈ Set.range (vertex x) := fun x e => e ▸ hy
      rcases hall (t, k) (by rw [hk, edge, hsv, hsw]) with e | e <;>
        have hy' := hmem _ (congrArg Prod.fst e)
      · rw [r₁] at hy'
        rcases hy' with h | h | h
        exacts [absurd h hyv, absurd (Subtype.ext h).symm hwy, Or.inl h]
      · rw [r₂] at hy'
        rcases hy' with h | h | h
        exacts [absurd h hyv, absurd (Subtype.ext h).symm hwy, Or.inr h]
    · rintro (h | h)
      · refine ⟨fun e => d₁' (by rw [← h, ← e]), s.1, ?_, ?_, ?_⟩ <;> rw [r₁] <;> simp [h]
      · refine ⟨fun e => d₂' (by rw [← h, ← e]), s'.1, ?_, ?_, ?_⟩ <;> rw [r₂] <;> simp [h]
  have hfin : Finite (neighbours vertex v) := by
    refine Nat.finite_of_card_ne_zero ?_
    obtain ⟨w⟩ := hconn.nonempty
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hout_w w
    rw [hcard]
    exact Finset.card_ne_zero.2 ⟨s.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨s.2, hs⟩⟩
  have hbranch : branchPoints (linkGraph vertex v) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun w (hw : _ = 3) => by rw [htwo] at hw; omega
  refine ⟨⟨hconn, fun w => Or.inl (htwo w), fun e he => ?_, Or.inl (by simp [hbranch]),
    fun u hu => by simp [hbranch] at hu⟩, ?_⟩
  · induction e with
    | h a b => exact not_isBridge_of_two htwo he
  -- the regions are the two sides of the sheet
  suffices hface : Nat.card (LinkFace vertex next v) = 2 by
    unfold IsCompatibleAt
    rw [hface, hcard, add_comm]
  set R : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} →
      {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} → Prop :=
    fun d d' => TurnsTo vertex next (otherCorner d.1) d'.1 with hR
  have hp : ∀ d : (Fin T × Fin 3) × Bool,
      dartPoint vertex (otherCorner d) = dartPoint vertex d := by
    rintro ⟨⟨t, k⟩, _ | _⟩ <;> simp [otherCorner, dartPoint, tail, head]
  have hflag : ∀ d : (Fin T × Fin 3) × Bool, (otherCorner d).2 = !d.2 := by
    rintro ⟨s, _ | _⟩ <;> rfl
  have hmem : ∀ d : (Fin T × Fin 3) × Bool, dartPoint vertex d = v → v ∈ edge vertex d.1 := by
    rintro ⟨s, _ | _⟩ rfl <;> simp [edge, dartPoint]
  -- a turn changes the direction of the side
  have hturn : ∀ d d' : (Fin T × Fin 3) × Bool, dartPoint vertex d = v →
      (TurnsTo vertex next d d' ↔ dartPoint vertex d' = v ∧
        edge vertex d'.1 = edge vertex d.1 ∧ d'.2 = !d.2) := by
    intro d d' hd
    obtain ⟨s', hne, he, ht, hh, hall⟩ := hacross d.1 (hmem d hd)
    have h2 : (sidesAlong vertex d.1).card = 2 := by
      obtain ⟨x, hx, hx', -⟩ := hreg d.1 (hmem d hd)
      rw [hx, Finset.card_pair hx']
    have hnbnd : ¬ IsBinding vertex d.1 := by unfold IsBinding; omega
    have hnbd : ¬ IsBoundary vertex d.1 := by unfold IsBoundary; omega
    have hsv : tail vertex d.1 ≠ head vertex d.1 := fun e => absurd (hinj d.1.1 e) (by omega)
    constructor
    · rintro ⟨h1, h2, -, h4⟩
      refine ⟨h1.trans hd, h2, ?_⟩
      have hx := (hall d'.1 h2).resolve_left ((h4 hnbnd).resolve_right hnbd)
      obtain ⟨x, b⟩ := d'
      obtain ⟨y, c⟩ := d
      simp only at hx
      subst hx
      cases b <;> cases c <;> simp only [dartPoint, if_true, Bool.false_eq_true, if_false] at h1 hd <;>
        first
          | rfl
          | exact absurd (h1.symm.trans hh).symm hsv
          | exact absurd (h1.symm.trans ht) hsv
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1.trans hd.symm, h2, fun e => absurd e hnbnd, fun _ => Or.inl fun e => ?_⟩
      obtain ⟨x, b⟩ := d'
      obtain ⟨y, c⟩ := d
      simp only at e h3
      subst e
      cases c <;> simp only [h3, dartPoint, Bool.not_true, Bool.not_false, if_true,
        Bool.false_eq_true, if_false] at h1 hd
      · exact hsv (h1.trans hd.symm)
      · exact hsv (hd.trans h1.symm)
  have hinv : ∀ a b, R a b → a.1.2 = b.1.2 := fun a b h => by
    rw [((hturn _ b.1 ((hp _).trans a.2)).1 h).2.2, hflag, Bool.not_not]
  -- the dart of a direction in a triangle
  have hdart : ∀ (t : Fin T) (b : Bool), v ∈ Set.range (vertex t) →
      ∃! d : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v}, d.1.1.1 = t ∧ d.1.2 = b := by
    rintro t b ⟨k, hk⟩
    refine ⟨⟨((t, cond b k (k - 1)), b), by cases b <;> simp [dartPoint, tail, head, hk]⟩,
      ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨⟨t', k'⟩, b'⟩, hd⟩ ⟨rfl : t' = t, rfl : b' = b⟩
    cases b' <;> simp [dartPoint, tail, head] at hd
    · have := hinj t' (hd.trans hk.symm)
      exact Subtype.ext (Prod.ext (Prod.ext rfl (by simp; omega)) rfl)
    · have := hinj t' (hd.trans hk.symm)
      exact Subtype.ext (Prod.ext (Prod.ext rfl this) rfl)
  -- triangles that share a neighbour have the same regions
  have hstep : ∀ a b : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v},
      a.1.2 = b.1.2 → ∀ w ∈ neighbours vertex v, w ∈ Set.range (vertex a.1.1.1) →
        w ∈ Set.range (vertex b.1.1.1) → Quot.mk R a = Quot.mk R b := by
    intro a b hab w hw ha hb
    have hwv : v ≠ w := fun e => by
      obtain ⟨x, hx⟩ := hw
      subst e
      rcases Sym2.eq_iff.1 hx with ⟨p, q⟩ | ⟨p, q⟩ <;>
        exact absurd (hinj x.1 (p.trans q.symm)) (by omega)
    have hva : v ∈ Set.range (vertex a.1.1.1) := by
      obtain ⟨⟨⟨t, k⟩, _ | _⟩, rfl⟩ := a <;> simp [dartPoint, tail, head]
    have hvb : v ∈ Set.range (vertex b.1.1.1) := by
      obtain ⟨⟨⟨t, k⟩, _ | _⟩, rfl⟩ := b <;> simp [dartPoint, tail, head]
    obtain ⟨x, hxt, hxv, hxe⟩ := exists_dart hva ha hwv
    obtain ⟨y, hyt, hyv, hye⟩ := exists_dart hvb hb hwv
    rcases eq_or_ne a.1.1.1 b.1.1.1 with ht | ht
    · obtain ⟨d, -, hu⟩ := hdart a.1.1.1 a.1.2 hva
      exact congrArg _ ((hu a ⟨rfl, rfl⟩).trans (hu b ⟨ht.symm, hab.symm⟩).symm)
    have hside : x.1 ≠ y.1 := fun e => ht (by rw [← hxt, ← hyt, e])
    have hflip : y.2 = !x.2 := by
      refine ((hturn x y hxv).1 ⟨hyv.trans hxv.symm, hye.trans hxe.symm, fun hb3 => ?_,
        fun _ => Or.inl hside.symm⟩).2.2
      obtain ⟨z, hz, hz', -⟩ := hreg x.1 (hmem x hxv)
      rw [IsBinding, hz, Finset.card_pair hz'] at hb3
      omega
    -- the dart of a triangle with a given direction
    have huniq : ∀ c : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v},
        ∀ d, dartPoint vertex d = v → d.1.1 = c.1.1.1 → d.2 = c.1.2 → d = c.1 := by
      intro c d hd h1 h2
      obtain ⟨e, -, hu⟩ := hdart c.1.1.1 c.1.2 (by
        obtain ⟨⟨⟨t, k⟩, _ | _⟩, rfl⟩ := c <;> simp [dartPoint, tail, head])
      exact congrArg Subtype.val ((hu ⟨d, hd⟩ ⟨h1, h2⟩).trans (hu c ⟨rfl, rfl⟩).symm)
    by_cases hxf : x.2 = a.1.2
    · -- from the second triangle to the first
      have e1 : x = a.1 := huniq a x hxv hxt hxf
      have e2 : otherCorner b.1 = y := by
        obtain ⟨c, -, hu⟩ := hdart b.1.1.1 y.2 hvb
        refine congrArg Subtype.val ((hu ⟨_, (hp b.1).trans b.2⟩ ⟨?_, ?_⟩).trans
          (hu ⟨y, hyv⟩ ⟨hyt, rfl⟩).symm)
        · obtain ⟨⟨⟨t, k⟩, _ | _⟩, _⟩ := b <;> rfl
        · rw [hflag, hflip, hxf, hab]
      refine (Quot.sound (r := R) ?_).symm
      show TurnsTo vertex next (otherCorner b.1) a.1
      rw [e2, hturn y _ hyv, ← e1]
      exact ⟨hxv, hxe.trans hye.symm, by rw [hflip, Bool.not_not]⟩
    · have hxf' : x.2 = !a.1.2 := by revert hxf; cases x.2 <;> cases a.1.2 <;> simp
      have e1 : y = b.1 := huniq b y hyv hyt (by rw [hflip, hxf', Bool.not_not, hab])
      have e2 : otherCorner a.1 = x := by
        obtain ⟨c, -, hu⟩ := hdart a.1.1.1 x.2 hva
        refine congrArg Subtype.val ((hu ⟨_, (hp a.1).trans a.2⟩ ⟨?_, ?_⟩).trans
          (hu ⟨x, hxv⟩ ⟨hxt, rfl⟩).symm)
        · obtain ⟨⟨⟨t, k⟩, _ | _⟩, _⟩ := a <;> rfl
        · rw [hflag, hxf']
      refine Quot.sound (r := R) ?_
      show TurnsTo vertex next (otherCorner a.1) b.1
      rw [e2, hturn x _ hxv, ← e1]
      exact ⟨hyv, hye.trans hxe.symm, hflip⟩
  have hsame : ∀ a b : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v},
      a.1.2 = b.1.2 → Quot.mk R a = Quot.mk R b := by
    -- move along the link
    have walk : ∀ {w w'}, (linkGraph vertex v).Walk w w' →
        ∀ a b : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v}, a.1.2 = b.1.2 →
          (w : α) ∈ Set.range (vertex a.1.1.1) → (w' : α) ∈ Set.range (vertex b.1.1.1) →
            Quot.mk R a = Quot.mk R b := by
      intro w w' p
      induction p with
      | nil => exact fun a b hab ha hb => hstep a b hab _ (Subtype.prop _) ha hb
      | @cons x y z hxy p ih =>
        intro a b hab ha hb
        obtain ⟨t, hv, hx, hy⟩ := hxy.2
        obtain ⟨c, ⟨hct, hcf⟩, -⟩ := hdart t a.1.2 hv
        refine (hstep a c hcf.symm x x.2 ha (by rw [hct]; exact hx)).trans
          (ih c b (hcf.trans hab) (by rw [hct]; exact hy) hb)
    have hsome : ∀ a : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v},
        ∃ w : neighbours vertex v, (w : α) ∈ Set.range (vertex a.1.1.1) := by
      rintro ⟨⟨⟨t, k⟩, _ | _⟩, hd⟩
      · exact ⟨⟨vertex t k, (t, k), by rw [← hd]; exact Sym2.eq_swap⟩, k, rfl⟩
      · exact ⟨⟨vertex t (k + 1), (t, k), by rw [← hd]; rfl⟩, k + 1, rfl⟩
    intro a b hab
    obtain ⟨w, hw⟩ := hsome a
    obtain ⟨w', hw'⟩ := hsome b
    obtain ⟨p⟩ := hconn.preconnected w w'
    exact walk p a b hab hw hw'
  obtain ⟨w⟩ := hconn.nonempty
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hout_w w
  show Nat.card (Quot R) = 2
  rw [← Nat.card_eq_two_iff.2 ⟨true, false, by decide, by ext b; cases b <;> simp⟩]
  refine Nat.card_eq_of_bijective (Quot.lift (fun d => d.1.2) hinv) ⟨?_, fun b => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact hsame a b hab
  · obtain ⟨d, ⟨-, hd⟩, -⟩ := hdart s.1 b ⟨s.2, hs⟩
    exact ⟨Quot.mk R d, hd⟩

end GlFoam.Triangulation
