/-
Closed edge weights of order two on a one-cusped triangulation.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.PathValues
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps
import Canon.Lemmas.SpineCalculus.Flattening.Parity
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# Closed edge weights of order two

Let the weights of the edges have order at most two and add up to zero around every face.  In each
tetrahedron they are sums of values at the two ends, and these values change by one number across
each face.  One end chosen on every edge makes of them a potential, hence a path cocycle, which is
zero on the cusp loops.  If every cocycle that is zero on some cusp loop is a coboundary, the values
can be made to agree across all faces; then they are one constant, as there is one cusp, and the
weights vanish.

## Main results

* `FurtherTheory.CriticalSolutions.eq_zero_of_closed`: the weights vanish.
-/

noncomputable section

open Finset Equiv SpineCalculus TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.GluedTetrahedra.PotentialHolonomy
open scoped unitInterval

namespace FurtherTheory.CriticalSolutions

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {A : Type*} [AddCommGroup A]

/-- The path cocycle of a potential. -/
def ofPotential {B : T.Face → Multiplicative A} {D : Point T → Multiplicative A}
    (hD : IsPotential B D) : PathCocycle M A where
  toFun γ := (transport hD (Path.Homotopic.Quotient.mk γ)).toAdd
  homotopic h := by rw [Path.Homotopic.Quotient.eq.2 h]
  trans γ γ' := by rw [Path.Homotopic.Quotient.mk_trans, transport_trans, toAdd_mul]

/-- Inside a tetrahedron the cocycle of a potential is the difference of its values. -/
theorem ofPotential_comap {B : T.Face → Multiplicative A} {D : Point T → Multiplicative A}
    (hD : IsPotential B D) {t : T.Tet} {x y : TuraevViro.truncatedTetrahedron (T.ideal t)}
    (δ : Path x y) :
    ((ofPotential hD).comap (EdgeLoops.inclusion t)).toFun δ =
      (D ⟨t, x⟩).toAdd - (D ⟨t, y⟩).toAdd := by
  have h := transport_of_lift hD (δ.map (EdgeLoops.inclusion t).continuous) (fun s => ⟨t, δ s⟩)
    (continuous_sigmaMk.comp δ.continuous) fun s => rfl
  refine (congrArg Multiplicative.toAdd h).trans ?_
  simp [sub_eq_add_neg]

/-- The number of pairs from a set, one from each two that differ by the order, is odd for two or
three elements. -/
theorem two_dvd_card_pairs_sub {r : Fin 4 → Fin 4 → Prop} [DecidableRel r]
    (hr : ∀ x y, x ≠ y → (r x y ↔ ¬ r y x)) (hr' : ∀ x, ¬ r x x) {S : Finset (Fin 4)}
    (h2 : 2 ≤ S.card) (h3 : S.card ≤ 3) :
    (2 : ℤ) ∣ (∑ x ∈ S, ∑ y ∈ S, if r x y then (1 : ℤ) else 0) - 1 := by
  have h : (∑ x ∈ S, ∑ y ∈ S, if r x y then (1 : ℤ) else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if r x y then (1 : ℤ) else 0) = S.card * S.card - S.card := by
    conv_lhs => enter [2]; rw [sum_comm]
    simp only [← sum_add_distrib]
    have : ∀ x ∈ S, ∑ y ∈ S, ((if r x y then (1 : ℤ) else 0) + if r y x then 1 else 0) =
        S.card - 1 := fun x hx => by
      rw [← sum_erase_add _ _ hx, if_neg (hr' x), sum_congr rfl (g := fun _ => (1 : ℤ))]
      · simp [card_erase_of_mem hx, Nat.cast_sub (show 1 ≤ S.card by omega)]
      · intro y hy
        have := hr x y (ne_of_mem_erase hy).symm
        by_cases h : r y x <;> simp [this, h]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  obtain h' | h' : S.card = 2 ∨ S.card = 3 := by omega
  all_goals
    rw [h'] at h
    push_cast at h
    omega

/-- The values at the vertices of a tetrahedron of closed edge weights, from the first vertex. -/
def vertexValue (h : T.Edge → A) (t : T.Tet) (x : Fin 4) : A :=
  if x = 0 then 0 else h (T.joinEdge t 0 x)

/-- A closed edge weight of order two is the sum of the values at its ends. -/
theorem vertexValue_add {h : T.Edge → A} (h2 : ∀ e, (2 : ℕ) • h e = 0)
    (hside : ∀ t b, sideSum (fun t x y => h (T.joinEdge t x y)) t b = 0) (t : T.Tet) {x y : Fin 4}
    (hxy : x ≠ y) : vertexValue h t x + vertexValue h t y = h (T.joinEdge t x y) := by
  have hj : ∀ t x y, h (T.joinEdge t x y) = h (T.joinEdge t y x) := fun t x y => by
    simp only [joinEdge, TetEdge.join_comm x y]
  simp only [vertexValue]
  split_ifs with hx hy hy
  · exact absurd (hx.trans hy.symm) hxy
  · rw [hx, zero_add]
  · rw [hy, add_zero, hj]
  · obtain ⟨b, h0b, hxb, hyb⟩ := (by decide : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ b, 0 ≠ b ∧ x ≠ b ∧ y ≠ b) x y hx hy hxy
    have h0 := hside t b
    rw [sideSum_eq hj t (Ne.symm hx) (Ne.symm hy) h0b hxy hxb hyb] at h0
    have h3 := h2 (T.joinEdge t x y)
    rw [two_nsmul] at h3
    linear_combination (norm := abel) h0 - h3

/-- The values at the vertices of a face change across it by one number. -/
theorem exists_vertexValue_glue {h : T.Edge → A} (h2 : ∀ e, (2 : ℕ) • h e = 0)
    (hside : ∀ t b, sideSum (fun t x y => h (T.joinEdge t x y)) t b = 0) :
    ∃ s : T.Face → A, (∀ f, (2 : ℕ) • s f = 0) ∧ ∀ f x, x ≠ (T.side (f, false)).2 →
      vertexValue h (T.side (f, true)).1 (T.perm f x) =
        vertexValue h (T.side (f, false)).1 x + s f := by
  have hv : ∀ t x, (2 : ℕ) • vertexValue h t x = 0 := fun t x => by
    rw [vertexValue]
    split_ifs
    · exact smul_zero _
    · exact h2 _
  choose u hu using fun f => (by decide : ∀ b : Fin 4, ∃ u, u ≠ b) (T.side (f, false)).2
  refine ⟨fun f => vertexValue h (T.side (f, true)).1 (T.perm f (u f)) -
    vertexValue h (T.side (f, false)).1 (u f), fun f => by rw [nsmul_sub, hv, hv, sub_self],
    fun f x hx => ?_⟩
  beta_reduce
  rcases eq_or_ne x (u f) with rfl | hne
  · abel
  · have e1 := vertexValue_add h2 hside (T.side (f, false)).1 hne
    have e2 := vertexValue_add h2 hside (T.side (f, true)).1 ((T.perm f).injective.ne hne)
    rw [T.joinEdge_glue f hne hx (hu f), ← e1] at e2
    have e3 := hv (T.side (f, true)).1 (T.perm f (u f))
    have e4 := hv (T.side (f, false)).1 (u f)
    rw [two_nsmul] at e3 e4
    linear_combination (norm := abel) e2 - e3 + e4

/-- The end of an edge at `x` comes before that at `y` in a fixed order of all ends of edges. -/
def EndBefore (t : T.Tet) (x y : Fin 4) : Prop :=
  ∃ h : x ≠ y, Fintype.equivFin T.CuspVertex (T.vertexAt ⟨(t, x, y), h⟩) <
    Fintype.equivFin T.CuspVertex (T.vertexAt ⟨(t, y, x), h.symm⟩)

/-- One of the two ends of an edge comes first. -/
theorem endBefore_iff (hT : T.IsOrientedIdeal) (t : T.Tet) {x y : Fin 4} (h : x ≠ y) :
    EndBefore t x y ↔ ¬ EndBefore t y x := by
  have hne : Fintype.equivFin T.CuspVertex (T.vertexAt ⟨(t, x, y), h⟩) ≠
      Fintype.equivFin T.CuspVertex (T.vertexAt ⟨(t, y, x), h.symm⟩) := fun e =>
    CuspVertex.opposite_ne hT (T.vertexAt ⟨(t, x, y), h⟩)
      ((Fintype.equivFin T.CuspVertex).injective e).symm
  simp only [EndBefore, exists_prop_of_true h, exists_prop_of_true h.symm, not_lt]
  exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' hne⟩

/-- The order of the ends passes to glued edges. -/
theorem endBefore_glue (f : T.Face) {x y : Fin 4} (hx : x ≠ (T.side (f, false)).2)
    (hy : y ≠ (T.side (f, false)).2) : EndBefore (T.side (f, true)).1 (T.perm f x) (T.perm f y) ↔
      EndBefore (T.side (f, false)).1 x y := by
  have h : ∀ {x y : Fin 4} (h : x ≠ y), x ≠ (T.side (f, false)).2 → y ≠ (T.side (f, false)).2 →
      T.vertexAt ⟨((T.side (f, true)).1, T.perm f x, T.perm f y), (T.perm f).injective.ne h⟩ =
        T.vertexAt ⟨((T.side (f, false)).1, x, y), h⟩ := fun h hx hy =>
    (Quot.sound ⟨f, rfl, hx, hy, rfl⟩).symm
  constructor
  · rintro ⟨hne, hlt⟩
    have hxy : x ≠ y := fun e => hne (e ▸ rfl)
    exact ⟨hxy, h hxy hx hy ▸ h hxy.symm hy hx ▸ hlt⟩
  · rintro ⟨hxy, hlt⟩
    exact ⟨(T.perm f).injective.ne hxy, (h hxy hx hy).symm ▸ (h hxy.symm hy hx).symm ▸ hlt⟩

open Classical in
/-- The potential of a closed edge weight: the sum of the values at the chosen ends of the edges
whose ends are in the support of the point. -/
def edgePotential (h : T.Edge → A) (p : Point T) : A :=
  ∑ x with p.2.1 x ≠ 0, ∑ y with p.2.1 y ≠ 0, if EndBefore p.1 x y then vertexValue h p.1 x else 0

/-- Across a face the potential changes like the values at its vertices. -/
theorem edgePotential_glue (hT : T.IsOrientedIdeal) {h : T.Edge → A} {s : T.Face → A}
    (hs2 : ∀ f, (2 : ℕ) • s f = 0) (hs : ∀ f x, x ≠ (T.side (f, false)).2 →
      vertexValue h (T.side (f, true)).1 (T.perm f x) =
        vertexValue h (T.side (f, false)).1 x + s f) {f : T.Face} {p q : Point T}
    (hpq : Step f p q) : edgePotential h q = edgePotential h p + s f := by
  classical
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', y, hy⟩ := q
  obtain ⟨rfl, h0, rfl, rfl⟩ := hpq
  dsimp only at h0
  have hsum : ∀ F : Fin 4 → A, ∑ u with (x ∘ (T.perm f).symm) u ≠ 0, F u =
      ∑ u with x u ≠ 0, F (T.perm f u) := fun F =>
    (sum_equiv (T.perm f) (by simp) fun _ _ => rfl).symm
  have hne : ∀ u, x u ≠ 0 → u ≠ (T.side (f, false)).2 := fun u hu e => hu (e ▸ h0)
  simp only [edgePotential, hsum]
  have hterm : ∀ u ∈ ({u | x u ≠ 0} : Finset (Fin 4)), ∀ v ∈ ({u | x u ≠ 0} : Finset (Fin 4)),
      (if EndBefore (T.side (f, true)).1 (T.perm f u) (T.perm f v)
        then vertexValue h (T.side (f, true)).1 (T.perm f u) else 0) =
        (if EndBefore (T.side (f, false)).1 u v then vertexValue h (T.side (f, false)).1 u else 0) +
          (if EndBefore (T.side (f, false)).1 u v then (1 : ℤ) else 0) • s f := fun u hu v hv => by
    rw [mem_filter] at hu hv
    rw [if_congr (endBefore_glue f (hne u hu.2) (hne v hv.2)) rfl rfl, hs f u (hne u hu.2)]
    split_ifs <;> simp
  rw [sum_congr rfl fun u hu => sum_congr rfl (hterm u hu)]
  simp only [sum_add_distrib, ← sum_smul]
  congr 1
  refine (zsmul_congr_of_two_dvd (hs2 f) (two_dvd_card_pairs_sub
    (fun u v huv => endBefore_iff hT _ huv) (fun u hu => hu.1 rfl) ?_ ?_)).trans (one_zsmul _)
  · by_contra hcard
    obtain ⟨u, hu⟩ := card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 (not_le.1 hcard))
    have h1 : ∑ v, x v = x u := sum_eq_single u (fun v _ hv => by
      by_contra h'
      exact hv (mem_singleton.1 (hu (mem_filter.2 ⟨mem_univ _, h'⟩)))) (by simp)
    have h2 := hx.2 u (hT.1 _ _)
    rw [← h1, hx.1.2] at h2
    norm_num at h2
  · refine Nat.lt_succ_iff.1 ((card_lt_univ_of_notMem (x := (T.side (f, false)).2) ?_).trans_eq ?_)
    · simp [h0]
    · simp

/-- A point has at most one coordinate `2 / 3`. -/
theorem eq_of_eq_two_thirds {J : Fin 4 → Prop} (x : TuraevViro.truncatedTetrahedron J) {u v : Fin 4}
    (hu : x.1 u = 2 / 3) (hv : x.1 v = 2 / 3) : u = v := by
  by_contra h
  have h1 : x.1 u + x.1 v ≤ ∑ w, x.1 w :=
    (sum_pair h).ge.trans (sum_le_univ_sum_of_nonneg fun w => x.2.1.1 w)
  rw [hu, hv, x.2.1.2] at h1
  norm_num at h1

/-- **Closed edge weights of order two vanish** if every path cocycle that is zero on a simple curve
of some cusp loop is a coboundary. -/
theorem eq_zero_of_closed (hT : T.IsOneCusped) {L : T.CuspLoop} (C : L.SimpleCurve)
    (hM : ∀ ψ : PathCocycle M A, ψ.toFun C.path = 0 →
      ∃ b : M → A, ∀ {x y : M} (γ : Path x y), ψ.toFun γ = b y - b x)
    {h : T.Edge → A} (h2 : ∀ e, (2 : ℕ) • h e = 0)
    (hside : ∀ t b, sideSum (fun t x y => h (T.joinEdge t x y)) t b = 0) (e : T.Edge) :
    h e = 0 := by
  obtain ⟨s, hs2, hs⟩ := exists_vertexValue_glue h2 hside
  have hglue : ∀ {f p q}, Step f p q → edgePotential h q = edgePotential h p + s f :=
    fun hpq => edgePotential_glue hT.1 hs2 hs hpq
  have hD : IsPotential (fun f => Multiplicative.ofAdd (s f))
      fun p : Point T => Multiplicative.ofAdd (edgePotential h p) :=
    fun f p q hpq => congrArg Multiplicative.ofAdd (hglue hpq)
  have hval : ∀ (t : T.Tet) (x y : TuraevViro.truncatedTetrahedron (T.ideal t)),
      pointValue (ofPotential hD) ⟨t, y⟩ - pointValue (ofPotential hD) ⟨t, x⟩ =
        edgePotential h ⟨t, x⟩ - edgePotential h ⟨t, y⟩ := fun t x y => by
    rw [← comap_inclusion_apply _ (straight x y), ofPotential_comap, toAdd_ofAdd, toAdd_ofAdd]
  -- the cocycle is zero on the loop
  have htop : ∀ {f} {p q : Point T} {u v}, Step f p q → p.2.1 u = 2 / 3 → q.2.1 v = 2 / 3 →
      edgePotential h q - vertexValue h q.1 v = edgePotential h p - vertexValue h p.1 u := by
    intro f p q u v hpq hu hv
    have hu' : u ≠ (T.side (f, false)).2 := fun e => by
      have := hpq.2.1
      rw [← e, hu] at this
      norm_num at this
    obtain rfl : T.perm f u = v := eq_of_eq_two_thirds q.2 (by rw [hpq.2.2.2]; simpa using hu) hv
    rw [hglue hpq, hpq.1, hpq.2.2.1, hs f u hu']
    abel
  have hC : (ofPotential hD).toFun C.path = 0 := by
    rw [apply_simpleCurve]
    have hnext : ∀ i, edgePotential h (curvePoint C i 1) -
        vertexValue h (L.step i).1 ((L.step i).2 0) = edgePotential h (curvePoint C (i + 1) 0) -
          vertexValue h (L.step (i + 1)).1 ((L.step (i + 1)).2 0) := fun i => by
      have hc : ∀ i s, (curvePoint C i s).2.1 ((L.step i).2 0) = 2 / 3 := fun i s => by
        simp [curvePoint, CuspLoop.chordPoint]
      rcases step_curvePoint C i with h' | h'
      · exact (htop h' (hc _ _) (hc _ _)).symm
      · exact htop h' (hc _ _) (hc _ _)
    have hsum := Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i =>
      edgePotential h (curvePoint C i 0) - vertexValue h (L.step i).1 ((L.step i).2 0)
    simp only [Equiv.coe_addRight, ← hnext] at hsum
    refine (sum_congr rfl fun i _ => hval (L.step i).1 _ _).trans ?_
    rw [← sub_eq_zero.2 hsum.symm, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_sub_sub_cancel_right _ _ _).symm
  obtain ⟨b, hb⟩ := hM _ hC
  -- so the numbers of the faces are a coboundary
  let β (t : T.Tet) : A := edgePotential h ⟨t, EdgeLoops.middle t⟩ +
    b (EdgeLoops.inclusion t (EdgeLoops.middle t))
  have hβ : ∀ p : Point T, edgePotential h p + b (T.homeo (cls p)) = β p.1 := fun ⟨t, x⟩ => by
    have h1 := (comap_inclusion_apply (ofPotential hD) (straight (EdgeLoops.middle t) x)).trans
      (hval t _ _)
    rw [PathCocycle.comap_toFun, hb] at h1
    show edgePotential h ⟨t, x⟩ + b (EdgeLoops.inclusion t x) = edgePotential h _ + b _
    linear_combination (norm := abel) h1
  have hstep : ∀ x y : T.Tet × Fin 4, T.VertexStep x y →
      vertexValue h x.1 x.2 - β x.1 = vertexValue h y.1 y.2 - β y.1 := by
    rintro ⟨t, x⟩ _ ⟨f, rfl, hx, rfl⟩
    obtain ⟨u, hxu, hu⟩ := (by decide : ∀ x b : Fin 4, x ≠ b → ∃ u, x ≠ u ∧ u ≠ b) x _ hx
    have hp := step_edgePoint f hxu hx hu
    have h1 := hβ (edgePoint (T.side (f, false)).1 hxu)
    have h2 := hβ (edgePoint (T.side (f, true)).1 ((T.perm f).injective.ne hxu))
    rw [hglue hp, ← hp.cls_eq] at h2
    have h3 := hs f x hx
    simp only [edgePoint] at h1 h2 h3 ⊢
    linear_combination (norm := abel) h1 - h2 - h3
  obtain ⟨x, hx⟩ := hT.2.1
  have hconst : ∀ y : T.Tet × Fin 4,
      vertexValue h y.1 y.2 - β y.1 = vertexValue h x.1 x.2 - β x.1 := fun y =>
    (congrArg (Quot.lift (fun y : T.Tet × Fin 4 => vertexValue h y.1 y.2 - β y.1) hstep)
      (Quot.eqvGen_sound (hx y))).symm
  obtain ⟨t, u, v, huv, rfl⟩ := T.exists_joinEdge e
  have huv' : vertexValue h t u = vertexValue h t v :=
    sub_left_injective ((hconst (t, u)).trans (hconst (t, v)).symm)
  rw [← vertexValue_add h2 hside t huv, huv', ← two_nsmul, vertexValue]
  split_ifs
  · exact smul_zero _
  · exact h2 _

end FurtherTheory.CriticalSolutions

end
