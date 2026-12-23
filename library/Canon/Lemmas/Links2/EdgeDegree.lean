import Canon.Published2.EdgeDegree
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Counting the faces that a gluing of tetrahedra identifies

Two faces of the tetrahedra of a gluing have the same image in the glued space exactly when a chain
of face pairings carries one to the other. So the degree of an edge is the number of steps after
which the walk around it returns.

* `Published2.EdgeDegree.simplex_eq_simplex_iff`: the faces with the same image.
* `Published2.EdgeDegree.degree_eq_minimalPeriod`: the degree of an edge is the period of the walk.
-/

noncomputable section

namespace Published2.EdgeDegree

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The face `x.2` of the tetrahedron `x.1` lies in a face that the gluing pairs with another one,
and `y` is the face to which the pairing carries it. -/
def FaceGlued (x y : τ × Finset (Fin 4)) : Prop :=
  ∃ a ∉ x.2, (g.partner (x.1, a)).1 = y.1 ∧ y.2 = x.2.map (g.vertexMap (x.1, a)).toEmbedding

variable {g}

/-- Being paired is symmetric. -/
theorem FaceGlued.symm {x y : τ × Finset (Fin 4)} (h : FaceGlued g x y) : FaceGlued g y x := by
  obtain ⟨a, ha, h1, h2⟩ := h
  have hp : (y.1, g.vertexMap (x.1, a) a) = g.partner (x.1, a) :=
    Prod.ext h1.symm (g.vertexMap_self (x.1, a))
  refine ⟨g.vertexMap (x.1, a) a, ?_, ?_, ?_⟩
  · rw [h2]
    simpa using ha
  · rw [hp, g.partner_partner]
  · rw [hp, g.vertexMap_partner, h2]
    ext b
    simp [Equiv.Perm.inv_def]

/-- A face that is carried to another one has the same image in the glued space. -/
theorem FaceGlued.simplex_subset {x y : τ × Finset (Fin 4)} (h : FaceGlued g x y) :
    simplex g x.1 x.2 ⊆ simplex g y.1 y.2 := by
  obtain ⟨a, ha, h1, h2⟩ := h
  rintro _ ⟨p, hp, rfl⟩
  let q : stdSimplex ℝ (Fin 4) := ⟨fun c => p ((g.vertexMap (x.1, a)).symm c),
    fun c => p.2.1 _, (Equiv.sum_comp (g.vertexMap (x.1, a)).symm fun c => (p : Fin 4 → ℝ) c).trans
      p.2.2⟩
  refine ⟨q, fun c hc => hp _ fun hc' => hc ?_, ?_⟩
  · rw [h2]
    exact Finset.mem_map.2 ⟨_, hc', Equiv.apply_symm_apply _ c⟩
  · refine (Quot.sound ⟨a, hp a ha, h1, fun c => ?_⟩).symm
    exact congrArg (fun b => (p : Fin 4 → ℝ) b) (Equiv.symm_apply_apply _ c)

/-- Faces that a chain of pairings connects have the same image in the glued space. -/
theorem simplex_eq_of_eqvGen {x y : τ × Finset (Fin 4)}
    (h : Relation.EqvGen (FaceGlued g) x y) : simplex g x.1 x.2 = simplex g y.1 y.2 := by
  induction h with
  | rel x y h => exact h.simplex_subset.antisymm h.symm.simplex_subset
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Faces that a chain of pairings connects have the same number of vertices. -/
theorem card_eq_of_eqvGen {x y : τ × Finset (Fin 4)}
    (h : Relation.EqvGen (FaceGlued g) x y) : x.2.card = y.2.card := by
  induction h with
  | rel x y h =>
    obtain ⟨a, -, -, h2⟩ := h
    rw [h2, Finset.card_map]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The vertices of the smallest face that contains a point. -/
def support (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : τ × Finset (Fin 4) :=
  (p.1, Finset.univ.filter fun a => (p.2 : Fin 4 → ℝ) a ≠ 0)

/-- The smallest faces that contain two identified points are connected by a chain of pairings. -/
theorem eqvGen_support {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen g.Glued p q) : Relation.EqvGen (FaceGlued g) (support p) (support q) := by
  induction h with
  | rel p q h =>
    obtain ⟨a, ha, h1, h2⟩ := h
    refine .rel _ _ ⟨a, by simpa [support] using ha, h1, ?_⟩
    ext c
    have hc := h2 ((g.vertexMap (p.1, a)).symm c)
    rw [Equiv.apply_symm_apply] at hc
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [hc]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Every face has a point in its interior. -/
theorem exists_support_eq (t : τ) {s : Finset (Fin 4)} (hs : s.Nonempty) :
    ∃ p : stdSimplex ℝ (Fin 4), support ⟨t, p⟩ = (t, s) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  refine ⟨⟨fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0, fun a => ?_, ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard]
  · refine Prod.ext rfl (Finset.ext fun a => ?_)
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a ∈ s
    · exact iff_of_true (by
        show (if a ∈ s then (s.card : ℝ)⁻¹ else 0) ≠ 0
        rw [if_pos ha]
        exact inv_ne_zero hcard) ha
    · exact iff_of_false (by
        show ¬(if a ∈ s then (s.card : ℝ)⁻¹ else 0) ≠ 0
        rw [if_neg ha]
        exact not_not.2 rfl) ha

private theorem exists_eqvGen_subset {x y : τ × Finset (Fin 4)} (hx : x.2.Nonempty)
    (h : simplex g x.1 x.2 ⊆ simplex g y.1 y.2) :
    ∃ s ⊆ y.2, Relation.EqvGen (FaceGlued g) x (y.1, s) := by
  obtain ⟨p, hp⟩ := exists_support_eq x.1 hx
  have hmem : Quot.mk g.Glued ⟨x.1, p⟩ ∈ simplex g x.1 x.2 := by
    refine ⟨p, fun a ha => ?_, rfl⟩
    by_contra hne
    refine ha ?_
    rw [← congrArg Prod.snd hp]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, hne⟩
  obtain ⟨q, hq, hpq⟩ := h hmem
  refine ⟨(support ⟨y.1, q⟩).2, fun a ha => ?_, ?_⟩
  · by_contra hne
    exact (Finset.mem_filter.1 ha).2 (hq a hne)
  · have h1 := eqvGen_support (Quot.eqvGen_exact hpq.symm)
    rw [hp] at h1
    exact h1

/-- Two faces of the tetrahedra have the same image in the glued space exactly when a chain of face
pairings carries one to the other. -/
theorem simplex_eq_simplex_iff {x y : τ × Finset (Fin 4)} (hx : x.2.Nonempty) (hy : y.2.Nonempty) :
    simplex g x.1 x.2 = simplex g y.1 y.2 ↔ Relation.EqvGen (FaceGlued g) x y := by
  refine ⟨fun h => ?_, simplex_eq_of_eqvGen⟩
  obtain ⟨s, hs, hxs⟩ := exists_eqvGen_subset hx h.subset
  obtain ⟨s', hs', hys⟩ := exists_eqvGen_subset hy h.symm.subset
  have hcard : y.2.card ≤ s.card := by
    rw [card_eq_of_eqvGen hys, ← card_eq_of_eqvGen hxs]
    exact Finset.card_le_card hs'
  rw [Finset.eq_of_subset_of_card_le hs hcard] at hxs
  exact hxs

/-- The edge around which a place lies: the intersection of its two faces. -/
def Corner.edge (x : Corner τ) : τ × Finset (Fin 4) :=
  (x.1.1, {x.1.2.1, x.1.2.2}ᶜ)

/-- The same place in the walk around the edge in the other direction. -/
def Corner.flip (x : Corner τ) : Corner τ :=
  ⟨(x.1.1, x.1.2.2, x.1.2.1), x.2.symm⟩

/-- Reversing the direction twice changes nothing. -/
theorem Corner.flip_flip (x : Corner τ) : x.flip.flip = x := rfl

/-- The two directions around an edge are different. -/
theorem Corner.flip_ne (x : Corner τ) : x.flip ≠ x := fun h =>
  x.2 (congrArg (fun y : Corner τ => y.1.2.1) h).symm

/-- Two places belong to one edge of one tetrahedron exactly when they agree up to the direction. -/
theorem Corner.edge_eq_edge_iff {x y : Corner τ} : x.edge = y.edge ↔ y = x ∨ y = x.flip := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := x
  obtain ⟨⟨t', a', b'⟩, hab'⟩ := y
  simp only [Corner.edge, Corner.flip, Prod.mk.injEq, compl_inj_iff]
  constructor
  · rintro ⟨rfl, h⟩
    have ha : a' ∈ ({a, b} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self _ _
    have hb : b' ∈ ({a, b} : Finset (Fin 4)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only at hab'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab'
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hab'
  · rintro (h | h)
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
      exact ⟨rfl, Finset.pair_comm _ _⟩

/-- Every edge of a tetrahedron has a place. -/
theorem Corner.exists_edge_eq (t : τ) {s : Finset (Fin 4)} (hs : s.card = 2) :
    ∃ x : Corner τ, x.edge = (t, s) := by
  have hc : sᶜ.card = 2 := by
    rw [Finset.card_compl, hs, Fintype.card_fin]
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 hc
  exact ⟨⟨(t, a, b), hab⟩, Prod.ext rfl ((congrArg _ h.symm).trans (compl_compl s))⟩

variable (g) in
/-- A step after the reversed step leads back. -/
theorem next_flip_next (x : Corner τ) : next g (next g x).flip = x.flip := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := x
  have hp : ((g.partner (t, b)).1, g.vertexMap (t, b) b) = g.partner (t, b) :=
    Prod.ext rfl (g.vertexMap_self (t, b))
  refine Subtype.ext ?_
  simp only [next, Corner.flip, hp, g.partner_partner, g.vertexMap_partner]
  simp

variable (g) in
/-- The walk around the edges as a permutation of the places. -/
def nextEquiv : Equiv.Perm (Corner τ) where
  toFun := next g
  invFun x := (next g x.flip).flip
  left_inv x := congrArg Corner.flip (next_flip_next g x)
  right_inv x := next_flip_next g x.flip

private theorem flip_zpow (k : ℤ) (x : Corner τ) :
    ((nextEquiv g ^ k) x).flip = (nextEquiv g ^ (-k)) x.flip := by
  have h1 (x : Corner τ) : (nextEquiv g x).flip = (nextEquiv g)⁻¹ x.flip :=
    Equiv.Perm.eq_inv_iff_eq.2 (next_flip_next g x)
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1, neg_add, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
  | pred i ih =>
    have h2 : ((nextEquiv g)⁻¹ x).flip = nextEquiv g x.flip := rfl
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h2, neg_sub, sub_neg_eq_add, neg_neg, add_comm,
      zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- A walk around an edge never comes back to a place in the other direction. -/
theorem zpow_ne_flip (k : ℤ) (x : Corner τ) : (nextEquiv g ^ k) x ≠ x.flip := by
  intro h
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · refine Corner.flip_ne ((nextEquiv g ^ m) x) ?_
    rw [flip_zpow, ← h, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  · have h1 : ((nextEquiv g ^ m) x).flip = nextEquiv g ((nextEquiv g ^ m) x) := by
      rw [flip_zpow, ← h, ← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply,
        ← zpow_one_add]
      congr 2
      ring
    generalize (nextEquiv g ^ m) x = y at h1
    have h2 : ((g.partner (y.1.1, y.1.2.2)).1, g.vertexMap (y.1.1, y.1.2.2) y.1.2.2) =
        (y.1.1, y.1.2.2) := congrArg (fun z : Corner τ => (z.1.1, z.1.2.1)) h1.symm
    rw [g.vertexMap_self (y.1.1, y.1.2.2)] at h2
    exact g.partner_ne (y.1.1, y.1.2.2) h2

variable (g) in
/-- The edge of the next place is the one to which the pairing of the second face carries the
edge. -/
theorem edge_next (x : Corner τ) : (next g x).edge =
    ((g.partner (x.1.1, x.1.2.2)).1,
      x.edge.2.map (g.vertexMap (x.1.1, x.1.2.2)).toEmbedding) := by
  refine Prod.ext rfl (Finset.ext fun c => ?_)
  simp [Corner.edge, next, Equiv.symm_apply_eq, and_comm]

/-- A face pairing carries the edge of a place to the edge of the next place. -/
theorem faceGlued_next (x : Corner τ) : FaceGlued g x.edge (next g x).edge := by
  refine ⟨x.1.2.2, fun h => ?_, ?_, ?_⟩
  · exact Finset.mem_compl.1 h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [edge_next]
    rfl
  · rw [edge_next]
    rfl

private theorem eqvGen_zpow (k : ℤ) (x : Corner τ) :
    Relation.EqvGen (FaceGlued g) x.edge ((nextEquiv g ^ k) x).edge := by
  induction k using Int.induction_on with
  | zero => exact .refl _
  | succ i ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact ih.trans _ _ _ (.rel _ _ (faceGlued_next _))
  | pred i ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    refine ih.trans _ _ _ (.symm _ _ (.rel _ _ ?_))
    have h := faceGlued_next (g := g) ((nextEquiv g)⁻¹ ((nextEquiv g ^ (-(i : ℤ))) x))
    have h2 : next g ((nextEquiv g)⁻¹ ((nextEquiv g ^ (-(i : ℤ))) x)) =
        (nextEquiv g ^ (-(i : ℤ))) x := (nextEquiv g).apply_symm_apply _
    rw [h2] at h
    exact h

/-- Being at the same edge, up to the direction. -/
private def SameEdge (g : TetrahedralGluing τ) (x y : Corner τ) : Prop :=
  ∃ k : ℤ, (nextEquiv g ^ k) x = y ∨ (nextEquiv g ^ k) x = y.flip

private theorem SameEdge.symm {x y : Corner τ} (h : SameEdge g x y) : SameEdge g y x := by
  obtain ⟨k, h | h⟩ := h
  · refine ⟨-k, .inl ?_⟩
    rw [← h, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · refine ⟨k, .inr ?_⟩
    have h1 := congrArg Corner.flip h
    rw [flip_zpow, Corner.flip_flip] at h1
    rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]

private theorem SameEdge.trans {x y z : Corner τ} (h : SameEdge g x y) (h' : SameEdge g y z) :
    SameEdge g x z := by
  obtain ⟨k, rfl | h⟩ := h
  · obtain ⟨l, h' | h'⟩ := h'
    · exact ⟨l + k, .inl (by rw [zpow_add, Equiv.Perm.mul_apply, h'])⟩
    · exact ⟨l + k, .inr (by rw [zpow_add, Equiv.Perm.mul_apply, h'])⟩
  · obtain ⟨l, h' | h'⟩ := h'
    · refine ⟨-l + k, .inr ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, h, ← h', flip_zpow]
    · refine ⟨-l + k, .inl ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, h, ← flip_zpow, h', Corner.flip_flip]

private theorem sameEdge_of_faceGlued {x y : Corner τ} (h : FaceGlued g x.edge y.edge) :
    SameEdge g x y := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have hc' : c ∈ ({x.1.2.1, x.1.2.2} : Finset (Fin 4)) := by
    by_contra hne
    exact hc (Finset.mem_compl.2 hne)
  rcases Finset.mem_insert.1 hc' with rfl | hc'
  · have h3 : (next g x.flip).edge = y.edge := by
      rw [edge_next]
      refine Prod.ext h1 (h2.trans ?_).symm
      congr 1
      exact congrArg Prod.snd (Corner.edge_eq_edge_iff.2 (.inr rfl))
    have h4 : next g x.flip = ((nextEquiv g ^ (-1 : ℤ)) x).flip := by
      rw [flip_zpow, neg_neg, zpow_one]
      rfl
    rcases Corner.edge_eq_edge_iff.1 h3 with h5 | h5
    · exact ⟨-1, .inr (by rw [h5, h4, Corner.flip_flip])⟩
    · exact ⟨-1, .inl (by rw [h5, h4, Corner.flip_flip])⟩
  · obtain rfl := Finset.mem_singleton.1 hc'
    have h3 : (next g x).edge = y.edge := by
      rw [edge_next]
      exact Prod.ext h1 h2.symm
    rcases Corner.edge_eq_edge_iff.1 h3 with h5 | h5
    · exact ⟨1, .inl (by rw [h5, zpow_one]; rfl)⟩
    · exact ⟨1, .inr (by rw [h5, zpow_one, Corner.flip_flip]; rfl)⟩

private theorem sameEdge_of_eqvGen {e e' : τ × Finset (Fin 4)}
    (h : Relation.EqvGen (FaceGlued g) e e') :
    ∀ x y : Corner τ, x.edge = e → y.edge = e' → SameEdge g x y := by
  induction h with
  | rel e e' h =>
    rintro x y rfl rfl
    exact sameEdge_of_faceGlued h
  | refl e =>
    rintro x y rfl hy
    rcases Corner.edge_eq_edge_iff.1 hy with rfl | rfl
    · exact ⟨0, .inl rfl⟩
    · exact ⟨0, .inr rfl⟩
  | symm _ _ _ ih => exact fun x y hx hy => (ih y x hy hx).symm
  | trans e e' e'' h h' ih ih' =>
    rintro x z rfl rfl
    have hcard : e'.2.card = 2 := by
      rw [← card_eq_of_eqvGen h, Corner.edge, Finset.card_compl, Finset.card_pair x.2,
        Fintype.card_fin]
    obtain ⟨y, hy⟩ := Corner.exists_edge_eq e'.1 hcard
    exact (ih x y rfl hy).trans (ih' y z hy rfl)

/-- The number of edges of the tetrahedra that are glued to one edge is the number of steps after
which the walk around it returns; both are `0` if the walk never returns. -/
theorem degree_eq_minimalPeriod (x : Corner τ) :
    degree g (simplex g x.edge.1 x.edge.2) = Function.minimalPeriod (next g) x := by
  have hne (y : Corner τ) : y.edge.2.Nonempty := by
    rw [← Finset.card_pos, Corner.edge, Finset.card_compl, Finset.card_pair y.2, Fintype.card_fin]
    exact Nat.zero_lt_two
  have horbit (y : MulAction.orbit (Subgroup.zpowers (nextEquiv g)) x) :
      ∃ k : ℤ, (nextEquiv g ^ k) x = y := by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := y.2
    exact ⟨k, hk⟩
  rw [show Function.minimalPeriod (next g) x =
      Nat.card (MulAction.orbit (Subgroup.zpowers (nextEquiv g)) x) from
    ((Nat.card_congr (MulAction.orbitZPowersEquiv (nextEquiv g) x)).trans
      (Nat.card_zmod _)).symm]
  have hsimplex (y : MulAction.orbit (Subgroup.zpowers (nextEquiv g)) x) :
      simplex g y.1.edge.1 y.1.edge.2 = simplex g x.edge.1 x.edge.2 := by
    obtain ⟨k, hk⟩ := horbit y
    rw [← hk]
    exact (simplex_eq_of_eqvGen (eqvGen_zpow k x)).symm
  refine (Nat.card_congr (Equiv.ofBijective (fun y => ⟨y.1.edge, hne y.1, hsimplex y⟩)
    ⟨?_, ?_⟩)).symm
  · intro y z h
    obtain ⟨k, hk⟩ := horbit y
    obtain ⟨l, hl⟩ := horbit z
    rcases Corner.edge_eq_edge_iff.1 (congrArg Subtype.val h) with h1 | h1
    · exact Subtype.ext h1.symm
    · refine absurd ?_ (zpow_ne_flip (g := g) (l - k) y.1)
      rw [← h1, ← hl, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
  · rintro ⟨f, hf, h⟩
    have h1 := (simplex_eq_simplex_iff hf (hne x)).1 h
    have hcard : f.2.card = 2 := by
      rw [card_eq_of_eqvGen h1, Corner.edge, Finset.card_compl, Finset.card_pair x.2,
        Fintype.card_fin]
    obtain ⟨y, hy⟩ := Corner.exists_edge_eq f.1 hcard
    obtain ⟨k, hk⟩ := sameEdge_of_eqvGen (.symm _ _ h1) x y rfl hy
    refine ⟨⟨(nextEquiv g ^ k) x, ⟨⟨nextEquiv g ^ k, k, rfl⟩, rfl⟩⟩, Subtype.ext ?_⟩
    rcases hk with hk | hk
    · exact (congrArg Corner.edge hk).trans hy
    · exact (congrArg Corner.edge hk).trans ((Corner.edge_eq_edge_iff.2 (.inr rfl)).trans hy)

end Published2.EdgeDegree
