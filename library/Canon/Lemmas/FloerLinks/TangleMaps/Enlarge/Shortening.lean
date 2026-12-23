/-
A vertex where a path of walls in the link is replaced by two triangles.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Collapse
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Corners

/-!
# Shortened links

The triangles at a vertex are kept, but for a path in the link between two of its nodes, through
points with two triangles each, which becomes a path through one new node.  The link of an
interior point stays one and compatible cyclic orders stay compatible.

## Main definitions

* `FloerLinks.LinkCorners.IsShortening`: the data of such a replacement.

## Main results

* `FloerLinks.LinkCorners.IsShortening.isInteriorLink`: the link stays interior.
* `FloerLinks.LinkCorners.IsShortening.isCompatibleAt`: the orders stay compatible.
-/

noncomputable section

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.LinkCorners

variable {α : Type} {T T' : ℕ} {vertex : Fin T → Fin 3 → α} {vertex' : Fin T' → Fin 3 → α}
  {next : Fin T × Fin 3 → Fin T × Fin 3} {next' : Fin T' × Fin 3 → Fin T' × Fin 3}
  {v a b c : α} {ta tb : Fin T'} {Ψ : Fin T' → Fin T}

/-- The neighbours of a vertex are the other points of its triangles. -/
theorem mem_neighbours_iff [DecidableEq α] (hinj : ∀ t, Function.Injective (vertex t)) {w : α} :
    w ∈ neighbours vertex v ↔
      w ≠ v ∧ ∃ t, v ∈ range (vertex t) ∧ w ∈ range (vertex t) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun e => ?_, s.1, mem_range_of_edge hs⟩
    rw [e] at hs
    rcases Sym2.eq_iff.1 hs with ⟨x, y⟩ | ⟨x, y⟩ <;>
      exact absurd (hinj s.1 (x.trans y.symm)) (by omega)
  · rintro ⟨hne, t, hv, hw⟩
    obtain ⟨k, hk⟩ := exists_side hv hw hne.symm
    exact ⟨(t, k), hk⟩

/-- There are finitely many corners at a vertex. -/
instance : Finite (Corner vertex v) :=
  Finite.of_injective (β := Fin T × Fin 3) (fun x => (x.1.1, x.2.2.1.choose)) fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext e₁
      (x.2.2.1.choose_spec.symm.trans ((congrArg₂ vertex e₁ e₂).trans y.2.2.1.choose_spec)))

/-- A triangle at a vertex has two corners there. -/
theorem card_corner (hinj : ∀ t, Function.Injective (vertex t)) :
    Nat.card (Corner vertex v) = Nat.card {t // v ∈ range (vertex t)} * 2 := by
  classical
  have hex : ∀ t : {t // v ∈ range (vertex t)}, ∃ x : Corner vertex v, x.1.1 = t.1 := by
    rintro ⟨t, k, rfl⟩
    exact ⟨⟨(t, vertex t (k + 1)), ⟨k, rfl⟩, ⟨_, rfl⟩,
      fun e => absurd (hinj t e) (by omega)⟩, rfl⟩
  choose p hp using hex
  rw [← Nat.card_eq_fintype_card.trans Fintype.card_bool, ← Nat.card_prod]
  refine (Nat.card_eq_of_bijective
    (fun z : {t // v ∈ range (vertex t)} × Bool => cond z.2 (p z.1) (flip hinj (p z.1)))
    ⟨?_, fun x => ?_⟩).symm
  · rintro ⟨t, i⟩ ⟨u, j⟩ e
    have ht : t = u := Subtype.ext (by
      have := congrArg (fun x : Corner vertex v => x.1.1) e
      cases i <;> cases j <;> simpa [flip_tri, hp] using this)
    subst ht
    cases i <;> cases j <;> first | rfl | skip
    · exact absurd (congrArg (fun x : Corner vertex v => x.1.2) e) (flip_node hinj (p t)).1
    · exact absurd (congrArg (fun x : Corner vertex v => x.1.2) e).symm (flip_node hinj (p t)).1
  · let t : {t // v ∈ range (vertex t)} := ⟨x.1.1, x.2.1⟩
    by_cases h : x.1.2 = (p t).1.2
    · exact ⟨(t, true), Subtype.ext (Prod.ext (hp t) h.symm)⟩
    · exact ⟨(t, false), (eq_flip hinj (hp t).symm h).symm⟩

variable [DecidableEq α]

variable (vertex' v a b c) in
/-- A node of the link that is kept. -/
def IsKept (x : α) : Prop :=
  x = a ∨ x = b ∨ ∃ t', v ∈ range (vertex' t') ∧ c ∉ range (vertex' t') ∧ x ∈ range (vertex' t')

/-- At `v` the second triangulation is the first with a path in the link between `a` and `b`
replaced by the path through `c`; `Ψ` sends a kept triangle to itself and the two new ones to the
first and last of the path. -/
structure IsShortening (vertex : Fin T → Fin 3 → α) (next : Fin T × Fin 3 → Fin T × Fin 3)
    (vertex' : Fin T' → Fin 3 → α) (next' : Fin T' × Fin 3 → Fin T' × Fin 3) (v a b c : α)
    (ta tb : Fin T') (Ψ : Fin T' → Fin T) : Prop where
  /-- The triangles of the first are proper. -/
  vertex_injective : ∀ t, Function.Injective (vertex t)
  /-- No two triangles of the first have the same points. -/
  triangle_injective : Function.Injective fun t => Finset.univ.image (vertex t)
  /-- The triangles of the second are proper. -/
  vertex_injective' : ∀ t, Function.Injective (vertex' t)
  /-- The two ends differ. -/
  ne_ends : a ≠ b
  /-- The new triangle at `a`. -/
  range_first : range (vertex' ta) = {v, a, c}
  /-- The new triangle at `b`. -/
  range_last : range (vertex' tb) = {v, c, b}
  /-- The new node lies in the new triangles alone. -/
  at_new : ∀ t', v ∈ range (vertex' t') → c ∈ range (vertex' t') → t' = ta ∨ t' = tb
  /-- Different triangles go to different ones. -/
  injOn : InjOn Ψ {t' | v ∈ range (vertex' t')}
  /-- A kept triangle goes to itself. -/
  range_kept : ∀ t', v ∈ range (vertex' t') → c ∉ range (vertex' t') →
    range (vertex (Ψ t')) = range (vertex' t')
  /-- The first triangle of the path. -/
  first_mem : v ∈ range (vertex (Ψ ta)) ∧ a ∈ range (vertex (Ψ ta)) ∧ b ∉ range (vertex (Ψ ta))
  /-- The last triangle of the path. -/
  last_mem : v ∈ range (vertex (Ψ tb)) ∧ b ∈ range (vertex (Ψ tb)) ∧ a ∉ range (vertex (Ψ tb))
  /-- Another triangle is on the path: it meets no kept node but the ends, and those only first
  and last. -/
  path : ∀ t, v ∈ range (vertex t) →
    (∀ t', v ∈ range (vertex' t') → c ∉ range (vertex' t') → Ψ t' ≠ t) →
    ∀ x ∈ range (vertex t), x ≠ v → (IsKept vertex' v a b c x → x = a ∨ x = b) ∧
      (x = a → t = Ψ ta) ∧ (x = b → t = Ψ tb)
  /-- An inner node of the path is in two triangles. -/
  two : ∀ t x, v ∈ range (vertex t) → x ∈ range (vertex t) → x ≠ v →
    ¬ IsKept vertex' v a b c x → ∃ u, u ≠ t ∧ ∀ z, v ∈ range (vertex z) ∧ x ∈ range (vertex z) ↔
      z = t ∨ z = u
  /-- At a kept node the turns are kept. -/
  follows : ∀ t' w, v ∈ range (vertex' t') → w ∈ range (vertex' t') → w ≠ v → w ≠ c →
    ∃ u', Follows vertex' next' v w t' u' ∧ Follows vertex next v w (Ψ t') (Ψ u')

namespace IsShortening

variable (h : IsShortening vertex next vertex' next' v a b c ta tb Ψ)
include h

/-- The replacement backwards. -/
protected theorem symm : IsShortening vertex next vertex' next' v b a c tb ta Ψ := by
  have hk : ∀ x, IsKept vertex' v b a c x ↔ IsKept vertex' v a b c x := fun x => or_left_comm
  refine ⟨h.vertex_injective, h.triangle_injective, h.vertex_injective', h.ne_ends.symm,
    h.range_last.trans (congrArg (insert v) (Set.pair_comm c b)),
    h.range_first.trans (congrArg (insert v) (Set.pair_comm a c)),
    fun t hv hc => (h.at_new t hv hc).symm, h.injOn, h.range_kept, h.last_mem, h.first_mem,
    fun t hv ht x hx hxv => ?_, fun t x hv hx hxv hk' => h.two t x hv hx hxv fun e =>
      hk' ((hk x).2 e), h.follows⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.path t hv ht x hx hxv
  exact ⟨fun e => (h₁ ((hk x).1 e)).symm, h₃, h₂⟩

/-- The new triangle at `a` is at the vertex, with both nodes. -/
theorem mem_first : v ∈ range (vertex' ta) ∧ a ∈ range (vertex' ta) ∧ c ∈ range (vertex' ta) := by
  rw [h.range_first]; simp

/-- The vertex, the ends and the new node differ. -/
theorem ne_nodes : a ≠ v ∧ c ≠ v ∧ a ≠ c := by
  have hc : (range (vertex' ta)).ncard = 3 := by
    rw [Set.ncard_range_of_injective (h.vertex_injective' ta), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [h.range_first, e] at hc <;>
    simp only [Set.insert_eq_of_mem, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
      at hc <;>
    linarith [Set.ncard_insert_le v ({c} : Set α), Set.ncard_insert_le v ({a} : Set α),
      Set.ncard_insert_le a ({v} : Set α), Set.ncard_singleton a, Set.ncard_singleton c,
      Set.ncard_singleton v]

/-- The new node is no kept one. -/
theorem not_isKept_new : ¬ IsKept vertex' v a b c c := by
  rintro (e | e | ⟨t, -, hc, hc'⟩)
  exacts [h.ne_nodes.2.2 e.symm, h.symm.ne_nodes.2.2 e.symm, hc hc']

/-- The first triangle of the path is no kept one. -/
theorem first_not_kept {t' : Fin T'} (hv : v ∈ range (vertex' t'))
    (hc : c ∉ range (vertex' t')) : Ψ t' ≠ Ψ ta := fun e =>
  hc (h.injOn hv h.mem_first.1 e ▸ h.mem_first.2.2)

/-- The nodes of a triangle of the second are kept or new. -/
theorem isKept_or_new {t' : Fin T'} {x : α} (hv : v ∈ range (vertex' t'))
    (hx : x ∈ range (vertex' t')) (hxv : x ≠ v) : IsKept vertex' v a b c x ∨ x = c := by
  by_cases hc : c ∈ range (vertex' t')
  · rcases h.at_new t' hv hc with rfl | rfl
    · rw [h.range_first] at hx
      rcases hx with e | e | e
      exacts [absurd e hxv, Or.inl (Or.inl e), Or.inr e]
    · rw [h.range_last] at hx
      rcases hx with e | e | e
      exacts [absurd e hxv, Or.inr e, Or.inl (Or.inr (Or.inl e))]
  · exact Or.inl (Or.inr (Or.inr ⟨t', hv, hc, hx⟩))

/-- Kept nodes are neighbours in the second. -/
theorem exists_mem_of_isKept {x : α} (hx : IsKept vertex' v a b c x) :
    ∃ t', v ∈ range (vertex' t') ∧ x ∈ range (vertex' t') := by
  rcases hx with rfl | rfl | ⟨t', hv, -, hx⟩
  exacts [⟨ta, h.mem_first.1, h.mem_first.2.1⟩, ⟨tb, h.symm.mem_first.1, h.symm.mem_first.2.1⟩,
    ⟨t', hv, hx⟩]

/-- The image of a triangle at a kept node is at it. -/
theorem psi_mem {t' : Fin T'} (hv : v ∈ range (vertex' t')) :
    v ∈ range (vertex (Ψ t')) ∧
      ∀ x ∈ range (vertex' t'), x ≠ c → x ∈ range (vertex (Ψ t')) := by
  by_cases hc : c ∈ range (vertex' t')
  · rcases h.at_new t' hv hc with rfl | rfl
    · refine ⟨h.first_mem.1, fun x hx hxc => ?_⟩
      rw [h.range_first] at hx
      rcases hx with e | e | e
      exacts [e ▸ h.first_mem.1, e ▸ h.first_mem.2.1, absurd e hxc]
    · refine ⟨h.last_mem.1, fun x hx hxc => ?_⟩
      rw [h.range_last] at hx
      rcases hx with e | e | e
      exacts [e ▸ h.last_mem.1, absurd e hxc, e ▸ h.last_mem.2.1]
  · rw [h.range_kept t' hv hc]
    exact ⟨hv, fun x hx _ => hx⟩

/-- Every triangle at a kept node is the image of one there. -/
theorem exists_psi_eq {t : Fin T} {x : α} (hv : v ∈ range (vertex t)) (hx : x ∈ range (vertex t))
    (hxv : x ≠ v) (hk : IsKept vertex' v a b c x) :
    ∃ t', v ∈ range (vertex' t') ∧ x ∈ range (vertex' t') ∧ Ψ t' = t := by
  by_cases ht : ∃ t', v ∈ range (vertex' t') ∧ c ∉ range (vertex' t') ∧ Ψ t' = t
  · obtain ⟨t', hv', hc', rfl⟩ := ht
    rw [h.range_kept t' hv' hc'] at hx
    exact ⟨t', hv', hx, rfl⟩
  · push Not at ht
    obtain ⟨hab, h₁, h₂⟩ := h.path t hv ht x hx hxv
    rcases hab hk with e | e
    · exact ⟨ta, h.mem_first.1, e ▸ h.mem_first.2.1, (h₁ e).symm⟩
    · exact ⟨tb, h.symm.mem_first.1, e ▸ h.symm.mem_first.2.1, (h₂ e).symm⟩

/-- The triangle at an inner node has no kept triangle. -/
theorem not_kept_of_inner {t : Fin T} {x : α} (hx : x ∈ range (vertex t))
    (hk : ¬ IsKept vertex' v a b c x) :
    ∀ t', v ∈ range (vertex' t') → c ∉ range (vertex' t') → Ψ t' ≠ t := by
  rintro t' hv' hc' rfl
  rw [h.range_kept t' hv' hc'] at hx
  exact hk (Or.inr (Or.inr ⟨t', hv', hc', hx⟩))

/-- **The link stays that of an interior point.** -/
theorem isInteriorLink (hI : IsInteriorLink (linkGraph vertex v)) :
    IsInteriorLink (linkGraph vertex' v) := by
  classical
  have hold : ∀ {x : α}, x ∈ neighbours vertex v → IsKept vertex' v a b c x →
      x ∈ neighbours vertex' v := fun hx hk =>
    (mem_neighbours_iff h.vertex_injective').2
      ⟨((mem_neighbours_iff h.vertex_injective).1 hx).1, h.exists_mem_of_isKept hk⟩
  have hcn : c ∈ neighbours vertex' v := (mem_neighbours_iff h.vertex_injective').2
    ⟨h.ne_nodes.2.1, ta, h.mem_first.1, h.mem_first.2.2⟩
  let φ : neighbours vertex v → neighbours vertex' v := fun x =>
    if hk : IsKept vertex' v a b c x then ⟨x, hold x.2 hk⟩ else ⟨c, hcn⟩
  have φk : ∀ x : neighbours vertex v, IsKept vertex' v a b c x → (φ x : α) = x := fun x hk => by
    simp [φ, hk]
  have φn : ∀ x : neighbours vertex v, ¬ IsKept vertex' v a b c x → φ x = ⟨c, hcn⟩ :=
    fun x hk => by simp [φ, hk]
  have φc : ∀ x, (φ x : α) = c ↔ ¬ IsKept vertex' v a b c x := fun x =>
    ⟨fun e hk => h.not_isKept_new ((φk x hk).symm.trans e ▸ hk), fun hk => by rw [φn x hk]⟩
  have toW : ∀ {t : Fin T} {x : α}, v ∈ range (vertex t) → x ∈ range (vertex t) → x ≠ v →
      x ∈ neighbours vertex v := fun hv hx hxv =>
    (mem_neighbours_iff h.vertex_injective).2 ⟨hxv, _, hv, hx⟩
  obtain ⟨a₁, ha₁v, ha₁a, hr₁⟩ := exists_third h.vertex_injective
    (⟨(Ψ ta, a), h.first_mem.1, h.first_mem.2.1, h.ne_nodes.1⟩ : Corner vertex v)
  dsimp only at ha₁a hr₁
  have ha₁m : a₁ ∈ range (vertex (Ψ ta)) := hr₁ ▸ by simp
  have ha₁k : ¬ IsKept vertex' v a b c a₁ := fun hk => by
    rcases (h.path _ h.first_mem.1 (fun _ => h.first_not_kept) a₁ ha₁m ha₁v).1 hk with e | e
    exacts [ha₁a e, h.first_mem.2.2 (e ▸ ha₁m)]
  refine LinkCollapse.isInteriorLink_of_collapse φ (c := ⟨c, hcn⟩) hI (fun w => ?_)
    (fun x y hxy => ?_) (fun u w huw => ?_) (fun x y e => ?_) ?_ fun x hx => ?_
  · -- onto
    obtain ⟨hwv, t', hv, hw⟩ := (mem_neighbours_iff h.vertex_injective').1 w.2
    rcases h.isKept_or_new hv hw hwv with hk | e
    · have hwc : (w : α) ≠ c := fun e => h.not_isKept_new (e ▸ hk)
      exact ⟨⟨w, toW (h.psi_mem hv).1 ((h.psi_mem hv).2 _ hw hwc) hwv⟩, Subtype.ext (φk _ hk)⟩
    · exact ⟨⟨a₁, toW h.first_mem.1 ha₁m ha₁v⟩, (φn _ ha₁k).trans (Subtype.ext e.symm)⟩
  · -- edges go to edges or points
    obtain ⟨hne, t, hv, hx, hy⟩ := hxy
    have hxv := ((mem_neighbours_iff h.vertex_injective).1 x.2).1
    have hyv := ((mem_neighbours_iff h.vertex_injective).1 y.2).1
    by_cases hkx : IsKept vertex' v a b c x <;> by_cases hky : IsKept vertex' v a b c y
    · refine Or.inr ⟨fun e => hne (Subtype.ext ((φk x hkx).symm.trans
        ((congrArg Subtype.val e).trans (φk y hky)))), ?_⟩
      rw [φk x hkx, φk y hky]
      obtain ⟨t', hv', hx', rfl⟩ := h.exists_psi_eq hv hx hxv hkx
      by_cases hc' : c ∈ range (vertex' t')
      · exfalso
        have hp : ∀ t'', v ∈ range (vertex' t'') → c ∉ range (vertex' t'') → Ψ t'' ≠ Ψ t' :=
          fun t'' hv'' hc'' e => hc'' (h.injOn hv'' hv' e ▸ hc')
        obtain ⟨p₁, p₂, p₃⟩ := h.path _ hv hp x hx hxv
        obtain ⟨q₁, q₂, q₃⟩ := h.path _ hv hp y hy hyv
        rcases p₁ hkx with e | e <;> rcases q₁ hky with e' | e'
        · exact hne (Subtype.ext (e.trans e'.symm))
        · exact h.first_mem.2.2 (e' ▸ p₂ e ▸ hy)
        · exact h.first_mem.2.2 (e ▸ q₂ e' ▸ hx)
        · exact hne (Subtype.ext (e.trans e'.symm))
      · exact ⟨t', hv', hx', h.range_kept t' hv' hc' ▸ hy⟩
    all_goals first
      | exact Or.inl ((φn x hkx).trans (φn y hky).symm)
      | skip
    · refine Or.inr ⟨fun e => h.not_isKept_new ?_, ?_⟩
      · have e' : (x : α) = c :=
          (φk x hkx).symm.trans ((congrArg Subtype.val e).trans ((φc y).2 hky))
        exact e' ▸ hkx
      · have hp := h.not_kept_of_inner hy hky
        rw [φk x hkx, φn y hky]
        rcases (h.path t hv hp x hx hxv).1 hkx with e | e
        · exact ⟨ta, h.mem_first.1, e ▸ h.mem_first.2.1, h.mem_first.2.2⟩
        · exact ⟨tb, h.symm.mem_first.1, e ▸ h.symm.mem_first.2.1, h.symm.mem_first.2.2⟩
    · refine Or.inr ⟨fun e => h.not_isKept_new ?_, ?_⟩
      · have e' : (y : α) = c :=
          (φk y hky).symm.trans ((congrArg Subtype.val e).symm.trans ((φc x).2 hkx))
        exact e' ▸ hky
      · have hp := h.not_kept_of_inner hx hkx
        rw [φk y hky, φn x hkx]
        rcases (h.path t hv hp y hy hyv).1 hky with e | e
        · exact ⟨ta, h.mem_first.1, h.mem_first.2.2, e ▸ h.mem_first.2.1⟩
        · exact ⟨tb, h.symm.mem_first.1, h.symm.mem_first.2.2, e ▸ h.symm.mem_first.2.1⟩
  · -- every edge has one preimage
    obtain ⟨hne, t', hv', hu, hw⟩ := huw
    have back : ∀ x, φ x = u → (u : α) ≠ c → (x : α) = u := fun x e hu' => by
      have e' := congrArg Subtype.val e
      exact (φk x (not_not.1 fun hk => hu' (e'.symm.trans ((φc x).2 hk)))).symm.trans e'
    have back' : ∀ x, φ x = w → (w : α) ≠ c → (x : α) = w := fun x e hw' => by
      have e' := congrArg Subtype.val e
      exact (φk x (not_not.1 fun hk => hw' (e'.symm.trans ((φc x).2 hk)))).symm.trans e'
    have huv := ((mem_neighbours_iff h.vertex_injective').1 u.2).1
    have hwv := ((mem_neighbours_iff h.vertex_injective').1 w.2).1
    have lift : ∀ z : neighbours vertex' v, (z : α) ∈ range (vertex' t') → (z : α) ≠ c →
        ∃ hz : (z : α) ∈ neighbours vertex v, φ ⟨z, hz⟩ = z := fun z hz hzc => by
      have hzv := ((mem_neighbours_iff h.vertex_injective').1 z.2).1
      refine ⟨toW (h.psi_mem hv').1 ((h.psi_mem hv').2 _ hz hzc) hzv, Subtype.ext (φk _ ?_)⟩
      exact (h.isKept_or_new hv' hz hzv).resolve_right hzc
    -- at the end of a new edge the path starts in one way
    have start : ∀ {t₀ : Fin T'} {e₀ : α}, v ∈ range (vertex' t₀) → c ∈ range (vertex' t₀) →
        e₀ ∈ range (vertex' t₀) → e₀ ≠ v → e₀ ≠ c → ∀ z : neighbours vertex v, (z : α) ≠ e₀ →
        (z : α) ∈ range (vertex (Ψ t₀)) → ¬ IsKept vertex' v a b c z ∧
          ∀ (z' : neighbours vertex v) (t : Fin T), ¬ IsKept vertex' v a b c z' →
            v ∈ range (vertex t) → e₀ ∈ range (vertex t) → (z' : α) ∈ range (vertex t) →
              z' = z := by
      intro t₀ e₀ hv₀ hc₀ he₀ hev hec z hze hzm
      have hzv := ((mem_neighbours_iff h.vertex_injective).1 z.2).1
      have hkt : ∀ t'', v ∈ range (vertex' t'') → c ∉ range (vertex' t'') → Ψ t'' ≠ Ψ t₀ :=
        fun t'' hv'' hc'' e => hc'' (h.injOn hv'' hv₀ e ▸ hc₀)
      obtain ⟨p₁, p₂, p₃⟩ := h.path _ (h.psi_mem hv₀).1 hkt z hzm hzv
      obtain ⟨q₁, q₂, q₃⟩ := h.path _ (h.psi_mem hv₀).1 hkt e₀ ((h.psi_mem hv₀).2 _ he₀ hec) hev
      have hzk : ¬ IsKept vertex' v a b c z := fun hk => by
        rcases q₁ ((h.isKept_or_new hv₀ he₀ hev).resolve_right hec) with e' | e' <;>
          rcases p₁ hk with e'' | e''
        · exact hze (e''.trans e'.symm)
        · exact h.first_mem.2.2 (e'' ▸ q₂ e' ▸ hzm)
        · exact h.last_mem.2.2 (e'' ▸ q₃ e' ▸ hzm)
        · exact hze (e''.trans e'.symm)
      refine ⟨hzk, fun z' t hk' hvt het hz't => ?_⟩
      obtain ⟨r₁, r₂, r₃⟩ := h.path t hvt (h.not_kept_of_inner hz't hk') e₀ het hev
      have ht : t = Ψ t₀ := by
        rcases r₁ ((h.isKept_or_new hv₀ he₀ hev).resolve_right hec) with e' | e'
        exacts [(r₂ e').trans (q₂ e').symm, (r₃ e').trans (q₃ e').symm]
      subst ht
      have hz'v := ((mem_neighbours_iff h.vertex_injective).1 z'.2).1
      have hz'e : (z' : α) ≠ e₀ := fun e' =>
        hk' (e' ▸ (h.isKept_or_new hv₀ he₀ hev).resolve_right hec)
      let x₀ : Corner vertex v := ⟨(Ψ t₀, e₀), hvt, het, hev⟩
      exact Subtype.ext (congrArg (fun x : Corner vertex v => x.1.2)
        ((eq_flip h.vertex_injective (x := x₀) (y := ⟨(Ψ t₀, (z' : α)), hvt, hz't, hz'v⟩)
            rfl hz'e).trans
          (eq_flip h.vertex_injective (x := x₀) (y := ⟨(Ψ t₀, (z : α)), hvt, hzm, hzv⟩)
            rfl hze).symm))
    by_cases huc : (u : α) = c
    · have hwc : (w : α) ≠ c := fun e => hne (Subtype.ext (huc.trans e.symm))
      obtain ⟨hwW, ew⟩ := lift w hw hwc
      have hwm := (h.psi_mem hv').2 _ hw hwc
      obtain ⟨z, hzv, hze, hzr⟩ := exists_third h.vertex_injective
        (⟨(Ψ t', (w : α)), (h.psi_mem hv').1, hwm, hwv⟩ : Corner vertex v)
      dsimp only at hze hzr
      have hzm : z ∈ range (vertex (Ψ t')) := hzr ▸ by simp
      obtain ⟨hzk, hzu⟩ := start hv' (huc ▸ hu) hw hwv hwc ⟨z, toW (h.psi_mem hv').1 hzm hzv⟩
        hze hzm
      refine ⟨⟨z, toW (h.psi_mem hv').1 hzm hzv⟩, ⟨w, hwW⟩,
        ⟨fun e => hze (congrArg Subtype.val e), Ψ t', (h.psi_mem hv').1, hzm, hwm⟩,
        (φn _ hzk).trans (Subtype.ext huc.symm), ew, fun x' y' ⟨_, t, hvt, hxt, hyt⟩ ex ey => ?_⟩
      have ey' := back' y' ey hwc
      refine ⟨hzu x' t ((φc x').1 ((congrArg Subtype.val ex).trans huc)) hvt ?_ hxt,
        Subtype.ext ey'⟩
      rw [← ey']; exact hyt
    obtain ⟨huW, eu⟩ := lift u hu huc
    by_cases hwc : (w : α) = c
    · have hum := (h.psi_mem hv').2 _ hu huc
      obtain ⟨z, hzv, hze, hzr⟩ := exists_third h.vertex_injective
        (⟨(Ψ t', (u : α)), (h.psi_mem hv').1, hum, huv⟩ : Corner vertex v)
      dsimp only at hze hzr
      have hzm : z ∈ range (vertex (Ψ t')) := hzr ▸ by simp
      obtain ⟨hzk, hzu⟩ := start hv' (hwc ▸ hw) hu huv huc ⟨z, toW (h.psi_mem hv').1 hzm hzv⟩
        hze hzm
      refine ⟨⟨u, huW⟩, ⟨z, toW (h.psi_mem hv').1 hzm hzv⟩,
        ⟨fun e => hze (congrArg Subtype.val e).symm, Ψ t', (h.psi_mem hv').1, hum, hzm⟩,
        eu, (φn _ hzk).trans (Subtype.ext hwc.symm), fun x' y' ⟨_, t, hvt, hxt, hyt⟩ ex ey => ?_⟩
      have ex' := back x' ex huc
      refine ⟨Subtype.ext ex',
        hzu y' t ((φc y').1 ((congrArg Subtype.val ey).trans hwc)) hvt ?_ hyt⟩
      rw [← ex']; exact hxt
    obtain ⟨hwW, ew⟩ := lift w hw hwc
    exact ⟨⟨u, huW⟩, ⟨w, hwW⟩, ⟨fun e => hne (Subtype.ext (congrArg (fun z : neighbours vertex v => (z : α)) e)), Ψ t',
      (h.psi_mem hv').1, (h.psi_mem hv').2 _ hu huc, (h.psi_mem hv').2 _ hw hwc⟩, eu, ew,
      fun x' y' _ ex ey => ⟨Subtype.ext (back x' ex huc), Subtype.ext (back' y' ey hwc)⟩⟩
  · -- the fibres
    by_cases hx : (φ x : α) = c
    · exact Or.inr (Subtype.ext hx)
    · have hkx : IsKept vertex' v a b c x := not_not.1 fun hk => hx ((φc x).2 hk)
      have hky : IsKept vertex' v a b c y := not_not.1 fun hk => hx (e ▸ (φc y).2 hk)
      exact Or.inl (Subtype.ext ((φk x hkx).symm.trans ((congrArg Subtype.val e).trans (φk y hky))))
  · -- the new node has two neighbours
    have han : a ∈ neighbours vertex' v := (mem_neighbours_iff h.vertex_injective').2
      ⟨h.ne_nodes.1, ta, h.mem_first.1, h.mem_first.2.1⟩
    have hbn : b ∈ neighbours vertex' v := (mem_neighbours_iff h.vertex_injective').2
      ⟨h.symm.ne_nodes.1, tb, h.symm.mem_first.1, h.symm.mem_first.2.1⟩
    rw [show (linkGraph vertex' v).neighborSet ⟨c, hcn⟩ = {⟨a, han⟩, ⟨b, hbn⟩} from ?_]
    · exact Set.ncard_pair fun e => h.ne_ends (congrArg Subtype.val e)
    ext y
    constructor
    · rintro ⟨hne, t', hv, hc', hy⟩
      have hyv := ((mem_neighbours_iff h.vertex_injective').1 y.2).1
      rcases h.at_new t' hv hc' with rfl | rfl
      · rw [h.range_first] at hy
        rcases hy with e | e | e
        exacts [absurd e hyv, Or.inl (Subtype.ext e), absurd (Subtype.ext e.symm) hne]
      · rw [h.range_last] at hy
        rcases hy with e | e | e
        exacts [absurd e hyv, absurd (Subtype.ext e.symm) hne, Or.inr (Subtype.ext e)]
    · rintro (rfl | rfl)
      · exact ⟨fun e => h.ne_nodes.2.2 (congrArg Subtype.val e).symm, ta, h.mem_first.1,
          h.mem_first.2.2, h.mem_first.2.1⟩
      · exact ⟨fun e => h.symm.ne_nodes.2.2 (congrArg Subtype.val e).symm, tb,
          h.symm.mem_first.1, h.symm.mem_first.2.2, h.symm.mem_first.2.1⟩
  · -- an inner node has two neighbours
    have hk : ¬ IsKept vertex' v a b c x := (φc x).1 (congrArg Subtype.val hx)
    obtain ⟨hxv, t, hv, hxt⟩ := (mem_neighbours_iff h.vertex_injective).1 x.2
    obtain ⟨u, hut, hu⟩ := h.two t x hv hxt hxv hk
    obtain ⟨hvu, hxu⟩ := (hu u).2 (Or.inr rfl)
    obtain ⟨p, hpv, hpx, hp⟩ := exists_third h.vertex_injective
      (⟨(t, (x : α)), hv, hxt, hxv⟩ : Corner vertex v)
    obtain ⟨q, hqv, hqx, hq⟩ := exists_third h.vertex_injective
      (⟨(u, (x : α)), hvu, hxu, hxv⟩ : Corner vertex v)
    dsimp only at hp hq hpx hqx
    have hpm : p ∈ range (vertex t) := hp ▸ by simp
    have hqm : q ∈ range (vertex u) := hq ▸ by simp
    have hpq : p ≠ q := fun e => hut (h.triangle_injective (by
      ext z
      have := congrArg (fun s : Set α => z ∈ s) (hq.trans (e ▸ hp.symm : _ = range (vertex t)))
      simpa using this))
    rw [show (linkGraph vertex v).neighborSet x =
      {⟨p, toW hv hpm hpv⟩, ⟨q, toW hvu hqm hqv⟩} from ?_]
    · exact Set.ncard_pair fun e => hpq (congrArg Subtype.val e)
    ext y
    constructor
    · rintro ⟨hne, t₀, hv₀, hx₀, hy⟩
      have hyv := ((mem_neighbours_iff h.vertex_injective).1 y.2).1
      rcases (hu t₀).1 ⟨hv₀, hx₀⟩ with rfl | rfl
      · rw [hp] at hy
        rcases hy with e | e | e
        exacts [absurd e hyv, absurd (Subtype.ext e.symm) hne, Or.inl (Subtype.ext e)]
      · rw [hq] at hy
        rcases hy with e | e | e
        exacts [absurd e hyv, absurd (Subtype.ext e.symm) hne, Or.inr (Subtype.ext e)]
    · rintro (rfl | rfl)
      · exact ⟨fun e => hpx (congrArg Subtype.val e).symm, t, hv, hxt, hpm⟩
      · exact ⟨fun e => hqx (congrArg Subtype.val e).symm, u, hvu, hxu, hqm⟩

end IsShortening

end FloerLinks.LinkCorners

end
