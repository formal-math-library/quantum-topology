import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# The pigments at a vertex of a coloured closed foam

At a vertex two pigments that both occur and are told apart by some triangle lie on exactly one
circle through the vertex, so on two thick sides there.  As the link has at most four branch
points, some triangle at the vertex carries all pigments that occur there.

* `GlFoam.Colouring.exists_circle_of_separated`: separated pigments lie on a circle.
* `GlFoam.Colouring.card_circleSidesAt`: a circle has two sides at a vertex on it.
* `GlFoam.Colouring.exists_full_triangle`: a triangle with all pigments of the vertex.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}

open scoped Classical in
/-- The triangles at a vertex. -/
noncomputable def Foam.starTriangles (F : Foam α) (v : α) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => ∃ k, F.vertex t k = v

open scoped Classical in
/-- The thick sides through a vertex. -/
noncomputable def Foam.thickAt (F : Foam α) (v : α) : Finset F.Side :=
  Finset.univ.filter fun s => v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s

/-- Membership in the triangles at a vertex. -/
theorem Foam.mem_starTriangles {v : α} {t : Fin F.numTriangles} :
    t ∈ F.starTriangles v ↔ ∃ k, F.vertex t k = v := by
  simp [Foam.starTriangles]

/-- Membership in the thick sides through a vertex. -/
theorem Foam.mem_thickAt {v : α} {s : F.Side} :
    s ∈ F.thickAt v ↔ v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s := by
  simp [Foam.thickAt]

/-- A triangle with a side through a vertex is at the vertex. -/
theorem Foam.mem_starTriangles_of_mem_edge {v : α} {s : F.Side} (h : v ∈ edge F.vertex s) :
    s.1 ∈ F.starTriangles v := by
  rcases Sym2.mem_iff.1 h with rfl | rfl
  · exact Foam.mem_starTriangles.2 ⟨s.2, rfl⟩
  · exact Foam.mem_starTriangles.2 ⟨s.2 + 1, rfl⟩

/-- The link of a vertex of a closed foam has at most four branch points, so at most four thick
sides pass through the vertex. -/
theorem Foam.card_thickAt_le (hF : F.IsClosed) (v : α) : (F.thickAt v).card ≤ 4 := by
  classical
  rcases (F.thickAt v).eq_empty_or_nonempty with h | ⟨s₀, hs₀⟩
  · simp [h]
  have hv : v ∈ points F.vertex := by
    obtain ⟨k, hk⟩ := Foam.mem_starTriangles.1
      (Foam.mem_starTriangles_of_mem_edge (Foam.mem_thickAt.1 hs₀).1)
    exact Finset.mem_image.2 ⟨(s₀.1, k), Finset.mem_univ _, hk⟩
  obtain ⟨-, -, -, hb, -⟩ := hF.isInteriorLink hv
  have hfin : (branchPoints (linkGraph F.vertex v)).Finite := by
    have : Finite (neighbours F.vertex v) := by
      refine ((Set.finite_range fun e : F.Dart => Foam.dartNode e).subset ?_).to_subtype
      intro z hz
      obtain ⟨e, -, he⟩ := Foam.exists_dart_of_neighbour ⟨z, hz⟩
      exact ⟨e, he⟩
    exact Set.toFinite _
  let g : {s // s ∈ F.thickAt v} → {z // z ∈ branchPoints (linkGraph F.vertex v)} := fun s => by
    let d : F.Dart := (s.1, decide (tail F.vertex s.1 = v))
    have hd : dartPoint F.vertex d = v := by
      by_cases h : tail F.vertex s.1 = v
      · simp [d, dartPoint, h]
      · have := (Sym2.mem_iff.1 (Foam.mem_thickAt.1 s.2).1).resolve_left fun e => h e.symm
        simp [d, dartPoint, this]
    refine ⟨⟨Foam.dartNode d, hd ▸ Foam.dartNode_mem_neighbours d⟩, ?_⟩
    have key : ∀ (u : α) (z : neighbours F.vertex u), u = dartPoint F.vertex d →
        (z : α) = Foam.dartNode d → z ∈ branchPoints (linkGraph F.vertex u) := by
      rintro u z rfl hz
      exact (Foam.mem_branchPoints_iff hF d hz).2 (Foam.mem_thickAt.1 s.2).2.1
    exact key v _ hd.symm rfl
  have hg : Function.Injective g := by
    rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
    obtain ⟨h1, h1'⟩ := Foam.mem_thickAt.1 hs
    obtain ⟨h2, h2'⟩ := Foam.mem_thickAt.1 hs'
    have hn : Foam.dartNode (F := F) (s, decide (tail F.vertex s = v)) =
        Foam.dartNode (F := F) (s', decide (tail F.vertex s' = v)) :=
      congrArg (fun z : {z // z ∈ branchPoints (linkGraph F.vertex v)} => (z.1 : α)) h
    have he : ∀ x : F.Side, v ∈ edge F.vertex x →
        edge F.vertex x = s(v, Foam.dartNode (F := F) (x, decide (tail F.vertex x = v))) := by
      intro x hx
      by_cases h : tail F.vertex x = v
      · simp [edge, Foam.dartNode, h]
      · have := (Sym2.mem_iff.1 hx).resolve_left fun e => h e.symm
        simp [edge, Foam.dartNode, this, Sym2.eq_swap]
    obtain ⟨q, -, hq⟩ := Foam.existsUnique_thick h1'.1
    refine Subtype.ext ((hq s ⟨h1', rfl⟩).trans (hq s' ⟨h2', ?_⟩).symm)
    rw [he s h1, he s' h2, hn]
  have : Finite {z // z ∈ branchPoints (linkGraph F.vertex v)} := hfin.to_subtype
  have hle : (F.thickAt v).card ≤ (branchPoints (linkGraph F.vertex v)).ncard := by
    rw [← Nat.card_eq_finsetCard, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hg
  omega

namespace Colouring

variable (c : Colouring N F)

/-- Pigments of a vertex that some triangle there tells apart lie on a circle through it. -/
theorem exists_circle_of_separated (hF : F.IsClosed) {v : α} {i j : Fin N}
    {t ti tj : Fin F.numTriangles} (ht : t ∈ F.starTriangles v) (hti : ti ∈ F.starTriangles v)
    (htj : tj ∈ F.starTriangles v) (hi : i ∈ c.pigments ti) (hj : j ∈ c.pigments tj)
    (hsep : ¬(i ∈ c.pigments t ↔ j ∈ c.pigments t)) :
    ∃ s, c.IsCircleSide i j s ∧ v ∈ edge F.vertex s := by
  -- it is enough to treat the case that `t` has the first pigment
  have main : ∀ (a b : Fin N) (t t' : Fin F.numTriangles), t ∈ F.starTriangles v →
      t' ∈ F.starTriangles v → a ∈ c.pigments t → b ∉ c.pigments t → b ∈ c.pigments t' →
      ∃ s, c.IsCircleSide a b s ∧ v ∈ edge F.vertex s := by
    intro a b t t' ht ht' ha hb hb'
    obtain ⟨k, hk⟩ := Foam.mem_starTriangles.1 ht
    obtain ⟨k', hk'⟩ := Foam.mem_starTriangles.1 ht'
    have hv : tail F.vertex (t, k) = tail F.vertex (t', k') := hk.trans hk'.symm
    have fin : (∃ d, c.IsCircleSide a b d ∧
        (tail F.vertex d = tail F.vertex (t, k) ∨ head F.vertex d = tail F.vertex (t, k))) →
        ∃ s, c.IsCircleSide a b s ∧ v ∈ edge F.vertex s := by
      rintro ⟨d, hd, h⟩
      exact ⟨d, hd, Sym2.mem_iff.2 (h.imp (fun e => (e.trans hk).symm) fun e => (e.trans hk).symm)⟩
    refine fin ?_
    by_cases ha' : a ∈ c.pigments t'
    · exact c.exists_circleSide_of_vertex hF (c.isUnitCycle_indicator a)
        (fun x => b ∉ c.pigments x) (fun x hx => Or.inl (by simpa [indicator] using hx))
        (fun x x' _ _ h h' e => h' fun hx' => h (e.2.2 hx')) (s := (t, k)) (s' := (t', k'))
        (by simp [indicator, ha]) (by simp [indicator, ha']) hb (fun h => h hb') hv
    · refine c.exists_circleSide_of_vertex hF (c.isUnitCycle_sub a b)
        (fun x => a ∈ c.pigments x) (fun x hx => ?_) (fun x x' _ _ h h' e => h' (e.1.1 h))
        (s := (t, k)) (s' := (t', k')) (by simp [indicator, ha, hb])
        (by simp [indicator, ha', hb']) ha ha' hv
      by_contra h
      simp only [not_or] at h
      simp [indicator, h.1, h.2] at hx
  by_cases hit : i ∈ c.pigments t
  · exact main i j t tj ht htj hit (fun h => hsep ⟨fun _ => h, fun _ => hit⟩) hj
  · have hjt : j ∈ c.pigments t := by
      by_contra h
      exact hsep ⟨fun e => absurd e hit, fun e => absurd e h⟩
    obtain ⟨s, hs, hv⟩ := main j i t ti ht hti hjt hit hi
    exact ⟨s, (c.isCircleSide_swap s).1 hs, hv⟩

open scoped Classical in
/-- The circle sides of two pigments through a vertex. -/
noncomputable def circleSidesAt (i j : Fin N) (v : α) : Finset F.Side :=
  (F.thickAt v).filter fun s => c.IsCircleSide i j s

/-- Membership in the circle sides through a vertex. -/
theorem mem_circleSidesAt {i j : Fin N} {v : α} {s : F.Side} :
    s ∈ c.circleSidesAt i j v ↔ c.IsCircleSide i j s ∧ v ∈ edge F.vertex s := by
  classical
  simp only [circleSidesAt, Finset.mem_filter, Foam.mem_thickAt]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1⟩⟩

/-- A circle through a vertex has one side that starts there and one that ends there. -/
theorem exists_circleSidesAt_eq (hF : F.IsClosed) {i j : Fin N} {v : α} {s : F.Side}
    (hs : c.IsCircleSide i j s) (hv : v ∈ edge F.vertex s) :
    ∃ x y, x ≠ y ∧ tail F.vertex x = v ∧ head F.vertex y = v ∧
      c.circleSidesAt i j v = {x, y} := by
  classical
  obtain ⟨x, y, hx, hy, ex, ey⟩ : ∃ x y, c.IsCircleSide i j x ∧ c.IsCircleSide i j y ∧
      tail F.vertex x = v ∧ head F.vertex y = v := by
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · obtain ⟨y, hy, e⟩ := c.exists_circleSide_succ hF hs
      exact ⟨s, y, hs, hy, rfl, e⟩
    · obtain ⟨x, hx, e⟩ := c.exists_circleSide_pred hF hs
      exact ⟨x, s, hx, hs, e, rfl⟩
  refine ⟨x, y, fun e => Foam.tail_ne_head x (ex.trans ((e ▸ ey).symm)), ex, ey, ?_⟩
  ext z
  rw [mem_circleSidesAt, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hzv⟩
    rcases Sym2.mem_iff.1 hzv with h | h
    · exact Or.inl ((c.circlesLocal hF i j).tail_inj z x hz hx (h.symm.trans ex.symm))
    · exact Or.inr ((c.circlesLocal hF i j).head_inj z y hz hy (h.symm.trans ey.symm))
  · rintro (rfl | rfl)
    · exact ⟨hx, Sym2.mem_iff.2 (Or.inl ex.symm)⟩
    · exact ⟨hy, Sym2.mem_iff.2 (Or.inr ey.symm)⟩

/-- A circle has no or two sides at a vertex. -/
theorem card_circleSidesAt (hF : F.IsClosed) {i j : Fin N} {v : α}
    (h : (c.circleSidesAt i j v).Nonempty) : (c.circleSidesAt i j v).card = 2 := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨hs1, hs2⟩ := c.mem_circleSidesAt.1 hs
  obtain ⟨x, y, hne, -, -, e⟩ := c.exists_circleSidesAt_eq hF hs1 hs2
  rw [e, Finset.card_pair hne]

/-- **Some triangle at a vertex carries every pigment that occurs there.** -/
theorem exists_full_triangle (hF : F.IsClosed) {v : α} {t₀ : Fin F.numTriangles}
    (ht₀ : t₀ ∈ F.starTriangles v) :
    ∃ t ∈ F.starTriangles v, ∀ t' ∈ F.starTriangles v, c.pigments t' ⊆ c.pigments t := by
  classical
  by_contra hno
  simp only [not_exists, not_and, not_forall] at hno
  -- for every triangle a pigment of the vertex that it lacks
  have lack : ∀ t ∈ F.starTriangles v,
      ∃ i, i ∉ c.pigments t ∧ ∃ t' ∈ F.starTriangles v, i ∈ c.pigments t' := fun t ht => by
    obtain ⟨t', ht', h⟩ := hno t ht
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 h
    exact ⟨i, hi', t', ht', hi⟩
  -- two pigments of the vertex with different triangles share a pair of opposite thick sides
  let M : Fin N → Finset F.Side := fun i => (F.thickAt v).filter fun s => i ∈ c.pigments s.1
  have pair : ∀ i j, (∃ t ∈ F.starTriangles v, i ∈ c.pigments t) →
      (∃ t ∈ F.starTriangles v, j ∈ c.pigments t) →
      (∃ t ∈ F.starTriangles v, ¬(i ∈ c.pigments t ↔ j ∈ c.pigments t)) →
      ∃ x y, x ≠ y ∧ tail F.vertex x = v ∧ head F.vertex y = v ∧
        x ∈ M i ∧ x ∈ M j ∧ y ∈ M i ∧ y ∈ M j := by
    rintro i j ⟨ti, hti, hi⟩ ⟨tj, htj, hj⟩ ⟨t, ht, hsep⟩
    obtain ⟨s, hs, hv⟩ := c.exists_circle_of_separated hF ht hti htj hi hj hsep
    obtain ⟨x, y, hne, ex, ey, e⟩ := c.exists_circleSidesAt_eq hF hs hv
    have both : ∀ z ∈ c.circleSidesAt i j v, z ∈ M i ∧ z ∈ M j := fun z hz => by
      obtain ⟨hzc, hzv⟩ := c.mem_circleSidesAt.1 hz
      have hm : z ∈ F.thickAt v := Foam.mem_thickAt.2 ⟨hzv, hzc.1⟩
      obtain ⟨-, -, -, -, -, -, h⟩ := c.mem_parts_of_circleSide hzc
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨Finset.mem_filter.2 ⟨hm, h.1⟩, Finset.mem_filter.2 ⟨hm, h.2⟩⟩
    obtain ⟨hxi, hxj⟩ := both x (by rw [e]; simp)
    obtain ⟨hyi, hyj⟩ := both y (by rw [e]; simp)
    exact ⟨x, y, hne, ex, ey, hxi, hxj, hyi, hyj⟩
  let U : Fin N → Prop := fun i => ∃ t ∈ F.starTriangles v, i ∈ c.pigments t
  -- no thick side is lacked by nobody, and each pigment has two
  have hS : ∀ s ∈ F.thickAt v, ∃ i, U i ∧ i ∉ c.pigments s.1 := fun s hs => by
    obtain ⟨i, hi, hU⟩ := lack s.1
      (Foam.mem_starTriangles_of_mem_edge (Foam.mem_thickAt.1 hs).1)
    exact ⟨i, hU, hi⟩
  have htwo : ∀ i, U i → ∃ x y, x ≠ y ∧ x ∈ M i ∧ y ∈ M i := by
    rintro i ⟨ti, hti, hi⟩
    obtain ⟨j, hj, hUj⟩ := lack ti hti
    obtain ⟨x, y, hne, -, -, hx, -, hy, -⟩ :=
      pair i j ⟨ti, hti, hi⟩ hUj ⟨ti, hti, fun h => hj (h.1 hi)⟩
    exact ⟨x, y, hne, hx, hy⟩
  -- so each lacks at most one of at most four thick sides
  have hone : ∀ i, U i → ∀ p q, p ∈ F.thickAt v → q ∈ F.thickAt v → i ∉ c.pigments p.1 →
      i ∉ c.pigments q.1 → p = q := by
    intro i hUi p q hp hq hip hiq
    by_contra hpq
    obtain ⟨x, y, hxy, hx, hy⟩ := htwo i hUi
    have hMle : (M i).card ≤ 2 := by
      have h1 : M i ⊆ ((F.thickAt v).erase p).erase q := fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        simp only [Finset.mem_erase]
        exact ⟨fun e => hiq (e ▸ hz2), fun e => hip (e ▸ hz2), hz1⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hpq e.symm, hq⟩),
        Finset.card_erase_of_mem hp] at h2
      have := Foam.card_thickAt_le hF v
      omega
    have hMeq : M i = {x, y} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hx, hy]) (by rw [Finset.card_pair hxy]; exact hMle)).symm
    -- a pigment lacked by `x` would need two further common sides
    obtain ⟨k, hUk, hk⟩ := hS x (Finset.mem_filter.1 hx).1
    have hix : i ∈ c.pigments x.1 := (Finset.mem_filter.1 hx).2
    obtain ⟨a, b, hab, -, -, hai, hak, hbi, hbk⟩ := pair i k hUi hUk
      ⟨x.1, Foam.mem_starTriangles_of_mem_edge (Foam.mem_thickAt.1 (Finset.mem_filter.1 hx).1).1,
        fun h => hk (h.1 hix)⟩
    rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hai hbi
    rcases hai with rfl | rfl
    · exact hk (Finset.mem_filter.1 hak).2
    rcases hbi with rfl | rfl
    · exact hk (Finset.mem_filter.1 hbk).2
    · exact hab rfl
  -- thick sides lacked by two pigments leave two others, which face opposite ways
  have opp : ∀ p q, p ∈ F.thickAt v → q ∈ F.thickAt v → p ≠ q →
      ∀ r ∈ F.thickAt v, ∀ s ∈ F.thickAt v, r ≠ p → r ≠ q → s ≠ p → s ≠ q → r ≠ s →
      ¬(tail F.vertex r = v ↔ tail F.vertex s = v) := by
    intro p q hp hq hpq r hr s hs hrp hrq hsp hsq hrs hiff
    obtain ⟨i, hUi, hip⟩ := hS p hp
    obtain ⟨j, hUj, hjq⟩ := hS q hq
    have hjp : j ∈ c.pigments p.1 := by
      by_contra h
      exact hpq (hone j hUj p q hp hq h hjq)
    obtain ⟨x, y, hxy, ex, ey, hxi, hxj, hyi, hyj⟩ := pair i j hUi hUj
      ⟨p.1, Foam.mem_starTriangles_of_mem_edge (Foam.mem_thickAt.1 hp).1,
        fun h => hip (h.2 hjp)⟩
    have hall : F.thickAt v = {p, q, r, s} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hp, hq, hr, hs]) (by
        rw [Finset.card_insert_of_notMem (by simp [hpq, hrp.symm, hsp.symm]),
          Finset.card_insert_of_notMem (by simp [hrq.symm, hsq.symm]), Finset.card_pair hrs]
        exact Foam.card_thickAt_le hF v)).symm
    have loc : ∀ z, z ∈ M i → z ∈ M j → z = r ∨ z = s := by
      intro z h1 h2
      obtain ⟨hz, hzi⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, hzj⟩ := Finset.mem_filter.1 h2
      rw [hall] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | h | h
      · exact absurd hzi hip
      · exact absurd hzj hjq
      · exact Or.inl h
      · exact Or.inr h
    have hy : tail F.vertex y ≠ v := fun e => Foam.tail_ne_head y (e.trans ey.symm)
    rcases loc x hxi hxj with rfl | rfl <;> rcases loc y hyi hyj with rfl | rfl
    · exact hxy rfl
    · exact hy (hiff.1 ex)
    · exact hy (hiff.2 ex)
    · exact hxy rfl
  -- there are four thick sides
  obtain ⟨i₀, hi₀, hU₀⟩ := lack t₀ ht₀
  obtain ⟨p, q, hpq, hp, hq⟩ := htwo i₀ hU₀
  replace hp := (Finset.mem_filter.1 hp).1
  replace hq := (Finset.mem_filter.1 hq).1
  obtain ⟨i, hUi, hip⟩ := hS p hp
  obtain ⟨j, hUj, hjq⟩ := hS q hq
  have hjp : j ∈ c.pigments p.1 := by
    by_contra h
    exact hpq (hone j hUj p q hp hq h hjq)
  obtain ⟨r, s, hrs, er, es, hri, hrj, hsi, hsj⟩ := pair i j hUi hUj
    ⟨p.1, Foam.mem_starTriangles_of_mem_edge (Foam.mem_thickAt.1 hp).1, fun h => hip (h.2 hjp)⟩
  have hrp : r ≠ p := fun e => hip (e ▸ (Finset.mem_filter.1 hri).2)
  have hrq : r ≠ q := fun e => hjq (e ▸ (Finset.mem_filter.1 hrj).2)
  have hsp : s ≠ p := fun e => hip (e ▸ (Finset.mem_filter.1 hsi).2)
  have hsq : s ≠ q := fun e => hjq (e ▸ (Finset.mem_filter.1 hsj).2)
  replace hr := (Finset.mem_filter.1 hri).1
  replace hs := (Finset.mem_filter.1 hsi).1
  -- three of them cannot be opposite in pairs
  have h1 := opp r s hr hs hrs p hp q hq hrp.symm hsp.symm hrq.symm hsq.symm hpq
  have h2 := opp p s hp hs hsp.symm q hq r hr hpq.symm hsq.symm hrp hrs hrq.symm
  have h3 := opp q s hq hs hsq.symm p hp r hr hpq hsp.symm hrq hrs hrp.symm
  tauto

end Colouring

end GlFoam
