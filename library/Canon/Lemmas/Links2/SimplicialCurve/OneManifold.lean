import Canon.Published2.Pseudomanifold.Boundary
import Canon.SimplicialComplex.SingularManifold

/-!
# Simplicial complexes that are manifolds of dimension one

In a manifold of dimension one, with or without boundary, the link of each vertex consists of one
vertex or of two: the manifold is made of vertices and edges, and every vertex is an end of one edge
or of two edges. Its boundary consists of the vertices with one edge.
-/

namespace Published2.Links.SimplicialCurve

open Pseudomanifold

variable {V : Type*} (C : PreAbstractSimplicialComplex V)

/-- The vertices joined to `v` by an edge. -/
def neighbours (v : V) : Set V :=
  {w | w ≠ v ∧ ∃ e ∈ C, v ∈ e ∧ w ∈ e}

variable {C} in
theorem mem_of_subset {s t : Finset V} (ht : t ∈ C) (hst : s ⊆ t) (hs : s.Nonempty) : s ∈ C :=
  (C.isRelLowerSet_faces ht).2 hst hs

variable {C} in
theorem singleton_mem_link_iff [DecidableEq V] {v w : V} :
    {w} ∈ (C.link {v}).faces ↔ w ∈ neighbours C v := by
  constructor
  · rintro ⟨-, hd, he⟩
    exact ⟨by simpa using hd, _, he, by simp, by simp⟩
  · rintro ⟨hne, e, he, hve, hwe⟩
    refine ⟨Finset.singleton_nonempty w, by simpa using hne, mem_of_subset he ?_ ?_⟩
    · simp [Finset.insert_subset_iff, hve, hwe]
    · simp

/-- The link of each vertex consists of two vertices or of one exactly when the complex has no
simplices but vertices and edges, and every vertex is an end of one edge or of two edges. -/
theorem link_eq_iff {_ : DecidableEq V} :
    (∀ v ∈ C.vertices, ∃ a b, (C.link {v}).faces = {{a}, {b}}) ↔
      (∀ s ∈ C, s.card ≤ 2) ∧ ∀ v ∈ C.vertices, ∃ a b, neighbours C v = {a, b} := by
  constructor
  · refine fun h => ⟨fun s hs => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv⟩ := (C.isRelLowerSet_faces hs).1
      by_contra hc
      have hcard : 2 ≤ (s.erase v).card := by
        rw [Finset.card_erase_of_mem hv]
        omega
      have hmem : s.erase v ∈ (C.link {v}).faces := by
        refine ⟨Finset.card_pos.mp (by omega), by simp, ?_⟩
        rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
      obtain ⟨a, b, hab⟩ :=
        h v (mem_of_subset hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
      rw [hab] at hmem
      obtain ⟨c, hc⟩ : ∃ c, s.erase v = {c} := hmem.elim (fun h => ⟨a, h⟩) fun h => ⟨b, h⟩
      rw [hc, Finset.card_singleton] at hcard
      omega
    · obtain ⟨a, b, hab⟩ := h v hv
      refine ⟨a, b, Set.ext fun w => ?_⟩
      rw [← singleton_mem_link_iff, hab]
      simp
  · rintro ⟨hcard, h⟩ v hv
    obtain ⟨a, b, hab⟩ := h v hv
    refine ⟨a, b, Set.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · have hc := hcard _ hu.2.2
      rw [Finset.card_union_of_disjoint hu.2.1, Finset.card_singleton] at hc
      have hu' := Finset.card_pos.mpr hu.1
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (show u.card = 1 by omega)
      have hw := singleton_mem_link_iff.mp hu
      rw [hab] at hw
      simpa using hw
    · obtain ⟨w, hw, rfl⟩ : ∃ w ∈ neighbours C v, u = {w} := by
        rw [hab]
        rcases hu with rfl | rfl
        · exact ⟨a, by simp, rfl⟩
        · exact ⟨b, by simp, rfl⟩
      exact singleton_mem_link_iff.mpr hw

variable {C} in
/-- The boundary of a complex of dimension one consists of the vertices that are an end of exactly
one edge. -/
theorem mem_boundary_iff {s : Finset V} :
    s ∈ boundary C 1 ↔ ∃ v, s = {v} ∧ s ∈ C ∧ ∃! e, e ∈ C ∧ v ∈ e ∧ e.card = 2 := by
  constructor
  · rintro ⟨hs, t, ht, hst, hc, hu⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    obtain rfl := (Finset.subset_singleton_iff.mp hst).resolve_left hs.ne_empty
    exact ⟨v, rfl, ht, by simpa using hu⟩
  · rintro ⟨v, rfl, hv, hu⟩
    exact ⟨Finset.singleton_nonempty v, _, hv, subset_rfl, rfl, by simpa using hu⟩

variable {C} in
theorem existsUnique_edge_iff (v : V) :
    (∃! e, e ∈ C ∧ v ∈ e ∧ e.card = 2) ↔ ∃ a, neighbours C v = {a} := by
  classical
  have h : ∀ w, w ∈ neighbours C v ↔ w ≠ v ∧ ({v, w} : Finset V) ∈ C := by
    refine fun w => and_congr_right fun hw => ⟨fun ⟨e, he, h₁, h₂⟩ => ?_, fun h => ⟨_, h, ?_, ?_⟩⟩
    · exact mem_of_subset he (by simp [Finset.insert_subset_iff, h₁, h₂]) (by simp)
    · simp
    · simp
  have h₂ : ∀ e : Finset V, v ∈ e → e.card = 2 → ∃ a, a ≠ v ∧ e = {v, a} := fun e hve hc => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (e.erase v).card = 1 by
      rw [Finset.card_erase_of_mem hve, hc])
    exact ⟨a, Finset.ne_of_mem_erase (ha ▸ Finset.mem_singleton_self a),
      by rw [← ha, Finset.insert_erase hve]⟩
  constructor
  · rintro ⟨e, ⟨he, hve, hc⟩, hu⟩
    obtain ⟨a, ha, rfl⟩ := h₂ e hve hc
    refine ⟨a, Set.ext fun w => ⟨fun hw => ?_, ?_⟩⟩
    · have := hu {v, w} ⟨((h w).mp hw).2, by simp, Finset.card_pair ((h w).mp hw).1.symm⟩
      have : w ∈ ({v, a} : Finset V) := this ▸ by simp
      simpa [((h w).mp hw).1] using this
    · rintro rfl
      exact (h _).mpr ⟨ha, he⟩
  · rintro ⟨a, ha⟩
    have ha' : a ∈ neighbours C v := ha ▸ rfl
    refine ⟨{v, a}, ⟨((h a).mp ha').2, by simp, Finset.card_pair ((h a).mp ha').1.symm⟩, ?_⟩
    rintro e ⟨he, hve, hc⟩
    obtain ⟨w, hw, rfl⟩ := h₂ e hve hc
    have hw' : w ∈ neighbours C v := (h w).mpr ⟨hw, he⟩
    rw [ha, Set.mem_singleton_iff] at hw'
    rw [hw']

variable {C} in
/-- A manifold of dimension one in a triangulated surface meets the boundary of the surface exactly
in its own boundary when its edges are interior edges, and a vertex has one edge if it lies on the
boundary of the surface, and two otherwise. -/
theorem inf_boundary_iff {K : PreAbstractSimplicialComplex V} (hcard : ∀ s ∈ C, s.card ≤ 2)
    (hnb : ∀ v ∈ C.vertices, ∃ a b, neighbours C v = {a, b}) :
    C ⊓ boundary K 2 = boundary C 1 ↔ (∀ e ∈ C, e.card = 2 → e ∉ boundary K 2) ∧
      ∀ v ∈ C.vertices, ({v} ∈ boundary K 2 → (neighbours C v).ncard = 1) ∧
        ({v} ∉ boundary K 2 → (neighbours C v).ncard = 2) := by
  constructor
  · intro h
    have hb : ∀ s ∈ C, (s ∈ boundary K 2 ↔ s ∈ boundary C 1) := fun s hs => by
      rw [← h]
      exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
    refine ⟨fun e he hc he' => ?_, fun v hv => ?_⟩
    · obtain ⟨v, rfl, -⟩ := mem_boundary_iff.mp ((hb e he).mp he')
      simp at hc
    · have hv' : ({v} : Finset V) ∈ boundary C 1 ↔ ∃ a, neighbours C v = {a} := by
        rw [mem_boundary_iff, ← existsUnique_edge_iff v]
        exact ⟨fun ⟨w, hw, _, h⟩ => Finset.singleton_injective hw ▸ h, fun h => ⟨v, rfl, hv, h⟩⟩
      rw [hb _ hv, hv', ← Set.ncard_eq_one]
      refine ⟨id, fun h₁ => ?_⟩
      obtain ⟨a, b, hab⟩ := hnb v hv
      have hne : a ≠ b := fun h => h₁ (by simp [hab, h])
      rw [hab, Set.ncard_pair hne]
  · rintro ⟨hint, hdeg⟩
    refine SetLike.ext fun s => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hs, hs'⟩ : s ∈ C ∧ s ∈ boundary K 2 := h
      have h₁ := Finset.card_pos.mpr (C.isRelLowerSet_faces hs).1
      have h₂ := hcard s hs
      have h₃ : s.card ≠ 2 := fun hc => hint s hs hc hs'
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      exact mem_boundary_iff.mpr ⟨v, rfl, hs,
        (existsUnique_edge_iff v).mpr (Set.ncard_eq_one.mp ((hdeg v hs).1 hs'))⟩
    · obtain ⟨v, rfl, hs, hu⟩ := mem_boundary_iff.mp h
      refine ⟨hs, by_contra fun hs' => ?_⟩
      have h₁ := Set.ncard_eq_one.mpr ((existsUnique_edge_iff v).mp hu)
      have h₂ := (hdeg v hs).2 hs'
      omega

/-! ### Complexes on finitely many vertices -/

section Spanned

variable {n : ℕ}

/-- The complex on `n` vertices with the maximal simplices `S`. -/
def spanned (S : Finset (Finset (Fin n))) : PreAbstractSimplicialComplex (Fin n) where
  faces := {t | t.Nonempty ∧ ∃ s ∈ S, t ⊆ s}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hrs hr =>
    ⟨hr, h.2.imp fun _ hs => ⟨hs.1, hrs.trans hs.2⟩⟩⟩

instance (S : Finset (Finset (Fin n))) (t : Finset (Fin n)) : Decidable (t ∈ spanned S) :=
  inferInstanceAs (Decidable (t.Nonempty ∧ ∃ s ∈ S, t ⊆ s))

instance (S : Finset (Finset (Fin n))) (t : Finset (Fin n)) (m : ℕ) :
    Decidable (t ∈ boundary (spanned S) m) :=
  inferInstanceAs (Decidable (t.Nonempty ∧ ∃ e, e ∈ spanned S ∧ t ⊆ e ∧ e.card = m ∧
    ∃ u, (u ∈ spanned S ∧ e ⊆ u ∧ u.card = m + 1) ∧
      ∀ y, y ∈ spanned S ∧ e ⊆ y ∧ y.card = m + 1 → y = u))

/-- The number of edges at the vertex `v`. -/
def degree (S : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => w ≠ v ∧ ∃ e, e ∈ spanned S ∧ v ∈ e ∧ w ∈ e).card

theorem ncard_neighbours (S : Finset (Finset (Fin n))) (v : Fin n) :
    (neighbours (spanned S) v).ncard = degree S v := by
  rw [degree, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun w => by simp [neighbours])

theorem exists_neighbours_eq (S : Finset (Finset (Fin n)))
    (h : ∀ v, {v} ∈ spanned S → degree S v = 1 ∨ degree S v = 2) :
    ∀ v ∈ (spanned S).vertices, ∃ a b, neighbours (spanned S) v = {a, b} := by
  intro v hv
  rcases h v hv with h | h <;> rw [← ncard_neighbours] at h
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
    exact ⟨a, a, by simpa using ha⟩
  · obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.mp h
    exact ⟨a, b, hab⟩

end Spanned

end Published2.Links.SimplicialCurve
