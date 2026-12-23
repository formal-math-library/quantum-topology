import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.CofaceRoles
import Canon.Lemmas.Triangulation.PrismBoundary
import Canon.Lemmas.Triangulation.Prism

/-!
# The roles of the tetrahedra of a cylinder

In an oriented cylinder with at most two 4-simplices on each tetrahedron, the boundary is the top
end minus the bottom end. So a tetrahedron of an end lies on exactly one 4-simplex, and any other
on none or on two, with the basis vector in one and the dual vector in the other. The prism over
a triangulation with at most two tetrahedra on each triangle has at most two 4-simplices on each
tetrahedron.

## Main results

* `LatticeConjectures.mapTetrahedron_top_ne_bottom`: the ends are disjoint.
* `LatticeConjectures.exists_cofaces_end`, `LatticeConjectures.exists_cofaces_inner`: the roles.
* `LatticeConjectures.natCard_cofaces_prism_le_two`: the prism.
-/

namespace LatticeConjectures

open PreAbstractSimplicialComplex TriangulationB CraneYetter

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder)
  {o : T.Orientation 3} (ε : Z.Orientation o)

/-- The ordered tetrahedron of a moved simplex is the moved ordered tetrahedron. -/
theorem mapTetrahedron_ordTetrahedronEquiv {Y : Type*} [TopologicalSpace Y] {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) (t : T.Simplex 3) :
    mapTetrahedron φ hφ (ordTetrahedronEquiv t) = ordTetrahedronEquiv (t.map φ hφ) := by
  apply Subtype.ext
  change (φ (t.vertex 0), φ (t.vertex 1), φ (t.vertex 2), φ (t.vertex 3)) =
    ((t.map φ hφ).vertex 0, (t.map φ hφ).vertex 1, (t.map φ hφ).vertex 2, (t.map φ hφ).vertex 3)
  simp only [Simplex.map_vertex]

/-- Moving simplices by an embedding of vertices is injective. -/
theorem map_simplex_injective {Y : Type*} [TopologicalSpace Y] {W : TriangulationB Y}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) {d : ℕ} :
    Function.Injective fun t : T.Simplex d => t.map φ hφ :=
  fun _ _ h => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

/-- A top copy and a bottom copy of simplices differ: their heights are `1` and `0`. -/
theorem map_top_ne_map_bottom {d : ℕ} (s t : T.Simplex d) :
    s.map Z.top Z.top_mem ≠ t.map Z.bottom Z.bottom_mem := by
  intro h
  have := Z.toSingular_top s stdSimplex.barycenter
  rw [h, Z.toSingular_bottom] at this
  exact zero_ne_one (Prod.mk.inj this).2

/-- The ends of a cylinder share no tetrahedron. -/
theorem mapTetrahedron_top_ne_bottom
    (τ τ' : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    mapTetrahedron Z.top Z.top_mem τ ≠ mapTetrahedron Z.bottom Z.bottom_mem τ' := by
  obtain ⟨s, rfl⟩ := ordTetrahedronEquiv.surjective τ
  obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective τ'
  intro h
  exact map_top_ne_map_bottom Z s t (ordTetrahedronEquiv.injective
    ((mapTetrahedron_ordTetrahedronEquiv Z.top Z.top_mem s).symm.trans
      (h.trans (mapTetrahedron_ordTetrahedronEquiv Z.bottom Z.bottom_mem t))))

/-- Different vertices give different faces. -/
theorem face_eq_face_iff {d : ℕ} (s : T.Simplex (d + 1)) (i j : Fin (d + 2)) :
    s.face i = s.face j ↔ i = j :=
  ⟨fun h => eq_of_erase_vertex_eq s (congrArg Subtype.val h), fun h => h ▸ rfl⟩

/-- The coefficient `±1` of a face in the boundary of a signed 4-simplex tells its role. -/
theorem isBasisFace_or_isDualFace (t : Z.toTriangulationB.Simplex 3)
    (s : Z.toTriangulationB.Simplex 4) (i : Fin 5) (hi : s.face i = t) :
    ((-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) = 1 →
      IsBasisFace (∃ s' : Z.toTriangulationB.Simplex 4,
          (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧ ε.sign s' = 1)
        (ordTetrahedronEquiv t) (ordFourSimplexEquiv s)) ∧
    ((-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) = -1 →
      IsDualFace (∃ s' : Z.toTriangulationB.Simplex 4,
          (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧ ε.sign s' = 1)
        (ordTetrahedronEquiv t) (ordFourSimplexEquiv s)) := by
  have hpos : (∃ s' : Z.toTriangulationB.Simplex 4,
      (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧ ε.sign s' = 1) ↔ ε.sign s = 1 :=
    ⟨fun ⟨s', h, h1⟩ => by
      rwa [← simplex_eq_of_vertex_eq fun i => (h i).trans (toFun_ordFourSimplexEquiv s i)],
    fun h => ⟨s, fun i => (toFun_ordFourSimplexEquiv s i).symm, h⟩⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
  simp only [IsBasisFace, IsDualFace, hpos, h0, h1, h2, h3, h4, ← hi, EmbeddingLike.apply_eq_iff_eq,
    face_eq_face_iff]
  rcases Int.units_eq_one_or (ε.sign s) with h | h <;> rw [h] <;> clear hi <;> revert i <;> decide

/-- The 4-simplices on a tetrahedron, when there are at most two: if the boundary has a
coefficient `±1` there, one; if `0`, none or two of opposite roles. -/
theorem exists_cofaces
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (t : Z.toTriangulationB.Simplex 3) (c : ℤ) (hc : c = 0 ∨ c = 1 ∨ c = -1)
    (hsum : ∑ᶠ s : T.Simplex 3,
      ((if s.1.map Z.top.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map Z.bottom.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0)) = c) :
    let P := fun ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex =>
      ∃ s : Z.toTriangulationB.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1
    let τ := ordTetrahedronEquiv t
    (c ≠ 0 → ∃ ξ, (c = 1 ∧ IsBasisFace (P ξ) τ ξ ∨ c = -1 ∧ IsDualFace (P ξ) τ ξ) ∧
      ∀ ξ' ≠ ξ, ¬ IsFaceOf τ ξ') ∧
    (c = 0 → (∀ ξ, ¬ IsFaceOf τ ξ) ∨ ∃ ξ₁ ξ₂, ξ₁ ≠ ξ₂ ∧ IsBasisFace (P ξ₁) τ ξ₁ ∧
      IsDualFace (P ξ₂) τ ξ₂ ∧ ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf τ ξ) := by
  classical
  intro P τ
  set F := Finset.univ.filter fun p : Z.toTriangulationB.Simplex 4 × Fin 5 => p.1.face p.2 = t
  let w : Z.toTriangulationB.Simplex 4 × Fin 5 → ℤ := fun p =>
    (-1) ^ (p.2 : ℕ) * ((ε.sign p.1 : ℤˣ) : ℤ)
  have hmem : ∀ p, p ∈ F ↔ p.1.face p.2 = t := fun p => by simp [F]
  have hw : ∀ p, w p = 1 ∨ w p = -1 := fun p => by
    rcases neg_one_pow_eq_or ℤ (p.2 : ℕ) with h | h <;>
      rcases Int.units_eq_one_or (ε.sign p.1) with h' | h' <;> simp [w, h, h']
  have hcard : F.card ≤ 2 := by
    refine le_trans ?_ ((Nat.card_eq_fintype_card (α := {s : Z.toTriangulationB.Simplex 4 //
      t.1 ⊆ s.1})).symm.trans_le (h2 t))
    rw [Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
    · simp [← (hmem p).1 hp, Simplex.face, Finset.erase_subset]
    · obtain ⟨s, i⟩ := p
      obtain ⟨s', j⟩ := q
      obtain rfl : s = s' := h
      exact Prod.ext rfl
        ((face_eq_face_iff s i j).1 (((hmem _).1 hp).trans ((hmem _).1 hq).symm))
  have hwsum : ∑ p ∈ F, w p = c := by
    rw [← hsum, ← ε.boundary_eq t.1 t.2.1, finsum_eq_sum_of_fintype, Finset.sum_filter,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
      if_congr Subtype.ext_iff rfl rfl
  have hface : ∀ ξ, IsFaceOf τ ξ → ∃ p ∈ F, ordFourSimplexEquiv p.1 = ξ := fun ξ hξ => by
    obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
    obtain ⟨i, hi⟩ := (isFaceOf_ordFourSimplexEquiv_iff t s).1 hξ
    exact ⟨(s, i), (hmem _).2 hi, rfl⟩
  have hrole := fun p (hp : p ∈ F) => isBasisFace_or_isDualFace Z ε t p.1 p.2 ((hmem p).1 hp)
  have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases hcases with h0 | h1 | h2'
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at hwsum
    exact ⟨fun h => absurd hwsum.symm h, fun _ => Or.inl fun ξ hξ => by
      obtain ⟨p, hp, -⟩ := hface ξ hξ
      simp [h0] at hp⟩
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    rw [hp, Finset.sum_singleton] at hwsum
    have hpF : p ∈ F := by simp [hp]
    refine ⟨fun _ => ⟨ordFourSimplexEquiv p.1, (hw p).imp
      (fun h => ⟨hwsum.symm.trans h, (hrole p hpF).1 h⟩)
      fun h => ⟨hwsum.symm.trans h, (hrole p hpF).2 h⟩, fun ξ hne hξ => ?_⟩, fun h => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hface ξ hξ
      rw [hp, Finset.mem_singleton] at hq
      exact hne (by rw [hq])
    · rcases hw p with h' | h' <;> omega
  · obtain ⟨p, q, hpq, hF⟩ := Finset.card_eq_two.1 h2'
    rw [hF, Finset.sum_pair hpq] at hwsum
    have hp := hw p
    have hq := hw q
    refine ⟨fun h => absurd hwsum (by omega), fun h => Or.inr ?_⟩
    obtain ⟨p', q', hF', hp', hq'⟩ : ∃ p' q', F = {p', q'} ∧ w p' = 1 ∧ w q' = -1 := by
      rcases hp with hp | hp
      · exact ⟨p, q, hF, hp, by omega⟩
      · exact ⟨q, p, by rw [hF, Finset.pair_comm], by omega, hp⟩
    have hmp : p' ∈ F := by simp [hF']
    have hmq : q' ∈ F := by simp [hF']
    refine ⟨ordFourSimplexEquiv p'.1, ordFourSimplexEquiv q'.1, fun e => ?_,
      (hrole p' hmp).1 hp', (hrole q' hmq).2 hq', fun ξ h₁ h₂ hξ => ?_⟩
    · obtain ⟨s, i⟩ := p'
      obtain ⟨s', j⟩ := q'
      obtain rfl : s = s' := ordFourSimplexEquiv.injective e
      obtain rfl : i = j :=
        (face_eq_face_iff s i j).1 (((hmem _).1 hmp).trans ((hmem _).1 hmq).symm)
      omega
    · obtain ⟨r, hr, rfl⟩ := hface ξ hξ
      rw [hF', Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h₁ rfl
      · exact h₂ rfl

/-- The top copy of a tetrahedron lies on exactly one 4-simplex, and carries the basis vector there
if the tetrahedron is positive and the dual vector if it is negative. -/
theorem exists_coface_top
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (s : T.Simplex 3) :
    ∃ ξ, ((o.sign s : ℤ) = 1 ∧ IsBasisFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1)
          (ordTetrahedronEquiv (s.map Z.top Z.top_mem)) ξ ∨
        (o.sign s : ℤ) = -1 ∧ IsDualFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1)
          (ordTetrahedronEquiv (s.map Z.top Z.top_mem)) ξ) ∧
      ∀ ξ' ≠ ξ, ¬ IsFaceOf (ordTetrahedronEquiv (s.map Z.top Z.top_mem)) ξ' := by
  classical
  refine (exists_cofaces Z ε h2 _ (o.sign s : ℤ) (Or.inr ?_) ?_).1 (Units.ne_zero _)
  · rcases Int.units_eq_one_or (o.sign s) with h | h <;> simp [h]
  rw [finsum_eq_single _ s fun r hr => ?_]
  · exact (congrArg₂ (· - ·) (if_pos rfl)
      (if_neg fun h => map_top_ne_map_bottom Z s s (Subtype.ext h.symm))).trans (sub_zero _)
  · exact (congrArg₂ (· - ·)
      (if_neg fun h => hr (map_simplex_injective Z.top Z.top_mem (Subtype.ext h)))
      (if_neg fun h => map_top_ne_map_bottom Z s r (Subtype.ext h.symm))).trans (sub_zero _)

/-- The bottom copy of a tetrahedron lies on exactly one 4-simplex, and carries the dual vector
there if the tetrahedron is positive and the basis vector if it is negative. -/
theorem exists_coface_bottom
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (s : T.Simplex 3) :
    ∃ ξ, (-(o.sign s : ℤ) = 1 ∧ IsBasisFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1)
          (ordTetrahedronEquiv (s.map Z.bottom Z.bottom_mem)) ξ ∨
        -(o.sign s : ℤ) = -1 ∧ IsDualFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1)
          (ordTetrahedronEquiv (s.map Z.bottom Z.bottom_mem)) ξ) ∧
      ∀ ξ' ≠ ξ, ¬ IsFaceOf (ordTetrahedronEquiv (s.map Z.bottom Z.bottom_mem)) ξ' := by
  classical
  refine (exists_cofaces Z ε h2 _ (-(o.sign s : ℤ)) (Or.inr ?_) ?_).1
    (neg_ne_zero.2 (Units.ne_zero _))
  · rcases Int.units_eq_one_or (o.sign s) with h | h <;> simp [h]
  rw [finsum_eq_single _ s fun r hr => ?_]
  · exact (congrArg₂ (· - ·) (if_neg fun h => map_top_ne_map_bottom Z s s (Subtype.ext h))
      (if_pos rfl)).trans (zero_sub _)
  · exact (congrArg₂ (· - ·) (if_neg fun h => map_top_ne_map_bottom Z r s (Subtype.ext h))
      (if_neg fun h => hr (map_simplex_injective Z.bottom Z.bottom_mem (Subtype.ext h)))).trans
        (sub_zero _)

/-- A tetrahedron of an end of a cylinder lies on exactly one 4-simplex. -/
theorem exists_cofaces_end
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    {τ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (hτ : τ ∈ Set.range (mapTetrahedron Z.top Z.top_mem) ∪
      Set.range (mapTetrahedron Z.bottom Z.bottom_mem)) :
    ∃ ξ, (IsBasisFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1) τ ξ ∨
        IsDualFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ.toFun i) ∧ ε.sign s = 1) τ ξ) ∧
      ∀ ξ' ≠ ξ, ¬ IsFaceOf τ ξ' := by
  rcases hτ with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> obtain ⟨s, rfl⟩ := ordTetrahedronEquiv.surjective x <;>
    rw [mapTetrahedron_ordTetrahedronEquiv]
  · exact (exists_coface_top Z ε h2 s).imp fun _ h => ⟨h.1.imp And.right And.right, h.2⟩
  · exact (exists_coface_bottom Z ε h2 s).imp fun _ h => ⟨h.1.imp And.right And.right, h.2⟩

/-- An inner tetrahedron of a cylinder lies on no 4-simplex or on two of opposite roles. -/
theorem exists_cofaces_inner
    (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
      Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    {τ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (hτ : τ ∉ Set.range (mapTetrahedron Z.top Z.top_mem) ∪
      Set.range (mapTetrahedron Z.bottom Z.bottom_mem)) :
    (∀ ξ, ¬ IsFaceOf τ ξ) ∨ ∃ ξ₁ ξ₂, ξ₁ ≠ ξ₂ ∧
      IsBasisFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ₁.toFun i) ∧ ε.sign s = 1) τ ξ₁ ∧
      IsDualFace (∃ s : Z.toTriangulationB.Simplex 4,
          (∀ i, s.vertex i = ξ₂.toFun i) ∧ ε.sign s = 1) τ ξ₂ ∧
      ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf τ ξ := by
  classical
  obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective τ
  refine (exists_cofaces Z ε h2 t 0 (Or.inl rfl) ?_).2 rfl
  refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
  rw [if_neg fun h => hτ (Or.inl ⟨ordTetrahedronEquiv s, ?_⟩),
    if_neg fun h => hτ (Or.inr ⟨ordTetrahedronEquiv s, ?_⟩), sub_zero]
  all_goals
    rw [mapTetrahedron_ordTetrahedronEquiv]
    exact congrArg _ (Subtype.ext h)

section Layers

variable {n : ℕ}

/-- If no top copy in a set of vertices of the prism comes before a bottom copy, at most one
vertex is in both layers. -/
theorem prism_eq_of_mem_layers {r : Finset (Fin (n + n))}
    (hr : ∀ a b : Fin n, Fin.natAdd n a ∈ r → Fin.castAdd n b ∈ r → b ≤ a) {a b : Fin n}
    (ha : a ∈ prismBottom r ∩ prismTop r) (hb : b ∈ prismBottom r ∩ prismTop r) : a = b := by
  simp only [Finset.mem_inter, mem_prismBottom, mem_prismTop] at ha hb
  exact le_antisymm (hr b a hb.2 ha.1) (hr a b ha.2 hb.1)

/-- Five vertices of the prism over at most four vertices have one vertex in both layers, and
lie over four. -/
theorem exists_mem_layers {r : Finset (Fin (n + n))}
    (hr : ∀ a b : Fin n, Fin.natAdd n a ∈ r → Fin.castAdd n b ∈ r → b ≤ a) (h5 : r.card = 5)
    (h4 : (r.image (prismProj n)).card ≤ 4) :
    ∃ m, m ∈ prismBottom r ∩ prismTop r ∧ (r.image (prismProj n)).card = 4 := by
  have hu := Finset.card_union_add_card_inter (prismBottom r) (prismTop r)
  have hc := card_eq_card_prismBottom_add r
  have hone : (prismBottom r ∩ prismTop r).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => prism_eq_of_mem_layers hr ha hb
  rw [image_prismProj] at h4 ⊢
  obtain ⟨m, hm⟩ := Finset.card_pos.1 (show 0 < (prismBottom r ∩ prismTop r).card by omega)
  exact ⟨m, hm, by omega⟩

/-- Four vertices of the prism lie over four, or over three and one of them in both layers. -/
theorem card_image_eq_or_exists_mem_layers {r : Finset (Fin (n + n))}
    (hr : ∀ a b : Fin n, Fin.natAdd n a ∈ r → Fin.castAdd n b ∈ r → b ≤ a) (h4 : r.card = 4) :
    (r.image (prismProj n)).card = 4 ∨
      (r.image (prismProj n)).card = 3 ∧ ∃ c, c ∈ prismBottom r ∩ prismTop r := by
  have hu := Finset.card_union_add_card_inter (prismBottom r) (prismTop r)
  have hc := card_eq_card_prismBottom_add r
  have hone : (prismBottom r ∩ prismTop r).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => prism_eq_of_mem_layers hr ha hb
  rw [image_prismProj]
  rcases hone.eq_or_lt with h | h
  · exact Or.inr ⟨by omega, Finset.card_pos.1 (by omega)⟩
  · exact Or.inl (by omega)

/-- Two sets of vertices of the prism over one set with the vertex `m` in both layers, in which
no top copy comes before a bottom copy, are equal. -/
theorem prism_ext_of_mem {s s' : Finset (Fin (n + n))}
    (hs : ∀ a b : Fin n, Fin.natAdd n a ∈ s → Fin.castAdd n b ∈ s → b ≤ a)
    (hs' : ∀ a b : Fin n, Fin.natAdd n a ∈ s' → Fin.castAdd n b ∈ s' → b ≤ a)
    (himg : s.image (prismProj n) = s'.image (prismProj n)) {m : Fin n}
    (hm : m ∈ prismBottom s ∩ prismTop s) (hm' : m ∈ prismBottom s' ∩ prismTop s') : s = s' := by
  have key : ∀ r : Finset (Fin (n + n)),
      (∀ a b : Fin n, Fin.natAdd n a ∈ r → Fin.castAdd n b ∈ r → b ≤ a) →
      m ∈ prismBottom r ∩ prismTop r →
      prismBottom r = (r.image (prismProj n)).filter (· ≤ m) ∧
        prismTop r = (r.image (prismProj n)).filter (m ≤ ·) := by
    intro r hord hmr
    rw [Finset.mem_inter, mem_prismBottom, mem_prismTop] at hmr
    constructor <;> ext a <;>
      simp only [image_prismProj, Finset.mem_filter, Finset.mem_union, mem_prismBottom,
        mem_prismTop]
    · refine ⟨fun h => ⟨Or.inl h, hord m a hmr.2 h⟩, fun h => h.1.elim id fun h' => ?_⟩
      rw [le_antisymm h.2 (hord a m h' hmr.1)]
      exact hmr.1
    · refine ⟨fun h => ⟨Or.inr h, hord a m h hmr.1⟩, fun h => h.1.elim (fun h' => ?_) id⟩
      rw [le_antisymm (hord m a hmr.2 h') h.2]
      exact hmr.2
  obtain ⟨h1, h1'⟩ := key s hs hm
  obtain ⟨h2, h2'⟩ := key s' hs' hm'
  exact prism_ext (by rw [h1, h2, himg]) (by rw [h1', h2', himg])

/-- Two enlargements of `r` over one set, with their vertices in both layers in one layer of
`r`, are equal. -/
theorem prism_coface_eq {r s s' : Finset (Fin (n + n))}
    (hs : ∀ a b : Fin n, Fin.natAdd n a ∈ s → Fin.castAdd n b ∈ s → b ≤ a)
    (hs' : ∀ a b : Fin n, Fin.natAdd n a ∈ s' → Fin.castAdd n b ∈ s' → b ≤ a)
    (hrs : r ⊆ s) (hrs' : r ⊆ s') (himg : s.image (prismProj n) = s'.image (prismProj n))
    {m m' : Fin n} (hm : m ∈ prismBottom s ∩ prismTop s) (hm' : m' ∈ prismBottom s' ∩ prismTop s')
    (hmr : m ∈ r.image (prismProj n)) (hmr' : m' ∈ r.image (prismProj n))
    (hside : m ∈ prismBottom r ↔ m' ∈ prismBottom r) : s = s' := by
  suffices h : m = m' by exact prism_ext_of_mem hs hs' himg hm (h ▸ hm')
  simp only [image_prismProj, Finset.mem_union, Finset.mem_inter, mem_prismBottom,
    mem_prismTop] at hm hm' hmr hmr' hside
  by_cases hb : Fin.castAdd n m ∈ r
  · exact le_antisymm (hs' m' m hm'.2 (hrs' hb)) (hs m m' hm.2 (hrs (hside.1 hb)))
  · exact le_antisymm (hs m' m (hrs (hmr'.resolve_left (mt hside.2 hb))) hm.1)
      (hs' m m' (hrs' (hmr.resolve_left hb)) hm'.1)

end Layers

variable (T) in

/-- In the prism over a triangulation of dimension at most three with at most two tetrahedra on
each triangle every tetrahedron lies on at most two 4-simplices. -/
theorem natCard_cofaces_prism_le_two (hT : ∀ s ∈ T.faces, s.card ≤ 4)
    (h2 : ∀ t : T.Simplex 2, Nat.card {s : T.Simplex 3 // t.1 ⊆ s.1} ≤ 2)
    (t : T.prism.toTriangulationB.Simplex 3) :
    Nat.card {s : T.prism.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2 := by
  classical
  let n := T.numVertices
  let U := {s : T.prism.toTriangulationB.Simplex 4 // t.1 ⊆ s.1}
  have hord := fun (u : U) => (T.mem_prism_faces_iff.1 u.1.2.1).2
  choose m hm hfour using fun u : U =>
    exists_mem_layers (n := n) (hord u) u.1.2.2 (hT _ (T.mem_prism_faces_iff.1 u.1.2.1).1)
  have hmem := T.mem_prism_faces_iff.1 t.2.1
  rcases card_image_eq_or_exists_mem_layers (n := n) hmem.2 t.2.2 with h | ⟨h, c, hc⟩
  · have himg : ∀ u : U, Finset.image (prismProj n) u.1.1 = Finset.image (prismProj n) t.1 :=
      fun u => (Finset.eq_of_subset_of_card_le (Finset.image_subset_image u.2)
        ((hfour u).trans h.symm).le).symm
    have hmt : ∀ u : U, m u ∈ Finset.image (prismProj n) t.1 := fun u => by
      rw [← himg u]
      exact Finset.mem_image.2
        ⟨Fin.castAdd n (m u), mem_prismBottom.1 (Finset.mem_inter.1 (hm u)).1,
          prismProj_castAdd n _⟩
    refine (Nat.card_le_card_of_injective (fun u : U => decide (m u ∈ prismBottom (n := n) t.1))
      fun u u' e => Subtype.ext (Subtype.ext ?_)).trans (by simp)
    exact prism_coface_eq (n := n) (hord u) (hord u') u.2 u'.2 ((himg u).trans (himg u').symm)
      (hm u) (hm u') (hmt u) (hmt u') (decide_eq_decide.1 e)
  · let t' : T.Simplex 2 := ⟨Finset.image (prismProj n) t.1, hmem.1, h⟩
    refine (Nat.card_le_card_of_injective
      (fun u : U => (⟨⟨Finset.image (prismProj n) u.1.1, (T.mem_prism_faces_iff.1 u.1.2.1).1,
        hfour u⟩, Finset.image_subset_image u.2⟩ : {s : T.Simplex 3 // t'.1 ⊆ s.1}))
      fun u u' e => Subtype.ext (Subtype.ext ?_)).trans (h2 t')
    have hcm : ∀ v : U, c ∈ prismBottom (n := n) v.1.1 ∩ prismTop (n := n) v.1.1 := fun v =>
      Finset.mem_inter.2
        ⟨mem_prismBottom.2 (v.2 (mem_prismBottom.1 (Finset.mem_inter.1 hc).1)),
          mem_prismTop.2 (v.2 (mem_prismTop.1 (Finset.mem_inter.1 hc).2))⟩
    exact prism_ext_of_mem (n := n) (hord u) (hord u') (congrArg (fun x => x.1.1) e)
      (hcm u) (hcm u')

end LatticeConjectures
