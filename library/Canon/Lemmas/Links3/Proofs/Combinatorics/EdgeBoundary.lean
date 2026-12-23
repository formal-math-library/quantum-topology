import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.CombinatorialMap.Homology
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The boundary of a chain of edges modulo 2

The sum of a function over the edges at a vertex is the official boundary of a chain of edges
modulo 2, on combinatorial maps without loops and multiple edges. Every finite set of edges is
that of such a map.
-/

open Finset

namespace Published3.Links.TriangleSurface

/-- A finite set has a permutation whose cycles are the fibres of a given function. -/
theorem exists_perm_sameCycle_iff {D V : Type*} [Finite D] (f : D → V) :
    ∃ r : Equiv.Perm D, ∀ d d', f d = f d' ↔ r.SameCycle d d' := by
  choose s hs _ using fun v => (Set.toFinite {d | f d = v}).countable.exists_cycleOn
  have hf : ∀ d, f (s (f d) d) = f d := fun d => (hs (f d)).1.mapsTo rfl
  have hinj : Function.Injective fun d => s (f d) d := fun d d' h => by
    have h' : f d = f d' := by rw [← hf d, ← hf d']; exact congrArg f h
    have h'' : s (f d) d = s (f d') d' := h
    rw [h'] at h''
    exact (s _).injective h''
  let r : Equiv.Perm D := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hr : ∀ (n : ℕ) (d : D), f ((r ^ n) d) = f d ∧ (r ^ n) d = (s (f d) ^ n) d := fun n d => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih.2]
      have h : r ((r ^ n) d) = s (f ((r ^ n) d)) ((r ^ n) d) := rfl
      rw [h, hf, ih.1]
      exact ⟨rfl, rfl⟩
  refine ⟨r, fun d d' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, hn⟩ := ((hs (f d)).2 rfl (show f d' = f d from h.symm)).exists_nat_pow_eq
    exact ⟨n, (hr n d).2.trans hn⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact (hr n d).1.symm

universe u

variable {α : Type u} [DecidableEq α]

/-- The vertices, the edges and the ends of the edges of a finite set of edges are those of a
combinatorial map. -/
theorem exists_combinatorialMap {Z : Finset (Finset α)} (hZ : ∀ e ∈ Z, e.card = 2) :
    ∃ (D : Type u) (_ : Fintype D) (F : Type u)
      (M : CombinatorialMapB D (Canon.TriangleSurface.vertices Z) Z F),
      ∀ d, (M.edge d : Finset α) = {(M.vert d : α), (M.vert (M.flip d) : α)} := by
  let V := Canon.TriangleSurface.vertices Z
  let D := {p : V × V // ({p.1.1, p.2.1} : Finset α) ∈ Z}
  let flip : Equiv.Perm D :=
    ((Equiv.prodComm V V).subtypeEquiv fun p => by rw [pair_comm]; rfl)
  obtain ⟨rot, hrot⟩ := exists_perm_sameCycle_iff fun d : D => d.1.1
  have hne : ∀ d : D, d.1.1 ≠ d.1.2 := fun d h => by
    have := hZ _ d.2
    rw [h, pair_eq_singleton, card_singleton] at this
    omega
  have hsurj : ∀ e ∈ Z, ∀ v ∈ e, ∃ d : D, d.1.1.1 = v ∧ {d.1.1.1, d.1.2.1} = e := by
    intro e he v hv
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hZ e he)
    have hmem : ∀ w ∈ ({a, b} : Finset α), w ∈ V := fun w hw =>
      Canon.TriangleSurface.mem_vertices.2 ⟨_, he, hw⟩
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨⟨(⟨v, hmem v (by simp)⟩, ⟨b, hmem b (by simp)⟩), he⟩, rfl, rfl⟩
    · rw [mem_singleton] at hv
      subst hv
      exact ⟨⟨(⟨v, hmem v (by simp)⟩, ⟨a, hmem a (by simp)⟩), by rwa [pair_comm]⟩, rfl,
        pair_comm _ _⟩
  refine ⟨D, Fintype.ofFinite D, Quotient (Equiv.Perm.SameCycle.setoid (rot⁻¹ * flip)),
    { rot := rot
      flip := flip
      vert := fun d => d.1.1
      edge := fun d => ⟨_, d.2⟩
      face := Quotient.mk _
      flip_flip := fun d => rfl
      flip_ne := fun d h => hne d (congrArg (fun d : D => d.1.2) h)
      vert_surjective := fun v => by
        obtain ⟨e, he, hv⟩ := Canon.TriangleSurface.mem_vertices.1 v.2
        obtain ⟨d, hd, -⟩ := hsurj e he v hv
        exact ⟨d, Subtype.ext hd⟩
      edge_surjective := fun e => by
        obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.1.card by rw [hZ _ e.2]; omega)
        obtain ⟨d, -, hd⟩ := hsurj e e.2 v hv
        exact ⟨d, Subtype.ext hd⟩
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := hrot
      edge_eq_iff := fun d d' => by
        obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ := d
        obtain ⟨⟨⟨a', _⟩, ⟨b', _⟩⟩, _⟩ := d'
        rw [Subtype.mk.injEq, ← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]
        simp only [flip, D, V, Equiv.subtypeEquiv_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Subtype.mk.injEq, Prod.mk.injEq]
        tauto
      face_eq_iff := fun d d' => Quotient.eq }, fun d => rfl⟩

/-- On a combinatorial map without loops and multiple edges the official boundary of a chain of
edges modulo 2 is its sum over the edges at each vertex. An edge is given by the set of its two
ends. -/
theorem boundary_eq_edgeSum {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V]
    [DecidableEq E] (M : CombinatorialMapB D V E F) (ι : V ↪ α) {ends : E → Finset α}
    (hinj : Function.Injective ends) (h2 : ∀ e, (ends e).card = 2)
    (hends : ∀ d, ends (M.edge d) = {ι (M.vert d), ι (M.vert (M.flip d))})
    (z : Finset α → ZMod 2) (v : V) :
    M.boundary (fun e => z (ends e)) v =
      Canon.TriangleSurface.edgeSum (univ.image ends) z (ι v) := by
  have hstar : ∀ e, M.star v e = if ι v ∈ ends e then 1 else 0 := by
    intro e
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    have hne : M.vert d ≠ M.vert (M.flip d) := fun h => by
      have := h2 (M.edge d)
      rw [hends, h, pair_eq_singleton, card_singleton] at this
      omega
    classical
    have hmem : ∀ d', M.vert d' = v ∧ M.edge d' = M.edge d ↔
        M.vert d = v ∧ d' = d ∨ M.vert (M.flip d) = v ∧ d' = M.flip d := fun d' => by
      rw [eq_comm (a := M.edge d'), M.edge_eq_iff]
      constructor
      · rintro ⟨h, rfl | rfl⟩ <;> simp [h]
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]
    have hone : ∀ (x : D) [DecidablePred (· = x)], (univ.filter (· = x)).card = 1 :=
      fun x _ => card_eq_one.2 ⟨x, by ext; simp⟩
    rw [CombinatorialMapB.star, hends, filter_congr fun d' _ => hmem d']
    by_cases h : M.vert d = v
    · have h' : M.vert (M.flip d) ≠ v := fun h' => hne (h.trans h'.symm)
      simp [h, h', hone]
    · by_cases h' : M.vert (M.flip d) = v
      · simp [h, h', hone]
      · simp [h, h', eq_comm (a := v)]
  rw [CombinatorialMapB.boundary, Matrix.mulVecLin_apply, Canon.TriangleSurface.edgeSum,
    sum_filter, sum_image fun _ _ _ _ h => hinj h]
  exact sum_congr rfl fun e _ => by
    change M.star v e * z (ends e) = _
    rw [hstar, ite_mul, one_mul, zero_mul]

/-- The sum over the edges at a vertex is the official boundary of a chain of edges modulo 2, for
every finite set of edges: the set is that of a combinatorial map. -/
theorem exists_boundary_eq_edgeSum {Z : Finset (Finset α)} (hZ : ∀ e ∈ Z, e.card = 2) :
    ∃ (D : Type u) (_ : Fintype D) (F : Type u)
      (M : CombinatorialMapB D (Canon.TriangleSurface.vertices Z) Z F),
      (∀ d, (M.edge d : Finset α) = {(M.vert d : α), (M.vert (M.flip d) : α)}) ∧
        ∀ (z : Finset α → ZMod 2) (v : Canon.TriangleSurface.vertices Z),
          Canon.TriangleSurface.edgeSum Z z v = M.boundary (fun e => z e) v := by
  obtain ⟨D, hD, F, M, hM⟩ := exists_combinatorialMap hZ
  refine ⟨D, hD, F, M, hM, fun z v => ?_⟩
  rw [boundary_eq_edgeSum M (Function.Embedding.subtype _) Subtype.val_injective
    (fun e => hZ _ e.2) hM]
  congr 1
  ext e
  simp

/-- On the edges of a finite simplicial complex the sum over the edges at a vertex is the simplicial
boundary of a chain of edges with coefficients modulo 2. -/
theorem simplicialBoundaryMap_apply {β : Type*} [LinearOrder β] (K : AbstractSimplicialComplex β)
    {Z : Finset (Finset β)} (hZ : ∀ e, e ∈ Z ↔ e ∈ K ∧ e.card = 2) {c : K.Simplex 1 →₀ ZMod 2}
    {z : Finset β → ZMod 2} (hc : ∀ e, c e = z e.vertices) (v : K.Simplex 0) (x : β)
    (hx : v.vertices = {x}) :
    AbstractSimplicialComplex.simplicialBoundaryMap K (ZMod 2) 0 c v =
      Canon.TriangleSurface.edgeSum Z z x := by
  have key : ∀ s : K.Simplex 1, (∑ m : Fin 2, ((-1) ^ (m : ℕ) : ℤ) •
      Finsupp.single (s.deleteVertex m) (1 : ZMod 2)) v = if x ∈ s.vertices then 1 else 0 := by
    intro s
    have hne : s.vertex 0 ≠ s.vertex 1 := fun h => by simpa using s.vertex.injective h
    have hs : s.vertices = {s.vertex 0, s.vertex 1} := by
      refine (eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
      · rcases mem_insert.1 hy with rfl | hy
        · exact s.vertex_mem 0
        · exact mem_singleton.1 hy ▸ s.vertex_mem 1
      · rw [s.card_eq, card_pair hne]
    have h0 : s.deleteVertex 0 = v ↔ s.vertex 1 = x := by
      rw [AbstractSimplicialComplex.Simplex.ext_iff, hx]
      change s.vertices.erase _ = _ ↔ _
      rw [hs, erase_insert (by simp [hne]), singleton_inj]
    have h1 : s.deleteVertex 1 = v ↔ s.vertex 0 = x := by
      rw [AbstractSimplicialComplex.Simplex.ext_iff, hx]
      change s.vertices.erase _ = _ ↔ _
      rw [hs, pair_comm, erase_insert (by simp [hne.symm]), singleton_inj]
    classical
    rw [Fin.sum_univ_two, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply, if_congr h0 rfl rfl, if_congr h1 rfl rfl, hs]
    by_cases hx0 : s.vertex 0 = x
    · have hx1 : s.vertex 1 ≠ x := fun h => hne (hx0.trans h.symm)
      simp [hx0, hx1]
    · by_cases hx1 : s.vertex 1 = x
      · simp [hx0, hx1]
      · simp [hx0, hx1, eq_comm (a := x)]
  rw [AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Canon.TriangleSurface.edgeSum, sum_filter]
  have hsub : c.support.image (fun s => s.vertices) ⊆ Z := fun e he => by
    obtain ⟨s, -, rfl⟩ := mem_image.1 he
    exact (hZ _).2 ⟨s.mem, s.card_eq⟩
  rw [← sum_subset hsub fun e he he' => ?_,
    sum_image fun s _ t _ h => AbstractSimplicialComplex.Simplex.ext h, Finsupp.sum]
  · refine sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_apply, key, hc, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · obtain ⟨hK, h2⟩ := (hZ e).1 he
    have h0 : c ⟨e, hK, h2⟩ = 0 := by_contra fun h =>
      he' (mem_image.2 ⟨_, Finsupp.mem_support_iff.2 h, rfl⟩)
    rw [show z e = 0 from (hc ⟨e, hK, h2⟩).symm.trans h0, ite_self]

end Published3.Links.TriangleSurface
