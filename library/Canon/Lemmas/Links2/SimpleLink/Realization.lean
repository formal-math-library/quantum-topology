/-
The links of the vertices of a triangulated polyhedron as drawn graphs.
-/
import Canon.Lemmas.Links2.SimpleLink.Drawing
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Published2.PureComplex
import Canon.SimplicialComplex.SingularManifold

/-!
# The links of the vertices of a triangulated polyhedron

The geometric realisation of a finite complex of vertices and edges is a drawing of the graph of its
edges.  So the number of vertices with three edges depends on the space alone.

## Main results

* `Published2.Links.SimpleLink.nonempty_homeomorph_simplexEdge`: the realisation is drawn with the
  edges of a simplex.
* `Published2.Links.SimpleLink.ncard_three_eq`: homeomorphic drawings have the same number of
  vertices with three arcs.
* `Published2.Links.SimpleLink.ncard_isTripleEdge_eq`: the number of triple edges at a vertex of a
  polyhedron depends on its link alone.
-/

noncomputable section

open Set Topology Convexity
open Published2.SimpleLink Published2.Links.SpineComplex

namespace Published2.Links.SimpleLink

/-! ### The realisation of a graph -/

section Realization

variable {V I : Type*} [DecidableEq V] {L : PreAbstractSimplicialComplex V} {ends : I → V × V}

/-- The geometric realisation of a finite complex, all of whose simplices lie in given edges, is the
union of these edges. -/
theorem nonempty_homeomorph_simplexEdge (hL : L.faces.Finite) (hne : ∀ i, (ends i).1 ≠ (ends i).2)
    (hmem : ∀ i, {(ends i).1, (ends i).2} ∈ L.faces)
    (hall : ∀ s ∈ L.faces, ∃ i, s ⊆ {(ends i).1, (ends i).2}) :
    Nonempty (SimplicialRealization L ≃ₜ
      (⋃ i, simplexEdge (ends i) '' Icc (-1) 1 : Set (V → ℝ))) := by
  have := SimplicialRealization.compactSpace hL
  let f : SimplicialRealization L → V → ℝ := fun x v => x.1.weights v
  have hf : IsClosedEmbedding f :=
    (continuous_pi SimplicialRealization.continuous_weights).isClosedEmbedding fun _ _ h =>
      Subtype.ext (StdSimplex.ext (DFunLike.coe_injective h))
  have hr : range f = ⋃ i, simplexEdge (ends i) '' Icc (-1) 1 := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := hall _ x.2
      have h1 : x.1.weights (ends i).1 + x.1.weights (ends i).2 = 1 := by
        rw [← x.1.total, Finsupp.sum_of_support_subset _ hi _ fun _ _ => rfl,
          Finset.sum_pair (hne i)]
      refine ⟨i, x.1.weights (ends i).2 - x.1.weights (ends i).1,
        ⟨by linarith [x.1.weights_nonneg (ends i).2],
          by linarith [x.1.weights_nonneg (ends i).1]⟩, ?_⟩
      funext k
      rcases eq_or_ne k (ends i).1 with rfl | h2
      · simp [simplexEdge, hne i, f]
        linarith
      rcases eq_or_ne k (ends i).2 with rfl | h3
      · simp [simplexEdge, (hne i).symm, f]
        linarith
      · have h4 : x.1.weights k = 0 := Finsupp.notMem_support_iff.1 fun h => by
          simpa [h2, h3] using hi h
        simp [simplexEdge, h2, h3, f, h4]
    · rintro ⟨i, u, hu, rfl⟩
      let w : V →₀ ℝ := .single (ends i).1 ((1 - u) / 2) + .single (ends i).2 ((1 + u) / 2)
      have h1 : (w : V → ℝ) = simplexEdge (ends i) u := by
        simp [w, simplexEdge, Finsupp.single_eq_pi_single]
      have h2 : w.support ⊆ {(ends i).1, (ends i).2} :=
        Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_single_subset
          Finsupp.support_single_subset)
      let x : StdSimplex ℝ V := ⟨w, ?_, ?_⟩
      · exact ⟨⟨x, (L.isRelLowerSet_faces (hmem i)).2 h2
          (StdSimplex.support_weights_nonempty _)⟩, h1⟩
      · refine fun v => add_nonneg ?_ ?_
        · exact Finsupp.single_nonneg.2 (by linarith [hu.2]) v
        · exact Finsupp.single_nonneg.2 (by linarith [hu.1]) v
      · rw [Finsupp.sum_of_support_subset _ h2 _ fun _ _ => rfl, Finset.sum_pair (hne i), h1]
        simp [simplexEdge, hne i, (hne i).symm]
        ring
  exact ⟨hf.isEmbedding.toHomeomorph.trans (.setCongr hr)⟩

end Realization

/-! ### The number of vertices with three arcs -/

section Count

variable {V I V' I' E : Type*} [TopologicalSpace E] [T2Space E] [Finite I] [Finite I']
  {ends : I → V × V} {p : V → E} {γ : I → ℝ → E} {ends' : I' → V' × V'} {p' : V' → E}
  {γ' : I' → ℝ → E}

theorem image_three_subset (h : IsDrawing ends p γ) (h' : IsDrawing ends' p' γ')
    (hS : ⋃ i, γ i '' Icc (-1) 1 = ⋃ i, γ' i '' Icc (-1) 1) :
    p '' {a | Nat.card (ArcsAt ends a) = 3} ⊆ p' '' {a | Nat.card (ArcsAt ends' a) = 3} := by
  rintro _ ⟨a, ha : Nat.card (ArcsAt ends a) = 3, rfl⟩
  have hne : Nonempty (ArcsAt ends a) := (Nat.card_pos_iff.1 (ha ▸ three_pos)).1
  have hpa : p a ∈ ⋃ i, γ i '' Icc (-1) 1 := by
    obtain ⟨i, rfl | rfl⟩ := hne
    exacts [mem_iUnion.2 ⟨i, -1, by simp, h.start i⟩, mem_iUnion.2 ⟨i, 1, by simp, h.stop i⟩]
  obtain ⟨j, v, hv, hjv⟩ := mem_iUnion.1 (hS ▸ hpa)
  have key : ∀ a', Nonempty (ArcsAt ends' a') → γ' j v = p' a' →
      p a ∈ p' '' {a | Nat.card (ArcsAt ends' a) = 3} := fun a' hne' he =>
    ⟨a', (card_arcsAt_eq h h' hS hne hne' (hjv.symm.trans he)).symm.trans ha, he.symm.trans hjv⟩
  rcases eq_or_ne v (-1) with rfl | h1
  · exact key _ ⟨j, .inl rfl⟩ (h'.start j)
  rcases eq_or_ne v 1 with rfl | h2
  · exact key _ ⟨j, .inr rfl⟩ (h'.stop j)
  have := card_arcsAt_eq_two h h' hS hne ⟨hv.1.lt_of_ne h1.symm, hv.2.lt_of_ne h2⟩ hjv.symm
  omega

/-- Homeomorphic drawings have the same number of vertices with three arcs. -/
theorem ncard_three_eq {F : Type*} [TopologicalSpace F] [T2Space F] {p' : V' → F} {γ' : I' → ℝ → F}
    (h : IsDrawing ends p γ) (h' : IsDrawing ends' p' γ')
    (hends : ∀ a, Nonempty (ArcsAt ends' a))
    (e : (⋃ i, γ' i '' Icc (-1) 1 : Set F) ≃ₜ (⋃ i, γ i '' Icc (-1) 1 : Set E)) :
    {a | Nat.card (ArcsAt ends a) = 3}.ncard = {a | Nat.card (ArcsAt ends' a) = 3}.ncard := by
  obtain ⟨q, δ, hδ, hS⟩ := exists_drawing_of_homeomorph h' hends e
  rw [← ncard_image_of_injective _ h.injective, ← ncard_image_of_injective _ hδ.injective,
    (image_three_subset h hδ hS).antisymm (image_three_subset hδ h hS.symm)]

end Count

/-! ### The triple edges at a vertex -/

section TripleEdge

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {v : V}

/-- The triangles at an edge correspond to the edges at a vertex of the link. -/
theorem isTripleEdge_iff_ncard (w : V) : IsTripleEdge K {v, w} ↔
    {e | (e ∈ (K.link {v}).faces ∧ e.card = 2) ∧ w ∈ e}.ncard = 3 := by
  have hv : ∀ e ∈ (K.link {v}).faces, v ∉ e := fun e he => by simpa using he.2.1
  have himg (hvw : v ≠ w) : insert v '' {e | (e ∈ (K.link {v}).faces ∧ e.card = 2) ∧ w ∈ e} =
      {t ∈ PureComplex.facets K 2 | {v, w} ⊆ t} := by
    ext t
    constructor
    · rintro ⟨e, ⟨⟨he, h2⟩, hw⟩, rfl⟩
      refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem (hv e he), h2]⟩, by
        simp [Finset.insert_subset_iff, hw]⟩
      rw [Finset.insert_eq, Finset.union_comm]
      exact he.2.2
    · rintro ⟨⟨ht, h3⟩, hs⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
      have hw : w ∈ t.erase v := Finset.mem_erase.2 ⟨hvw.symm, hs.2⟩
      have h2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hs.1, h3]
      refine ⟨t.erase v, ⟨⟨⟨⟨w, hw⟩, by simp, ?_⟩, h2⟩, hw⟩, Finset.insert_erase hs.1⟩
      rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hs.1]
  have hinj : {e | (e ∈ (K.link {v}).faces ∧ e.card = 2) ∧ w ∈ e}.InjOn (insert v) :=
    fun e he e' he' h => by
      rw [← Finset.erase_insert (hv e he.1.1), h, Finset.erase_insert (hv e' he'.1.1)]
  constructor
  · intro h
    rw [← h.2, ← himg fun hvw => by simpa [hvw] using h.1.2, hinj.ncard_image]
  · intro h
    obtain ⟨e, ⟨he, h2⟩, hw⟩ := nonempty_of_ncard_ne_zero (h.trans_ne three_ne_zero)
    have hvw : v ≠ w := fun hvw => hv e he (hvw ▸ hw)
    obtain ⟨ht, hs⟩ := (himg hvw).subset ⟨e, ⟨⟨he, h2⟩, hw⟩, rfl⟩
    exact ⟨⟨⟨_, ht, hs⟩, Finset.card_pair hvw⟩, by rw [← himg hvw, hinj.ncard_image, h]⟩

/-- The number of triple edges at a vertex of a polyhedron is the number of vertices with three arcs
in any drawing of its link. -/
theorem ncard_isTripleEdge_eq {V' I' E : Type*} [TopologicalSpace E] [T2Space E] [Finite I']
    {ends' : I' → V' × V'} {p' : V' → E} {γ' : I' → ℝ → E} (hK : PureComplex.IsPure K 2)
    (hv : (K.link {v}).faces.Finite) (h' : IsDrawing ends' p' γ')
    (hends : ∀ a, Nonempty (ArcsAt ends' a))
    (e : SimplicialRealization (K.link {v}) ≃ₜ (⋃ i, γ' i '' Icc (-1) 1 : Set E)) :
    {w | IsTripleEdge K {v, w}}.ncard = {a | Nat.card (ArcsAt ends' a) = 3}.ncard := by
  let I := {e // e ∈ (K.link {v}).faces ∧ e.card = 2}
  have : Finite I := hv.subset fun _ h => h.1
  choose a b hab he using fun e : I => Finset.card_eq_two.1 e.2.2
  let ends : I → V × V := fun e => (a e, b e)
  have hw (i : I) (w : V) : w ∈ i.1 ↔ (ends i).1 = w ∨ (ends i).2 = w := by
    rw [he i, Finset.mem_insert, Finset.mem_singleton, eq_comm, @eq_comm _ w]
  have h : IsDrawing ends (fun v => Pi.single v (1 : ℝ)) fun i => simplexEdge (ends i) := by
    refine isDrawing_simplexEdge hab fun i j hij => Subtype.ext ?_
    refine Finset.eq_of_subset_of_card_le ?_ (j.2.2.trans i.2.2.symm).le
    rw [he i, he j, ← Finset.coe_subset, Finset.coe_pair, Finset.coe_pair]
    exact hij
  obtain ⟨e'⟩ := nonempty_homeomorph_simplexEdge (ends := ends) hv hab (fun i => he i ▸ i.2.1)
    fun s hs => by
      obtain ⟨t, ht, hst⟩ := hK _ hs.2.2
      have hvt : v ∈ t := hst (by simp)
      have h2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, ht.2]
      refine ⟨⟨t.erase v, ⟨Finset.card_pos.1 (two_pos.trans_eq h2.symm), by simp, ?_⟩, h2⟩, ?_⟩
      · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvt]
        exact ht.1
      · rw [← he]
        exact Finset.subset_erase.2 ⟨Finset.subset_union_left.trans hst, by simpa using hs.2.1⟩
  rw [← ncard_three_eq h h' hends (e.symm.trans e')]
  congr 1
  ext w
  rw [mem_ofPred_eq, isTripleEdge_iff_ncard, mem_ofPred_eq, ← Nat.card_coe_set_eq]
  refine Eq.congr_left (Nat.card_congr ?_)
  exact
    { toFun := fun i => ⟨⟨i.1, i.2.1⟩, (hw ⟨i.1, i.2.1⟩ w).1 i.2.2⟩
      invFun := fun i => ⟨i.1.1, i.1.2, (hw i.1 w).2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Kinds

variable (hK : PureComplex.IsPure K 2) (hv : (K.link {v}).faces.Finite)
include hK hv

/-- If the link of a vertex is a circle, then the vertex has no triple edge. -/
theorem ncard_isTripleEdge_of_circle (h : Nonempty (SimplicialRealization (K.link {v}) ≃ₜ Circle)) :
    {w | IsTripleEdge K {v, w}}.ncard = 0 := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := nonempty_homeomorph_circle
  have h2 (a : Fin 2) : Nat.card (ArcsAt (fun _ : Fin 2 => ((0, 1) : Fin 2 × Fin 2)) a) = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide +revert
  rw [ncard_isTripleEdge_eq hK hv isDrawing_circle
    (fun a => (Nat.card_pos_iff.1 (two_pos.trans_eq (h2 a).symm)).1) (e.trans e')]
  simp only [h2]
  simp

/-- If the link of a vertex is a circle with a diameter, then the vertex has two triple edges. -/
theorem ncard_isTripleEdge_of_circleWithDiameter
    (h : Nonempty (SimplicialRealization (K.link {v}) ≃ₜ circleWithDiameter)) :
    {w | IsTripleEdge K {v, w}}.ncard = 2 := by
  obtain ⟨e⟩ := h
  have h3 (a : Fin 2) : Nat.card (ArcsAt (fun _ : Fin 3 => ((0, 1) : Fin 2 × Fin 2)) a) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide +revert
  rw [ncard_isTripleEdge_eq hK hv isDrawing_halfCircle
    (fun a => (Nat.card_pos_iff.1 (three_pos.trans_eq (h3 a).symm)).1)
    (e.trans (.setCongr circleWithDiameter_eq))]
  simp only [h3]
  simp [ncard_univ]

/-- If the link of a vertex is the graph of the edges of a tetrahedron, then the vertex has four
triple edges. -/
theorem ncard_isTripleEdge_of_tetrahedralGraph
    (h : Nonempty (SimplicialRealization (K.link {v}) ≃ₜ tetrahedralGraph)) :
    {w | IsTripleEdge K {v, w}}.ncard = 4 := by
  obtain ⟨e⟩ := h
  have h3 (a : Fin 4) :
      Nat.card (ArcsAt (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} => i.1) a) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide +revert
  rw [ncard_isTripleEdge_eq hK hv isDrawing_tetrahedron
    (fun a => (Nat.card_pos_iff.1 (three_pos.trans_eq (h3 a).symm)).1)
    (e.trans (.setCongr tetrahedralGraph_eq))]
  simp only [h3]
  simp [ncard_univ]

end Kinds

end TripleEdge

/-- The realisation of the complete graph with four vertices. -/
theorem nonempty_homeomorph_tetrahedralGraph {V : Type*} [DecidableEq V]
    {L : PreAbstractSimplicialComplex V} {c : Fin 4 → V} (hc : Function.Injective c)
    (h : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ s.card ≤ 2 ∧ ∀ x ∈ s, ∃ i, c i = x) :
    Nonempty (SimplicialRealization L ≃ₜ tetrahedralGraph) := by
  let ends : {i : Fin 4 × Fin 4 // i.1 < i.2} → V × V := fun i => (c i.1.1, c i.1.2)
  have hne (i) : (ends i).1 ≠ (ends i).2 := hc.ne i.2.ne
  have h1 : IsDrawing ends (fun v => Pi.single v (1 : ℝ)) fun i => simplexEdge (ends i) :=
    isDrawing_simplexEdge hne fun i j hij => by
      have h1 := hij (mem_insert _ _)
      have h2 := hij (mem_insert_of_mem _ rfl)
      simp only [ends, mem_insert_iff, mem_singleton_iff, hc.eq_iff] at h1 h2
      have hi := i.2
      have hj := j.2
      refine Subtype.ext (Prod.ext ?_ ?_) <;> omega
  have h2 : IsDrawing (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} => i.1)
      (fun i => Pi.single (c i) (1 : ℝ)) fun i => simplexEdge (ends i) :=
    ⟨h1.injective.comp hc, h1.continuousOn, h1.injOn, h1.start, h1.stop, h1.meet⟩
  have hL : L.faces.Finite := by
    refine (Finset.univ.image c).powerset.finite_toSet.subset fun s hs => ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    obtain ⟨i, rfl⟩ := ((h s).1 hs).2.2 x hx
    exact Finset.mem_image_of_mem c (Finset.mem_univ i)
  obtain ⟨e⟩ := nonempty_homeomorph_simplexEdge (ends := ends) hL hne
    (fun i => (h _).2 ⟨Finset.insert_nonempty _ _, Finset.card_le_two, by simp [ends]⟩)
    fun s hs => by
      obtain ⟨-, hs2, hs3⟩ := (h s).1 hs
      have key : ∀ t : Finset (Fin 4), t.card ≤ 2 → ∃ i j, i < j ∧ t ⊆ {i, j} := by decide
      obtain ⟨i, j, hij, ht⟩ := key (s.preimage c hc.injOn) (by
        rw [Finset.card_preimage]
        exact (Finset.card_filter_le _ _).trans hs2)
      refine ⟨⟨(i, j), hij⟩, fun x hx => ?_⟩
      obtain ⟨k, rfl⟩ := hs3 x hx
      have := ht (Finset.mem_preimage.2 hx)
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp [ends]
  obtain ⟨e'⟩ := nonempty_homeomorph h2 isDrawing_tetrahedron
  exact ⟨e.trans (e'.trans (.setCongr tetrahedralGraph_eq.symm))⟩

end Published2.Links.SimpleLink

end
