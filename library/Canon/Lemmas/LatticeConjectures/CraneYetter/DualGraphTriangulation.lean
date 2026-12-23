import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph
import Canon.Lemmas.LatticeConjectures.CraneYetter.Orientation
import Canon.Lemmas.Triangulation.OrdSimplex
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces
import Canon.Triangulation.FundamentalClass

/-!
# The gluing of an oriented three-dimensional triangulation

In a triangulation oriented in dimension three in which every triangle lies on at least one and
at most two tetrahedra, each triangle is the outgoing face of one tetrahedron and the incoming
face of one: the signed sum of the tetrahedra is a cycle. So the tetrahedra are glued in the
sense of `LatticeConjectures.DualCellulation.Gluing`, with the edges of the triangulation as the
edges, and the dual cellulation is defined.

A triangulation of class `C¹` of a compact oriented three-manifold without boundary, in any
universe, satisfies the two conditions. For the state sums its gluing is taken on ordered
simplices, the tetrahedra lifted to the universe of the labels.

## Main definitions

* `LatticeConjectures.IsGluingOf`: a gluing of the ordered simplices is that of the triangulation.

## Main results

* `LatticeConjectures.exists_pair_cofaces`: a triangle is the face of two tetrahedra, with
  opposite signs.
* `LatticeConjectures.DualCellulation.exists_gluing`: the gluing of the simplices.
* `LatticeConjectures.natCard_cofaces_le_two_of_isOfClass`: every triangle is on at most two
  tetrahedra.
* `LatticeConjectures.exists_isGluingOf`: the gluing of the ordered simplices.
-/

open TriangulationB PreAbstractSimplicialComplex
open scoped Manifold

namespace LatticeConjectures

/-- In an oriented triangulation in which every triangle lies on one or two tetrahedra, it is the
face of exactly two, and their signs induce opposite orientations on it. -/
theorem exists_pair_cofaces {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 3) (h2 : ∀ t : T.Simplex 2, Nat.card {s : T.Simplex 3 // t.1 ⊆ s.1} ≤ 2)
    (h1 : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) (t : T.Simplex 2) :
    ∃ p q : T.Simplex 3 × Fin 4, p ≠ q ∧
      (Finset.univ.filter fun x : T.Simplex 3 × Fin 4 => x.1.face x.2 = t) = {p, q} ∧
      (-1 : ℤ) ^ (p.2 : ℕ) * (oT.sign p.1 : ℤ) + (-1) ^ (q.2 : ℕ) * (oT.sign q.1 : ℤ) = 0 := by
  classical
  set A := Finset.univ.filter fun x : T.Simplex 3 × Fin 4 => x.1.face x.2 = t
  let w : T.Simplex 3 × Fin 4 → ℤ := fun x => (-1) ^ (x.2 : ℕ) * (oT.sign x.1 : ℤ)
  have hA : ∀ x, x ∈ A ↔ x.1.face x.2 = t := fun x => by simp [A]
  have hsum : ∑ x ∈ A, w x = 0 := by
    have h := oT.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype] at h
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
      if_congr Subtype.ext_iff rfl rfl
  have hcard : A.card ≤ 2 := by
    have hinj : Function.Injective fun x : A =>
        (⟨x.1.1, ((hA _).1 x.2).symm ▸ Finset.erase_subset _ _⟩ :
          {s : T.Simplex 3 // t.1 ⊆ s.1}) := by
      rintro ⟨⟨s, i⟩, hx⟩ ⟨⟨s', i'⟩, hy⟩ h
      obtain rfl : s = s' := congrArg Subtype.val h
      obtain rfl : i = i' := s.vertex.injective
        ((Finset.erase_inj s.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).1
          (congrArg Subtype.val (((hA _).1 hx).trans ((hA _).1 hy).symm)))
      rfl
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    exact this.trans (h2 t)
  obtain ⟨s, hs⟩ := h1 t
  obtain ⟨i, hi⟩ := exists_face_eq_of_subset hs
  have hp : (s, i) ∈ A := (hA _).2 hi
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ A, q ≠ (s, i) := by
    by_contra! h
    rw [Finset.sum_eq_single _ (fun b hb hb' => absurd (h b hb) hb') (absurd hp)] at hsum
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;>
      rcases Int.units_eq_one_or (oT.sign s) with e' | e' <;> simp [w, e, e'] at hsum
  have hA' : A = {(s, i), q} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
    (by rwa [Finset.card_pair hne.symm])).symm
  refine ⟨(s, i), q, hne.symm, hA', ?_⟩
  rwa [hA', Finset.sum_pair hne.symm] at hsum

end LatticeConjectures

namespace LatticeConjectures.DualCellulation

/-- The sign that a face inherits is positive exactly when the face goes out. -/
theorem isOut_eq_true_iff : ∀ (e : ℤˣ) (j : Fin 4),
    isOut (decide (e = 1)) j = true ↔ (-1 : ℤ) ^ (j : ℕ) * (e : ℤ) = 1 := by
  intro e
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The edge of a tetrahedron on two of its faces lies on each of them, opposite to the third
vertex: removing both vertices does not depend on the order. -/
theorem face_face_vertices (s : T.Simplex 3) (j : Fin 4) (r : Fin 3) :
    ((s.face j).face r).1 =
      (s.1.erase (s.vertex (sortPair j (j.succAbove r)).1)).erase
        (s.vertex (sortPair j (j.succAbove r)).2) := by
  change (s.1.erase (s.vertex j)).erase ((s.face j).vertex r) = _
  rw [Simplex.face_vertex]
  rcases le_total j (j.succAbove r) with h | h <;> simp only [sortPair, min_eq_left, min_eq_right,
    max_eq_left, max_eq_right, h]
  exact Finset.erase_right_comm

/-- An increasing pair is determined by the indices outside it. -/
theorem pair_unique : ∀ a b c d : Fin 4, a < b → c < d →
    (∀ x, x ≠ a ∧ x ≠ b ↔ x ≠ c ∧ x ≠ d) → a = c ∧ b = d := by
  decide

/-- An oriented triangulation in which every triangle lies on one or two tetrahedra gives glued
tetrahedra: the faces of a tetrahedron, its sign, and the edge that two faces share. -/
theorem exists_gluing (oT : T.Orientation 3)
    (h2 : ∀ t : T.Simplex 2, Nat.card {s : T.Simplex 3 // t.1 ⊆ s.1} ≤ 2)
    (h1 : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) :
    ∃ G : Gluing (T.Simplex 3) (T.Simplex 2) (T.Simplex 1),
      G.face = (fun s => s.face) ∧ G.pos = (fun s => decide (oT.sign s = 1)) ∧
      ∀ s a b, a < b → (G.edgeAt s a b).1 = (s.1.erase (s.vertex a)).erase (s.vertex b) := by
  classical
  let edge : T.Simplex 3 → Fin 4 → Fin 4 → T.Simplex 1 := fun s a b =>
    if h : a < b then (s.face a).face ⟨(b : ℕ) - 1, by omega⟩ else (s.face 0).face 0
  have hedge : ∀ s a b, a < b →
      (edge s a b).1 = (s.1.erase (s.vertex a)).erase (s.vertex b) := by
    intro s a b hab
    simp only [edge, dif_pos hab]
    change (s.1.erase (s.vertex a)).erase ((s.face a).vertex _) = _
    rw [Simplex.face_vertex]
    congr 2
    apply Fin.ext
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
    simp only [Fin.val_succ]
    omega
  have hlt : ∀ (j : Fin 4) (r : Fin 3),
      (sortPair j (j.succAbove r)).1 < (sortPair j (j.succAbove r)).2 := by decide
  have hglue : ∀ s j r, edge s (sortPair j (j.succAbove r)).1 (sortPair j (j.succAbove r)).2 =
      (s.face j).face r := fun s j r => Subtype.ext (by
    rw [hedge _ _ _ (hlt j r), face_face_vertices])
  refine ⟨⟨fun s => s.face, fun s => decide (oT.sign s = 1), edge, ?_, ?_, ?_⟩, rfl, rfl, hedge⟩
  · -- each triangle is a face of two tetrahedra, of opposite weights
    let w : T.Simplex 3 × Fin 4 → ℤ := fun p => (-1) ^ (p.2 : ℕ) * ((oT.sign p.1 : ℤˣ) : ℤ)
    have hw : ∀ p, w p = 1 ∨ w p = -1 := fun p => by
      rcases neg_one_pow_eq_or ℤ (p.2 : ℕ) with h | h <;>
        rcases Int.units_eq_one_or (oT.sign p.1) with h' | h' <;> simp [w, h, h']
    have key : ∀ (t : T.Simplex 2) (q : Bool), ∃! p : T.Simplex 3 × Fin 4,
        p.1.face p.2 = t ∧ isOut (decide (oT.sign p.1 = 1)) p.2 = q := by
      intro t
      obtain ⟨p, p', -, hS, hsum⟩ := exists_pair_cofaces oT h2 h1 t
      have hS' : ∀ x, x.1.face x.2 = t ↔ x = p ∨ x = p' := fun x => by
        simpa using Finset.ext_iff.1 hS x
      replace hsum : w p + w p' = 0 := hsum
      intro q
      have hout : ∀ x, isOut (decide (oT.sign x.1 = 1)) x.2 = decide (w x = 1) := fun x =>
        Bool.eq_iff_iff.2 ((isOut_eq_true_iff _ _).trans decide_eq_true_iff.symm)
      have huniq : ∀ x, x.1.face x.2 = t → x = p ∨ x = p' := fun x => (hS' x).1
      rcases hw p with e | e <;> rcases q with _ | _
      · refine ⟨p', ⟨(hS' p').2 (.inr rfl), by rw [hout]; simp; omega⟩, fun x hx => ?_⟩
        rcases huniq x hx.1 with rfl | rfl
        · simp [hout, e] at hx
        · rfl
      · refine ⟨p, ⟨(hS' p).2 (.inl rfl), by rw [hout]; simp [e]⟩, fun x hx => ?_⟩
        rcases huniq x hx.1 with rfl | rfl
        · rfl
        · simp [hout, show w x = -1 by omega] at hx
      · refine ⟨p, ⟨(hS' p).2 (.inl rfl), by rw [hout]; simp [e]⟩, fun x hx => ?_⟩
        rcases huniq x hx.1 with rfl | rfl
        · rfl
        · simp [hout, show w x = 1 by omega] at hx
      · refine ⟨p', ⟨(hS' p').2 (.inr rfl), by rw [hout]; simp; omega⟩, fun x hx => ?_⟩
        rcases huniq x hx.1 with rfl | rfl
        · simp [hout, e] at hx
        · rfl
    constructor
    · intro x y h
      obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
      exact (key _ _).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
    · rintro ⟨t, q⟩
      obtain ⟨p, hp, -⟩ := key t q
      exact ⟨p, Prod.ext hp.1 hp.2⟩
  · intro s s' j j' r h
    rw [hglue, hglue]
    exact congrArg (fun t => t.face r) h
  · intro s a b c d hab hcd h
    have h' := congrArg Subtype.val h
    rw [hedge s a b hab, hedge s c d hcd] at h'
    have key : ∀ x, s.vertex x ∈ (s.1.erase (s.vertex a)).erase (s.vertex b) ↔
        x ≠ a ∧ x ≠ b := fun x => by
      have hm : s.vertex x ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
      simp [hm, and_comm]
    have h2 : ∀ x, x ≠ a ∧ x ≠ b ↔ x ≠ c ∧ x ≠ d := fun x => by
      rw [← key, h']
      have hm : s.vertex x ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
      simp [hm, and_comm]
    exact pair_unique a b c d hab hcd h2

end LatticeConjectures.DualCellulation

namespace LatticeConjectures

open DualCellulation Module

universe u w

section Gluing

variable {Y : Type w} [TopologicalSpace Y] (τ : TriangulationB Y)

/-- The tetrahedra of a triangulation with ordered vertices, lifted: the darts of the dual graph
must lie in the universe of the labels. -/
abbrev Tet : Type u := ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron

/-- The triangles of a triangulation with ordered vertices. -/
abbrev Tri : Type := τ.complex.toPreAbstractSimplicialComplex.OrdTriangle

/-- The edges of a triangulation with ordered vertices. -/
abbrev Edg : Type := τ.complex.toPreAbstractSimplicialComplex.OrdEdge

/-- `G` is the gluing of `τ` oriented by `oτ`: it has the faces and the signs of the tetrahedra,
and the edge on two faces is the one on the other two vertices. -/
def IsGluingOf (oτ : τ.Orientation 3)
    (G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)) : Prop :=
  (∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]) ∧
  (∀ σ, (G.pos σ = true ↔
    ∃ s : τ.Simplex 3, (∀ j, s.vertex j = σ.down.toFun j) ∧ oτ.sign s = 1)) ∧
  ∀ σ a b c d, a < b → c < d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    (G.edgeAt σ a b).1 = (σ.down.toFun c, σ.down.toFun d)

variable [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) 1 Y]

/-- In a triangulation of class `C¹` of a compact oriented three-manifold without boundary a
triangle lies on at most two tetrahedra. -/
theorem natCard_cofaces_le_two_of_isOfClass {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1)
    (o : Manifold.Orientation (𝓡 3) Y) (t : τ.Simplex 2) :
    Nat.card {s : τ.Simplex 3 // t.1 ⊆ s.1} ≤ 2 := by
  have : Small.{0} Y := Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) Y
  let e : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := e.isManifold_pullback (𝓡 3) 1
  have : T2Space (Shrink.{0} Y) := e.symm.t2Space
  obtain ⟨o'⟩ := nonempty_orientation_pullback (I := 𝓡 3) e o
  obtain ⟨oT, hoT⟩ := (isOfClass_pullback e hτ).exists_orientation_isFundamental o'
    (d := 2) finrank_euclideanSpace_fin
  exact oT.natCard_cofaces_le_two
    (oT.isFundamentalCycle_singularChain_iff.2 hoT) t

/-- A triangulation of class `C¹` of a compact oriented three-manifold without boundary has a
gluing on its ordered simplices. -/
theorem exists_isGluingOf (hτ : τ.IsOfClass (𝓡 3) 1) (o : Manifold.Orientation (𝓡 3) Y)
    (oτ : τ.Orientation 3) : ∃ G, IsGluingOf.{u} τ oτ G := by
  have : Small.{0} Y := Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) Y
  let e : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let τ' := TriangulationB.ofHomeomorph τ.complex (τ.toHomeomorph.trans e.symm)
  have h2 : ∀ t : τ.Simplex 2, Nat.card {s : τ.Simplex 3 // t.1 ⊆ s.1} ≤ 2 :=
    natCard_cofaces_le_two_of_isOfClass hτ o
  have h1 : ∀ t : τ.Simplex 2, ∃ s : τ.Simplex 3, t.1 ⊆ s.1 := exists_tetrahedron_superset τ
  obtain ⟨G, hface, hpos, hedge⟩ :=
    exists_gluing (T := τ') ⟨oτ.sign, oτ.boundary_eq_zero⟩ h2 h1
  let φ : Tet.{u} τ ≃ τ.Simplex 3 := Equiv.ulift.trans τ.ordTetrahedronEquiv
  let ψ : τ.Simplex 2 → Tri τ := fun t =>
    ⟨(t.vertex 0, t.vertex 1, t.vertex 2), t.vertex.strictMono (by decide),
      t.vertex.strictMono (by decide), by
        have h := Finset.map_orderEmbOfFin_univ t.1 t.2.2
        rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} from rfl, Finset.map_insert,
          Finset.map_insert, Finset.map_singleton] at h
        exact h ▸ t.2.1⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun t t' h => Subtype.ext ?_, fun x => ?_⟩
    · obtain ⟨h0, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      have hv : ∀ i, t.vertex i = t'.vertex i := fun i => by fin_cases i <;> assumption
      rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, ← Finset.map_orderEmbOfFin_univ t'.1 t'.2.2,
        Finset.map_eq_image, Finset.map_eq_image]
      exact Finset.image_congr fun i _ => hv i
    · have hc : ({x.1.1, x.1.2.1, x.1.2.2} : Finset (Fin τ.numVertices)).card = 2 + 1 :=
        Finset.card_eq_three.2 ⟨_, _, _, x.2.1.ne, (x.2.1.trans x.2.2.1).ne, x.2.2.1.ne, rfl⟩
      refine ⟨⟨_, x.2.2.2, hc⟩, Subtype.ext ?_⟩
      have hmono : StrictMono ![x.1.1, x.1.2.1, x.1.2.2] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact x.2.1
          | exact x.2.2.1
          | exact x.2.1.trans x.2.2.1
          | exact absurd hij (by decide)
      have hv := Simplex.vertex_eq_of_strictMono
        (⟨_, x.2.2.2, hc⟩ : τ.Simplex 2) _ hmono (fun i => by fin_cases i <;> simp)
      exact Prod.ext (hv 0) (Prod.ext (hv 1) (hv 2))
  have hψf : ∀ σ : Tet.{u} τ, (fun j => ψ ((φ σ).face j)) =
      ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] := fun σ => by
    funext j
    apply Subtype.ext
    have hv : ∀ i, (φ σ).vertex i = σ.down.toFun i := τ.vertex_ordTetrahedronEquiv σ.down
    change (((φ σ).face j).vertex 0, ((φ σ).face j).vertex 1, ((φ σ).face j).vertex 2) = _
    simp only [Simplex.face_vertex, hv]
    fin_cases j <;> rfl
  refine ⟨⟨fun σ j => ψ ((φ σ).face j), fun σ => decide (oτ.sign (φ σ) = 1),
    fun σ a b => τ.ordEdgeEquiv.symm (G.edgeAt (φ σ) a b), ?_, ?_, ?_⟩, hψf, fun σ => ?_, ?_⟩
  · have h : Function.Bijective fun p : τ.Simplex 3 × Fin 4 =>
        (p.1.face p.2, isOut (decide (oτ.sign p.1 = 1)) p.2) := by
      have h := G.bijective_face
      rw [hface, hpos] at h
      exact h
    have h' := ((hψ.prodMap (Function.bijective_id (α := Bool))).comp h).comp
      (φ.prodCongr (Equiv.refl (Fin 4))).bijective
    simpa only [Function.comp_def, Prod.map, Equiv.prodCongr_apply, Equiv.coe_refl, id_eq]
      using h'
  · intro σ σ' j j' r h
    exact congrArg τ.ordEdgeEquiv.symm
      (G.edgeAt_glue (φ σ) (φ σ') j j' r (by rw [hface]; exact hψ.1 h))
  · intro σ a b c d hab hcd h
    exact G.edgeAt_injective _ _ _ _ _ hab hcd (τ.ordEdgeEquiv.symm.injective h)
  · simp only [decide_eq_true_iff]
    refine ⟨fun h => ⟨φ σ, τ.vertex_ordTetrahedronEquiv σ.down, h⟩, ?_⟩
    rintro ⟨s, hs, h⟩
    have hv : ∀ i, (φ σ).vertex i = σ.down.toFun i := τ.vertex_ordTetrahedronEquiv σ.down
    obtain rfl : φ σ = s := Subtype.ext (by
      rw [← Simplex.quadruple_vertex (φ σ), ← Simplex.quadruple_vertex s, hv, hv, hv, hv, hs, hs,
        hs, hs])
    exact h
  · intro σ a b c d hab hcd hca hcb hda hdb
    let q : τ.Simplex 1 := G.edgeAt (φ σ) a b
    change (q.vertex 0, q.vertex 1) = _
    have hmem : ∀ x, x ≠ a → x ≠ b → σ.down.toFun x ∈ q.1 := fun x hxa hxb => by
      have hm : (φ σ).vertex x ∈ (φ σ).1 := Finset.orderEmbOfFin_mem _ _ _
      rw [show q.1 = _ from hedge (φ σ) a b hab, ← τ.vertex_ordTetrahedronEquiv σ.down x]
      exact Finset.mem_erase.2 ⟨fun h => hxb ((φ σ).vertex.injective h),
        Finset.mem_erase.2 ⟨fun h => hxa ((φ σ).vertex.injective h), hm⟩⟩
    have hmono : StrictMono ![σ.down.toFun c, σ.down.toFun d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact τ.coe_vertex_ordTetrahedronEquiv σ.down ▸ (φ σ).vertex.strictMono hcd
        | exact absurd hij (by decide)
    have hv := q.vertex_eq_of_strictMono _ hmono fun i => by
      fin_cases i
      · exact hmem c hca hcb
      · exact hmem d hda hdb
    exact Prod.ext (hv 0) (hv 1)

end Gluing

end LatticeConjectures
