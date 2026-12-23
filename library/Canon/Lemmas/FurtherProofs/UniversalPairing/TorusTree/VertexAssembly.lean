/-
Isomorphisms of the groups of all vertices of two trees that respect a matching of the edges.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinMatching
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.OuterVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Part

/-!
# Matchings at all vertices

Let the vertices of two trees of tori be matched in a common completion of the groups.  The vertices
at the boundary are cusp vertices, and the elements that match them carry the groups of the boundary
components to each other.  So their groups have isomorphisms which respect the matching and the
groups of the boundary.  The same holds for the groups of Klein vertices, if one element matches
both neighbours of such a vertex.

## Main results

* `UniversalPairing.IsTorusTree.isCuspVertex_of_leaf`: leaves are cusp vertices.
* `UniversalPairing.IsVertexMatching.exists_respectsMatching_of_isKleinVertex`: Klein vertices.
* `UniversalPairing.IsVertexMatching.exists_isVertexIso`: all vertices.
-/

open Function MulAction

namespace UniversalPairing

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop}

/-- **Leaves are cusp vertices.** -/
theorem IsTorusTree.isCuspVertex_of_leaf (hT : IsTorusTree X T) {v b : V}
    (h : ∀ a, T.Adj v a ↔ a = b) : IsCuspVertex X T v where
  edge ha := hT.nonempty_subgroupOf ha
  exists_edge _ _ := ⟨b, (h b).2 rfl, fun x _ => (h _).1 <| by
    simpa only [show (x : X) • v = v from x.2] using hT.smul_adj (x : X) ((h b).2 rfl)⟩
  eq_of_smul_eq ha hb _ _ _ _ := ((h _).1 ha).trans ((h _).1 hb).symm

/-- The action carries Klein vertices to Klein vertices. -/
theorem IsKleinVertex.smul {v : V} (h : IsKleinVertex X T v)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) (x : X) :
    IsKleinVertex X T (x • v) := by
  obtain ⟨k, b, hk, hb, hkb, hall, z, hz, hzb, hzk⟩ := h
  have hc : ∀ (y : X) (c : V), (x * y * x⁻¹) • x • c = x • y • c := fun y c => by
    rw [mul_smul, inv_smul_smul, mul_smul]
  refine ⟨x * k * x⁻¹, x • b, by rw [hc, hk], hadj x hb, fun h => hkb (smul_left_cancel x ?_),
    fun c hxc => ?_, x * z * x⁻¹, by rw [hc, hz], by rw [hc, hzb], fun h => hzk ?_⟩
  · rwa [hc] at h
  · rw [hc, ← inv_smul_eq_iff, ← inv_smul_eq_iff]
    exact hall _ (by simpa only [inv_smul_smul] using hadj x⁻¹ hxc)
  · rw [conj_mul, conj_mul] at h
    exact mul_left_cancel (mul_right_cancel h)

/-- The group of a Klein vertex carries each edge to every other one. -/
theorem IsKleinVertex.exists_smul_eq {v : V} (h : IsKleinVertex X T v)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) {a b : V} (ha : T.Adj v a)
    (hb : T.Adj v b) : ∃ x : X, x • (v, a) = (v, b) := by
  obtain ⟨k, hk, -, hall, -⟩ := h.exists_exchange hadj ha
  rcases hall b hb with rfl | rfl
  exacts [⟨1, one_smul _ _⟩, ⟨k, Prod.ext hk rfl⟩]

/-- **Isomorphisms of the groups of Klein vertices** that respect the matching: an element that
matches an edge at the vertex also matches the other neighbours, or it carries the group of the
vertex to the closure of the group of the other vertex. -/
theorem IsVertexMatching.exists_respectsMatching_of_isKleinVertex
    (h : IsVertexMatching j T T' S S' N)
    (hD : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
    (hi : Injective (toPermLimit X)) (hj : Injective j) (hT : IsTorusTree X T)
    (hT' : IsTorusTree Y T') {a b : V} {a' b' : V'} {p : permLimit X} (ha : a ∉ S)
    (hK : IsKleinVertex X T a) (hK' : IsKleinVertex Y T' a')
    (hp : MatchesDarts j T T' N (a, b) (a', b') p)
    (hfar : (∃ c c', T.Adj a c ∧ c ≠ b ∧ T'.Adj a' c' ∧ c' ≠ b' ∧ N c c' p) ∨
      ∀ x : X, x • a = a → p * toPermLimit X x * p⁻¹ ∈ limitClosure j (stabilizer Y a')) :
    ∃ φ : stabilizer X a ≃* stabilizer Y a',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  obtain ⟨k, hk, hkb, hall, x, hx, hxb, hxk⟩ := hK.exists_exchange (fun x _ _ => hT.smul_adj x) hp.1
  obtain ⟨k', hk', hkb', hall', -⟩ := hK'.exists_exchange (fun y _ _ => hT'.smul_adj y) hp.2.1
  refine h.exists_respectsMatching_of_klein hD hi hj hT hT' hp hk hkb hall ⟨x, hx, hxb, hxk⟩ hk'
    hkb' hall' (hfar.imp ?_ fun h => h k hk)
  rintro ⟨c, c', hc, hcb, hc', hcb', hN⟩
  obtain rfl := (hall c hc).resolve_left hcb
  obtain rfl := (hall' c' hc').resolve_left hcb'
  exact ⟨(h.mem_or_mem hp.1).resolve_left ha, hN⟩

/-- **Isomorphisms of the groups of all vertices.**  The elements `q k` match the vertices `o k` and
`o' k` at the boundary and carry the elements of `X` between these vertices to those of `Y`.  Then a
vertex that is equivalent to one of them has an isomorphism which respects the matching, and also
the groups of the boundary up to conjugation.  For other vertices the isomorphism is given. -/
theorem IsVertexMatching.exists_isVertexIso (h : IsVertexMatching j T T' S S' N)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hi : Injective (toPermLimit X)) (hj : Injective j) {ι : Type*} {L : ι → Type*}
    [∀ k, Group (L k)] {a : ∀ k, L k →* X} {b : ∀ k, L k →* Y} {q : ι → permLimit X}
    (hq : ∀ k c, j (b k c) = q k * toPermLimit X (a k c) * (q k)⁻¹) {o : ι → V} {o' : ι → V'}
    (ho : ∀ (k l : ι) (x : X), x • o k = o l →
      ∃ y : Y, y • o' k = o' l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (ho' : ∀ (k l : ι) (y : Y), y • o' k = o' l →
      ∃ x : X, x • o k = o l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (hN : ∀ k, N (o k) (o' k) (q k)) (hS : boundaryVertices X o ⊆ S)
    (hcusp : ∀ v ∈ boundaryVertices X o, IsCuspVertex X T v)
    (hcusp' : ∀ k, IsCuspVertex Y T' (o' k)) {w : V}
    (hin : w ∉ boundaryVertices X o → ∃ (w' : V') (φ : stabilizer X w ≃* stabilizer Y w'),
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ) :
    ∃ (w' : V') (φ : stabilizer X w ≃* stabilizer Y w'),
      IsVertexIso (toPermLimit X) j T (MatchesDarts j T T' N) a b o o' φ := by
  by_cases hw : w ∈ boundaryVertices X o
  · obtain ⟨i, x₀, hx₀⟩ := id hw
    obtain ⟨φ, hφ, key⟩ := h.exists_respectsMatching_of_arcs hadj hadj' hex hi hj hq
      ⟨fun {x} hx => ho i i x hx, fun {y} hy => ho' i i y hy⟩ (hN i)
      (fun k x hx => ho k i x hx) (hS hw) hx₀
      fun φ u hu => (hcusp w hw).exists_edge_iff (hcusp' i) φ hu
    exact ⟨o' i, φ, hφ, key _ _⟩
  · obtain ⟨w', φ, hφ⟩ := hin hw
    exact ⟨w', φ, hφ, fun {k x} hx => (hw ⟨k, x, hx⟩).elim⟩

end UniversalPairing
