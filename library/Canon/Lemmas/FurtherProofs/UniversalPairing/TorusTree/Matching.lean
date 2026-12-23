/-
Matchings of the edges of two trees from their vertices in a common completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Assembly

/-!
# Matchings of edges from vertices

Let groups `X` and `Y` with a common profinite completion act on trees, and let elements of the
completion match the vertices of the trees.  Suppose that each edge has an end at which the groups
of the edges are separated in the completion, and that for each edge one element matches both of its
ends and carries its group onto that of an edge of the other tree.  Then these elements match the
edges, in the sense of `UniversalPairing.IsDartMatching`.  If one element carries the whole group of
a vertex onto that of another, then conjugation by it is an isomorphism that respects the matching.

## Main definitions

* `UniversalPairing.limitClosure`: the closure of a subgroup in the completion.
* `UniversalPairing.CarriesStabilizer`: elements that conjugate one stabiliser to another.
* `UniversalPairing.SeparatesEdges`: edges at a vertex that are separated in the completion.
* `UniversalPairing.IsVertexMatching`: the matchings of the vertices.

## Main results

* `UniversalPairing.IsVertexMatching.isDartMatching`: the matching of the edges.
* `UniversalPairing.IsVertexMatching.respectsMatching_of_carries`: isomorphisms of vertex groups.
-/

open Function MulAction

namespace UniversalPairing

section Closure

variable {X : Type} {Z : Type*} [Group X] [Group Z]

/-- The closure of the image of a subgroup in the profinite completion of `X`. -/
def limitClosure (e : Z →* permLimit X) (K : Subgroup Z) : Subgroup (permLimit X) where
  carrier := {p | ∀ k, ∃ z ∈ K, permProj X k (e z) = permProj X k p}
  one_mem' k := ⟨1, one_mem K, by rw [map_one]⟩
  mul_mem' {p q} hp hq k := by
    obtain ⟨y, hy, h1⟩ := hp k
    obtain ⟨z, hz, h2⟩ := hq k
    exact ⟨y * z, mul_mem hy hz, by rw [map_mul, map_mul, map_mul, h1, h2]⟩
  inv_mem' {p} hp k := by
    obtain ⟨y, hy, h1⟩ := hp k
    exact ⟨y⁻¹, inv_mem hy, by rw [map_inv, map_inv, map_inv, h1]⟩

theorem mem_limitClosure_of_mem (e : Z →* permLimit X) {K : Subgroup Z} {z : Z} (hz : z ∈ K) :
    e z ∈ limitClosure e K := fun _ => ⟨z, hz, rfl⟩

/-- Elements that commute with a subgroup commute with its closure. -/
theorem commute_of_mem_limitClosure {e : Z →* permLimit X} {K : Subgroup Z} {p q : permLimit X}
    (hp : p ∈ limitClosure e K) (hq : ∀ z ∈ K, Commute (e z) q) : Commute p q :=
  Subtype.ext <| funext fun k => by
    obtain ⟨z, hz, h⟩ := hp k
    have h1 := congrArg (permProj X k) (hq z hz).eq
    rw [map_mul, map_mul, h] at h1
    exact h1

end Closure

section Carries

variable {X Y Z P A B C : Type*} [Group X] [Group Y] [Group Z] [Group P] [MulAction X A]
  [MulAction Y B] [MulAction Z C] {i : X →* P} {j : Y →* P} {e : Z →* P} {a : A} {b : B} {c : C}
  {p q : P}

/-- Conjugation by an element of a common overgroup carries the stabiliser of one point onto that of
another. -/
structure CarriesStabilizer (i : X →* P) (j : Y →* P) (a : A) (b : B) (p : P) : Prop where
  exists_right {x : X} : x • a = a → ∃ y : Y, y • b = b ∧ j y = p * i x * p⁻¹
  exists_left {y : Y} : y • b = b → ∃ x : X, x • a = a ∧ j y = p * i x * p⁻¹

namespace CarriesStabilizer

theorem symm (h : CarriesStabilizer i j a b p) : CarriesStabilizer j i b a p⁻¹ where
  exists_right hy := by
    obtain ⟨x, hx, h1⟩ := h.exists_left hy
    exact ⟨x, hx, by rw [h1]; group⟩
  exists_left hx := by
    obtain ⟨y, hy, h1⟩ := h.exists_right hx
    exact ⟨y, hy, by rw [h1]; group⟩

theorem trans (h : CarriesStabilizer i j a b p) (h' : CarriesStabilizer j e b c q) :
    CarriesStabilizer i e a c (q * p) where
  exists_right hx := by
    obtain ⟨y, hy, h1⟩ := h.exists_right hx
    obtain ⟨z, hz, h2⟩ := h'.exists_right hy
    exact ⟨z, hz, by rw [h2, h1]; group⟩
  exists_left hz := by
    obtain ⟨y, hy, h2⟩ := h'.exists_left hz
    obtain ⟨x, hx, h1⟩ := h.exists_left hy
    exact ⟨x, hx, by rw [h2, h1]; group⟩

/-- An element of the group carries the stabiliser of a point to that of its image. -/
theorem of_smul (i : X →* P) (x : X) (a : A) : CarriesStabilizer i i a (x • a) (i x) where
  exists_right {z} hz := ⟨x * z * x⁻¹, by rw [mul_smul, inv_smul_smul, mul_smul, hz], by simp⟩
  exists_left {z} hz := ⟨x⁻¹ * z * x, by rw [mul_smul, mul_smul, hz, inv_smul_smul], by
    simp [mul_assoc]⟩

/-- The isomorphism of the stabilisers. -/
theorem exists_mulEquiv (h : CarriesStabilizer i j a b p) (hi : Injective i) (hj : Injective j) :
    ∃ φ : stabilizer X a ≃* stabilizer Y b, ∀ x, j (φ x) = p * i x * p⁻¹ := by
  choose f hf hf' using fun x : stabilizer X a => h.exists_right x.2
  have hmul : ∀ x y : stabilizer X a, f (x * y) = f x * f y := fun x y => hj (by
    rw [hf', map_mul, hf', hf', Subgroup.coe_mul, map_mul]
    group)
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' (fun x => (⟨f x, hf x⟩ : stabilizer Y b))
    fun x y => Subtype.ext (hmul x y)) ⟨fun x y hxy => ?_, fun y => ?_⟩, hf'⟩
  · have h1 : j (f x) = j (f y) := congrArg j (congrArg Subtype.val hxy)
    rw [hf', hf'] at h1
    exact Subtype.ext (hi (mul_left_cancel (mul_right_cancel h1)))
  · obtain ⟨x, hx, h1⟩ := h.exists_left y.2
    exact ⟨⟨x, hx⟩, Subtype.ext (hj ((hf' ⟨x, hx⟩).trans h1.symm))⟩

end CarriesStabilizer

end Carries

section Matching

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']

/-- The edges at a vertex are separated in the completion: an element of the closure of the group of
the vertex that carries the group of one edge onto that of another acts on it like an element of the
group of the vertex that carries the one edge to the other. -/
def SeparatesEdges {Z W : Type*} [Group Z] [MulAction Z W] (e : Z →* permLimit X)
    (T : SimpleGraph W) (v : W) : Prop :=
  ∀ a b, T.Adj v a → T.Adj v b → ∀ s ∈ limitClosure e (stabilizer Z v),
    CarriesStabilizer e e (v, a) (v, b) s → ∃ z : Z, z • (v, a) = (v, b) ∧
      ∀ x : Z, x • (v, a) = (v, a) → s * e x * s⁻¹ = e (z * x * z⁻¹)

/-- The edges that are matched by elements which match both ends and carry the group of the one edge
onto that of the other. -/
def MatchesDarts (j : Y →* permLimit X) (T : SimpleGraph V) (T' : SimpleGraph V')
    (N : V → V' → permLimit X → Prop) (d : V × V) (d' : V' × V') (p : permLimit X) : Prop :=
  T.Adj d.1 d.2 ∧ T'.Adj d'.1 d'.2 ∧ N d.1 d'.1 p ∧ N d.2 d'.2 p ∧
    CarriesStabilizer (toPermLimit X) j d d' p

/-- A matching of the vertices of two trees by elements of the common completion of the groups.
Each edge has an end in the sets `S` and `S'`: at these vertices the matching gives a bijection of
the orbits and is unique up to the closures of the stabilisers, and the edges are separated. -/
structure IsVertexMatching (j : Y →* permLimit X) (T : SimpleGraph V) (T' : SimpleGraph V')
    (S : Set V) (S' : Set V') (N : V → V' → permLimit X → Prop) : Prop where
  smul {v v' p} (x : X) (y : Y) : N v v' p → N (x • v) (y • v') (j y * p * (toPermLimit X x)⁻¹)
  mem_iff {v v' p} : N v v' p → (v ∈ S ↔ v' ∈ S')
  orbit_left {v w v' p q} : v' ∈ S' → N v v' p → N w v' q → ∃ x : X, x • v = w
  orbit_right {v v' w' p q} : v ∈ S → N v v' p → N v w' q → ∃ y : Y, y • v' = w'
  mem_left {v v' p q} : v ∈ S → N v v' p → N v v' q →
    q⁻¹ * p ∈ limitClosure (toPermLimit X) (stabilizer X v)
  mem_right {v v' p q} : v' ∈ S' → N v v' p → N v v' q →
    q * p⁻¹ ∈ limitClosure j (stabilizer Y v')
  separates_left {v} : v ∈ S → SeparatesEdges (toPermLimit X) T v
  separates_right {v'} : v' ∈ S' → SeparatesEdges j T' v'
  mem_or_mem {a b} : T.Adj a b → a ∈ S ∨ b ∈ S
  commute {a b} {x y : X} : T.Adj a b → x • (a, b) = (a, b) → y • (a, b) = (a, b) → Commute x y

variable {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {d e : V × V} {d' e' : V' × V'} {p q : permLimit X}

theorem smul_swap_eq_iff {Z W : Type*} [Group Z] [MulAction Z W] {z : Z} {c c' : W × W} :
    z • c.swap = c'.swap ↔ z • c = c' :=
  Prod.swap_injective.eq_iff (a := z • c)

/-- The change of the orientation. -/
theorem MatchesDarts.swap (hd : MatchesDarts j T T' N d d' p) :
    MatchesDarts j T T' N d.swap d'.swap p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  exact ⟨h1.symm, h2.symm, h4, h3,
    fun hx => (h5 (smul_swap_eq_iff.1 hx)).imp fun y hy => ⟨smul_swap_eq_iff.2 hy.1, hy.2⟩,
    fun hy => (h6 (smul_swap_eq_iff.1 hy)).imp fun x hx => ⟨smul_swap_eq_iff.2 hx.1, hx.2⟩⟩

namespace IsVertexMatching

variable (h : IsVertexMatching j T T' S S' N)
  (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
  (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
include h hadj hadj'

/-- The actions keep the matching of the edges. -/
theorem matchesDarts_smul (x : X) (y : Y) (hd : MatchesDarts j T T' N d d' p) :
    MatchesDarts j T T' N (x • d) (y • d') (j y * p * (toPermLimit X x)⁻¹) := by
  refine ⟨hadj x hd.1, hadj' y hd.2.1, h.smul x y hd.2.2.1, h.smul x y hd.2.2.2.1, ?_⟩
  have h1 := ((CarriesStabilizer.of_smul (toPermLimit X) x d).symm.trans hd.2.2.2.2).trans
    (.of_smul j y d')
  rwa [← mul_assoc] at h1

/-- Edges that are matched with one edge, at a vertex in `S'`, are equivalent, and the matching
elements act on their groups in the same way. -/
theorem exists_smul_eq_of_mem (hS : d'.1 ∈ S') (hd : MatchesDarts j T T' N d d' p)
    (he : MatchesDarts j T T' N e d' q) : ∃ x : X, x • d = e ∧ ∀ z : X, z • d = d →
      p * toPermLimit X z * p⁻¹ = q * toPermLimit X (x * z * x⁻¹) * q⁻¹ := by
  obtain ⟨x, hx⟩ := h.orbit_left hS hd.2.2.1 he.2.2.1
  have h1 := h.matchesDarts_smul hadj hadj' x 1 hd
  rw [map_one, one_mul, one_smul] at h1
  have hxd : x • d = (e.1, x • d.2) := Prod.ext hx rfl
  rw [hxd] at h1
  have hS₁ : e.1 ∈ S := (h.mem_iff he.2.2.1).2 hS
  obtain ⟨z, hz, hzw⟩ := h.separates_left hS₁ (x • d.2) e.2 h1.1 he.1 _
    (h.mem_left hS₁ h1.2.2.1 he.2.2.1) (h1.2.2.2.2.trans he.2.2.2.2.symm)
  refine ⟨z * x, by rw [mul_smul, hxd, hz], fun w hw => ?_⟩
  have h2 := hzw (x * w * x⁻¹) (by
    rw [← hxd, mul_smul, inv_smul_smul, mul_smul, hw])
  rw [show z * x * w * (z * x)⁻¹ = z * (x * w * x⁻¹) * z⁻¹ by group, ← h2]
  simp only [map_mul, map_inv]
  group

/-- Edges that are matched with one edge are equivalent. -/
theorem exists_smul_eq (hd : MatchesDarts j T T' N d d' p) (he : MatchesDarts j T T' N e d' q) :
    ∃ x : X, x • d = e ∧ ∀ z : X, z • d = d →
      p * toPermLimit X z * p⁻¹ = q * toPermLimit X (x * z * x⁻¹) * q⁻¹ := by
  rcases h.mem_or_mem hd.1 with hS | hS
  · exact h.exists_smul_eq_of_mem hadj hadj' ((h.mem_iff hd.2.2.1).1 hS) hd he
  · obtain ⟨x, hx, h1⟩ := h.exists_smul_eq_of_mem hadj hadj'
      (show d'.swap.1 ∈ S' from (h.mem_iff hd.2.2.2.1).1 hS) hd.swap he.swap
    exact ⟨x, smul_swap_eq_iff.1 hx, fun z hz => h1 z (smul_swap_eq_iff.2 hz)⟩

/-- Edges with which one edge is matched are equivalent. -/
theorem exists_smul_eq_right (hd : MatchesDarts j T T' N d d' p)
    (he : MatchesDarts j T T' N d e' q) : ∃ y : Y, y • d' = e' ∧ ∀ z : Y, z • d' = d' →
      (q * p⁻¹) * j z * (q * p⁻¹)⁻¹ = j (y * z * y⁻¹) := by
  wlog hS : d.1 ∈ S generalizing d d' e'
  · obtain ⟨y, hy, h1⟩ := this hd.swap he.swap ((h.mem_or_mem hd.1).resolve_left hS)
    exact ⟨y, smul_swap_eq_iff.1 hy, fun z hz => h1 z (smul_swap_eq_iff.2 hz)⟩
  obtain ⟨y, hy⟩ := h.orbit_right hS hd.2.2.1 he.2.2.1
  have h1 := h.matchesDarts_smul hadj hadj' 1 y hd
  rw [map_one, inv_one, mul_one, one_smul] at h1
  have hyd : y • d' = (e'.1, y • d'.2) := Prod.ext hy rfl
  rw [hyd] at h1
  have hS' : e'.1 ∈ S' := (h.mem_iff he.2.2.1).1 hS
  obtain ⟨z, hz, hzw⟩ := h.separates_right hS' (y • d'.2) e'.2 h1.2.1 he.2.1 _
    (h.mem_right hS' h1.2.2.1 he.2.2.1) (h1.2.2.2.2.symm.trans he.2.2.2.2)
  refine ⟨z * y, by rw [mul_smul, hyd, hz], fun w hw => ?_⟩
  have h2 := hzw (y * w * y⁻¹) (by
    rw [← hyd, mul_smul, inv_smul_smul, mul_smul, hw])
  rw [show z * y * w * (z * y)⁻¹ = z * (y * w * y⁻¹) * z⁻¹ by group, ← h2]
  simp only [map_mul, map_inv]
  group

/-- **The matching of the edges.** -/
theorem isDartMatching
    (hex : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    (hv : ∀ v' ∉ S', (∀ {v w p q}, N v v' p → N w v' q → ∃ x : X, x • v = w) ∨
      ∀ a b, T'.Adj v' a → T'.Adj v' b → ∃ y : Y, y • (v', a) = (v', b)) :
    IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N) where
  adj hd := hd.2.1
  smul x y hd := h.matchesDarts_smul hadj hadj' x y hd
  swap hd := hd.swap
  exists_left {d'} hd' := (hex d' hd').imp fun d => fun ⟨p, hp⟩ => ⟨p, hp.1, hp⟩
  orbit_left hd he := (h.exists_smul_eq hadj hadj' hd he).imp fun x hx => hx.1
  orbit_right hd he := (h.exists_smul_eq_right hadj hadj' hd he).imp fun y hy => hy.1
  vertex_left {d e d' e' p q} hd he hde := by
    by_cases hS : d'.1 ∈ S'
    · exact h.orbit_left hS hd.2.2.1 (hde ▸ he.2.2.1)
    · rcases hv _ hS with h1 | h1
      · exact h1 hd.2.2.1 (hde ▸ he.2.2.1)
      · obtain ⟨y, hy⟩ := h1 d'.2 e'.2 hd.2.1 (hde ▸ he.2.1)
        have h2 := h.matchesDarts_smul hadj hadj' 1 y hd
        rw [one_smul, show y • d' = e' from hy.trans (Prod.ext hde rfl)] at h2
        obtain ⟨x, hx, -⟩ := h.exists_smul_eq hadj hadj' h2 he
        exact ⟨x, congrArg Prod.fst hx⟩
  conj_eq {d d' p q x} hd he hx := by
    obtain ⟨z, hz, h1⟩ := h.exists_smul_eq hadj hadj' hd he
    rw [h1 x hx, (h.commute hd.1 hz hx).eq, mul_inv_cancel_right]

/-- **Vertices whose groups are conjugate in the completion.**  If one element matches two vertices
and carries the group of the first, with the groups of its edges, onto that of the second, then
conjugation by it respects the matching. -/
theorem respectsMatching_of_carries
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p) {v : V} {v' : V'}
    (hv : v ∈ S) (hp : N v v' p) {φ : stabilizer X v ≃* stabilizer Y v'}
    (hφ : ∀ x, j (φ x) = p * toPermLimit X x * p⁻¹)
    (hedge : ∀ a, T.Adj v a → ∃ b, T'.Adj v' b ∧
      ∀ x : stabilizer X v, (x : X) • a = a ↔ (φ x : Y) • b = b) :
    RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := hedge a ha
  obtain ⟨⟨w, c⟩, q, hq⟩ := hex (v, a) ha
  -- the matched edge may be taken at the vertex `v'`
  obtain ⟨y, hy⟩ := h.orbit_right hv hq.2.2.1 hp
  have h1 := h.matchesDarts_smul hadj hadj' 1 y hq
  rw [map_one, inv_one, mul_one, one_smul, show y • (w, c) = (v', y • c) from Prod.ext hy rfl] at h1
  have hpc : CarriesStabilizer (toPermLimit X) j (v, a) (v', b) p := by
    refine ⟨fun {x} hx => ?_, fun {y} hy => ?_⟩
    · have hxv : x • v = v := congrArg Prod.fst hx
      exact ⟨φ ⟨x, hxv⟩, Prod.ext (φ ⟨x, hxv⟩).2 ((hab ⟨x, hxv⟩).1 (congrArg Prod.snd hx)), hφ _⟩
    · have hyv : y • v' = v' := congrArg Prod.fst hy
      obtain ⟨x, hx⟩ := φ.surjective ⟨y, hyv⟩
      refine ⟨x, Prod.ext x.2 ((hab x).2 ?_), ?_⟩
      · rw [hx]
        exact congrArg Prod.snd hy
      · rw [← hφ, hx]
  obtain ⟨z, hz, hzw⟩ := h.separates_right ((h.mem_iff hp).1 hv) _ b h1.2.1 hb _
    (h.mem_right ((h.mem_iff hp).1 hv) h1.2.2.1 hp) (h1.2.2.2.2.symm.trans hpc)
  have h2 := h.matchesDarts_smul hadj hadj' 1 z h1
  rw [map_one, inv_one, mul_one, one_smul, hz] at h2
  refine ⟨b, _, h2, fun g => ⟨hab g, fun hg => ?_⟩⟩
  obtain ⟨x, hx, h3⟩ := h1.2.2.2.2.exists_right (x := g) (Prod.ext g.2 hg)
  have h4 := hzw x hx
  rw [h3] at h4
  rw [hφ]
  rw [map_mul, map_mul, map_inv, h3] at h4
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_inv] at h4 ⊢
  exact h4

end IsVertexMatching

end Matching

end UniversalPairing
