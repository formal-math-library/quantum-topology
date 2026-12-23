/-
Matchings of the vertices of two trees from marked sets and from the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Points
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeSeparation

/-!
# Matchings of vertices

Let groups `X` and `Y` with a common profinite completion act on trees.  An element of the
completion matches two vertices in one of three ways.  Vertices may be points of marked sets with a
common completion, and then these points have to correspond.  Other vertices belong to the boundary:
their groups contain the groups of components of the boundary, which are conjugate in the completion
by given elements, and the other matching elements differ from these by the actions and by the
closures of the stabilisers.  For the remaining vertices there is no condition.

## Main definitions

* `UniversalPairing.IsOrbitMatching`: matchings that determine the orbits and the closures.
* `UniversalPairing.MatchesMarks`: vertices that are points of marked sets.
* `UniversalPairing.MatchesBoundary`: vertices at the boundary.
* `UniversalPairing.MatchesVertices`: the matching of the vertices of two trees.

## Main results

* `UniversalPairing.IsMarkedCompletion.isVertexMatching`: it is a vertex matching.
-/

open Function MulAction

namespace UniversalPairing

section Basic

variable {Z X Y : Type} [Group Z] [Group X] [Group Y] {V V' : Type*} [MulAction X V]
  [MulAction Y V'] {i : X →* permLimit Z} {j : Y →* permLimit Z}

/-- A matching of some of the vertices of two graphs by elements of a common completion, which gives
a bijection of the orbits.  The elements that match two vertices are a coset of the closures of the
stabilisers. -/
structure IsOrbitMatching (i : X →* permLimit Z) (j : Y →* permLimit Z) (S : Set V) (S' : Set V')
    (N : V → V' → permLimit Z → Prop) : Prop where
  smul {v v' p} (x : X) (y : Y) : N v v' p → N (x • v) (y • v') (j y * p * (i x)⁻¹)
  mem_left {v v' p} : N v v' p → v ∈ S
  mem_right {v v' p} : N v v' p → v' ∈ S'
  orbit_left {v w v' p q} : N v v' p → N w v' q → ∃ x : X, x • v = w
  orbit_right {v v' w' p q} : N v v' p → N v w' q → ∃ y : Y, y • v' = w'
  iff_left {v v' p q} : N v v' p → (N v v' q ↔ p⁻¹ * q ∈ limitClosure i (stabilizer X v))
  iff_right {v v' p q} : N v v' p → (N v v' q ↔ q * p⁻¹ ∈ limitClosure j (stabilizer Y v'))

/-- Matchings of different vertices together. -/
theorem IsOrbitMatching.or {S₁ S₂ : Set V} {S₁' S₂' : Set V'} {N₁ N₂ : V → V' → permLimit Z → Prop}
    (h₁ : IsOrbitMatching i j S₁ S₁' N₁) (h₂ : IsOrbitMatching i j S₂ S₂' N₂)
    (hS : Disjoint S₁ S₂) (hS' : Disjoint S₁' S₂') :
    IsOrbitMatching i j (S₁ ∪ S₂) (S₁' ∪ S₂') fun v v' p => N₁ v v' p ∨ N₂ v v' p := by
  have hl : ∀ {v v' w' p q}, N₁ v v' p → ¬ N₂ v w' q := fun h h' =>
    hS.ne_of_mem (h₁.mem_left h) (h₂.mem_left h') rfl
  have hr : ∀ {v w v' p q}, N₁ v v' p → ¬ N₂ w v' q := fun h h' =>
    hS'.ne_of_mem (h₁.mem_right h) (h₂.mem_right h') rfl
  refine ⟨fun x y h => h.imp (h₁.smul x y) (h₂.smul x y), fun h => h.imp h₁.mem_left h₂.mem_left,
    fun h => h.imp h₁.mem_right h₂.mem_right, ?_, ?_, ?_, ?_⟩
  · rintro v w v' p q (h | h) (h' | h')
    exacts [h₁.orbit_left h h', (hr h h').elim, (hr h' h).elim, h₂.orbit_left h h']
  · rintro v v' w' p q (h | h) (h' | h')
    exacts [h₁.orbit_right h h', (hl h h').elim, (hl h' h).elim, h₂.orbit_right h h']
  · rintro v v' p q (h | h)
    exacts [(or_iff_left (hl h)).trans (h₁.iff_left h),
      (or_iff_right fun h' => hl h' h).trans (h₂.iff_left h)]
  · rintro v v' p q (h | h)
    exacts [(or_iff_left (hl h)).trans (h₁.iff_right h),
      (or_iff_right fun h' => hl h' h).trans (h₂.iff_right h)]

/-- An element that carries one stabiliser onto another carries the closure onto the closure. -/
theorem CarriesStabilizer.conj_mem_limitClosure {v : V} {v' : V'} {p c : permLimit Z}
    (h : CarriesStabilizer i j v v' p) (hc : c ∈ limitClosure i (stabilizer X v)) :
    p * c * p⁻¹ ∈ limitClosure j (stabilizer Y v') := fun k => by
  obtain ⟨x, hx, h1⟩ := hc k
  obtain ⟨y, hy, h2⟩ := h.exists_right hx
  exact ⟨y, hy, by rw [h2, map_mul, map_mul, h1, ← map_mul, ← map_mul]⟩

/-- **A matching of all vertices.**  The vertices outside `S` and `S'` are matched by all
elements. -/
theorem IsOrbitMatching.isVertexMatching {j : Y →* permLimit X} {T : SimpleGraph V}
    {T' : SimpleGraph V'} {S : Set V} {S' : Set V'} {N : V → V' → permLimit X → Prop}
    (h : IsOrbitMatching (toPermLimit X) j S S' N)
    (hS : ∀ (x : X), ∀ v ∈ S, x • v ∈ S) (hS' : ∀ (y : Y), ∀ v ∈ S', y • v ∈ S')
    (hsep : ∀ v ∈ S, SeparatesEdges (toPermLimit X) T v) (hsep' : ∀ v ∈ S', SeparatesEdges j T' v)
    (hmem : ∀ a b, T.Adj a b → a ∈ S ∨ b ∈ S)
    (hcomm : ∀ a b, T.Adj a b → ∀ x y : X, x • (a, b) = (a, b) → y • (a, b) = (a, b) →
      Commute x y) :
    IsVertexMatching j T T' S S' fun v v' p => N v v' p ∨ v ∉ S ∧ v' ∉ S' where
  smul x y := Or.imp (h.smul x y) fun ⟨h1, h2⟩ => ⟨fun h3 => h1 <| by simpa using hS x⁻¹ _ h3,
    fun h3 => h2 <| by simpa using hS' y⁻¹ _ h3⟩
  mem_iff := by
    rintro v v' p (h1 | h1)
    · exact iff_of_true (h.mem_left h1) (h.mem_right h1)
    · exact iff_of_false h1.1 h1.2
  orbit_left hv h1 h2 := h.orbit_left (h1.resolve_right fun h3 => h3.2 hv)
    (h2.resolve_right fun h3 => h3.2 hv)
  orbit_right hv h1 h2 := h.orbit_right (h1.resolve_right fun h3 => h3.1 hv)
    (h2.resolve_right fun h3 => h3.1 hv)
  mem_left hv h1 h2 := (h.iff_left (h2.resolve_right fun h3 => h3.1 hv)).1
    (h1.resolve_right fun h3 => h3.1 hv)
  mem_right hv h1 h2 := (h.iff_right (h1.resolve_right fun h3 => h3.2 hv)).1
    (h2.resolve_right fun h3 => h3.2 hv)
  separates_left hv := hsep _ hv
  separates_right hv := hsep' _ hv
  mem_or_mem := hmem _ _
  commute h1 := hcomm _ _ h1 _ _

end Basic

section Boundary

variable {X Y : Type} [Group X] [Group Y] {V V' ι : Type*} [MulAction X V] [MulAction Y V']

variable (X) in
/-- The vertices of the orbits of given ones. -/
def boundaryVertices (o : ι → V) : Set V :=
  {v | ∃ k, ∃ x : X, x • o k = v}

theorem smul_mem_boundaryVertices {o : ι → V} (x : X) {v : V} (hv : v ∈ boundaryVertices X o) :
    x • v ∈ boundaryVertices X o := by
  obtain ⟨k, z, rfl⟩ := hv
  exact ⟨k, x * z, mul_smul _ _ _⟩

/-- The matching of the vertices at the boundary: the elements `q k` match `o k` and `o' k`, and the
others differ from them by the actions and by the closures of the stabilisers. -/
def MatchesBoundary (j : Y →* permLimit X) (q : ι → permLimit X) (o : ι → V) (o' : ι → V') (v : V)
    (v' : V') (p : permLimit X) : Prop :=
  ∃ (k : ι) (x : X) (y : Y), x • o k = v ∧ y • o' k = v' ∧
    p * toPermLimit X x * (q k)⁻¹ * (j y)⁻¹ ∈ limitClosure j (stabilizer Y v')

variable {j : Y →* permLimit X} {q : ι → permLimit X} {o : ι → V} {o' : ι → V'}

/-- The elements `q k` match the vertices at the boundary. -/
theorem matchesBoundary_self (k : ι) : MatchesBoundary j q o o' (o k) (o' k) (q k) :=
  ⟨k, 1, 1, one_smul _ _, one_smul _ _, by simp [one_mem]⟩

/-- **The matching of the vertices at the boundary.**  The elements `q k` carry the elements of `X`
between the vertices `o k` to those of `Y` between the vertices `o' k`. -/
theorem isOrbitMatching_matchesBoundary
    (h : ∀ (k l : ι) (x : X), x • o k = o l →
      ∃ y : Y, y • o' k = o' l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (h' : ∀ (k l : ι) (y : Y), y • o' k = o' l →
      ∃ x : X, x • o k = o l ∧ j y = q l * toPermLimit X x * (q k)⁻¹) :
    IsOrbitMatching (toPermLimit X) j (boundaryVertices X o) (boundaryVertices Y o')
      (MatchesBoundary j q o o') := by
  have key : ∀ {v v' p r}, MatchesBoundary j q o o' v v' p →
      (MatchesBoundary j q o o' v v' r ↔ r * p⁻¹ ∈ limitClosure j (stabilizer Y v')) := by
    rintro v v' p r ⟨k, x, y, hx, hy, hp⟩
    refine ⟨fun ⟨l, x₁, y₁, hx₁, hy₁, hr⟩ => ?_, fun hr => ⟨k, x, y, hx, hy, ?_⟩⟩
    · obtain ⟨y₂, hy₂, h1⟩ := h k l (x₁⁻¹ * x) (by rw [mul_smul, hx, ← hx₁, inv_smul_smul])
      have h2 : y₁ * y₂ * y⁻¹ ∈ stabilizer Y v' := by
        rw [mem_stabilizer_iff, mul_smul, ← hy, inv_smul_smul, mul_smul, hy₂, hy₁, hy]
      have h3 := mul_mem (mul_mem hr (mem_limitClosure_of_mem j h2)) (inv_mem hp)
      convert h3 using 1
      rw [map_mul, map_mul, h1]
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
      group
    · convert mul_mem hr hp using 1
      group
  have hcar : ∀ k, CarriesStabilizer (toPermLimit X) j (o k) (o' k) (q k) := fun k =>
    ⟨fun {x} hx => h k k x hx, fun {y} hy => h' k k y hy⟩
  refine ⟨?_, fun ⟨k, x, y, hx, hy, _⟩ => ⟨k, x, hx⟩, fun ⟨k, x, y, hx, hy, _⟩ => ⟨k, y, hy⟩, ?_,
    ?_, ?_, key⟩
  · rintro _ _ p x₀ y₀ ⟨k, x, y, rfl, rfl, hp⟩
    refine ⟨k, x₀ * x, y₀ * y, mul_smul _ _ _, mul_smul _ _ _, ?_⟩
    convert (CarriesStabilizer.of_smul j y₀ (y • o' k)).conj_mem_limitClosure hp using 1
    rw [map_mul, map_mul]
    group
  · rintro v w v' p r ⟨k, x, y, rfl, hy, -⟩ ⟨l, x₁, y₁, rfl, hy₁, -⟩
    obtain ⟨x₂, hx₂, -⟩ := h' k l (y₁⁻¹ * y) (by rw [mul_smul, hy, ← hy₁, inv_smul_smul])
    exact ⟨x₁ * x₂ * x⁻¹, by rw [mul_smul, inv_smul_smul, mul_smul, hx₂]⟩
  · rintro v v' w' p r ⟨k, x, y, hx, rfl, -⟩ ⟨l, x₁, y₁, hx₁, rfl, -⟩
    obtain ⟨y₂, hy₂, -⟩ := h k l (x₁⁻¹ * x) (by rw [mul_smul, hx, ← hx₁, inv_smul_smul])
    exact ⟨y₁ * y₂ * y⁻¹, by rw [mul_smul, inv_smul_smul, mul_smul, hy₂]⟩
  · intro v v' p r hp
    -- one of the elements carries the stabiliser
    obtain ⟨s, hs, hs'⟩ : ∃ s, MatchesBoundary j q o o' v v' s ∧
        CarriesStabilizer (toPermLimit X) j v v' s := by
      obtain ⟨k, x, y, rfl, rfl, -⟩ := hp
      refine ⟨j y * (q k * (toPermLimit X x)⁻¹), ⟨k, x, y, rfl, rfl, ?_⟩,
        ((CarriesStabilizer.of_smul _ x (o k)).symm.trans (hcar k)).trans (.of_smul j y _)⟩
      rw [show j y * (q k * (toPermLimit X x)⁻¹) * toPermLimit X x * (q k)⁻¹ * (j y)⁻¹ = 1 by group]
      exact one_mem _
    have hps := (key hs).1 hp
    refine (key hs).trans ⟨fun hr => ?_, fun hr => ?_⟩
    · convert hs'.symm.conj_mem_limitClosure (mul_mem (inv_mem hps) hr) using 1
      group
    · convert mul_mem hps (hs'.conj_mem_limitClosure hr) using 1
      group

end Boundary

section Marks

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y W' : Type} [Group X]
  [Group Y] [MulAction X W] [MulAction Y W'] {A : Marking O Q C X W} {B : Marking O Q C Y W'}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → W'}
  {j : Y →* permLimit X} {q : ι → permLimit X} {β : ∀ k, W' → OrbitQuotient W (permKernel X k)}
  {V V' : Type*} [MulAction X V] [MulAction Y V'] {R : Set V} {R' : Set V'} {ν : V → W}
  {ν' : V' → W'}

variable (X) in
/-- An equivariant map from some of the vertices of a graph to a set, with different values. -/
structure IsVertexMark (R : Set V) (ν : V → W) : Prop where
  smul_mem (x : X) {v : V} : v ∈ R → x • v ∈ R
  map_smul (x : X) {v : V} : v ∈ R → ν (x • v) = x • ν v
  injOn : Set.InjOn ν R

theorem IsVertexMark.stabilizer_eq (hν : IsVertexMark X R ν) {v : V} (hv : v ∈ R) :
    stabilizer X (ν v) = stabilizer X v := by
  ext x
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hν.map_smul x hv,
    hν.injOn.eq_iff (hν.smul_mem x hv) hv]

/-- The matching of vertices that are points of marked sets. -/
def MatchesMarks (β : ∀ k, W' → OrbitQuotient W (permKernel X k)) (R : Set V) (R' : Set V')
    (ν : V → W) (ν' : V' → W') (v : V) (v' : V') (p : permLimit X) : Prop :=
  v ∈ R ∧ v' ∈ R' ∧ Corresponds β (ν' v') (ν v) p

/-- Elements that carry one point to a given point differ by the closure of its stabiliser. -/
theorem Corresponds.mem_limitClosure {w' : W'} {w : W} {p r : permLimit X}
    (hp : Corresponds β w' w p) (hr : Corresponds β w' w r) :
    r⁻¹ * p ∈ limitClosure (toPermLimit X) (stabilizer X w) := fun k => by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (permProj X k (r⁻¹ * p))
  have h1 : OrbitQuotient.mk (permKernel X k) (x • w) = OrbitQuotient.mk (permKernel X k) w := by
    rw [OrbitQuotient.mk_smul, hx, map_mul, map_inv, mul_smul, ← hp k, hr k, inv_smul_smul]
  obtain ⟨c, hc, hcw⟩ := OrbitQuotient.mk_eq_mk.1 h1
  refine ⟨c⁻¹ * x, by rw [mem_stabilizer_iff, mul_smul, ← hcw, inv_smul_smul], ?_⟩
  rw [permProj_toPermLimit, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem hc),
    one_mul, hx]

/-- The elements of the closure of the stabiliser keep the point. -/
theorem Corresponds.mul_right {w' : W'} {w : W} {p r : permLimit X} (hp : Corresponds β w' w p)
    (hr : r ∈ limitClosure (toPermLimit X) (stabilizer X w)) : Corresponds β w' w (p * r) :=
  fun k => by
    obtain ⟨x, hx, hxr⟩ := hr k
    rw [hp k, map_mul, ← hxr, mul_smul, permProj_toPermLimit, ← OrbitQuotient.mk_smul, hx]

/-- Points to which one element carries points of one orbit lie in one orbit. -/
theorem Corresponds.exists_smul_eq {w' : W'} {w w₁ : W} {p r : permLimit X}
    (hp : Corresponds β w' w p) (hr : Corresponds β w' w₁ r) : ∃ x : X, x • w = w₁ :=
  OrbitQuotient.exists_smul_mk_eq_iff (N := permKernel X 0).1
    ⟨(permProj X 0 r)⁻¹ * permProj X 0 p, by rw [mul_smul, ← hp 0, hr 0, inv_smul_smul]⟩

variable (h : IsMarkedCompletion A a m B b n j q β)
include h

/-- Elements that carry a point to one point differ by the closure of the stabiliser of the
latter. -/
theorem IsMarkedCompletion.mem_limitClosure {w' : W'} {w : W} {p r : permLimit X}
    (hp : Corresponds β w' w p) (hr : Corresponds β w' w r) :
    r * p⁻¹ ∈ limitClosure j (stabilizer Y w') := fun k => by
  obtain ⟨y, hy⟩ := h.isCompletionMap.surjective k (permProj X k (r * p⁻¹))
  have hy' : permProj X k (j y) = permProj X k (r * p⁻¹) := hy
  have h1 : β k (y • w') = β k w' := by
    refine ((h.isMarkedExtension k).map_smul y w').trans ?_
    change permProj X k (j y) • β k w' = β k w'
    rw [hy', hp k, smul_smul, ← map_mul, inv_mul_cancel_right, ← hr k, ← hp k]
  obtain ⟨c, hc, hcw⟩ := (h.eq_iff k _ _).1 h1
  refine ⟨c⁻¹ * y, by rw [mem_stabilizer_iff, mul_smul, ← hcw, inv_smul_smul], ?_⟩
  have h2 : permProj X k (j c) = 1 := by
    rw [← h.isCompletionMap.ker_eq] at hc
    exact hc
  rw [map_mul, map_mul, map_inv, map_inv, h2, inv_one, one_mul, hy']

/-- The elements of the closure of the stabiliser keep the point of the second set, too. -/
theorem IsMarkedCompletion.corresponds_mul_left {w' : W'} {w : W} {p r : permLimit X}
    (hp : Corresponds β w' w p) (hr : r ∈ limitClosure j (stabilizer Y w')) :
    Corresponds β w' w (r * p) := fun k => by
  obtain ⟨y, hy, hyr⟩ := hr k
  have h1 : β k (y • w') = permProj X k (j y) • β k w' := (h.isMarkedExtension k).map_smul y w'
  rw [map_mul, ← hyr, mul_smul, ← hp k, ← h1, hy]

/-- Points which one point is carried to lie in one orbit. -/
theorem IsMarkedCompletion.exists_smul_eq {w' w₁' : W'} {w : W} {p r : permLimit X}
    (hp : Corresponds β w' w p) (hr : Corresponds β w₁' w r) : ∃ y : Y, y • w' = w₁' := by
  obtain ⟨y, hy⟩ := h.isCompletionMap.surjective 0 (permProj X 0 (r * p⁻¹))
  have hy' : permProj X 0 (j y) = permProj X 0 (r * p⁻¹) := hy
  have h1 : β 0 (y • w') = β 0 w₁' := by
    refine ((h.isMarkedExtension 0).map_smul y w').trans ?_
    change permProj X 0 (j y) • β 0 w' = β 0 w₁'
    rw [hy', hp 0, smul_smul, ← map_mul, inv_mul_cancel_right, ← hr 0]
  obtain ⟨c, -, hc⟩ := (h.eq_iff 0 _ _).1 h1
  exact ⟨c⁻¹ * y, by rw [mul_smul, ← hc, inv_smul_smul]⟩

/-- **The matching of the vertices that are points of marked sets with a common completion.** -/
theorem IsMarkedCompletion.isOrbitMatching (hν : IsVertexMark X R ν) (hν' : IsVertexMark Y R' ν') :
    IsOrbitMatching (toPermLimit X) j R R' (MatchesMarks β R R' ν ν') where
  smul x y := fun ⟨h1, h2, h3⟩ => ⟨hν.smul_mem x h1, hν'.smul_mem y h2, by
    rw [hν.map_smul x h1, hν'.map_smul y h2]
    exact h.corresponds_smul h3 y x⟩
  mem_left h := h.1
  mem_right h := h.2.1
  orbit_left := fun ⟨h1, _, h3⟩ ⟨h1', _, h3'⟩ => (h3.exists_smul_eq h3').imp fun x hx =>
    hν.injOn (hν.smul_mem x h1) h1' ((hν.map_smul x h1).trans hx)
  orbit_right := fun ⟨_, h2, h3⟩ ⟨_, h2', h3'⟩ => (h.exists_smul_eq h3 h3').imp fun y hy =>
    hν'.injOn (hν'.smul_mem y h2) h2' ((hν'.map_smul y h2).trans hy)
  iff_left := fun {_ _ p q} ⟨h1, h2, h3⟩ => by
    rw [← hν.stabilizer_eq h1]
    exact ⟨fun h4 => h4.2.2.mem_limitClosure h3, fun h4 => ⟨h1, h2, by simpa using h3.mul_right h4⟩⟩
  iff_right := fun {_ _ p q} ⟨h1, h2, h3⟩ => by
    rw [← hν'.stabilizer_eq h2]
    exact ⟨fun h4 => h.mem_limitClosure h3 h4.2.2,
      fun h4 => ⟨h1, h2, by simpa using h.corresponds_mul_left h3 h4⟩⟩

end Marks

section Vertices

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y W' : Type} [Group X]
  [Group Y] [MulAction X W] [MulAction Y W'] {A : Marking O Q C X W} {B : Marking O Q C Y W'}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → W'}
  {V V' : Type*} [MulAction X V] [MulAction Y V']

/-- **The matching of the vertices of two trees**: vertices in `R` and `R'` by the points of marked
sets that belong to them, those at the boundary by the elements `q k`, and all others without a
condition. -/
def MatchesVertices (j : Y →* permLimit X) (q : ι → permLimit X)
    (β : ∀ k, W' → OrbitQuotient W (permKernel X k)) (R : Set V) (R' : Set V') (ν : V → W)
    (ν' : V' → W') (o : ι → V) (o' : ι → V') (v : V) (v' : V') (p : permLimit X) : Prop :=
  (MatchesMarks β R R' ν ν' v v' p ∨ MatchesBoundary j q o o' v v' p) ∨
    v ∉ R ∪ boundaryVertices X o ∧ v' ∉ R' ∪ boundaryVertices Y o'

variable {j : Y →* permLimit X} {q : ι → permLimit X}
  {β : ∀ k, W' → OrbitQuotient W (permKernel X k)} {R : Set V} {R' : Set V'} {ν : V → W}
  {ν' : V' → W'} {o : ι → V} {o' : ι → V'} {T : SimpleGraph V} {T' : SimpleGraph V'}

/-- **The vertices of two trees are matched** by the common completion of marked sets, when the
edges at the vertices in question are separated. -/
theorem IsMarkedCompletion.isVertexMatching (h : IsMarkedCompletion A a m B b n j q β)
    (hν : IsVertexMark X R ν) (hν' : IsVertexMark Y R' ν')
    (ho : ∀ (k l : ι) (x : X), x • o k = o l →
      ∃ y : Y, y • o' k = o' l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (ho' : ∀ (k l : ι) (y : Y), y • o' k = o' l →
      ∃ x : X, x • o k = o l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (hR : Disjoint R (boundaryVertices X o)) (hR' : Disjoint R' (boundaryVertices Y o'))
    (hsep : ∀ v ∈ R ∪ boundaryVertices X o, SeparatesEdges (toPermLimit X) T v)
    (hsep' : ∀ v ∈ R' ∪ boundaryVertices Y o', SeparatesEdges j T' v)
    (hmem : ∀ a b, T.Adj a b →
      a ∈ R ∪ boundaryVertices X o ∨ b ∈ R ∪ boundaryVertices X o)
    (hcomm : ∀ a b, T.Adj a b → ∀ x y : X, x • (a, b) = (a, b) → y • (a, b) = (a, b) →
      Commute x y) :
    IsVertexMatching j T T' (R ∪ boundaryVertices X o) (R' ∪ boundaryVertices Y o')
      (MatchesVertices j q β R R' ν ν' o o') :=
  ((h.isOrbitMatching hν hν').or (isOrbitMatching_matchesBoundary ho ho') hR hR').isVertexMatching
    (fun x _ => Or.imp (hν.smul_mem x) (smul_mem_boundaryVertices x))
    (fun y _ => Or.imp (hν'.smul_mem y) (smul_mem_boundaryVertices y)) hsep hsep' hmem hcomm

end Vertices

end UniversalPairing
