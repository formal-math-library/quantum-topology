/-
Lemmas only: sampled layouts, which a finished hierarchy gives to the tongues.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Layout
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# Sampled layouts

While a hierarchy is cut some regions are closed for good: the outside and the slabs of the
doubled sheets, and the finished children.  A layout is *sampled* relative to the closed cubes if
it has the curve, the valences, the free squares and the sectors on the curve of a sampled chain,
every square has a closed side and is within reach of the curve.  When all regions are finished,
so that both signs are exact, a sampled layout is a sampled chain
(`FloerLinks.Lattice.Layout.IsSampledAt.isSampledChain`).

Before a region is cut it is *collared*: its faces have no corner of one sign inside them, and the
other squares are within reach of the curve without its faces, so that cutting changes neither.

## Main definitions

* `FloerLinks.Lattice.Layout.IsSampled`
* `FloerLinks.Lattice.Layout.IsCollaredAt`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSign TonguePasses IsSoleFreeAt squareVertices IsSampledChain)

namespace FloerLinks.Lattice

namespace Layout

variable (L : Layout) (K : Set Vertex) (S : Finset Vertex) (next : Equiv.Perm Vertex)

/-- A square of the layout, taken with its negative side, on an edge. -/
def edgeValue (s : L.squares) (u v : Vertex) : ℤ :=
  edgeSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) s u v

/-- Tongues pass from one square of the layout to the other. -/
def Passes : L.squares → L.squares → Prop :=
  TonguePasses S next (fun t : L.squares => (t : Square)) fun t => L.orientation t

/-- The square has a side in the region of a cube. -/
def Faces (c₀ : Vertex) (s : L.squares) : Prop :=
  ∃ up, SameRegion L.sheets c₀ ((s : Square).cubeOn up)

/-- The region of a cube is collared: at an edge with three squares two on its faces run the same
way, and the squares off its faces are within reach of the curve through such squares. -/
structure IsCollaredAt (c₀ : Vertex) : Prop where
  /-- Of three squares at an edge off the curve two on the faces run the same way: no corner of
  one sign is inside the faces. -/
  noCorner : ∀ u v (s t r : L.squares), curveChain S next u v = 0 → r ≠ s → r ≠ t →
    L.edgeValue r u v ≠ 0 → L.edgeValue s u v ≠ 0 → L.edgeValue t u v ≠ 0 →
      L.Faces c₀ s → L.Faces c₀ t → L.edgeValue t u v = L.edgeValue s u v
  /-- The squares off the faces are within reach of the curve through such squares. -/
  reach : ∀ t, ¬L.Faces c₀ t → ∃ r u v, curveChain S next u v ≠ 0 ∧ L.edgeValue r u v ≠ 0 ∧
    ¬L.Faces c₀ r ∧ ReflTransGen (fun a b => L.Passes S next a b ∧ ¬L.Faces c₀ b) r t

open Classical in
/-- The layout is sampled relative to the closed cubes `K`, with the curve of `S` and `next`. -/
structure IsSampledAt : Prop where
  /-- The closed cubes fill regions. -/
  regions : ∀ c c', SameRegion L.sheets c c' → c ∈ K → c' ∈ K
  /-- Every square has a closed side. -/
  side : ∀ s : L.squares, ∃ up, (s : Square).cubeOn up ∈ K
  /-- The first level is bounded by a curve. -/
  curve : IsCurve S next
  /-- The curve is the boundary of the squares of level `0`. -/
  boundary : ∀ u v, ∑ s ∈ L.squares.filter (fun s => L.level s = 0),
    (L.orientation s : ℤ) * s.boundary u v = curveChain S next u v
  /-- An edge of the curve has a square of level `0` and one of level `1`, both along it. -/
  knot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁ : L.squares,
    L.level t₀ = 0 ∧ L.level t₁ = 1 ∧ L.edgeValue t₀ u v = curveChain S next u v ∧
      L.edgeValue t₁ u v = curveChain S next u v ∧
        ∀ t, L.edgeValue t u v ≠ 0 → t = t₀ ∨ t = t₁
  /-- An edge off the curve has two squares of one level with opposite signs and at most one
  more, of a higher level, at least `2`. -/
  edges : ∀ u v t, curveChain S next u v = 0 → L.edgeValue t u v ≠ 0 →
    ∃ r r' : L.squares, L.level r = L.level r' ∧ L.edgeValue r u v ≠ 0 ∧
      L.edgeValue r' u v = -L.edgeValue r u v ∧
      ∀ e, L.edgeValue e u v ≠ 0 → e ≠ r → e ≠ r' →
        max (L.level r) 1 < L.level e ∧ ∀ e', L.edgeValue e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e
  /-- Where three squares meet off the curve, the two of one level lie in one plane: sheets end
  on flat spots of lower ones. -/
  flat : ∀ u v (r r' e : L.squares), curveChain S next u v = 0 → L.edgeValue r u v ≠ 0 →
    L.edgeValue r' u v = -L.edgeValue r u v → L.level r = L.level r' →
      L.edgeValue e u v ≠ 0 → e ≠ r → e ≠ r' → (r : Square).plane = (r' : Square).plane
  /-- At a vertex of the squares off the curve just two sectors see one sign, on the two sides of a
  square. -/
  free : ∀ (t : L.squares) v, v ∈ squareVertices t → v ∉ S → ∃ r : L.squares,
    IsSoleFreeAt (fun t : L.squares => (t : Square)) (fun t => L.orientation t) r v
  /-- Round a vertex of the curve every sector sees both signs. -/
  onCurve : ∀ v ∈ S, ∀ o p, IsExposed L.sheets v o p →
    ¬Detection.SeesOneSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) v o
  /-- Every square is within reach of the curve. -/
  reach : ∀ t, ∃ r u v, curveChain S next u v ≠ 0 ∧ L.edgeValue r u v ≠ 0 ∧
    ReflTransGen (L.Passes S next) r t

/-- The layout is sampled relative to the closed cubes `K`. -/
def IsSampled : Prop :=
  ∃ S next, L.IsSampledAt K S next

variable {L K S next}

/-- At a suture of a collared region the square against the two faces is off the faces. -/
theorem IsCollaredAt.not_faces {c₀ : Vertex} (h : L.IsCollaredAt S next c₀) {u v : Vertex}
    {s t r : L.squares} (hc : curveChain S next u v = 0) (hne : s ≠ t)
    (hs : L.edgeValue s u v ≠ 0) (ht : L.edgeValue t u v = L.edgeValue s u v)
    (hr : L.edgeValue r u v = -L.edgeValue s u v) (hfs : L.Faces c₀ s) :
    ¬L.Faces c₀ r := fun hfr => by
  have hne' : t ≠ r := fun e => by rw [e, hr] at ht; omega
  have := h.noCorner u v s r t hc hne.symm hne' (ht ▸ hs) hs (by omega) hfs hfr
  omega

/-- Closing whole regions keeps a layout sampled. -/
theorem IsSampledAt.mono {K' : Set Vertex} (hK : K ⊆ K')
    (hK' : ∀ c c', SameRegion L.sheets c c' → c ∈ K' → c' ∈ K') (h : L.IsSampledAt K S next) :
    L.IsSampledAt K' S next where
  regions := hK'
  side s := (h.side s).imp fun _ hs => hK hs
  curve := h.curve
  boundary := h.boundary
  knot := h.knot
  edges := h.edges
  flat := h.flat
  free := h.free
  onCurve := h.onCurve
  reach := h.reach

/-- Closing one more region keeps a layout sampled. -/
theorem IsSampled.close_region (h : L.IsSampled K) (c₀ : Vertex) :
    L.IsSampled (K ∪ {c | SameRegion L.sheets c₀ c}) := by
  obtain ⟨S, next, h⟩ := h
  refine ⟨S, next, h.mono Set.subset_union_left fun c c' hcc' hc => ?_⟩
  rcases hc with hc | hc
  exacts [.inl (h.regions c c' hcc' hc), .inr (hc.trans hcc')]

open Classical in
/-- **A sampled layout with exact regions is a sampled chain.** -/
theorem IsSampledAt.isSampledChain (h : L.IsSampledAt K S next) (hreg : L.IsRegular)
    {lo hi : Vertex} (hinner : ∀ s ∈ L.squares, s.IsInner lo hi)
    (hmargin : ∀ s ∈ L.squares, ∀ v ∈ squareVertices s, ∀ o, IsBoxCube lo hi (octantCube v o))
    (hexact : ∀ b : Bool, ∀ A : Square → ℚ,
      (∀ v : Vertex, v.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A u fun s => s.IsRowEnd v) →
      ∃ G, IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A G fun _ => True) :
    IsSampledChain lo hi S next (fun t : L.squares => (t : Square))
      (fun t => L.orientation t) fun t => L.level t where
  injective := Subtype.val_injective
  inner t := hinner t t.2
  margin t := hmargin t t.2
  curve := h.curve
  boundary u v := by
    rw [← h.boundary u v]
    refine Eq.trans ?_ (Finset.sum_filter ..).symm
    rw [Finset.sum_filter]
    exact Finset.sum_coe_sort L.squares fun s =>
      if L.level s = 0 then (L.orientation s : ℤ) * s.boundary u v else 0
  acute v := by
    have e : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
    rw [e]
    exact hreg.acute v
  knot := h.knot
  edges := h.edges
  free := h.free
  onCurve v hv o p hp := h.onCurve v hv o p (by
    have e : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
    rwa [e] at hp)
  reach := h.reach
  exact ε neg hneg A hA := by
    have hrange : Set.range (fun t : L.squares => (t : Square)) = L.sheets := Subtype.range_coe
    rw [hrange] at hA ⊢
    have hn : ∀ s ∈ L.sheets, neg s = (L.neg s == decide (ε = 1)) := fun s hs => by
      have e : neg s = s.negSide (ε * L.orientation s) := hneg ⟨s, hs⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [e, negSide_orientation]
      · have hneg1 : ∀ τ : ℤˣ, s.negSide (-τ) = !s.negSide τ := fun τ => by
          rcases Int.units_eq_one_or τ with rfl | rfl <;> cases h : s.plane <;>
            simp [Square.negSide, Plane.orientation, h]
        simp [e, hneg1, negSide_orientation]
    have hcongr : ∀ {n n' : Square → Bool} {u : Vertex → ℚ} {p : Square → Prop},
        (∀ s ∈ L.sheets, n s = n' s) → IsCubeCoboundary lo hi L.sheets n A u p →
          IsCubeCoboundary lo hi L.sheets n' A u p := fun hnn hu s hi hp =>
      ⟨(hu s hi hp).1, fun hs => hnn s hs ▸ (hu s hi hp).2 hs⟩
    obtain ⟨G, hG⟩ := hexact (decide (ε = 1)) A fun v hv => (hA v hv).imp fun _ hu => hcongr hn hu
    exact ⟨G, hcongr (fun s hs => (hn s hs).symm) hG⟩

end Layout

end FloerLinks.Lattice
