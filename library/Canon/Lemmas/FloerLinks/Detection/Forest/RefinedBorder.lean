/-
Lemmas only: the border of a subdivided square read on the coarse chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedPatch
import Canon.Lemmas.FloerLinks.Detection.Forest.RingForest
import Canon.Lemmas.FloerLinks.Detection.Forest.Transfer

/-!
# The border of a refined square

The points on a side of a subdivided square are those of its coarse edge
(`FloerLinks.Detection.subdivisionPoint_borderPoint`).  Inside a coarse edge off the curve a
point is off the refined curve, every square at it comes from a square with that edge, and a
square alone with its sign on the edge is free there and has the others against it on the pieces.
At a coarse vertex off the curve the square free there stays free.  So the conditions on a push at
the border are conditions on the coarse squares.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace OnCoarse coordinate coarseCube coarseOctant)

variable {ι : Type*} {k m : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ} {a b u v : Vertex} {t : ι}

/-- The two ends of a side of a square. -/
def sideEnds (s : Square) : CellSide → Vertex × Vertex
  | .bottom => (s.base, s.middle₁)
  | .top => (s.middle₂, s.top)
  | .left => (s.base, s.middle₂)
  | .right => (s.middle₁, s.top)

/-- **The points of a side** of a subdivided square are those of the coarse edge. -/
theorem subdivisionPoint_borderPoint (k : ℕ) (s : Square) (e : CellSide) (m : ℕ) :
    subdivisionPoint k s (borderPoint k e m) =
      edgePoint k (sideEnds s e).1 (sideEnds s e).2 m := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases e <;>
    simp [subdivisionPoint, borderPoint, sideEnds, edgePoint, Square.corner, scaled,
      Square.middle₁, Square.middle₂, Square.top, mul_add]

/-- A side of a square is an edge of it. -/
theorem boundary_sideEnds_ne_zero (s : Square) (e : CellSide) :
    s.boundary (sideEnds s e).1 (sideEnds s e).2 ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases e <;>
    simp [sideEnds, Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top,
      Vertex.ext_iff]

/-- Where a point inside an ascending edge lies. -/
theorem edgePoint_axis_spec (P : Plane) (hm : 0 < m) (hmk : m < k) :
    ¬OnCoarse k (edgePoint k a (P.normal.translate a) m) P ∧
      (∀ q, OnCoarse k (edgePoint k a (P.normal.translate a) m) (sidePlane P q)) ∧
      coarseCube k (edgePoint k a (P.normal.translate a) m) = a := by
  obtain ⟨x, y, z⟩ := a
  have hk : (0 : ℤ) < k := by omega
  have hno : ∀ c : ℤ, ¬(k : ℤ) ∣ k * c + m := fun c hd => by
    have := Int.le_of_dvd (by omega) ((dvd_add_right (dvd_mul_right (k : ℤ) c)).1 hd)
    omega
  have e : ∀ c : ℤ, ((k : ℤ) * c + m) / k = c := fun c => by
    rw [Int.ediv_eq_iff_of_pos hk]
    constructor <;> nlinarith [(by exact_mod_cast hmk : (m : ℤ) + 1 ≤ k)]
  cases P <;>
    simp [OnCoarse, coordinate, sidePlane, coarseCube, edgePoint, Plane.normal, Vertex.translate,
      hno, e, Int.mul_ediv_cancel_left _ hk.ne']

/-- A point inside an edge read from its lower end. -/
theorem exists_axis_point (hab : Adjacent a b) (hm : 0 < m) (hmk : m < k) :
    ∃ (P : Plane) (c : Vertex) (n : ℕ), 0 < n ∧ n < k ∧
      edgePoint k c (P.normal.translate c) n = edgePoint k a b m ∧
      ((a = c ∧ b = P.normal.translate c) ∨ (b = c ∧ a = P.normal.translate c)) := by
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent hab
  · exact ⟨P, a, m, hm, hmk, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨P, b, k - m, by omega, by omega, (edgePoint_swap hmk.le _ _).symm,
      .inr ⟨rfl, rfl⟩⟩

/-- **Inside an edge off the curve** a point is off the refined curve. -/
theorem edgePoint_notMem_refinedCurve (hS : IsCurve S next) (hab : Adjacent a b)
    (hc : curveChain S next a b = 0) (hm : 0 < m) (hmk : m < k) :
    edgePoint k a b m ∉ refinedCurve k S next := by
  intro hmem
  obtain ⟨c, hcS, n, hn, e⟩ := mem_refinedCurve.1 hmem
  have hne : curveChain S next c (next c) ≠ 0 := by simp [curveChain, hcS, hS.not_back c hcS]
  rcases eq_or_eq_of_edgePoint_eq hab (hS.adjacent c hcS) hm hmk hn.le e with
    ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · exact hne hc
  · exact hne (by rw [curveChain_swap, hc, neg_zero])

/-- **Only the squares at an edge** come to a point inside it. -/
theorem edgeSign_ne_zero_of_mem_edgePoint (τ : ι → ℤˣ) (hab : Adjacent a b) (hm : 0 < m)
    (hmk : m < k) {x : ι × Fin k × Fin k}
    (hx : edgePoint k a b m ∈ squareVertices (refinedSquare k sq x)) :
    edgeSign sq τ x.1 a b ≠ 0 := by
  obtain ⟨P, c, n, hn, hnk, e, hends⟩ := exists_axis_point hab hm hmk
  rw [← e] at hx
  obtain ⟨hP, hon, hcube⟩ := edgePoint_axis_spec (a := c) P hn hnk
  obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
  obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace ho.symm
  obtain ⟨q, hq⟩ := exists_sidePlane hP hp
  have hne : edgeSign sq τ x.1 c (P.normal.translate c) ≠ 0 := by
    rw [hcube, ← hq] at ht
    rw [edgeSign_eq_of_octantFace (Lattice.side_coarseOctant_of_not_on hP) ht]
    split_ifs <;> simp
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · rwa [edgeSign_swap, neg_ne_zero]

/-- A square alone with its sign has all others against it. -/
theorem IsAloneAt.eq_neg (h : IsAloneAt sq τ t u v) {r : ι} (hr : r ≠ t)
    (hne : edgeSign sq τ r u v ≠ 0) : edgeSign sq τ r u v = -edgeSign sq τ t u v := by
  have := fun e => hr (h.2 r e)
  rcases edgeSign_cases (sq := sq) (τ := τ) t u v with e | e | e <;>
    rcases edgeSign_cases (sq := sq) (τ := τ) r u v with e' | e' | e' <;>
    first | exact absurd e h.1 | exact absurd e' hne | exact (this (e'.trans e.symm)).elim | omega

/-- **A square alone with its sign on an edge is free inside it.** -/
theorem isFreeAt_edgePoint (hsq : Function.Injective sq)
    (hac : ∀ v, Lattice.IsAcuteAt (Set.range sq) v) (h : IsAloneAt sq τ t a b) (hm : 0 < m)
    (hmk : m < k) {x : ι × Fin k × Fin k} (hxt : x.1 = t)
    (hx : edgePoint k a b m ∈ squareVertices (refinedSquare k sq x)) :
    IsFreeAt (refinedSquare k sq) (fun x => τ x.1) x (edgePoint k a b m) := by
  have hab : Adjacent a b := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul h.1)
  obtain ⟨P, c, n, hn, hnk, e, hends⟩ := exists_axis_point hab hm hmk
  rw [← e] at hx ⊢
  obtain ⟨hP, hon, hcube⟩ := edgePoint_axis_spec (a := c) P hn hnk
  have halone : IsAloneAt sq τ t c (P.normal.translate c) := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, IsAloneAt.comm.1 h]
  have halone' : ∀ r, r ≠ t → edgeSign sq τ r c (P.normal.translate c) ≠ 0 →
      edgeSign sq τ r c (P.normal.translate c) = -edgeSign sq τ t c (P.normal.translate c) :=
    fun r hr hne => halone.eq_neg hr hne
  obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
  obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace ho.symm
  obtain ⟨q, hq⟩ := exists_sidePlane hP hp
  rw [hcube, hxt, ← hq] at ht
  have key : ∀ o' : Lattice.Octant, sq t =
      octantFace c (coarseOctant k (edgePoint k c (P.normal.translate c) n) o') (sidePlane P q) →
      SeesOneSign (refinedSquare k sq) (fun x => τ x.1)
        (edgePoint k c (P.normal.translate c) n) o' := fun o' ht' => by
    refine (seesOneSign_refined_edge (by omega) hP hon (hac _)).2
      ⟨(coarseOctant k (edgePoint k c (P.normal.translate c) n) o').side (sidePlane P q) ==
        (sq t).negSide (τ t), fun o'' q' t' ho'' hs ht'' => ?_⟩
    rw [hcube] at hs ht''
    exact status_eq_of_alone hsq (hac _) halone' (Lattice.side_coarseOctant_of_not_on hP) ho''
      ht' ht'' hs
  refine ⟨o, _, ho.symm, key o ht, key _ ?_⟩
  rw [← hq, Lattice.coarseOctant_flip_of_on (hon q), Lattice.octantFace_flip]
  exact ht

/-- Where no coarse square of a level has an edge no refined one has its pieces. -/
theorem IsPiece.edgeSign_eq_zero {lev : ι → ℕ} {l : ℕ} (hp : IsPiece k a b u v)
    (h : ∀ r, lev r = l → edgeSign sq τ r a b = 0) {x : ι × Fin k × Fin k} (hx : lev x.1 = l) :
    edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v = 0 := by
  obtain ⟨g, -, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  by_contra hne
  rw [hg₃ x hne, hg₂] at hne
  exact hne (h x.1 hx)

/-- A coarse vertex is on all coarse planes, over itself. -/
theorem scaled_spec (hk : 0 < k) (v : Vertex) :
    (∀ p, OnCoarse k (scaled k v) p) ∧ coarseCube k (scaled k v) = v := by
  refine ⟨fun p => by cases p <;> simp [OnCoarse, coordinate, scaled], ?_⟩
  have hk' : (k : ℤ) ≠ 0 := by omega
  simp [coarseCube, scaled, Int.mul_ediv_cancel_left _ hk']

/-- A coarse vertex off the curve is off the refined curve. -/
theorem scaled_notMem_refinedCurve (hS : IsCurve S next) (hv : v ∉ S) :
    scaled k v ∉ refinedCurve k S next := by
  intro hmem
  obtain ⟨c, hcS, n, hn, e⟩ := mem_refinedCurve.1 hmem
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · rw [edgePoint_zero] at e
    exact hv ((congrArg (coarseCube k) e).symm.trans ((scaled_spec hn v).2) ▸
      ((scaled_spec hn c).2.symm ▸ hcS))
  · have hon := (scaled_spec (k := k) (by omega) v).1
    obtain ⟨P, d, n', hn', hnk', e', -⟩ := exists_axis_point (hS.adjacent c hcS) hn₀ hn
    exact (edgePoint_axis_spec (a := d) P hn' hnk').1 (e'.symm ▸ e ▸ hon P)

/-- Only the squares at a coarse vertex come to it. -/
theorem mem_squareVertices_of_scaled_mem {x : ι × Fin k × Fin k}
    (hx : scaled k v ∈ squareVertices (refinedSquare k sq x)) :
    v ∈ squareVertices (sq x.1) := by
  obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
  obtain ⟨-, ht⟩ := refinedSquare_eq_octantFace ho.symm
  rw [(scaled_spec x.2.1.pos v).2] at ht
  exact mem_squareVertices.2 (ht ▸ Lattice.vertex_octantFace _ _ _)

/-- **A square free at a coarse vertex stays free there.** -/
theorem isFreeAt_scaled (hac : ∀ v, Lattice.IsAcuteAt (Set.range sq) v)
    (h : IsFreeAt sq τ t v) {x : ι × Fin k × Fin k} (hxt : x.1 = t)
    (hx : scaled k v ∈ squareVertices (refinedSquare k sq x)) :
    IsFreeAt (refinedSquare k sq) (fun x => τ x.1) x (scaled k v) := by
  obtain ⟨hall, hcube⟩ := scaled_spec x.2.1.pos v
  obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
  obtain ⟨-, ht⟩ := refinedSquare_eq_octantFace ho.symm
  rw [hcube, Lattice.coarseOctant_eq_self hall, hxt] at ht
  obtain ⟨o', p, hface, h₁, h₂⟩ := h
  obtain ⟨P, hP, ho⟩ : ∃ P, (refinedSquare k sq x).plane = P ∧
      refinedSquare k sq x = octantFace (scaled k v) o P := ⟨_, rfl, ho.symm⟩
  rw [hP] at ht
  obtain rfl : p = P := by
    have := congrArg Square.plane (hface.symm.trans ht)
    rwa [Lattice.plane_octantFace, Lattice.plane_octantFace] at this
  have hside : ∀ q, q ≠ p → o'.side q = o.side q := fun q hq =>
    side_eq_of_octantFace_eq hq (hface.symm.trans ht)
  have hboth : o = o' ∨ o = o'.flip p := by
    rcases Bool.eq_or_eq_not (o.side p) (o'.side p) with e | e
    · exact .inl (Lattice.Octant.ext_side fun q => by
        by_cases hq : q = p
        · rw [hq, e]
        · rw [hside q hq])
    · exact .inr (Lattice.Octant.ext_side fun q => by
        by_cases hq : q = p
        · rw [hq, e, Lattice.Octant.side_flip_self]
        · rw [Lattice.Octant.side_flip_of_ne o' hq, hside q hq])
  have key : ∀ o'', SeesOneSign sq τ v o'' →
      SeesOneSign (refinedSquare k sq) (fun x => τ x.1) (scaled k v) o'' := fun o'' h =>
    (seesOneSign_refined_corner x.2.1.pos hall (hac _)).2 (hcube.symm ▸ h)
  refine ⟨o, p, ho, ?_⟩
  rcases hboth with rfl | rfl
  · exact ⟨key _ h₁, key _ h₂⟩
  · rw [Lattice.Octant.flip_flip]
    exact ⟨key _ h₂, key _ h₁⟩

end FloerLinks.Detection
