/-
An almost normal sphere in projective space that is not fundamental.
-/
import Canon.Lemmas.Links3.NormalSurface.FundamentalSphere
import Canon.Lemmas.Links3.NormalSurface.OneTetrahedron
import Canon.Lemmas.NormalSurfaces.Crushing.SignedEdges
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# An almost normal sphere that is not fundamental

Projective space is made of three tetrahedra.  In this triangulation an octagon lies on two
fundamental surfaces, one of them a projective plane.  The sum of this plane and a normal projective
plane is an almost normal sphere.

* `Published3.ProjectiveSpace.exists_sphere`: the almost normal sphere.
* `Published3.ProjectiveSpace.eulerCharacteristic_ne_two`: no such sphere is fundamental.
-/

open Equiv Matrix Metric TetrahedralGluing NormalSurface TuraevViro
open Published3.NormalSurface (IsOctagonal IsHilbertBasisElement eulerCharacteristic
  matchingEquations solves_iff_arcSum arcs_eq)

namespace Published3.ProjectiveSpace

/-- Projective space, made of three tetrahedra. -/
def gluing : TetrahedralGluing (Fin 3) where
  partner f := ![![(2, 0), (1, 0), (2, 3), (1, 3)], ![(0, 1), (2, 1), (2, 2), (0, 3)],
    ![(0, 0), (1, 1), (1, 2), (0, 2)]] f.1 f.2
  vertexMap f := ![![1, swap 0 1, swap 1 2 * swap 2 3, swap 1 2], ![swap 0 1, 1, 1, swap 1 2],
    ![1, 1, 1, swap 2 3 * swap 1 2]] f.1 f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

theorem hasNoReversedEdge_gluing : gluing.HasNoReversedEdge :=
  NormalSurfaces.hasNoReversedEdge_of_isSigning (μ := ![0, 0, 1]) (by
    unfold NormalSurfaces.IsSigning
    decide)

/-! ### The edges -/

/-- Edges of tetrahedra in a chain form one edge of the triangulation. -/
theorem mk_eq_of_isChain {α : Type*} {r : α → α → Prop} {L : List α} (h : L.IsChain r) :
    ∀ x ∈ L, ∀ y ∈ L, Quot.mk r x = Quot.mk r y := by
  induction h with
  | nil => simp
  | singleton a => simp
  | cons_cons hab _ ih =>
    have h := fun x hx => (Quot.sound hab).trans (ih _ List.mem_cons_self x hx)
    rintro x (_ | ⟨_, hx⟩) y (_ | ⟨_, hy⟩)
    exacts [rfl, h y hy, (h x hx).symm, ih x hx y hy]

/-- The edges of tetrahedra that form the four edges of the triangulation. -/
def edges : Fin 4 → List (Fin 3 × TetrahedronEdge) :=
  ![[(0, tetrahedronEdge 0 1), (1, tetrahedronEdge 0 2), (2, tetrahedronEdge 0 2)],
    [(0, tetrahedronEdge 2 3), (1, tetrahedronEdge 2 3), (2, tetrahedronEdge 2 3)],
    [(1, tetrahedronEdge 0 3), (2, tetrahedronEdge 0 3)],
    [(0, tetrahedronEdge 0 2), (1, tetrahedronEdge 1 2), (0, tetrahedronEdge 1 2),
      (2, tetrahedronEdge 1 2), (0, tetrahedronEdge 1 3), (2, tetrahedronEdge 1 3),
      (1, tetrahedronEdge 1 3), (0, tetrahedronEdge 0 3), (2, tetrahedronEdge 0 1),
      (1, tetrahedronEdge 0 1)]]

theorem isChain_edges : ∀ i, (edges i).IsChain gluing.EdgeGlued := by
  decide +kernel

theorem exists_mem_edges : ∀ e, ∃ i, e ∈ edges i := by
  decide +kernel

theorem mem_edges_iff (i : Fin 4) {x y : Fin 3 × TetrahedronEdge} (h : gluing.EdgeGlued x y) :
    x ∈ edges i ↔ y ∈ edges i :=
  ⟨fun hx => (by decide +kernel : ∀ i, ∀ x ∈ edges i, ∀ y, gluing.EdgeGlued x y → y ∈ edges i)
    i x hx y h,
  fun hy => (by decide +kernel : ∀ i, ∀ y ∈ edges i, ∀ x, gluing.EdgeGlued x y → x ∈ edges i)
    i y hy x h⟩

theorem nodup_edges : ∀ i, (edges i).Nodup := by
  decide +kernel

/-- The number of edges of tetrahedra that form one edge of the triangulation. -/
theorem valency_gluing (e : Fin 3 × TetrahedronEdge) : NormalSurface.valency gluing e =
    if e.2.1 = s(2, 3) ∨ e.1 = 0 ∧ e.2.1 = s(0, 1) ∨ e.1 ≠ 0 ∧ e.2.1 = s(0, 2) then 3
    else if e.1 ≠ 0 ∧ e.2.1 = s(0, 3) then 2 else 10 := by
  obtain ⟨i, he⟩ := exists_mem_edges e
  have key : ∀ e', Quot.mk gluing.EdgeGlued e' = Quot.mk gluing.EdgeGlued e ↔ e' ∈ edges i :=
    fun e' => ⟨fun h => (congrArg (Quot.lift (· ∈ edges i) fun _ _ h => propext (mem_edges_iff i h))
      h).mpr he, fun h => mk_eq_of_isChain (isChain_edges i) e' h e he⟩
  rw [NormalSurface.valency, Nat.card_congr (Equiv.subtypeEquivRight fun e' =>
    (key e').trans List.mem_toFinset.symm), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_edges i)]
  clear key
  revert e
  revert i
  decide +kernel

/-! ### The almost normal sphere -/

/-- The pieces of a projective plane with an octagon. -/
def plane : Finset (Fin 3 × Fin 10) :=
  {(0, 7), (1, 0), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3)}

/-- The pieces of another surface with an octagon. -/
def otherSurface : Finset (Fin 3 × Fin 10) :=
  {(0, 7), (1, 2), (1, 6), (2, 2), (2, 6)}

/-- The coordinates of a surface with one piece of each type in `s`. -/
def coordinates (s : Finset (Fin 3 × Fin 10)) (p : Fin 3 × Fin 10) : ℕ := if p ∈ s then 1 else 0

/-- The coordinates of a sphere with an octagon. -/
def sphere (p : Fin 3 × Fin 10) : ℕ :=
  ![![1, 1, 0, 0, 0, 0, 0, 1, 0, 0], ![2, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![2, 0, 1, 1, 1, 0, 0, 0, 0, 0]] p.1 p.2

theorem eulerCharacteristic_values : eulerCharacteristic gluing (coordinates plane) = 1 ∧
    eulerCharacteristic gluing (coordinates otherSurface) = -1 ∧
      eulerCharacteristic gluing sphere = 2 := by
  simp only [eulerCharacteristic, valency_gluing]
  decide +kernel

/-- The pieces of the sphere, each one but the first adjacent to one before it. -/
def pieces : Fin 13 → Fin 3 × Fin 10 × ℕ :=
  ![(0, 7, 0), (1, 0, 1), (1, 2, 0), (1, 3, 0), (1, 4, 0), (2, 0, 1), (2, 2, 0), (2, 3, 0),
    (2, 4, 0), (0, 0, 0), (0, 1, 0), (1, 0, 0), (2, 0, 0)]

/-- The pieces of the sphere are joined. -/
theorem isConnectedCoordinates_sphere : gluing.IsConnectedCoordinates sphere := by
  have hadj : ∀ i, i ≠ 0 → ∃ j < i, ∃ a b, a ≠ b ∧
      IsPieceArc sphere (pieces j) a b
        (pieceLayer sphere (pieces j).1 (pieces j).2.1 (pieces j).2.2 b) ∧
      (pieces i).1 = (gluing.partner ((pieces j).1, a)).1 ∧
      IsPieceArc sphere (pieces i) (gluing.partner ((pieces j).1, a)).2
        (gluing.vertexMap ((pieces j).1, a) b)
        (pieceLayer sphere (pieces j).1 (pieces j).2.1 (pieces j).2.2 b) := by
    unfold IsPieceArc
    decide +kernel
  have hroot : ∀ i, Relation.ReflTransGen (gluing.PiecesAdjacent sphere) (pieces 0) (pieces i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases h0 : i = 0
      · exact h0 ▸ .refl
      · obtain ⟨j, hj, a, b, h⟩ := hadj i h0
        exact (ih j hj).tail ⟨a, b, _, h⟩
  have hmem : ∀ p : Fin 3 × Fin 10 × ℕ, p.2.2 < sphere (p.1, p.2.1) → ∃ i, pieces i = p := by
    rintro ⟨t, k, j⟩ hj
    have h2 : ∀ p, sphere p ≤ 2 := by decide
    exact (by decide +kernel : ∀ (t : Fin 3) (k : Fin 10) (j : Fin 2), j.val < sphere (t, k) →
      ∃ i, pieces i = (t, k, j.val)) t k ⟨j, hj.trans_le (h2 _)⟩ hj
  refine ⟨⟨(0, 7), by decide⟩, fun p q hp hq => ?_⟩
  obtain ⟨i, rfl⟩ := hmem p hp
  obtain ⟨j, rfl⟩ := hmem q hq
  have : Std.Symm (gluing.PiecesAdjacent sphere) :=
    ⟨fun _ _ => NormalSurfaces.piecesAdjacent_symm gluing⟩
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (hroot i)).trans (hroot j)

/-! ### The fundamental surfaces with an octagon -/

variable {x : Fin 3 × Fin 10 → ℕ}

/-- Three equations between the numbers of squares and octagons. -/
theorem middle_eq (hx : ∀ f b, arcSum x f b = arcSum x (gluing.partner f) (gluing.vertexMap f b)) :
    x (0, 5) + x (0, 9) = x (0, 6) + x (0, 8) ∧
      x (1, 5) + x (1, 9) + x (2, 6) + x (2, 8) = x (1, 6) + x (1, 8) + x (2, 5) + x (2, 9) ∧
      x (1, 4) + x (1, 8) + x (2, 5) + x (2, 7) = x (1, 5) + x (1, 7) + x (2, 4) + x (2, 8) := by
  have e002 : x (0, 2) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (2, 2) + (x (2, 5) + (x (2, 7) + x (2, 9))) := arcs_eq hx (0, 0) (b := 2) (by decide)
  have e012 : x (0, 2) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (1, 2) + (x (1, 5) + (x (1, 7) + x (1, 9))) := arcs_eq hx (0, 1) (b := 2) (by decide)
  have e020 : x (0, 0) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (2, 0) + (x (2, 6) + (x (2, 7) + x (2, 8))) := arcs_eq hx (0, 2) (b := 0) (by decide)
  have e030 : x (0, 0) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (1, 0) + (x (1, 6) + (x (1, 7) + x (1, 8))) := arcs_eq hx (0, 3) (b := 0) (by decide)
  have e110 : x (1, 0) + (x (1, 4) + (x (1, 8) + x (1, 9))) =
      x (2, 0) + (x (2, 4) + (x (2, 8) + x (2, 9))) := arcs_eq hx (1, 1) (b := 0) (by decide)
  have e112 : x (1, 2) + (x (1, 6) + (x (1, 7) + x (1, 8))) =
      x (2, 2) + (x (2, 6) + (x (2, 7) + x (2, 8))) := arcs_eq hx (1, 1) (b := 2) (by decide)
  have e120 : x (1, 0) + (x (1, 5) + (x (1, 7) + x (1, 9))) =
      x (2, 0) + (x (2, 5) + (x (2, 7) + x (2, 9))) := arcs_eq hx (1, 2) (b := 0) (by decide)
  omega

/-- **The octagon** lies in the first tetrahedron, and the other two have the same squares. -/
theorem squares_eq (hx : ∀ f b, arcSum x f b = arcSum x (gluing.partner f) (gluing.vertexMap f b))
    (h : IsOctagonal x) : x (0, 7) = 1 ∧ x (1, 7) + (x (1, 8) + x (1, 9)) = 0 ∧
      x (2, 7) + (x (2, 8) + x (2, 9)) = 0 ∧ x (1, 4) = x (2, 4) ∧ x (1, 5) = x (2, 5) ∧
        x (1, 6) = x (2, 6) := by
  obtain ⟨hA, hB, hC⟩ := middle_eq hx
  have ho := h.1
  simp only [show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide, Fin.sum_univ_three,
    Finset.sum_insert (by decide : (7 : Fin 10) ∉ ({8, 9} : Finset (Fin 10))),
    Finset.sum_pair (by decide : (8 : Fin 10) ≠ 9)] at ho
  have hc : ∀ t k l, 4 ≤ k → k < l → x (t, k) = 0 ∨ x (t, l) = 0 := fun t k l hk hkl => by
    by_contra! h'
    exact hkl.ne (h.2 t k l hk (hk.trans hkl.le) h'.1 h'.2)
  have s (t : Fin 3) : x (t, 4) = 0 ∧ x (t, 5) = 0 ∨ x (t, 4) = 0 ∧ x (t, 6) = 0 ∨
      x (t, 5) = 0 ∧ x (t, 6) = 0 := by
    have h1 := hc t 4 5 (by decide) (by decide)
    have h2 := hc t 4 6 (by decide) (by decide)
    have h3 := hc t 5 6 (by decide) (by decide)
    tauto
  have q (t : Fin 3) (ht : x (t, 7) + (x (t, 8) + x (t, 9)) ≠ 0) :
      x (t, 4) + x (t, 5) + x (t, 6) = 0 := by
    obtain ⟨l, hl, hxl⟩ : ∃ l : Fin 10, 7 ≤ l ∧ x (t, l) ≠ 0 := by
      by_contra! h'
      exact ht (by rw [h' 7 (by decide), h' 8 (by decide), h' 9 (by decide)])
    have hk (k : Fin 10) (h4 : 4 ≤ k) (h7 : k < 7) :=
      (hc t k l h4 (h7.trans_le hl)).resolve_right hxl
    rw [hk 4 (by decide) (by decide), hk 5 (by decide) (by decide), hk 6 (by decide) (by decide)]
  have h1 : x (1, 7) + (x (1, 8) + x (1, 9)) = 0 := by
    have s2 := s 2
    have q1 := q 1
    clear * - hB hC s2 q1 ho
    by_contra h
    replace q1 := q1 h
    rcases s2 with s2 | s2 | s2 <;> omega
  have h2 : x (2, 7) + (x (2, 8) + x (2, 9)) = 0 := by
    have s1 := s 1
    have q2 := q 2
    clear * - hB hC s1 q2 ho
    by_contra h
    replace q2 := q2 h
    rcases s1 with s1 | s1 | s1 <;> omega
  have h0 := q 0 (by omega)
  have s1 := s 1
  have s2 := s 2
  clear * - hA hB hC s1 s2 h0 h1 h2 ho
  rcases s1 with s1 | s1 | s1 <;> rcases s2 with s2 | s2 | s2 <;> omega

/-- Every surface with one octagon contains the projective plane or the other surface. -/
theorem le_or_le (hx : ∀ f b, arcSum x f b = arcSum x (gluing.partner f) (gluing.vertexMap f b))
    (h : IsOctagonal x) : (∀ p ∈ plane, x p ≠ 0) ∨ ∀ p ∈ otherSurface, x p ≠ 0 := by
  obtain ⟨h0, h1, h2, h4, h5, h6⟩ := squares_eq hx h
  have e002 : x (0, 2) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (2, 2) + (x (2, 5) + (x (2, 7) + x (2, 9))) := arcs_eq hx (0, 0) (b := 2) (by decide)
  have e003 : x (0, 3) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (2, 3) + (x (2, 6) + (x (2, 7) + x (2, 8))) := arcs_eq hx (0, 0) (b := 3) (by decide)
  have e012 : x (0, 2) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (1, 2) + (x (1, 5) + (x (1, 7) + x (1, 9))) := arcs_eq hx (0, 1) (b := 2) (by decide)
  have e013 : x (0, 3) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (1, 3) + (x (1, 6) + (x (1, 7) + x (1, 8))) := arcs_eq hx (0, 1) (b := 3) (by decide)
  have e020 : x (0, 0) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (2, 0) + (x (2, 6) + (x (2, 7) + x (2, 8))) := arcs_eq hx (0, 2) (b := 0) (by decide)
  have e021 : x (0, 1) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (2, 2) + (x (2, 4) + (x (2, 8) + x (2, 9))) := arcs_eq hx (0, 2) (b := 1) (by decide)
  have e030 : x (0, 0) + (x (0, 6) + (x (0, 7) + x (0, 8))) =
      x (1, 0) + (x (1, 6) + (x (1, 7) + x (1, 8))) := arcs_eq hx (0, 3) (b := 0) (by decide)
  have e031 : x (0, 1) + (x (0, 5) + (x (0, 7) + x (0, 9))) =
      x (1, 2) + (x (1, 4) + (x (1, 8) + x (1, 9))) := arcs_eq hx (0, 3) (b := 1) (by decide)
  have h45 : x (1, 4) = 0 ∨ x (1, 5) = 0 := by
    by_contra! h'
    exact absurd (h.2 1 4 5 (by decide) (by decide) h'.1 h'.2) (by decide)
  by_cases hq : x (1, 6) = 0
  · left
    simp only [plane, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    omega
  · right
    simp only [otherSurface, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    omega

/-- **No almost normal sphere is fundamental.** -/
theorem eulerCharacteristic_ne_two (hx : IsHilbertBasisElement (matchingEquations gluing) x)
    (h : IsOctagonal x) : eulerCharacteristic gluing x ≠ 2 := by
  have key : ∀ s : Finset (Fin 3 × Fin 10), coordinates s ≠ 0 → (∀ f b, arcSum (coordinates s) f b =
      arcSum (coordinates s) (gluing.partner f) (gluing.vertexMap f b)) → (∀ p ∈ s, x p ≠ 0) →
        x = coordinates s := fun s hy0 hy hs => by
    set y := coordinates s
    have hyx : y ≤ x := fun p => by
      by_cases hp : p ∈ s
      · exact (if_pos hp).trans_le (Nat.one_le_iff_ne_zero.2 (hs p hp))
      · exact (if_neg hp).trans_le (Nat.zero_le _)
    have hsum : x = y + (x - y) := (add_tsub_cancel_of_le hyx).symm
    have hz : ∀ f b, arcSum (x - y) f b =
        arcSum (x - y) (gluing.partner f) (gluing.vertexMap f b) := fun f b => by
      have := solves_iff_arcSum.1 hx.1 f b
      rw [hsum, arcSum_add, arcSum_add, hy f b] at this
      exact Nat.add_left_cancel this
    have h0 := (hx.2.2 y (x - y) (solves_iff_arcSum.2 hy) (solves_iff_arcSum.2 hz)
      hsum).resolve_left hy0
    rw [hsum, h0, add_zero]
  rcases le_or_le (solves_iff_arcSum.1 hx.1) h with h | h
  · rw [key plane (fun e => by simpa [coordinates, plane] using congrFun e (0, 7))
      (by decide +kernel) h, eulerCharacteristic_values.1]
    norm_num
  · rw [key otherSurface (fun e => by simpa [coordinates, otherSurface] using congrFun e (0, 7))
      (by decide +kernel) h, eulerCharacteristic_values.2.1]
    norm_num

/-- **There is an almost normal sphere** with an octagon. -/
theorem exists_sphere : ∃ S : Set gluing.space, gluing.IsOctagonalAlmostNormalSurface S ∧
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have ho : IsOctagonal sphere := by
    unfold IsOctagonal
    decide +kernel
  obtain ⟨S, hS, hS'⟩ := FundamentalSphere.exists_surface (g := gluing)
    (solves_iff_arcSum.2 (by decide +kernel)) ho
  refine ⟨S, hS', (hS.nonempty_homeomorph_sphere_iff hasNoReversedEdge_gluing
    (FundamentalSphere.octagons_le_one ho)).2 ⟨isConnectedCoordinates_sphere, ?_⟩⟩
  rw [Links.PieceCounts.hasEulerCharacteristic_iff hasNoReversedEdge_gluing
    (gluing.arcSum_eq_of_hasPieceCoordinates hS), eulerCharacteristic_values.2.2]
  norm_num

end Published3.ProjectiveSpace
