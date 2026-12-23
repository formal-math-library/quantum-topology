/-
Lemmas only: the squares of a refinement and the edges of the fine lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineBalanced
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks

/-!
# Refined families of squares

When the lattice is refined `k` times each square of a family becomes `k` times `k` squares.  An
edge of the fine lattice is a piece of a coarse edge, and then it meets one subdividing square of
every square at that edge with the same sign, or it lies inside at most one coarse square, and
then two squares subdividing it meet there with opposite signs.

## Main definitions

* `FloerLinks.Detection.refinedSquare`: the refined family.
* `FloerLinks.Detection.edgePoint`, `FloerLinks.Detection.IsPiece`: pieces of a coarse edge.

## Main results

* `FloerLinks.Detection.exists_pieceSection`: the squares at a piece of a coarse edge.
* `FloerLinks.Detection.exists_opposite_of_not_piece`: the squares at any other edge.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (IsSubsquare coarseCube OnCoarse coordinate)

variable {ι : Type*} {k : ℕ}

/-- A vertex of the coarse lattice in the fine one. -/
def scaled (k : ℕ) (v : Vertex) : Vertex := ⟨k * v.x, k * v.y, k * v.z⟩

/-- The vertex `m` fine steps from the first end of a coarse edge towards the second. -/
def edgePoint (k : ℕ) (a b : Vertex) (m : ℕ) : Vertex :=
  ⟨k * a.x + m * (b.x - a.x), k * a.y + m * (b.y - a.y), k * a.z + m * (b.z - a.z)⟩

/-- The fine edge from `u` to `v` is a piece of the coarse edge from `a` to `b`. -/
def IsPiece (k : ℕ) (a b u v : Vertex) : Prop :=
  Adjacent a b ∧ ∃ m < k, u = edgePoint k a b m ∧ v = edgePoint k a b (m + 1)

/-- The squares subdividing those of a family. -/
def refinedSquare (k : ℕ) (sq : ι → Square) (x : ι × Fin k × Fin k) : Square :=
  (⟨scaled k (sq x.1).base, (sq x.1).plane⟩ : Square).shift x.2.1 x.2.2

/-- An edge begins at its first end. -/
@[simp] theorem edgePoint_zero (k : ℕ) (a b : Vertex) : edgePoint k a b 0 = scaled k a := by
  simp [edgePoint, scaled]

/-- An edge ends at its second end. -/
@[simp] theorem edgePoint_self (k : ℕ) (a b : Vertex) : edgePoint k a b k = scaled k b := by
  simp only [edgePoint, scaled, Vertex.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- An edge backwards. -/
theorem edgePoint_swap {m : ℕ} (hm : m ≤ k) (a b : Vertex) :
    edgePoint k b a m = edgePoint k a b (k - m) := by
  simp only [edgePoint, Vertex.ext_iff, Nat.cast_sub hm]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Pieces backwards. -/
theorem IsPiece.swap {a b u v : Vertex} (h : IsPiece k a b u v) : IsPiece k b a v u := by
  obtain ⟨hab, m, hm, rfl, rfl⟩ := h
  refine ⟨hab.symm, k - (m + 1), by omega, ?_, ?_⟩
  all_goals exact ((edgePoint_swap (by omega) _ _).trans (congrArg _ (by omega))).symm

/-- The step of a piece is that of its edge. -/
theorem IsPiece.sub_eq {a b u v : Vertex} (h : IsPiece k a b u v) :
    b.x - a.x = v.x - u.x ∧ b.y - a.y = v.y - u.y ∧ b.z - a.z = v.z - u.z := by
  obtain ⟨-, m, -, rfl, rfl⟩ := h
  simp only [edgePoint]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The ends of a piece are neighbours. -/
theorem IsPiece.adjacent {a b u v : Vertex} (h : IsPiece k a b u v) : Adjacent u v := by
  obtain ⟨h₁, h₂, h₃⟩ := h.sub_eq
  have := h.1
  unfold Adjacent at *
  omega

/-- The refined squares subdivide. -/
theorem isSubsquare_refinedSquare (sq : ι → Square) (x : ι × Fin k × Fin k) :
    IsSubsquare k (sq x.1) (refinedSquare k sq x) := by
  obtain ⟨t, ⟨i, hi⟩, ⟨j, hj⟩⟩ := x
  have hk : (0 : ℤ) < k := by omega
  have e : ∀ (a : ℤ) (i : ℕ), i < k → ((k : ℤ) * a + i) / k = a := fun a i hi => by
    rw [Int.ediv_eq_iff_of_pos hk]
    constructor <;> nlinarith [(by exact_mod_cast hi : (i : ℤ) + 1 ≤ k)]
  simp only [refinedSquare]
  obtain ⟨⟨a, b, c⟩, p⟩ := sq t
  cases p <;> simp [IsSubsquare, Square.shift, Square.corner, scaled, e _ _ hi, e _ _ hj]

/-- Every subdividing square is in the refined family. -/
theorem exists_refinedSquare_eq (hk : 0 < k) {sq : ι → Square} {t : ι} {s' : Square}
    (h : IsSubsquare k (sq t) s') :
    ∃ i j : Fin k, refinedSquare k sq (t, i, j) = s' := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  let r : ℤ → Fin k := fun a => ⟨(a % (k : ℤ)).toNat, by
    have := Int.emod_lt_of_pos a hk'
    omega⟩
  have e : ∀ a b : ℤ, a / (k : ℤ) = b → (k : ℤ) * b + ((r a : ℕ) : ℤ) = a := fun a b h => by
    subst h
    show (k : ℤ) * (a / k) + ((a % (k : ℤ)).toNat : ℤ) = a
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hk'.ne')]
    exact Int.mul_ediv_add_emod a k
  simp only [refinedSquare]
  revert h
  generalize sq t = s
  intro h
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  obtain ⟨⟨x, y, z⟩, p'⟩ := s'
  obtain ⟨rfl, h⟩ := h
  cases p' <;> obtain ⟨h₁, h₂, h₃⟩ := h
  · exact ⟨r x, r y, by simp [Square.shift, Square.corner, scaled, e _ _ h₁, e _ _ h₂, ← h₃]⟩
  · exact ⟨r x, r z, by simp [Square.shift, Square.corner, scaled, e _ _ h₁, e _ _ h₂, ← h₃]⟩
  · exact ⟨r y, r z, by simp [Square.shift, Square.corner, scaled, e _ _ h₁, e _ _ h₂, ← h₃]⟩

/-- The refined family of one square is injective. -/
theorem refinedSquare_injective_snd {sq : ι → Square} {x y : ι × Fin k × Fin k} (h : x.1 = y.1)
    (e : refinedSquare k sq x = refinedSquare k sq y) : x = y := by
  obtain ⟨t, i, j⟩ := x
  obtain ⟨t', i', j'⟩ := y
  obtain rfl : t = t' := h
  simp only [refinedSquare] at e
  revert e
  generalize sq t = s
  intro e
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  cases p <;>
    simp [Square.shift, Square.corner, scaled] at e <;>
    simp [Fin.ext_iff, e.1, e.2]

/-- Different squares have different subdividing squares. -/
theorem refinedSquare_injective (hk : 0 < k) {sq : ι → Square} (hsq : Function.Injective sq) :
    Function.Injective (refinedSquare k sq) := fun x y e =>
  refinedSquare_injective_snd
    (hsq ((e ▸ isSubsquare_refinedSquare sq x).eq hk (isSubsquare_refinedSquare sq y))) e

/-- The refined family fills the subdivided squares. -/
theorem range_refinedSquare (hk : 0 < k) (sq : ι → Square) :
    Set.range (refinedSquare k sq) = Lattice.subsheets k (Set.range sq) := by
  ext s'
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.1, rfl⟩, isSubsquare_refinedSquare sq x⟩
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    obtain ⟨i, j, e⟩ := exists_refinedSquare_eq hk h
    exact ⟨_, e⟩

/-- A subdividing square has the same negative side. -/
theorem negSide_refinedSquare (sq : ι → Square) (x : ι × Fin k × Fin k) (σ : ℤˣ) :
    (refinedSquare k sq x).negSide σ = (sq x.1).negSide σ := rfl

/-- The side planes of an edge are the two through it. -/
theorem exists_sidePlane_eq {P p : Plane} (h : p ≠ P) : ∃ q, sidePlane P q = p := by
  cases P <;> cases p <;> first | exact absurd rfl h | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩

/-- An ascending edge on two coarse planes is a piece. -/
theorem isPiece_of_onCoarse (hk : 0 < k) {P : Plane} {a : Vertex}
    (h : ∀ q, OnCoarse k a (sidePlane P q)) :
    IsPiece k (coarseCube k a) (P.normal.translate (coarseCube k a)) a
      (P.normal.translate a) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨x, y, z⟩ := a
  have h₁ := h true
  have h₂ := h false
  refine ⟨?_, ((coordinate ⟨x, y, z⟩ P) % (k : ℤ)).toNat, ?_, ?_⟩
  · cases P <;> simp [Adjacent, Plane.normal, Vertex.translate, coarseCube]
  · have := Int.emod_lt_of_pos (coordinate ⟨x, y, z⟩ P) hk'
    omega
  cases P <;> simp only [OnCoarse, coordinate, sidePlane] at h₁ h₂ <;>
    simp [edgePoint, Plane.normal, Vertex.translate, coarseCube, coordinate, Vertex.ext_iff,
      Int.mul_ediv_cancel' h₁, Int.mul_ediv_cancel' h₂,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne'), Int.mul_ediv_add_emod] <;>
    linarith [Int.mul_ediv_add_emod x k, Int.mul_ediv_add_emod y k, Int.mul_ediv_add_emod z k]

/-- An ascending piece lies on two coarse planes, over the edge at the coarse vertex below it. -/
theorem IsPiece.ascending {P : Plane} {a c d : Vertex}
    (h : IsPiece k c d a (P.normal.translate a)) :
    (∀ q, OnCoarse k a (sidePlane P q)) ∧ c = coarseCube k a ∧
      d = P.normal.translate (coarseCube k a) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.sub_eq
  obtain ⟨-, m, hm, ha, -⟩ := h
  have hk : (0 : ℤ) < k := by omega
  have e : ((k : ℤ) * 0 + m) / k = 0 := by
    rw [mul_zero, zero_add]
    exact Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hm)
  have e' : ∀ i : ℤ, ((k : ℤ) * i + m) / k = i := fun i => by
    rw [add_comm, Int.add_mul_ediv_left _ _ hk.ne']
    simpa using e
  obtain ⟨x, y, z⟩ := a
  obtain ⟨c₁, c₂, c₃⟩ := c
  obtain ⟨d₁, d₂, d₃⟩ := d
  cases P <;> simp [Plane.normal, Vertex.translate] at h₁ h₂ h₃ <;>
    simp [edgePoint, h₁, h₂, h₃] at ha <;> obtain ⟨rfl, rfl, rfl⟩ := ha <;>
    simp [OnCoarse, coordinate, sidePlane, coarseCube, Plane.normal, Vertex.translate,
      Int.mul_ediv_cancel_left _ hk.ne', e'] <;>
    omega

variable {sq : ι → Square} {τ : ι → ℤˣ}

/-- A refined square on an ascending edge and its coarse square. -/
theorem exists_edgeSquare_refined (hk : 0 < k) {P : Plane} {a : Vertex} {x : ι × Fin k × Fin k}
    (h : edgeSign (refinedSquare k sq) (fun x => τ x.1) x a (P.normal.translate a) ≠ 0) :
    ∃ q b, refinedSquare k sq x = edgeSquare P a q b ∧ OnCoarse k a (sidePlane P q) ∧
      (OnCoarse k a (sidePlane P !q) → sq x.1 = edgeSquare P (coarseCube k a) q b) ∧
      (¬OnCoarse k a (sidePlane P !q) → sq x.1 = edgeSquare P (coarseCube k a) q false) := by
  obtain ⟨q, b, e⟩ := exists_edgeSquare (right_ne_zero_of_mul h)
  have hsub := e.symm ▸ isSubsquare_refinedSquare sq x
  obtain ⟨hq, hs⟩ := (Lattice.isSubsquare_edgeSquare_iff hk _ q b).1 hsub
  exact ⟨q, b, e.symm, hq, fun h' => by rw [hs]; simp [h'], fun h' => by rw [hs]; simp [h']⟩

/-- The squares of an ascending piece. -/
theorem exists_pieceSection_axis [Nonempty (Fin k)] {P : Plane} {a : Vertex}
    (h : ∀ q, OnCoarse k a (sidePlane P q)) :
    ∃ g : ι → ι × Fin k × Fin k, (∀ t, (g t).1 = t) ∧
      (∀ t, edgeSign (refinedSquare k sq) (fun x => τ x.1) (g t) a (P.normal.translate a) =
        edgeSign sq τ t (coarseCube k a) (P.normal.translate (coarseCube k a))) ∧
      ∀ x, edgeSign (refinedSquare k sq) (fun x => τ x.1) x a (P.normal.translate a) ≠ 0 →
        x = g x.1 := by
  classical
  have hk : 0 < k := Fin.pos_iff_nonempty.2 inferInstance
  have hex : ∀ t, ∃ x : ι × Fin k × Fin k, x.1 = t ∧ ∀ q b,
      sq t = edgeSquare P (coarseCube k a) q b → refinedSquare k sq x = edgeSquare P a q b := by
    intro t
    by_cases ht : ∃ q b, sq t = edgeSquare P (coarseCube k a) q b
    · obtain ⟨q, b, e⟩ := ht
      obtain ⟨i, j, hij⟩ := exists_refinedSquare_eq hk (sq := sq) (t := t)
        (s' := edgeSquare P a q b)
        ((Lattice.isSubsquare_edgeSquare_iff hk _ q b).2 ⟨h q, by simp [e, h (!q)]⟩)
      refine ⟨(t, i, j), rfl, fun q' b' e' => ?_⟩
      obtain ⟨rfl, rfl⟩ : q = q' ∧ b = b' :=
        Prod.ext_iff.1 (edgeSquare_injective (a₁ := (q, b)) (a₂ := (q', b')) (e.symm.trans e'))
      exact hij
    · exact ⟨(t, Classical.arbitrary _, Classical.arbitrary _), rfl,
        fun q b e => absurd ⟨q, b, e⟩ ht⟩
  choose g hg₁ hg₂ using hex
  have key : ∀ x, edgeSign (refinedSquare k sq) (fun x => τ x.1) x a (P.normal.translate a) ≠ 0 →
      x = g x.1 := fun x hx => by
    obtain ⟨q, b, e, -, hs, -⟩ := exists_edgeSquare_refined hk hx
    exact refinedSquare_injective_snd (hg₁ _).symm (e.trans (hg₂ _ q b (hs (h _))).symm)
  refine ⟨g, hg₁, fun t => ?_, key⟩
  simp only [edgeSign, hg₁]
  by_cases ht : ∃ q b, sq t = edgeSquare P (coarseCube k a) q b
  · obtain ⟨q, b, e⟩ := ht
    rw [hg₂ t q b e, e, Lattice.boundary_edgeSquare, Lattice.boundary_edgeSquare]
  · have h₀ : (sq t).boundary (coarseCube k a) (P.normal.translate (coarseCube k a)) = 0 := by
      by_contra hne
      obtain ⟨q, b, e⟩ := exists_edgeSquare hne
      exact ht ⟨q, b, e.symm⟩
    have h₁ : (refinedSquare k sq (g t)).boundary a (P.normal.translate a) = 0 := by
      by_contra hne
      obtain ⟨q, b, -, -, hs, -⟩ := exists_edgeSquare_refined hk (sq := sq) (τ := τ) (x := g t)
        (mul_ne_zero (Units.ne_zero _) hne)
      exact ht ⟨q, b, hg₁ t ▸ hs (h _)⟩
    rw [h₀, h₁]

/-- **The squares at a piece of a coarse edge**: one for each square at the edge, with its
sign. -/
theorem exists_pieceSection {a b u v : Vertex} (h : IsPiece k a b u v) :
    ∃ g : ι → ι × Fin k × Fin k, (∀ t, (g t).1 = t) ∧
      (∀ t, edgeSign (refinedSquare k sq) (fun x => τ x.1) (g t) u v = edgeSign sq τ t a b) ∧
      ∀ x, edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v ≠ 0 → x = g x.1 := by
  obtain ⟨m, hm, -⟩ := h.2
  have : Nonempty (Fin k) := ⟨⟨m, hm⟩⟩
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent h.adjacent
  · obtain ⟨hon, rfl, rfl⟩ := h.ascending
    exact exists_pieceSection_axis hon
  · obtain ⟨hon, rfl, rfl⟩ := h.swap.ascending
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection_axis (sq := sq) (τ := τ) hon
    refine ⟨g, hg₁, fun t => ?_, fun x hx => hg₃ x ?_⟩
    · rw [edgeSign_swap, hg₂, ← edgeSign_swap]
    · rwa [edgeSign_swap, neg_ne_zero] at hx

/-- **The squares at any other edge**: two squares subdividing one square, with opposite signs. -/
theorem exists_opposite_of_not_piece (hsq : Function.Injective sq) {u v : Vertex}
    (h : ∀ a b, ¬IsPiece k a b u v) {x : ι × Fin k × Fin k}
    (hx : edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v ≠ 0) :
    ∃ x', x' ≠ x ∧ x'.1 = x.1 ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) x' u v =
        -edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v ∧
      ∀ y, edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0 → y = x ∨ y = x' := by
  have hk : 0 < k := x.2.1.pos
  have key : ∀ (P : Plane) (a : Vertex), (∀ c d, ¬IsPiece k c d a (P.normal.translate a)) →
      edgeSign (refinedSquare k sq) (fun x => τ x.1) x a (P.normal.translate a) ≠ 0 →
      ∃ x', x' ≠ x ∧ x'.1 = x.1 ∧
        edgeSign (refinedSquare k sq) (fun x => τ x.1) x' a (P.normal.translate a) =
          -edgeSign (refinedSquare k sq) (fun x => τ x.1) x a (P.normal.translate a) ∧
        ∀ y, edgeSign (refinedSquare k sq) (fun x => τ x.1) y a (P.normal.translate a) ≠ 0 →
          y = x ∨ y = x' := by
    intro P a hp hx
    obtain ⟨q, b, e, hq, -, hs⟩ := exists_edgeSquare_refined hk hx
    have hq' : ¬OnCoarse k a (sidePlane P !q) := fun hq' =>
      hp _ _ (isPiece_of_onCoarse hk fun r => by cases r <;> cases q <;> assumption)
    obtain ⟨i, j, hij⟩ := exists_refinedSquare_eq hk (sq := sq) (t := x.1)
      (s' := edgeSquare P a q !b)
      ((Lattice.isSubsquare_edgeSquare_iff hk _ q (!b)).2 ⟨hq, by rw [hs hq']; simp [hq']⟩)
    refine ⟨(x.1, i, j), fun he => ?_, rfl, ?_, fun y hy => ?_⟩
    · rw [he, e] at hij
      simpa using edgeSquare_injective (a₁ := (q, b)) (a₂ := (q, !b)) hij
    · simp only [edgeSign, hij, e, Lattice.boundary_edgeSquare]
      cases q <;> cases b <;> simp
    · obtain ⟨q', b', e', hq₁, -, hs'⟩ := exists_edgeSquare_refined hk hy
      obtain rfl : q' = q := by
        by_contra hne
        exact hq' (by rwa [show (!q) = q' by revert hne; cases q <;> cases q' <;> simp])
      have h₁ : y.1 = x.1 := hsq ((hs' hq').trans (hs hq').symm)
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · exact .inl (refinedSquare_injective_snd h₁ (e'.trans e.symm))
      · exact .inr (refinedSquare_injective_snd h₁ (e'.trans hij.symm))
  have hadj : Adjacent u v := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hx)
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent hadj
  · exact key P u h hx
  · rw [edgeSign_swap, neg_ne_zero] at hx
    obtain ⟨x', h₁, h₂, h₃, h₄⟩ := key P v (fun c d hc => h d c hc.swap) hx
    refine ⟨x', h₁, h₂, ?_, fun y hy => h₄ y ?_⟩
    · rw [edgeSign_swap, h₃, ← edgeSign_swap]
    · rwa [edgeSign_swap, neg_ne_zero] at hy

end FloerLinks.Detection
