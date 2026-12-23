/-
Lemmas only: refinement keeps the count of the first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Fields
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The count of the first level after refinement

The vertices of the refined squares of level `0` are the coarse vertices, `k - 1` points inside
each coarse edge and `(k - 1) ^ 2` inside each coarse square.  Every coarse edge of the level is
the side of two of its squares or of one, then on the curve, so the number of vertices less that
of squares and half that of vertices of the curve does not change.

## Main results

* `FloerLinks.Detection.firstLevelCount_refined`: the count is unchanged.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (OnCoarse coordinate)

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- The four sides of a square, upwards. -/
def squareSides (s : Square) : Finset (Vertex × Vertex) :=
  {(s.base, s.middle₁), (s.middle₁, s.top), (s.base, s.middle₂), (s.middle₂, s.top)}

/-- The fine vertices inside the sides of a square. -/
def sidePoints (k : ℕ) (s : Square) : Finset Vertex :=
  (squareSides s ×ˢ Finset.Ico 1 k).image fun x => edgePoint k x.1.1 x.1.2 x.2

/-- A side upwards goes one level up, and the boundary has it. -/
theorem of_mem_squareSides {s : Square} {a b : Vertex} (h : (a, b) ∈ squareSides s) :
    b.level = a.level + 1 ∧ s.boundary a b ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  simp only [squareSides, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases p <;>
    simp [Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top, Vertex.level] <;>
    ring

/-- An edge in the boundary is a side, one way or the other. -/
theorem mem_squareSides_of_boundary_ne_zero {s : Square} {a b : Vertex}
    (h : s.boundary a b ≠ 0) : (a, b) ∈ squareSides s ∨ (b, a) ∈ squareSides s := by
  by_contra hn
  simp only [squareSides, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hn
  apply h
  have e : ∀ c d, ¬(a = c ∧ b = d) → ¬(b = c ∧ a = d) → edgeChain c d a b = 0 := fun c d h₁ h₂ => by
    rw [edgeChain, if_neg h₁, if_neg fun h => h₂ ⟨h.2, h.1⟩, sub_zero]
  unfold Square.boundary
  rw [edgeChain_swap s.middle₂ s.top a b, edgeChain_swap s.base s.middle₂ a b,
    e _ _ hn.1.1 hn.2.1, e _ _ hn.1.2.1 hn.2.2.1, e _ _ hn.1.2.2.1 hn.2.2.2.1,
    e _ _ hn.1.2.2.2 hn.2.2.2.2]
  rfl

/-- A point inside a side of a square. -/
theorem mem_sidePoints {s : Square} {v : Vertex} :
    v ∈ sidePoints k s ↔
      ∃ a b m, s.boundary a b ≠ 0 ∧ 0 < m ∧ m < k ∧ v = edgePoint k a b m := by
  simp only [sidePoints, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨a, b, m, ⟨hab, h₁, h₂⟩, rfl⟩
    exact ⟨a, b, m, (of_mem_squareSides hab).2, h₁, h₂, rfl⟩
  · rintro ⟨a, b, m, hab, h₁, h₂, rfl⟩
    rcases mem_squareSides_of_boundary_ne_zero hab with h | h
    · exact ⟨a, b, m, ⟨h, h₁, h₂⟩, rfl⟩
    · refine ⟨b, a, k - m, ⟨h, by omega, by omega⟩, ?_⟩
      rw [edgePoint_swap (by omega) a b]
      congr 1
      omega

/-- A square has `4 (k - 1)` points inside its sides. -/
theorem card_sidePoints (k : ℕ) (s : Square) : (sidePoints k s).card = 4 * (k - 1) := by
  rw [sidePoints, Finset.card_image_of_injOn, Finset.card_product, Nat.card_Ico]
  · congr 1
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> simp [squareSides, Square.middle₁, Square.middle₂, Square.top]
  · rintro ⟨⟨a, b⟩, m⟩ hx ⟨⟨c, d⟩, m'⟩ hy e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hx hy
    obtain ⟨hab, hab'⟩ := of_mem_squareSides hx.1
    obtain ⟨hcd, hcd'⟩ := of_mem_squareSides hy.1
    rcases eq_or_eq_of_edgePoint_eq (adjacent_of_boundary_ne_zero hab')
      (adjacent_of_boundary_ne_zero hcd') hx.2.1 hx.2.2 hy.2.2.le e with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩
    · rfl
    · omega

/-- The point at two steps in a scaled square is on a vertex, in a side or inside. -/
theorem corner_scaled_cases {s : Square} {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (∃ q ∈ squareVertices s,
        (⟨scaled k s.base, s.plane⟩ : Square).corner i j = scaled k q) ∨
      (⟨scaled k s.base, s.plane⟩ : Square).corner i j ∈ sidePoints k s ∨
        (0 < i ∧ i < k ∧ 0 < j ∧ j < k) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have side : ∀ {a b : Vertex} {m : ℕ} {w : Vertex},
      (a, b) ∈ squareSides ⟨⟨x, y, z⟩, p⟩ → 0 < m → m < k → edgePoint k a b m = w →
      w ∈ sidePoints k ⟨⟨x, y, z⟩, p⟩ := fun {a b m w} hab h₁ h₂ e =>
    mem_sidePoints.2 ⟨a, b, m, (of_mem_squareSides hab).2, h₁, h₂, e.symm⟩
  have vert : ∀ {q w : Vertex}, q ∈ squareVertices ⟨⟨x, y, z⟩, p⟩ → scaled k q = w →
      ∃ q ∈ squareVertices ⟨⟨x, y, z⟩, p⟩, w = scaled k q := fun {q w} hq e => ⟨q, hq, e.symm⟩
  by_cases hi₀ : i = 0
  · subst hi₀
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · refine .inl (vert (q := ⟨x, y, z⟩) (by simp [squareVertices]) ?_)
      cases p <;> simp [scaled, Square.corner]
    rcases hj.lt_or_eq with hjk | rfl
    · refine .inr (.inl (side (a := (⟨⟨x, y, z⟩, p⟩ : Square).base)
        (b := (⟨⟨x, y, z⟩, p⟩ : Square).middle₂) (by simp [squareSides]) hj₀ hjk ?_))
      cases p <;> simp [edgePoint, scaled, Square.corner, Square.middle₂]
    · refine .inl (vert (q := (⟨⟨x, y, z⟩, p⟩ : Square).middle₂) (by simp [squareVertices]) ?_)
      cases p <;> simp [scaled, Square.corner, Square.middle₂] <;> ring
  by_cases hik : i = k
  · subst hik
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · refine .inl (vert (q := (⟨⟨x, y, z⟩, p⟩ : Square).middle₁) (by simp [squareVertices]) ?_)
      cases p <;> simp [scaled, Square.corner, Square.middle₁] <;> ring
    rcases hj.lt_or_eq with hjk | rfl
    · refine .inr (.inl (side (a := (⟨⟨x, y, z⟩, p⟩ : Square).middle₁)
        (b := (⟨⟨x, y, z⟩, p⟩ : Square).top) (by simp [squareSides]) hj₀ hjk ?_))
      cases p <;> simp [edgePoint, scaled, Square.corner, Square.middle₁, Square.top] <;> ring
    · refine .inl (vert (q := (⟨⟨x, y, z⟩, p⟩ : Square).top) (by simp [squareVertices]) ?_)
      cases p <;> simp [scaled, Square.corner, Square.top] <;> ring_nf <;> simp
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · refine .inr (.inl (side (a := (⟨⟨x, y, z⟩, p⟩ : Square).base)
      (b := (⟨⟨x, y, z⟩, p⟩ : Square).middle₁) (by simp [squareSides]) (by omega) (by omega)
      (m := i) ?_))
    cases p <;> simp [edgePoint, scaled, Square.corner, Square.middle₁]
  rcases hj.lt_or_eq with hjk | rfl
  · exact .inr (.inr ⟨by omega, by omega, hj₀, hjk⟩)
  · refine .inr (.inl (side (a := (⟨⟨x, y, z⟩, p⟩ : Square).middle₂)
      (b := (⟨⟨x, y, z⟩, p⟩ : Square).top) (by simp [squareSides]) (by omega) (by omega)
      (m := i) ?_))
    cases p <;> simp [edgePoint, scaled, Square.corner, Square.middle₂, Square.top] <;> ring

/-- An interior point of a coarse square is on one coarse plane only. -/
theorem onCoarse_base_iff {x : ι × Fin k × Fin k} (hi : 0 < (x.2.1 : ℕ))
    (hj : 0 < (x.2.2 : ℕ)) (q : Plane) :
    OnCoarse k (refinedSquare k sq x).base q ↔ q = (sq x.1).plane := by
  have hmod : ∀ (a : ℤ) (n : Fin k), 0 < (n : ℕ) → ¬(k : ℤ) ∣ (k * a + (n : ℕ)) := fun a n h₁ hd => by
    have := Int.le_of_dvd (by omega) ((dvd_add_right (dvd_mul_right (k : ℤ) a)).1 hd)
    omega
  simp only [refinedSquare]
  generalize sq x.1 = s
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  cases p <;> cases q <;>
    simp [OnCoarse, coordinate, Square.shift, Square.corner, scaled, hmod _ _ hi, hmod _ _ hj]

/-- A point of an edge is on the coarse planes across which the edge does not move. -/
theorem onCoarse_edgePoint {a b : Vertex} {m : ℕ} {q : Plane}
    (h : coordinate a q = coordinate b q) : OnCoarse k (edgePoint k a b m) q := by
  cases q <;> simp only [coordinate] at h <;> simp [OnCoarse, coordinate, edgePoint, h]

/-- A point of an edge is never inside a coarse square. -/
theorem edgePoint_ne_base {x : ι × Fin k × Fin k} (hi : 0 < (x.2.1 : ℕ)) (hj : 0 < (x.2.2 : ℕ))
    {a b : Vertex} (hab : Adjacent a b) (m : ℕ) :
    edgePoint k a b m ≠ (refinedSquare k sq x).base := fun e => by
  obtain ⟨q, r, hqr, hq, hr⟩ : ∃ q r, q ≠ r ∧ coordinate a q = coordinate b q ∧
      coordinate a r = coordinate b r := by
    unfold Adjacent at hab
    by_cases hx : a.x = b.x
    · by_cases hy : a.y = b.y
      · exact ⟨.yz, .xz, by decide, hx, hy⟩
      · exact ⟨.yz, .xy, by decide, hx, by simp only [coordinate]; omega⟩
    · exact ⟨.xz, .xy, by decide, by simp only [coordinate]; omega,
        by simp only [coordinate]; omega⟩
  exact hqr (((onCoarse_base_iff hi hj q).1 (e ▸ onCoarse_edgePoint hq)).trans
    ((onCoarse_base_iff hi hj r).1 (e ▸ onCoarse_edgePoint hr)).symm)

variable [Fintype ι]

open Classical in
/-- The vertices of the refined squares of level `0`. -/
theorem biUnion_squareVertices_refined (hk : 0 < k) :
    ((Finset.univ.filter fun x : ι × Fin k × Fin k => lev x.1 = 0).biUnion fun x =>
        squareVertices (refinedSquare k sq x)) =
      ((Finset.univ.filter fun t => lev t = 0).biUnion fun t => squareVertices (sq t)).image
          (scaled k) ∪
        (Finset.univ.filter fun t => lev t = 0).biUnion (fun t => sidePoints k (sq t)) ∪
        (Finset.univ.filter fun x : ι × Fin k × Fin k =>
          lev x.1 = 0 ∧ 0 < (x.2.1 : ℕ) ∧ 0 < (x.2.2 : ℕ)).image
            (fun x => (refinedSquare k sq x).base) := by
  have hgrid : ∀ x : ι × Fin k × Fin k, ∀ v, v ∈ squareVertices (refinedSquare k sq x) ↔
      ∃ i ∈ ({(x.2.1 : ℕ), (x.2.1 : ℕ) + 1} : Finset ℕ),
        ∃ j ∈ ({(x.2.2 : ℕ), (x.2.2 : ℕ) + 1} : Finset ℕ),
          v = (⟨scaled k (sq x.1).base, (sq x.1).plane⟩ : Square).corner i j := fun x v => by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := Square.shift_vertices
      (⟨scaled k (sq x.1).base, (sq x.1).plane⟩ : Square) x.2.1 x.2.2
    rw [mem_squareVertices, refinedSquare, e₁, e₂, e₃, e₄]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    tauto
  have hall : ∀ t, lev t = 0 → ∀ i ≤ k, ∀ j ≤ k, (⟨scaled k (sq t).base, (sq t).plane⟩ : Square).corner i j ∈
      (Finset.univ.filter fun x : ι × Fin k × Fin k => lev x.1 = 0).biUnion fun x =>
        squareVertices (refinedSquare k sq x) := fun t ht i hi j hj => by
    refine Finset.mem_biUnion.2 ⟨(t, ⟨min i (k - 1), by omega⟩, ⟨min j (k - 1), by omega⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩, (hgrid _ _).2 ⟨i, ?_, j, ?_, rfl⟩⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨i, hi, j, hj, rfl⟩ := (hgrid x v).1 hv
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases corner_scaled_cases (k := k) (s := sq x.1) (i := i) (j := j)
        (by omega) (by omega) with ⟨q, hq, e⟩ | h | ⟨h₁, h₂, h₃, h₄⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨q, Finset.mem_biUnion.2 ⟨x.1, by simpa using hx', hq⟩, e.symm⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨x.1, by simpa using hx', h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(x.1, ⟨i, h₂⟩, ⟨j, h₄⟩), by simp [hx', h₁, h₃], rfl⟩)
  · intro hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv
    rcases hv with (⟨q, ⟨t, ht, hq⟩, rfl⟩ | ⟨t, ht, h⟩) | ⟨x, ⟨hx, -, -⟩, rfl⟩
    · rw [mem_squareVertices] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · convert hall t ht 0 (by omega) 0 (by omega) using 1
        cases h : (sq t).plane <;> simp [scaled, Square.corner]
      · convert hall t ht k le_rfl k le_rfl using 1
        cases h : (sq t).plane <;> simp [scaled, Square.corner, Square.top, h] <;> ring_nf <;> simp
      · convert hall t ht k le_rfl 0 (by omega) using 1
        cases h : (sq t).plane <;> simp [scaled, Square.corner, Square.middle₁, h] <;> ring
      · convert hall t ht 0 (by omega) k le_rfl using 1
        cases h : (sq t).plane <;> simp [scaled, Square.corner, Square.middle₂, h] <;> ring
    · obtain ⟨⟨⟨a, b⟩, m⟩, hm, rfl⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_product, squareSides, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Finset.mem_Ico] at hm
      rcases hm.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert hall t ht m hm.2.2.le 0 (by omega) using 1
        cases h : (sq t).plane <;>
          simp [edgePoint, scaled, Square.corner, Square.middle₁, h]
      · convert hall t ht k le_rfl m hm.2.2.le using 1
        cases h : (sq t).plane <;>
          simp [edgePoint, scaled, Square.corner, Square.middle₁, Square.top, h] <;> ring
      · convert hall t ht 0 (by omega) m hm.2.2.le using 1
        cases h : (sq t).plane <;>
          simp [edgePoint, scaled, Square.corner, Square.middle₂, h]
      · convert hall t ht m hm.2.2.le k le_rfl using 1
        cases h : (sq t).plane <;>
          simp [edgePoint, scaled, Square.corner, Square.middle₂, Square.top, h] <;> ring
    · exact hall x.1 hx x.2.1 x.2.1.2.le x.2.2 x.2.2.2.le

open Classical in
/-- The points inside the edges of level `0`, twice, are those of its squares and those of the
curve. -/
theorem two_mul_card_sidePoints (hS : IsCurve S next)
    (hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
      curveChain S next u v)
    (hknot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e) :
    2 * ((Finset.univ.filter fun t => lev t = 0).biUnion fun t => sidePoints k (sq t)).card =
      4 * (k - 1) * (Finset.univ.filter fun t => lev t = 0).card + (k - 1) * S.card := by
  set F := Finset.univ.filter fun t => lev t = 0 with hF
  set B := F.biUnion fun t => sidePoints k (sq t) with hB
  -- the squares at a point
  have hat : ∀ {a b : Vertex} {m : ℕ}, Adjacent a b → 0 < m → m < k → ∀ t,
      edgePoint k a b m ∈ sidePoints k (sq t) ↔ edgeSign sq τ t a b ≠ 0 := by
    intro a b m hab h₁ h₂ t
    rw [mem_sidePoints, edgeSign, mul_ne_zero_iff]
    constructor
    · rintro ⟨c, d, m', hcd, h₁', h₂', e⟩
      refine ⟨Units.ne_zero _, ?_⟩
      rcases eq_or_eq_of_edgePoint_eq hab (adjacent_of_boundary_ne_zero hcd) h₁ h₂ h₂'.le e with
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact hcd
      · rwa [boundary_swap (sq t) b a, neg_ne_zero]
    · exact fun h => ⟨a, b, m, h.2, h₁, h₂, rfl⟩
  have hcount : ∀ v ∈ B, (F.filter fun t => v ∈ sidePoints k (sq t)).card +
      (if v ∈ refinedCurve k S next then 1 else 0) = 2 := by
    intro v hv
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨a, b, m, hab, h₁, h₂, rfl⟩ := mem_sidePoints.1 hv
    have hadj := adjacent_of_boundary_ne_zero hab
    have hsame : (F.filter fun t => edgePoint k a b m ∈ sidePoints k (sq t)) =
        F.filter fun t => edgeSign sq τ t a b ≠ 0 :=
      Finset.filter_congr fun t _ => hat hadj h₁ h₂ t
    have hmem : edgePoint k a b m ∈ refinedCurve k S next ↔ curveChain S next a b ≠ 0 := by
      rw [mem_refinedCurve]
      constructor
      · rintro ⟨c, hc, m', hm', e⟩
        have hcc : curveChain S next c (next c) ≠ 0 := by
          simp [curveChain, hc, hS.not_back c hc]
        rcases eq_or_eq_of_edgePoint_eq hadj (hS.adjacent c hc) h₁ h₂ hm'.le e with
          ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · exact hcc
        · rwa [curveChain_swap, neg_ne_zero]
      · intro hc
        by_cases ha : a ∈ S ∧ next a = b
        · exact ⟨a, ha.1, m, h₂, by rw [ha.2]⟩
        · obtain ⟨hb, hb'⟩ : b ∈ S ∧ next b = a := by
            by_contra hb
            exact hc (by simp [curveChain, ha, hb])
          exact ⟨b, hb, k - m, by omega, by rw [hb', edgePoint_swap (by omega) a b,
            show k - (k - m) = m by omega]⟩
    have hne : edgeSign sq τ t a b ≠ 0 := mul_ne_zero (Units.ne_zero _) hab
    rw [hsame]
    by_cases hc : curveChain S next a b = 0
    · rw [if_neg (mt hmem.1 (not_not.2 hc)), add_zero]
      obtain ⟨r, r', hl, hr, hr', hall⟩ := hedges a b t hc hne
      have ht' : lev t = 0 := (Finset.mem_filter.1 ht).2
      have hr₀ : lev r = 0 := by
        by_cases e₁ : t = r
        · rwa [← e₁]
        · by_cases e₂ : t = r'
          · rwa [hl, ← e₂]
          · have := (hall t hne e₁ e₂).1
            omega
      have hne' : r ≠ r' := fun e => by
        rw [← e] at hr'
        omega
      rw [show F.filter (fun t => edgeSign sq τ t a b ≠ 0) = {r, r'} from ?_,
        Finset.card_pair hne']
      ext u
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hu, hu'⟩ => ?_, ?_⟩
      · by_contra hn
        rw [not_or] at hn
        have := (hall u hu' hn.1 hn.2).1
        omega
      · rintro (rfl | rfl)
        exacts [⟨hr₀, hr⟩, ⟨hl ▸ hr₀, by omega⟩]
    · rw [if_pos (hmem.2 hc)]
      obtain ⟨t₀, t₁, l₀, l₁, e₀, e₁, hall⟩ := hknot a b hc
      rw [show F.filter (fun t => edgeSign sq τ t a b ≠ 0) = {t₀} from ?_, Finset.card_singleton]
      ext u
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hu, hu'⟩ => ?_, ?_⟩
      · rcases hall u hu' with rfl | rfl
        · rfl
        · omega
      · rintro rfl
        exact ⟨l₀, e₀ ▸ hc⟩
  -- the points of the curve among them
  have hcurve : (B.filter fun v => v ∈ refinedCurve k S next) =
      (S ×ˢ Finset.Ico 1 k).image fun x => edgePoint k x.1 (next x.1) x.2 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Prod.exists]
    constructor
    · rintro ⟨hv, hv'⟩
      obtain ⟨c, hc, m, hm, rfl⟩ := mem_refinedCurve.1 hv'
      refine ⟨c, m, ⟨hc, ?_, hm⟩, rfl⟩
      by_contra hm₀
      obtain ⟨t, -, hv⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨a, b, m', hab, h₁, h₂, e⟩ := mem_sidePoints.1 hv
      rcases eq_or_eq_of_edgePoint_eq (adjacent_of_boundary_ne_zero hab) (hS.adjacent c hc) h₁ h₂
        hm.le e.symm with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ <;> omega
    · rintro ⟨c, m, ⟨hc, h₁, h₂⟩, rfl⟩
      have hne : curveChain S next c (next c) ≠ 0 := by simp [curveChain, hc, hS.not_back c hc]
      rw [← hboundary] at hne
      obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨Finset.mem_biUnion.2 ⟨t, ht, (hat (hS.adjacent c hc) h₁ h₂ t).2 hne⟩,
        edgePoint_mem hS hc (by omega) h₂.le⟩
  have hcard : (B.filter fun v => v ∈ refinedCurve k S next).card = (k - 1) * S.card := by
    rw [hcurve, Finset.card_image_of_injOn, Finset.card_product, Nat.card_Ico, mul_comm]
    rintro ⟨c, m⟩ hx ⟨d, m'⟩ hy e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hx hy
    have := edgePoint_curve_injective hS (k := k) (a₁ := (⟨c, hx.1⟩, ⟨m, hx.2.2⟩))
      (a₂ := (⟨d, hy.1⟩, ⟨m', hy.2.2⟩)) e
    simpa [Prod.ext_iff, Subtype.ext_iff, Fin.ext_iff] using this
  have hdouble : 4 * (k - 1) * F.card =
      ∑ v ∈ B, (F.filter fun t => v ∈ sidePoints k (sq t)).card := by
    refine Eq.trans ?_ (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := F) (t := B) (r := fun t v => v ∈ sidePoints k (sq t)))
    rw [Finset.sum_congr rfl fun t ht => show _ = 4 * (k - 1) from ?_, Finset.sum_const,
      smul_eq_mul, mul_comm]
    rw [← card_sidePoints k (sq t)]
    congr 1
    ext v
    simp only [Finset.bipartiteAbove, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv => Finset.mem_biUnion.2 ⟨t, ht, hv⟩
  rw [← hcard, hdouble, Finset.card_filter, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hcount, Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **Refinement keeps the count of the first level** of different squares on a curve that bounds
it, with the valences of a sampled chain. -/
theorem firstLevelCount_refined_of_edges (hsq : Function.Injective sq) (hS : IsCurve S next)
    (hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
      curveChain S next u v)
    (hknot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e)
    (hk : 0 < k) :
    firstLevelCount (refinedCurve k S next) (refinedSquare k sq)
        (fun x : ι × Fin k × Fin k => lev x.1) =
      firstLevelCount S sq lev := by
  set F := Finset.univ.filter fun t => lev t = 0 with hF
  set V := F.biUnion fun t => squareVertices (sq t) with hV
  set B := F.biUnion fun t => sidePoints k (sq t) with hB
  have hside : ∀ v ∈ B, ∃ a b m, Adjacent a b ∧ 0 < m ∧ m < k ∧ v = edgePoint k a b m :=
    fun v hv => by
      obtain ⟨t, -, hv⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨a, b, m, hab, h₁, h₂, e⟩ := mem_sidePoints.1 hv
      exact ⟨a, b, m, adjacent_of_boundary_ne_zero hab, h₁, h₂, e⟩
  have hinner : (Finset.univ.filter fun x : ι × Fin k × Fin k =>
      lev x.1 = 0 ∧ 0 < (x.2.1 : ℕ) ∧ 0 < (x.2.2 : ℕ)).card = F.card * (k - 1) * (k - 1) := by
    have e : (Finset.univ.filter fun x : ι × Fin k × Fin k =>
        lev x.1 = 0 ∧ 0 < (x.2.1 : ℕ) ∧ 0 < (x.2.2 : ℕ)) =
          F ×ˢ ((Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)) ×ˢ
            Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)) := by
      ext x
      simp [hF]
    have e' : (Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)).card = k - 1 := by
      rw [show (Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)) = Finset.univ.erase ⟨0, hk⟩ from
          by ext i; simp [Fin.ext_iff, Nat.pos_iff_ne_zero],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [e, Finset.card_product, Finset.card_product, e', mul_assoc]
  have hV' : ((Finset.univ.filter fun x : ι × Fin k × Fin k => lev x.1 = 0).biUnion fun x =>
      squareVertices (refinedSquare k sq x)).card =
        V.card + B.card + F.card * (k - 1) * (k - 1) := by
    rw [biUnion_squareVertices_refined hk, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      hinner]
    · rintro x hx y hy (e : (refinedSquare k sq x).base = (refinedSquare k sq y).base)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have hp : (sq x.1).plane = (sq y.1).plane :=
        (onCoarse_base_iff hy.2.1 hy.2.2 _).1
          (e ▸ (onCoarse_base_iff hx.2.1 hx.2.2 _).2 rfl)
      exact refinedSquare_injective hk hsq (Square.ext e hp)
    · intro a _ b _ e
      simp only [scaled, Vertex.mk.injEq, mul_eq_mul_left_iff, Nat.cast_eq_zero, hk.ne',
        or_false] at e
      exact Vertex.ext e.1 e.2.1 e.2.2
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨a, b, m, hab, h₁, h₂, e⟩ := hside _ hv'
      rw [← edgePoint_zero k q ⟨q.x + 1, q.y, q.z⟩] at e
      rcases eq_or_eq_of_edgePoint_eq hab (show Adjacent q ⟨q.x + 1, q.y, q.z⟩ by simp [Adjacent])
        h₁ h₂ (Nat.zero_le k) e.symm with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ <;> omega
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨q, -, e⟩ := Finset.mem_image.1 hv
        rw [← edgePoint_zero k q ⟨q.x + 1, q.y, q.z⟩] at e
        exact edgePoint_ne_base hx.2.1 hx.2.2 (by simp [Adjacent]) 0 e
      · obtain ⟨a, b, m, hab, -, -, e⟩ := hside _ hv
        exact edgePoint_ne_base hx.2.1 hx.2.2 hab m e.symm
  have hF' : (Finset.univ.filter fun x : ι × Fin k × Fin k => lev x.1 = 0).card =
      F.card * k * k := by
    rw [show (Finset.univ.filter fun x : ι × Fin k × Fin k => lev x.1 = 0) =
      F ×ˢ (Finset.univ : Finset (Fin k × Fin k)) from by ext x; simp [hF]]
    simp [mul_assoc]
  have hB' := two_mul_card_sidePoints (k := k) hS hboundary hknot hedges
  rw [← hF, ← hB] at hB'
  simp only [firstLevelCount, hV', hF', card_refinedCurve hS, ← hF, ← hV]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hB' ⊢
  have := congrArg (fun n : ℕ => (n : ℚ)) hB'
  push_cast at this ⊢
  linear_combination (1 / 2 : ℚ) * this

/-- Refinement keeps the count of the first level of a sampled chain. -/
theorem firstLevelCount_refined {lo hi : Vertex} (h : IsSampledChain lo hi S next sq τ lev)
    (hk : 0 < k) :
    firstLevelCount (refinedCurve k S next) (refinedSquare k sq)
        (fun x : ι × Fin k × Fin k => lev x.1) =
      firstLevelCount S sq lev :=
  firstLevelCount_refined_of_edges h.injective h.curve h.boundary h.knot h.edges hk

end FloerLinks.Detection
