/-
The corners of a second triangulation are vertices of the polygons of the first.
-/
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.Transition.Polygon

/-!
# Cusps

The flags at the corners of a triangle are seen from every point over it, so near a puncture the
flag at a corner of any triangulation is that of a vertex of some polygon of the first one.  If
one local system separates the vertices of the polygons, the vertex does not depend on the local
system.

## Main statements

* `FockGoncharov.exists_cuspVertex`: the vertex of a corner of a second triangulation.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v w

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

variable {F E : Type} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  {q₀ : F × Fin 3} {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))
  {L : FramedLocalSystem K m P} {G : F → Fin 3 → Flag K m}

variable (L G) in
/-- The flag at the corner `i` of a triangle, seen from a point of the triangle and carried along
a class of paths to a base point. -/
def coverFlag {z₀ : ↥((P : Set M)ᶜ)} (f : F) (x : idealTriangle)
    (c : Path.Homotopic.Quotient z₀ (T.faceMap f x)) (i : Fin 3) : Flag K m :=
  (classTransport L.localSystem c)⁻¹ •
    classTransport L.localSystem (T.faceClass f triangleCentre x) • G f i

/-- The flag at a corner seen from another point of the triangle. -/
theorem coverFlag_move {z₀ : ↥((P : Set M)ᶜ)} (f : F) (x y : idealTriangle)
    (c : Path.Homotopic.Quotient z₀ (T.faceMap f x)) (i : Fin 3) :
    coverFlag L G f y (c.trans (T.faceClass f x y)) i = coverFlag L G f x c i := by
  simp only [coverFlag]
  rw [← T.faceClass_trans f triangleCentre x y, classTransport_trans, classTransport_trans,
    _root_.mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

/-- The flag at a corner is that of the framing at points close to it. -/
theorem coverFlag_corner {z₀ : ↥((P : Set M)ᶜ)} {f : F} {x : idealTriangle}
    (c : Path.Homotopic.Quotient z₀ (T.faceMap f x)) {i : Fin 3} {p : P}
    (hGi : G f i = classTransport L.localSystem (T.faceClass f x triangleCentre) •
      L.flag p (T.faceMap f x)) :
    coverFlag L G f x c i = (classTransport L.localSystem c)⁻¹ • L.flag p (T.faceMap f x) := by
  simp only [coverFlag]
  rw [hGi, smul_smul (classTransport L.localSystem (T.faceClass f triangleCentre x)),
    ← classTransport_trans, T.faceClass_trans, T.faceClass_self, classTransport_refl, one_smul]

/-- The flags of a branch seen from a point of its triangle. -/
theorem branchFlags_eq_coverFlag (p : Branch m T q₀) (x : idealTriangle) (i : Fin 3) :
    branchFlags L G p i = coverFlag L G p.side.1 x (coverPoint p x).2 (p.side.2 + i) := by
  simp only [coverFlag, coverPoint, branchFlags]
  rw [← T.faceClass_trans p.side.1 triangleCentre (triangleMid p.side.2) x, classTransport_trans]
  erw [classTransport_trans, classTransport_pathIn]
  on_goal 1 =>
    rw [_root_.mul_inv_rev, mul_smul, mul_smul]
    congr 1
    exact eq_inv_smul_iff.2 rfl
  all_goals rfl

/-- The side and the class of a branch, without its matrix. -/
def Branch.route (p : Branch m T q₀) :
    Σ s : F × Fin 3, Path.Homotopic.Quotient (T.sideMid q₀) (T.sideMid s) :=
  ⟨p.side, p.cls⟩

theorem route_next {m' : ℕ} {p : Branch m T q₀} {p' : Branch m' T q₀} (h : p.route = p'.route)
    (b : Fin 3) : (p.next σ hmate b).route = (p'.next σ hmate b).route := by
  obtain ⟨s, c, A⟩ := p
  obtain ⟨s', c', A'⟩ := p'
  cases h
  rfl

theorem coverPoint_route {m' : ℕ} {p : Branch m T q₀} {p' : Branch m' T q₀}
    (h : p.route = p'.route) (x : idealTriangle) : coverPoint p x = coverPoint p' x := by
  obtain ⟨s, c, A⟩ := p
  obtain ⟨s', c', A'⟩ := p'
  cases h
  rfl

/-- The polygons do not depend on the rank. -/
theorem HalfNode.exists_route_eq {m' : ℕ} : ∀ {n : ℕ} {p q : Branch m T q₀}
    {p' : Branch m' T q₀} {w : Fin 3 → ℕ}, p.route = p'.route → HalfNode σ hmate n p q w →
      ∃ q' : Branch m' T q₀, q.route = q'.route ∧ HalfNode σ hmate n p' q' w
  | n + 1, p, q, p', w, h, Or.inl ⟨hq, hw⟩ => ⟨p', hq ▸ h, Or.inl ⟨rfl, hw⟩⟩
  | n + 1, p, q, p', w, h, Or.inr (Or.inl hn) => by
    obtain ⟨q', e, hq'⟩ := HalfNode.exists_route_eq (route_next hmate h 1) hn
    exact ⟨q', e, Or.inr (Or.inl hq')⟩
  | n + 1, p, q, p', w, h, Or.inr (Or.inr ⟨v, hn, hw⟩) => by
    obtain ⟨q', e, hq'⟩ := HalfNode.exists_route_eq (route_next hmate h 2) hn
    exact ⟨q', e, Or.inr (Or.inr ⟨v, hq', hw⟩)⟩

theorem PolyNode.exists_route_eq (m' : ℕ) {n : ℕ} {q : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : PolyNode σ hmate n q w) :
    ∃ q' : Branch m' T q₀, q.route = q'.route ∧ PolyNode σ hmate n q' w := by
  rcases h with h | ⟨v, h, hw⟩
  · obtain ⟨q', e, h'⟩ := h.exists_route_eq hmate
      (show (rootBranch m T q₀).route = (rootBranch m' T q₀).route from rfl)
    exact ⟨q', e, Or.inl h'⟩
  · obtain ⟨q', e, h'⟩ := h.exists_route_eq hmate (route_next (σ := σ) hmate
      (show (rootBranch m T q₀).route = (rootBranch m' T q₀).route from rfl) 0)
    exact ⟨q', e, Or.inr ⟨v, h', hw⟩⟩

/-! ### The vertices -/

section glued

variable {α : Type*} {φ : Branch m T q₀ → Fin 3 → α} (hφ : IsGlued hmate φ σ)
include hφ

theorem halfVertex_two_mul : ∀ (n : ℕ) (p : Branch m T q₀) {k : ℕ}, k ≤ 2 ^ n →
    halfVertex σ hmate φ (n + 1) p (2 * k) = halfVertex σ hmate φ n p k
  | 0, p, k, hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hk) with rfl | rfl
    · simpa [halfVertex] using (hφ p 1).2
    · simpa [halfVertex] using (hφ p 2).1
  | n + 1, p, k, hk => by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
    conv_lhs => rw [halfVertex]
    conv_rhs => rw [halfVertex]
    by_cases h : k ≤ 2 ^ n
    · rw [if_pos (by omega), if_pos h, halfVertex_two_mul n _ h]
    · rw [if_neg (by omega), if_neg h, show 2 * k - 2 ^ (n + 1) = 2 * (k - 2 ^ n) by omega,
        halfVertex_two_mul n _ (by omega)]

theorem polyVertex_two_mul (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (n + 1)) :
    polyVertex σ hmate φ (n + 1) (2 * k) = polyVertex σ hmate φ n k := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
  simp only [polyVertex]
  by_cases h : k ≤ 2 ^ n
  · rw [if_pos (by omega), if_pos h, halfVertex_two_mul hmate hφ n _ h]
  · rw [if_neg (by omega), if_neg h, show 2 * k - 2 ^ (n + 1) = 2 * (k - 2 ^ n) by omega,
      halfVertex_two_mul hmate hφ n _ (by omega)]

/-- A vertex of a polygon in a larger one. -/
theorem polyVertex_pow_mul (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (n + 1)) :
    ∀ d : ℕ, polyVertex σ hmate φ (n + d) (2 ^ d * k) = polyVertex σ hmate φ n k
  | 0 => by simp
  | d + 1 => by
    rw [← add_assoc, pow_succ, mul_comm (2 ^ d) 2, mul_assoc, polyVertex_two_mul hmate hφ,
      polyVertex_pow_mul n hk d]
    calc 2 ^ d * k ≤ 2 ^ d * 2 ^ (n + 1) := Nat.mul_le_mul_left _ hk
      _ = 2 ^ (n + d + 1) := by rw [← pow_add]; ring_nf

theorem polyVertex_period (n : ℕ) :
    polyVertex σ hmate φ n (2 ^ (n + 1)) = polyVertex σ hmate φ n 0 := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
  have := Nat.two_pow_pos n
  simp only [polyVertex]
  rw [if_neg (by omega), if_pos (Nat.zero_le _), show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega,
    (halfVertex_ends hmate hφ n _).2, (halfVertex_ends hmate hφ n _).1, (hφ _ 0).1]
  rfl

/-- The second half of a polygon. -/
theorem polyVertex_add (n j : ℕ) : polyVertex σ hmate φ n (j + 2 ^ n) =
    halfVertex σ hmate φ n ((rootBranch m T q₀).next σ hmate 0) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [polyVertex, if_pos (by omega), zero_add, (halfVertex_ends hmate hφ n _).2,
      (halfVertex_ends hmate hφ n _).1, (hφ _ 0).2]
  · rw [polyVertex, if_neg (by omega), Nat.add_sub_cancel]

/-- The values at the corners of a triangle of a polygon. -/
theorem PolyNode.value {n : ℕ} {p : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : PolyNode σ hmate n p w) (i : Fin 3) : φ p i = polyVertex σ hmate φ n (w i) := by
  rcases h with h | ⟨v, h, rfl⟩
  · rw [polyVertex, if_pos ((HalfNode.bounds hmate h).2.2 i), HalfNode.value hmate hφ h]
  · rw [polyVertex_add hmate hφ, HalfNode.value hmate hφ h]

end glued

/-- The corners of a triangle of a polygon are distinct vertices in the cyclic order. -/
theorem PolyNode.bounds {n : ℕ} {p : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : PolyNode σ hmate n p w) :
    w 1 < w 2 ∧ w 2 < w 0 ∧ (∀ i, w i ≤ 2 ^ (n + 1)) ∧ w 0 < w 1 + 2 ^ (n + 1) := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
  have := Nat.two_pow_pos n
  rcases h with h | ⟨v, h, rfl⟩ <;> obtain ⟨a, b, c⟩ := HalfNode.bounds hmate h
  · exact ⟨a, b, fun i => by have := c i; omega, by have := c 0; omega⟩
  · exact ⟨Nat.add_lt_add_right a _, Nat.add_lt_add_right b _,
      fun i => by show v i + 2 ^ n ≤ _; have := c i; omega,
      by show v 0 + 2 ^ n < v 1 + 2 ^ n + _; have := c 0; omega⟩

/-! ### The vertex of a corner -/

variable [T2Space M] [CompactSpace M] (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
  {F' E' : Type*} {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'} {f' : F'} {i' : Fin 3}
  {y : idealTriangle} (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f' y))

omit [CompactSpace M] in
include hG in
/-- A point near a corner of the second triangulation and near a corner of a triangle of a
polygon of the first. -/
theorem corner_eq_polyVertex {p : P} {n : ℕ} {br : Branch m T q₀} {v : Fin 3 → ℕ}
    (hnode : PolyNode σ hmate n br v) {f : F} {i : Fin 3} {x x' : idealTriangle}
    (hx : T.faceMap f x = T'.faceMap f' x') (hf : br.side.1 = f)
    (hpt : coverPoint br x =
      ⟨T.faceMap f x, (c.trans (T'.faceClass f' y x')).cast rfl hx⟩)
    (hGi : G f i = classTransport L.localSystem (T.faceClass f x triangleCentre) •
      L.flag p (T.faceMap f x))
    {G' : Flag K m} (hG' : G' = classTransport L.localSystem (T'.faceClass f' x' y) •
      L.flag p (T'.faceMap f' x')) :
    (classTransport L.localSystem c)⁻¹ • G' = polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n
      (if v (i - br.side.2) = 2 ^ (n + 1) then 0 else v (i - br.side.2)) := by
  have hglue := isGlued_branchFlags (σ := σ) (q₀ := q₀) hmate hG
  have e : polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n
      (if v (i - br.side.2) = 2 ^ (n + 1) then 0 else v (i - br.side.2)) =
      branchFlags L G br (i - br.side.2) := by
    rw [PolyNode.value hmate hglue hnode]
    split_ifs with h
    · rw [h, polyVertex_period hmate hglue]
    · rfl
  subst hf
  have hc : (coverPoint br x).2 = (c.trans (T'.faceClass f' y x')).cast rfl hx :=
    eq_of_heq (Sigma.mk.inj_iff.1 hpt).2
  rw [e, branchFlags_eq_coverFlag br x, add_sub_cancel]
  refine Eq.trans ?_ (coverFlag_corner (coverPoint br x).2 hGi).symm
  rw [hc, hG',
    classTransport_cast, classTransport_trans, _root_.mul_inv_rev, mul_smul]
  congr 1
  rw [eq_inv_smul_iff, smul_smul, ← classTransport_trans, T'.faceClass_trans,
    T'.faceClass_self, classTransport_refl, one_smul]
  exact congrArg (L.flag p) hx.symm

include hG in
/-- Two local systems see a corner of a second triangulation at one vertex. -/
theorem exists_vertex_pair (σ : E → F × Fin 3) {K₀ : Type w} [Field K₀] {m₀ : ℕ}
    {L₀ : FramedLocalSystem K₀ m₀ P} {G₀ : F → Fin 3 → Flag K₀ m₀}
    (hG₀ : ∀ f i, IsCornerFlag T L₀ f i triangleCentre (G₀ f i))
    {G' : Flag K m} (hG' : IsCornerFlag T' L f' i' y G')
    {G₀' : Flag K₀ m₀} (hG₀' : IsCornerFlag T' L₀ f' i' y G₀') :
    ∃ n k, k < 2 ^ (n + 1) ∧ (classTransport L.localSystem c)⁻¹ • G' =
        polyVertex σ hmate (branchFlags (m := m) (q₀ := q₀) L G) n k ∧
      (classTransport L₀.localSystem c)⁻¹ • G₀' =
        polyVertex σ hmate (branchFlags (m := m₀) (q₀ := q₀) L₀ G₀) n k := by
  have := neBot_corner i'
  obtain ⟨p, hp, hev⟩ := isCornerFlag_iff.1 hG'
  obtain ⟨p', hp', hev'⟩ := isCornerFlag_iff.1 hG₀'
  obtain rfl : p = p' := Subtype.ext (tendsto_nhds_unique hp hp')
  choose P₁ hP₁ hev₁ using fun f i => isCornerFlag_iff.1 (hG f i)
  choose P₂ hP₂ hev₂ using fun f i => isCornerFlag_iff.1 (hG₀ f i)
  have hlim : Tendsto (T'.faceMap f') (comap Subtype.val (𝓝 (Pi.single i' 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (p : M))) := tendsto_comap_iff.2 hp
  obtain ⟨x', ⟨h1, h2⟩, f, i, x, ⟨e1, e2⟩, hx, hfi⟩ := ((hev.and hev').and (hlim.eventually
    (eventually_exists_corner T p (s := fun f i => {x | _ ∧ _})
      fun f i => inter_mem (hev₁ f i) (hev₂ f i)))).exists
  have := neBot_corner i
  rw [show P₁ f i = p from Subtype.ext (tendsto_nhds_unique (hP₁ f i) hfi)] at e1
  rw [show P₂ f i = p from Subtype.ext (tendsto_nhds_unique (hP₂ f i) hfi)] at e2
  -- the branch through the point near the corner
  obtain ⟨n, br, v, hnode, hf, hpt⟩ :=
    exists_polyNode σ hmate m f x ((c.trans (T'.faceClass f' y x')).cast rfl hx)
  obtain ⟨br₀, hr, hnode₀⟩ := hnode.exists_route_eq hmate m₀
  have hpt₀ := (coverPoint_route hr x).symm.trans hpt
  have hf₀ : br₀.side.1 = f := (congrArg (fun r => r.1.1) hr).symm.trans hf
  have hs : br₀.side.2 = br.side.2 := (congrArg (fun r => r.1.2) hr).symm
  refine ⟨n, if v (i - br.side.2) = 2 ^ (n + 1) then 0 else v (i - br.side.2), ?_, ?_, ?_⟩
  · split_ifs with h
    · exact Nat.two_pow_pos _
    · exact lt_of_le_of_ne ((PolyNode.bounds hmate hnode).2.2.1 _) h
  · exact corner_eq_polyVertex hmate hG c hnode hx hf hpt e1 h1
  · rw [← hs]
    exact corner_eq_polyVertex hmate hG₀ c hnode₀ hx hf₀ hpt₀ e2 h2

include hG in
/-- **The vertex of a corner of a second triangulation.**  If the flags of one local system at the
vertices of every polygon are distinct, the corner has the flag of one vertex in every local
system. -/
theorem exists_cuspVertex {K₀ : Type w} [Field K₀] {m₀ : ℕ} {L₀ : FramedLocalSystem K₀ m₀ P}
    {G₀ : F → Fin 3 → Flag K₀ m₀}
    (hG₀ : ∀ f i, IsCornerFlag T L₀ f i triangleCentre (G₀ f i))
    (hinj : ∀ n k l, k < 2 ^ (n + 1) → l < 2 ^ (n + 1) →
      polyVertex σ hmate (branchFlags (q₀ := q₀) L₀ G₀) n k =
        polyVertex σ hmate (branchFlags (q₀ := q₀) L₀ G₀) n l → k = l)
    {n₀ k₀ : ℕ} (hk₀ : k₀ < 2 ^ (n₀ + 1)) {G₀' : Flag K₀ m₀}
    (hG₀' : IsCornerFlag T' L₀ f' i' y G₀')
    (h₀ : (classTransport L₀.localSystem c)⁻¹ • G₀' =
      polyVertex σ hmate (branchFlags (q₀ := q₀) L₀ G₀) n₀ k₀)
    {G' : Flag K m} (hG' : IsCornerFlag T' L f' i' y G') :
    (classTransport L.localSystem c)⁻¹ • G' =
      polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n₀ k₀ := by
  obtain ⟨n, k, hk, h, h'⟩ := exists_vertex_pair hmate hG c σ hG₀ hG' hG₀'
  have hg₀ := isGlued_branchFlags (σ := σ) (q₀ := q₀) hmate hG₀
  have hg := isGlued_branchFlags (σ := σ) (q₀ := q₀) hmate hG
  set N := max n₀ n
  have lift : ∀ a : ℕ, ∀ j < 2 ^ (a + 1), a ≤ N → 2 ^ (N - a) * j < 2 ^ (N + 1) :=
    fun a j hj ha => by
      rw [show N + 1 = N - a + (a + 1) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hj (Nat.two_pow_pos _)
  have e₀ := polyVertex_pow_mul hmate hg₀ n₀ hk₀.le (N - n₀)
  have e₁ := polyVertex_pow_mul hmate hg₀ n hk.le (N - n)
  rw [show n₀ + (N - n₀) = N by omega] at e₀
  rw [show n + (N - n) = N by omega] at e₁
  have hkk := hinj N _ _ (lift n₀ k₀ hk₀ (le_max_left _ _)) (lift n k hk (le_max_right _ _))
    (e₀.trans (h₀.symm.trans (h'.trans e₁.symm)))
  have f₀ := polyVertex_pow_mul hmate hg n₀ hk₀.le (N - n₀)
  have f₁ := polyVertex_pow_mul hmate hg n hk.le (N - n)
  rw [show n₀ + (N - n₀) = N by omega] at f₀
  rw [show n + (N - n) = N by omega] at f₁
  rw [h, ← f₁, ← hkk, f₀]

end FockGoncharov
