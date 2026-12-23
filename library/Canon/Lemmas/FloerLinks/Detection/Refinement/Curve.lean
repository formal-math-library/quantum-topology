/-
Lemmas only: the curve of a refinement.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Squares
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Refined curves

A lattice curve becomes in the refined lattice the curve that runs through `k` pieces of each of
its edges.  Its `k`th iterate takes the image of a vertex to the image of the successor, so the
components and their shapes are kept, and on an edge of the fine lattice it has the value of the
coarse curve when the edge is a piece of a coarse edge and none otherwise.

## Main definitions

* `FloerLinks.Detection.refinedCurve`, `FloerLinks.Detection.refinedNext`: the refined curve.

## Main results

* `FloerLinks.Detection.isCurve_refined`: it is a curve.
* `FloerLinks.Detection.curveChain_refined_of_piece`: its value on a piece.
* `FloerLinks.Detection.refinedNext_iterate`: it follows the coarse curve.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {k : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- One coordinate of an interior point of an edge. -/
theorem eq_or_eq_of_coord_eq {a b c d : ℤ} {m m' : ℕ} (hm : 0 < m) (hmk : m < k) (hm' : m' ≤ k)
    (h₁ : (b - a).natAbs ≤ 1) (h₂ : (d - c).natAbs ≤ 1)
    (h : (k : ℤ) * a + m * (b - a) = k * c + m' * (d - c)) :
    (a = b ∧ (c = d → a = c)) ∨ (a = c ∧ b = d ∧ m = m') ∨ (a = d ∧ b = c ∧ m + m' = k) := by
  have hk : (0 : ℤ) < k := by omega
  have hd : (k : ℤ) * (a - c) = m' * (d - c) - m * (b - a) := by linarith
  clear h
  obtain ⟨i, rfl⟩ : ∃ i, b = a + i := ⟨b - a, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = c + j := ⟨d - c, by ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, a = c + e := ⟨a - c, by ring⟩
  simp only [add_sub_cancel_left] at hd h₁ h₂
  have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  have hr : -2 * (k : ℤ) < k * e ∧ (k : ℤ) * e < 2 * k := by
    rw [hd]
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> constructor <;> omega
  have he₁ : e < 2 := lt_of_mul_lt_mul_left (by linarith [hr.2] : (k : ℤ) * e < k * 2) hk.le
  have he₂ : -2 < e := lt_of_mul_lt_mul_left (by linarith [hr.1] : (k : ℤ) * -2 < k * e) hk.le
  clear hr h₁ h₂
  obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  all_goals rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

/-- An interior point of an edge lies on no other edge. -/
theorem eq_or_eq_of_edgePoint_eq {a b c d : Vertex} {m m' : ℕ} (hab : Adjacent a b)
    (hcd : Adjacent c d) (hm : 0 < m) (hmk : m < k) (hm' : m' ≤ k)
    (e : edgePoint k a b m = edgePoint k c d m') :
    (a = c ∧ b = d ∧ m = m') ∨ (a = d ∧ b = c ∧ m + m' = k) := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain ⟨c₁, c₂, c₃⟩ := c
  obtain ⟨d₁, d₂, d₃⟩ := d
  simp only [edgePoint, Vertex.mk.injEq] at e
  obtain ⟨e₁, e₂, e₃⟩ := e
  unfold Adjacent at hab hcd
  dsimp only at hab hcd
  have hx := eq_or_eq_of_coord_eq hm hmk hm' (by omega) (by omega) e₁
  have hy := eq_or_eq_of_coord_eq hm hmk hm' (by omega) (by omega) e₂
  have hz := eq_or_eq_of_coord_eq hm hmk hm' (by omega) (by omega) e₃
  clear e₁ e₂ e₃
  have ab : (a₁ ≠ b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ∨ (a₁ = b₁ ∧ a₂ ≠ b₂ ∧ a₃ = b₃) ∨
      (a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ ≠ b₃) := by clear hx hy hz hcd; omega
  have cd₁ : c₁ ≠ d₁ → c₂ = d₂ ∧ c₃ = d₃ := by clear hx hy hz hab ab; omega
  have cd₂ : c₂ ≠ d₂ → c₁ = d₁ ∧ c₃ = d₃ := by clear hx hy hz hab ab cd₁; omega
  have cd₃ : c₃ ≠ d₃ → c₁ = d₁ ∧ c₂ = d₂ := by clear hx hy hz hab ab cd₁ cd₂; omega
  clear hab hcd
  simp only [Vertex.mk.injEq]
  rcases ab with ⟨na, ea, ea'⟩ | ⟨ea, na, ea'⟩ | ⟨ea, ea', na⟩
  · rcases hx with ⟨h, -⟩ | ⟨h, h', hk⟩ | ⟨h, h', hk⟩
    · exact absurd h na
    all_goals
      subst h h'
      obtain ⟨f, f'⟩ := cd₁ (by omega)
      rcases hy with ⟨-, hy⟩ | ⟨g, g', -⟩ | ⟨g, g', -⟩ <;>
        rcases hz with ⟨-, hz⟩ | ⟨u, u', -⟩ | ⟨u, u', -⟩ <;> simp_all
  · rcases hy with ⟨h, -⟩ | ⟨h, h', hk⟩ | ⟨h, h', hk⟩
    · exact absurd h na
    all_goals
      subst h h'
      obtain ⟨f, f'⟩ := cd₂ (by omega)
      rcases hx with ⟨-, hx⟩ | ⟨g, g', -⟩ | ⟨g, g', -⟩ <;>
        rcases hz with ⟨-, hz⟩ | ⟨u, u', -⟩ | ⟨u, u', -⟩ <;> simp_all
  · rcases hz with ⟨h, -⟩ | ⟨h, h', hk⟩ | ⟨h, h', hk⟩
    · exact absurd h na
    all_goals
      subst h h'
      obtain ⟨f, f'⟩ := cd₃ (by omega)
      rcases hx with ⟨-, hx⟩ | ⟨g, g', -⟩ | ⟨g, g', -⟩ <;>
        rcases hy with ⟨-, hy⟩ | ⟨u, u', -⟩ | ⟨u, u', -⟩ <;> simp_all

/-- The vertices of the refined curve. -/
def refinedCurve (k : ℕ) (S : Finset Vertex) (next : Equiv.Perm Vertex) : Finset Vertex :=
  (S ×ˢ Finset.range k).image fun x => edgePoint k x.1 (next x.1) x.2

/-- A vertex of the refined curve. -/
theorem mem_refinedCurve {v : Vertex} :
    v ∈ refinedCurve k S next ↔ ∃ a ∈ S, ∃ m < k, v = edgePoint k a (next a) m := by
  simp only [refinedCurve, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨a, m, ⟨ha, hm⟩, e⟩ => ⟨a, ha, m, hm, e.symm⟩,
    fun ⟨a, ha, m, hm, e⟩ => ⟨a, m, ⟨ha, hm⟩, e.symm⟩⟩

/-- The points of the refined curve are different. -/
theorem edgePoint_curve_injective (h : IsCurve S next) :
    Function.Injective fun x : {v // v ∈ S} × Fin k => edgePoint k x.1 (next x.1) x.2 := by
  rintro ⟨⟨a, ha⟩, ⟨m, hm⟩⟩ ⟨⟨c, hc⟩, ⟨m', hm'⟩⟩ e
  dsimp only at e
  have key : ∀ {a c : Vertex} {m m' : ℕ}, a ∈ S → c ∈ S → 0 < m → m < k → m' < k →
      edgePoint k a (next a) m = edgePoint k c (next c) m' → a = c ∧ m = m' := by
    intro a c m m' ha hc h₀ hm hm' e
    rcases eq_or_eq_of_edgePoint_eq (h.adjacent a ha) (h.adjacent c hc) h₀ hm hm'.le e with
      ⟨e₁, -, e₂⟩ | ⟨e₁, e₂, -⟩
    · exact ⟨e₁, e₂⟩
    · exact absurd ((congrArg next e₂).trans e₁.symm) (h.not_back a ha)
  obtain ⟨rfl, rfl⟩ : a = c ∧ m = m' := by
    rcases Nat.eq_zero_or_pos m with rfl | h₀
    · rcases Nat.eq_zero_or_pos m' with rfl | h₀'
      · have hk : (k : ℤ) ≠ 0 := by omega
        simp only [edgePoint_zero, scaled, Vertex.mk.injEq, mul_eq_mul_left_iff, hk,
          or_false] at e
        exact ⟨Vertex.ext e.1 e.2.1 e.2.2, rfl⟩
      · obtain ⟨rfl, rfl⟩ := key hc ha h₀' hm' hm e.symm
        exact ⟨rfl, rfl⟩
    · exact key ha hc h₀ hm hm' e
  rfl

/-- One step along the pieces of a curve. -/
def pieceShift (k : ℕ) (h : IsCurve S next) : Equiv.Perm ({v // v ∈ S} × Fin k) :=
  ((Equiv.refl _).prodCongr (finRotate k)).trans
    (Equiv.prodCongrLeft fun m : Fin k =>
      if (m : ℕ) = 0 then next.subtypePerm (p := fun v => v ∈ S) fun v => (h.mem v).symm
      else Equiv.refl _)

/-- The successor along the refined curve. -/
noncomputable def refinedNext (k : ℕ) (h : IsCurve S next) : Equiv.Perm Vertex :=
  (pieceShift k h).viaEmbedding ⟨_, edgePoint_curve_injective h⟩

/-- The successor of a point of an edge is the next one. -/
theorem refinedNext_edgePoint (h : IsCurve S next) {a : Vertex} (ha : a ∈ S) {m : ℕ}
    (hm : m < k) :
    refinedNext k h (edgePoint k a (next a) m) = edgePoint k a (next a) (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ((pieceShift (k + 1) h).viaEmbedding_apply ⟨_, edgePoint_curve_injective h⟩
    (⟨a, ha⟩, ⟨m, hm⟩)).trans ?_
  simp only [pieceShift, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.prodCongrLeft_apply, Function.Embedding.coeFn_mk, coe_finRotate]
  by_cases hlast : m + 1 < k + 1
  · simp [show (⟨m, hm⟩ : Fin (k + 1)) ≠ Fin.last k from fun e => by
      have := congrArg Fin.val e; simp at this; omega]
  · obtain rfl : m = k := by omega
    simp [show (⟨m, hm⟩ : Fin (m + 1)) = Fin.last m from rfl]

/-- **The refined curve follows the coarse one.** -/
theorem refinedNext_iterate (h : IsCurve S next) {a : Vertex} (ha : a ∈ S) {m : ℕ} (hm : m ≤ k) :
    (refinedNext k h)^[m] (scaled k a) = edgePoint k a (next a) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), refinedNext_edgePoint h ha (by omega)]

/-- A point of the curve on an edge, the ends included. -/
theorem edgePoint_mem (h : IsCurve S next) {a : Vertex} (ha : a ∈ S) {m : ℕ} (hk : 0 < k)
    (hm : m ≤ k) : edgePoint k a (next a) m ∈ refinedCurve k S next := by
  rw [mem_refinedCurve]
  rcases hm.lt_or_eq with hm | rfl
  · exact ⟨a, ha, m, hm, rfl⟩
  · exact ⟨next a, (h.mem a).1 ha, 0, hk, by simp⟩

/-- The edges of the refined curve are pieces. -/
theorem isPiece_refinedNext (h : IsCurve S next) {v : Vertex} (hv : v ∈ refinedCurve k S next) :
    ∃ a ∈ S, IsPiece k a (next a) v (refinedNext k h v) := by
  obtain ⟨a, ha, m, hm, rfl⟩ := mem_refinedCurve.1 hv
  exact ⟨a, ha, h.adjacent a ha, m, hm, rfl, refinedNext_edgePoint h ha hm⟩

/-- Two coarse edges with one piece are one. -/
theorem IsPiece.edge_eq {a b c d u v : Vertex} (h : IsPiece k a b u v) (h' : IsPiece k c d u v) :
    a = c ∧ b = d := by
  have hk : 0 < k := (Nat.zero_le _).trans_lt h.2.choose_spec.1
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent h.adjacent
  · exact ⟨h.ascending.2.1.trans h'.ascending.2.1.symm,
      h.ascending.2.2.trans h'.ascending.2.2.symm⟩
  · exact ⟨h.swap.ascending.2.2.trans h'.swap.ascending.2.2.symm,
      h.swap.ascending.2.1.trans h'.swap.ascending.2.1.symm⟩

/-- **The refined curve is a curve.** -/
theorem isCurve_refined (h : IsCurve S next) :
    IsCurve (refinedCurve k S next) (refinedNext k h) where
  mem v := by
    constructor
    · intro hv
      obtain ⟨a, ha, m, hm, rfl⟩ := mem_refinedCurve.1 hv
      rw [refinedNext_edgePoint h ha hm]
      exact edgePoint_mem h ha (by omega) hm
    · intro hv
      by_contra hn
      refine hn ?_
      rwa [refinedNext, Equiv.Perm.viaEmbedding_apply_of_notMem] at hv
      rintro ⟨⟨a, m⟩, rfl⟩
      exact hn (mem_refinedCurve.2 ⟨a, a.2, m, m.2, rfl⟩)
  adjacent v hv := by
    obtain ⟨_, _, hp⟩ := isPiece_refinedNext h hv
    exact hp.adjacent
  not_back v hv he := by
    obtain ⟨a, ha, m, hm, rfl⟩ := mem_refinedCurve.1 hv
    have hp : IsPiece k a (next a) (edgePoint k a (next a) m) (edgePoint k a (next a) (m + 1)) :=
      ⟨h.adjacent a ha, m, hm, rfl, rfl⟩
    rw [refinedNext_edgePoint h ha hm] at he
    by_cases hlast : m + 1 < k
    · rw [refinedNext_edgePoint h ha hlast] at he
      have hq : IsPiece k a (next a) (edgePoint k a (next a) (m + 1))
          (edgePoint k a (next a) m) := ⟨h.adjacent a ha, m + 1, hlast, rfl, he.symm⟩
      have := (IsPiece.edge_eq hq hp.swap).1
      have := h.adjacent a ha
      simp [Adjacent, ← ‹a = next a›] at this
    · have hk : m + 1 = k := by omega
      have hb := (h.mem a).1 ha
      have e : edgePoint k a (next a) (m + 1) = edgePoint k (next a) (next (next a)) 0 := by
        simp [hk]
      rw [e, refinedNext_edgePoint h hb (by omega)] at he
      have hq : IsPiece k (next a) (next (next a)) (edgePoint k a (next a) (m + 1))
          (edgePoint k a (next a) m) := ⟨h.adjacent _ hb, 0, by omega, e, he.symm⟩
      exact h.not_back a ha (IsPiece.edge_eq hq hp.swap).2

/-- An edge of the refined curve is a piece of one of the coarse curve. -/
theorem refined_edge_iff (h : IsCurve S next) {a b u v : Vertex} (hp : IsPiece k a b u v) :
    u ∈ refinedCurve k S next ∧ refinedNext k h u = v ↔ a ∈ S ∧ next a = b := by
  constructor
  · rintro ⟨hu, rfl⟩
    obtain ⟨c, hc, hq⟩ := isPiece_refinedNext h hu
    obtain ⟨rfl, rfl⟩ := hq.edge_eq hp
    exact ⟨hc, rfl⟩
  · rintro ⟨ha, rfl⟩
    obtain ⟨-, m, hm, rfl, rfl⟩ := hp
    exact ⟨edgePoint_mem h ha (by omega) hm.le, refinedNext_edgePoint h ha hm⟩

/-- **The refined curve on a piece** of a coarse edge. -/
theorem curveChain_refined_of_piece (h : IsCurve S next) {a b u v : Vertex}
    (hp : IsPiece k a b u v) :
    curveChain (refinedCurve k S next) (refinedNext k h) u v = curveChain S next a b := by
  classical
  simp only [curveChain, refined_edge_iff h hp, refined_edge_iff h hp.swap]

/-- The refined curve runs on pieces only. -/
theorem curveChain_refined_of_not_piece (h : IsCurve S next) {u v : Vertex}
    (hp : ∀ a b, ¬IsPiece k a b u v) :
    curveChain (refinedCurve k S next) (refinedNext k h) u v = 0 := by
  have h₁ : ¬(u ∈ refinedCurve k S next ∧ refinedNext k h u = v) := by
    rintro ⟨hu, rfl⟩
    obtain ⟨_, _, hq⟩ := isPiece_refinedNext h hu
    exact hp _ _ hq
  have h₂ : ¬(v ∈ refinedCurve k S next ∧ refinedNext k h v = u) := by
    rintro ⟨hv, rfl⟩
    obtain ⟨_, _, hq⟩ := isPiece_refinedNext h hv
    exact hp _ _ hq.swap
  simp [curveChain, h₁, h₂]

/-- The refined curve has `k` times as many vertices. -/
theorem card_refinedCurve (h : IsCurve S next) :
    (refinedCurve k S next).card = k * S.card := by
  rw [refinedCurve, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, mul_comm]
  rintro ⟨a, m⟩ hx ⟨c, m'⟩ hy e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hy
  have := edgePoint_curve_injective h (k := k) (a₁ := (⟨a, hx.1⟩, ⟨m, hx.2⟩))
    (a₂ := (⟨c, hy.1⟩, ⟨m', hy.2⟩)) e
  simpa [Prod.ext_iff, Subtype.ext_iff, Fin.ext_iff] using this

end FloerLinks.Detection
