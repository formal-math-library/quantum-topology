/-
Lemmas only: pushes onto two neighbouring points of a side of a refined square.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorChart
import Canon.Lemmas.FloerLinks.Detection.Forest.LevelFresh
import Canon.Lemmas.FloerLinks.Detection.Refinement.Sampled

/-!
# Pushes onto the border

In the odd refinement of a sampled chain the square at a segment of a side of a subdivided square
can be pushed onto the two ends of the segment when the coarse square is alone with its sign on
that edge off the curve, and is the sole free one at the coarse vertex where the segment is at an
end of the edge (`FloerLinks.Detection.IsChartOf.canPush_segment`).  This covers the pairs
hanging inside the sides and the squares at the corners.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}

/-- A square free at its two new vertices, these being off the curve, has the others against it on
its three new sides. -/
theorem IsSampledChain.edgeSign_eq_neg_of_isFreeAt {S : Finset Vertex} {next : Equiv.Perm Vertex}
    {τ : ι → ℤˣ} {lev : ι → ℕ} (h : IsSampledChain lo hi S next sq τ lev) {t r : ι}
    {x y : Vertex} (hx : (x ∉ S ∧ IsFreeAt sq τ t x) ∨ (y ∉ S ∧ IsFreeAt sq τ t y))
    (hr : r ≠ t) (ht : edgeSign sq τ t x y ≠ 0) (hne : edgeSign sq τ r x y ≠ 0) :
    edgeSign sq τ r x y = -edgeSign sq τ t x y := by
  rcases hx with ⟨hS, hf⟩ | ⟨hS, hf⟩
  · exact (h.isAloneAt_of_isFreeAt hS hf ht).eq_neg hr hne
  · rw [edgeSign_swap t y x, neg_ne_zero] at ht
    exact (IsAloneAt.comm.1 (h.isAloneAt_of_isFreeAt hS hf ht)).eq_neg hr hne

/-- On an edge off the curve a square of higher level alone with its sign has no company of the
first level. -/
theorem IsSampledChain.edgeSign_eq_zero_of_isAloneAt {S : Finset Vertex}
    {next : Equiv.Perm Vertex} {τ : ι → ℤˣ} {lev : ι → ℕ}
    (h : IsSampledChain lo hi S next sq τ lev) {t r : ι} {x y : Vertex}
    (hc : curveChain S next x y = 0) (ht : IsAloneAt sq τ t x y) (hl : lev t ≠ 0) (hr : lev r = 0) :
    edgeSign sq τ r x y = 0 := by
  by_contra hne
  obtain ⟨r', -, hr', he, -⟩ := h.exists_levelPartner hc hne hr
  have h₁ : r ≠ t := fun e => hl (e ▸ hr)
  have h₂ : r' ≠ t := fun e => hl (e ▸ hr')
  have e₁ := ht.eq_neg h₁ hne
  have e₂ := ht.eq_neg h₂ (by rw [he]; exact neg_ne_zero.2 hne)
  omega

variable {hS : IsCurve a.S a.next} {t : ι}
  {P : FlatPatch (refinedSquare k sq) (refinedState k a hS) k} {U V : CellSide → Vertex}

/-- **A push onto a segment of the border.**  The cell at the segment `x` of the side `e`,
entered from the opposite side, can be pushed when the square is alone with its sign on that
edge off the curve and sole free at an end of the edge that the segment reaches. -/
theorem IsChartOf.canPush_segment (hP : IsChartOf t P U V)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hodd : k % 2 = 1) (e : CellSide) {x : ℕ}
    (hx : x < k) (hc : curveChain a.S a.next (U e) (V e) = 0)
    (halone : IsAloneAt sq a.τ t (U e) (V e))
    (hfirst : x = 0 → U e ∉ a.S ∧ IsSoleFreeAt sq a.τ t (U e))
    (hlast : x + 1 = k → V e ∉ a.S ∧ IsSoleFreeAt sq a.τ t (V e)) :
    CanPush (refinedSquare k sq) (refinedState k a hS) (P.cell (borderCell k e x))
      (P.pushVertex (borderCell k e x) e.opposite 0) (P.pushVertex (borderCell k e x) e.opposite 1)
      (P.pushVertex (borderCell k e x) e.opposite 2)
      (P.pushVertex (borderCell k e x) e.opposite 3) := by
  set c := borderCell k e x with hc₀
  have hR := h.refined_of_odd hodd
  have hlt : c.1 < k ∧ c.2 < k := by cases e <;> simp [hc₀, borderCell] <;> omega
  have hnew : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      ∃ m, (m = x ∨ m = x + 1) ∧ cellRound c e.opposite i = borderPoint k e m := fun i hi => by
    obtain rfl | rfl := hi <;> cases e <;>
      simp [hc₀, borderCell, CellSide.opposite, cellRound, borderPoint, Prod.ext_iff] <;> omega
  have hmem : ∀ i, P.point (cellRound c e.opposite i) ∈
      squareVertices (refinedSquare k sq (P.cell c)) := fun i => by
    have hb := P.edgeSign_round hlt e.opposite i
    exact mem_squareVertices_of_boundary_ne_zero ((edgeSign_ne_zero_iff _ _ _ _).1
      (by rw [hb]; split <;> decide : edgeSign (refinedSquare k sq) (refinedState k a hS).τ
        (P.cell c) _ (P.point (cellRound c e.opposite (i + 1))) ≠ 0))
  have hgood : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      P.point (cellRound c e.opposite i) ∉ refinedCurve k a.S a.next ∧
        IsFreeAt (refinedSquare k sq) (fun x => a.τ x.1) (P.cell c)
          (P.point (cellRound c e.opposite i)) ∧
        (P.level ≠ 0 → ∀ r : ι × Fin k × Fin k, a.lev r.1 = 0 →
          P.point (cellRound c e.opposite i) ∉ squareVertices (refinedSquare k sq r)) := by
    intro i hi
    obtain ⟨m, hm, he⟩ := hnew i hi
    have hmem' := hmem i
    rw [he, hP.point e m (by omega)] at hmem' ⊢
    have hadj : Adjacent (U e) (V e) :=
      adjacent_of_boundary_ne_zero (right_ne_zero_of_mul (hP.side e))
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · obtain ⟨hU, hsole⟩ := hfirst (by omega)
      rw [edgePoint_zero] at hmem' ⊢
      exact ⟨scaled_notMem_refinedCurve h.curve hU,
        isFreeAt_scaled h.acute hsole.isFreeAt (hP.fst_cell c) hmem',
        fun hl r hr hmem => h.lev_ne_zero_of_isSoleFreeAt hU hsole (hP.level_eq ▸ hl)
          (mem_squareVertices_of_scaled_mem hmem) hr⟩
    rcases (show m ≤ k by omega).lt_or_eq with hmk | rfl
    · exact ⟨edgePoint_notMem_refinedCurve h.curve hadj hc hm₀ hmk,
        isFreeAt_edgePoint h.injective h.acute halone hm₀ hmk (hP.fst_cell c) hmem',
        fun hl r hr hmem => edgeSign_ne_zero_of_mem_edgePoint a.τ hadj hm₀ hmk hmem
          (h.edgeSign_eq_zero_of_isAloneAt hc halone (hP.level_eq ▸ hl) hr)⟩
    · obtain ⟨hV, hsole⟩ := hlast (by omega)
      rw [edgePoint_self] at hmem' ⊢
      exact ⟨scaled_notMem_refinedCurve h.curve hV,
        isFreeAt_scaled h.acute hsole.isFreeAt (hP.fst_cell c) hmem',
        fun hl r hr hmem => h.lev_ne_zero_of_isSoleFreeAt hV hsole (hP.level_eq ▸ hl)
          (mem_squareVertices_of_scaled_mem hmem) hr⟩
  refine P.canPush hlt _ (fun i hi => .inr ⟨(hgood i hi).1, fun _ => (hgood i hi).2.1,
    (hgood i hi).2.2⟩) fun i j hij => .inr (.inr fun r hr hne => ?_)
  have hij' : j = i + 1 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hcell : edgeSign (refinedSquare k sq) (refinedState k a hS).τ (P.cell c)
      (P.point (cellRound c e.opposite i)) (P.point (cellRound c e.opposite j)) ≠ 0 := by
    rw [hij', P.edgeSign_round hlt e.opposite i]
    split <;> decide
  refine hR.edgeSign_eq_neg_of_isFreeAt ?_ hr hcell hne
  rcases hij with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [.inr ⟨(hgood 2 (.inl rfl)).1, (hgood 2 (.inl rfl)).2.1⟩,
    .inl ⟨(hgood 2 (.inl rfl)).1, (hgood 2 (.inl rfl)).2.1⟩,
    .inl ⟨(hgood 3 (.inr rfl)).1, (hgood 3 (.inr rfl)).2.1⟩]

end FloerLinks.Detection
