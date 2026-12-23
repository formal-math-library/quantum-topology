/-
Lemmas only: no cycle of dual arrows within one subdivided square after a covering forest of pushes.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DeadSides
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedPushes
import Canon.Lemmas.FloerLinks.Detection.Forest.ReachedState
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks

/-!
# Subdivided squares after a forest

When a forest of pushes on a refinement covers all vertices of the squares off the curve, the
reached curve runs through every point inside a subdivided square and from there along edges of
that square to its border.  So no cycle of dual arrows stays within one subdivided square
(`FloerLinks.Detection.PushForest.IsReached.not_transGen_in_square`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

variable {ι : Type*} [DecidableEq ι] {k : ℕ} {sq : ι → Square}
  {a : TongueState ι} {hS : IsCurve a.S a.next}
  {F : PushForest (refinedSquare k sq) (refinedState k a hS)}
  {b : TongueState (ι × Fin k × Fin k)}

/-- **No cycle of dual arrows within one subdivided square.** -/
theorem PushForest.IsReached.not_transGen_in_square (hb : F.IsReached F.pushed b)
    (hsq : Function.Injective sq) (hk : 0 < k)
    (hall : ∀ x, ∀ v ∈ squareVertices (refinedSquare k sq x), v ∉ (refinedState k a hS).S →
      ∃ r ∈ F.pushed, v = F.fst r ∨ v = F.snd r)
    (t : ι) (x : ι × Fin k × Fin k) :
    ¬TransGen (fun y z => y.1 = t ∧ z.1 = t ∧
      IsDualArrow b.S b.next (refinedSquare k sq) b.τ b.lev y z) x x := by
  classical
  intro hcyc
  set Q := refinedPatch sq hsq hk a hS t
  have hc : IsCurve (refinedState k a hS).S (refinedState k a hS).next := isCurve_refined hS
  have hmem : ∀ p, IsInnerPoint k p → Q.point p ∈ b.S := fun p hp => by
    have hv := Q.mem_squareVertices_round (c := p) ⟨hp.2.1, hp.2.2.2⟩ .bottom 0
    rw [show cellRound p .bottom 0 = p from rfl] at hv
    exact (hb.2.1 _).2 (.inr (hall _ _ hv (Q.notMem p hp)))
  have hout : ∀ p, IsInnerPoint k p →
      ∃ m, ¬∃ q, IsInnerPoint k q ∧ b.next^[m] (Q.point p) = Q.point q := fun p hp => by
    obtain ⟨m, hm⟩ := hb.exists_iterate_mem hc (hmem p hp)
    exact ⟨m, fun ⟨q, hq, e⟩ => Q.notMem q hq (e ▸ hm)⟩
  -- the curve leaves an inner point along an edge of the square
  have hstep : ∀ p, IsInnerPoint k p → ∃ c d,
      ((p = cellRound c d 0 ∧ b.next (Q.point p) = Q.point (cellRound c d 1)) ∨
        (p = cellRound c d 1 ∧ b.next (Q.point p) = Q.point (cellRound c d 0))) := fun p hp => by
    rcases hb.next_cases hc (hmem p hp) with ⟨h, -⟩ | ⟨r, hr, hside⟩
    · exact absurd h (Q.notMem p hp)
    have hne : (refinedSquare k sq r).boundary (Q.point p) (b.next (Q.point p)) ≠ 0 :=
      (edgeSign_ne_zero_iff (refinedState k a hS).τ r _ _).1 (by
        rw [(F.sign_sides hc hr).2 hside]
        decide)
    obtain ⟨c, h₁, h₂, rfl, -⟩ := Q.squares r p hp (mem_squareVertices_of_boundary_ne_zero hne)
    obtain ⟨d, hd⟩ := Q.exists_side_of_boundary_ne_zero ⟨h₁, h₂⟩ hne
    have hle := cellRound_le (k := k) (c := c) ⟨h₁, h₂⟩ d
    rcases hd with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [⟨c, d, .inl ⟨Q.point_inj _ _ hp.2.1.le hp.2.2.2.le (hle _).1 (hle _).2 e₀, e₁⟩⟩,
      ⟨c, d, .inr ⟨Q.point_inj _ _ hp.2.1.le hp.2.2.2.le (hle _).1 (hle _).2 e₀, e₁⟩⟩]
  -- the steps up to the border
  set steps : ℕ × ℕ → ℕ := fun p =>
    if h : ∃ m, ¬∃ q, IsInnerPoint k q ∧ b.next^[m] (Q.point p) = Q.point q then Nat.find h else 0
  have hdec : ∀ p q, IsInnerPoint k p → b.next (Q.point p) = Q.point q → steps q < steps p :=
    fun p q hp e => by
    simp only [steps, dif_pos (hout p hp)]
    have hspec := Nat.find_spec (hout p hp)
    obtain ⟨m, hm⟩ : ∃ m, Nat.find (hout p hp) = m + 1 := by
      refine ⟨_, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun h0 => ?_)).symm⟩
      rw [h0] at hspec
      exact hspec ⟨p, hp, rfl⟩
    rw [hm] at hspec ⊢
    rw [Function.iterate_succ_apply, e] at hspec
    rw [dif_pos ⟨m, hspec⟩]
    exact Nat.lt_succ_of_le (Nat.find_min' _ hspec)
  set R : Square := ⟨scaled k (sq t).base, (sq t).plane⟩
  let sq' : {y : ι × Fin k × Fin k // y.1 = t} → Square := fun y => refinedSquare k sq y
  have hsq' : Function.Injective sq' := fun y z e =>
    Subtype.ext (refinedSquare_injective hk hsq e)
  have hlift : ∀ {y z}, TransGen (fun y z => y.1 = t ∧ z.1 = t ∧
      IsDualArrow b.S b.next (refinedSquare k sq) b.τ b.lev y z) y z → ∃ hy hz,
      TransGen (IsDualArrow b.S b.next sq' (fun y => b.τ y.1) fun y => b.lev y.1)
        ⟨y, hy⟩ ⟨z, hz⟩ := fun {y z} h => by
    have hsub : ∀ {y z} (hy : y.1 = t) (hz : z.1 = t),
        IsDualArrow b.S b.next (refinedSquare k sq) b.τ b.lev y z →
        IsDualArrow b.S b.next sq' (fun y => b.τ y.1) (fun y => b.lev y.1) ⟨y, hy⟩ ⟨z, hz⟩ :=
      fun _ _ ⟨hl, u, v, hu, hc, hlow, h₁, h₂⟩ =>
        ⟨hl, u, v, hu, hc, fun r => hlow r.1, h₁, h₂⟩
    induction h with
    | single h => exact ⟨h.1, h.2.1, .single (hsub h.1 h.2.1 h.2.2)⟩
    | tail _ h ih =>
      obtain ⟨hy, hz, ih⟩ := ih
      exact ⟨hy, h.2.1, ih.tail (hsub hz h.2.1 h.2.2)⟩
  obtain ⟨_, _, hcyc'⟩ := hlift hcyc
  refine IsDualArrow.not_transGen_self_of_blocks hsq' (fun _ => ()) (fun _ => R) (fun _ => k)
    (fun _ => k) (fun ⟨⟨_, i, j⟩, rfl⟩ => ⟨i, i.2, j, j.2, rfl⟩) (fun _ _ _ h => absurd rfl h)
    (fun _ i j => steps (i, j)) (fun _ i j hi hj => ?_) _ hcyc'
  have hp : IsInnerPoint k (i + 1, j + 1) := ⟨Nat.succ_pos i, hi, Nat.succ_pos j, hj⟩
  have hchain : ∀ q, b.next (Q.point (i + 1, j + 1)) = Q.point q →
      curveChain b.S b.next (Q.point q) (Q.point (i + 1, j + 1)) ≠ 0 := fun q e => by
    rw [curveChain_swap, curveChain, if_pos ⟨hmem _ hp, e⟩, if_neg fun h =>
      hb.1.not_back _ (hmem _ hp) (by rw [e]; exact h.2)]
    decide
  obtain ⟨c, d, ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩⟩ := hstep _ hp
  · refine ⟨(cellRound c d 1).1, (cellRound c d 1).2, ?_, hdec _ _ hp e₁, hchain _ e₁⟩
    cases d <;> simp [cellRound, Prod.ext_iff] at e₀ ⊢ <;> omega
  · refine ⟨(cellRound c d 0).1, (cellRound c d 0).2, ?_, hdec _ _ hp e₁, hchain _ e₁⟩
    cases d <;> simp [cellRound, Prod.ext_iff] at e₀ ⊢ <;> omega

end FloerLinks.Detection
